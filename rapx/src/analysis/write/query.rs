//! Demand-driven instance discovery, followed by bottom-up SCC evaluation.
use petgraph::{Direction::Incoming, algo::tarjan_scc, graph::DiGraph};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Operand, TerminatorKind, traversal},
    ty::{self, GenericArgsRef, Instance, InstanceKind, TyCtxt, TypingEnv},
};
use std::{collections::VecDeque, rc::Rc};

use super::{WriteSummary, dataflow, models, types::Frame};
use crate::{
    compat::{FxHashMap, FxHashSet},
    helpers::mir_utils::is_std_crate_def_id,
};

pub type QueryKey<'tcx> = (DefId, GenericArgsRef<'tcx>);
type Cache<'tcx> = FxHashMap<QueryKey<'tcx>, Rc<WriteSummary>>;
const MAX_DEPTH: usize = 32;
// Invalidation of a caller's reference slots can retract an old target.
// Bound re-evaluation even if an SCC alternates between two such summaries.
const MAX_ROUNDS: usize = 64;

pub struct WriteAnalysis<'tcx> {
    tcx: TyCtxt<'tcx>,
    cache: FxHashMap<TypingEnv<'tcx>, Cache<'tcx>>,
}

enum Callee<'tcx> {
    Instance(QueryKey<'tcx>),
    Leaf(Rc<WriteSummary>),
}

impl<'tcx> WriteAnalysis<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            cache: FxHashMap::default(),
        }
    }

    pub fn query_writes(&mut self, id: DefId, args: GenericArgsRef<'tcx>) -> Rc<WriteSummary> {
        self.query_writes_in(id, args, TypingEnv::post_analysis(self.tcx, id))
    }

    /// Use the root caller's environment if args contain its type parameters.
    pub fn query_writes_in(
        &mut self,
        id: DefId,
        args: GenericArgsRef<'tcx>,
        env: TypingEnv<'tcx>,
    ) -> Rc<WriteSummary> {
        let tcx = self.tcx;
        let cache = self.cache.entry(env).or_default();
        let root = (id, tcx.erase_and_anonymize_regions(args));
        if let Some(hit) = cache.get(&root) {
            return hit.clone();
        }
        if !tcx.is_mir_available(id) || tcx.intrinsic(id).is_some() {
            return Rc::new(models::unknown());
        }

        let mut graph = DiGraph::<_, ()>::new();
        let start = graph.add_node(root);
        let mut nodes = FxHashMap::from_iter([(root, start)]);
        let mut work = VecDeque::from([(start, 0)]);
        let mut calls = FxHashMap::default();
        let frame = |(id, args)| Frame {
            tcx,
            body: tcx.optimized_mir(id),
            args,
            env,
        };
        while let Some((node, depth)) = work.pop_front() {
            let f = frame(graph[node]);
            let mut sites = FxHashMap::default();
            for (bb, block) in traversal::reverse_postorder(f.body) {
                let term = &block.terminator().kind;
                let TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } = term
                else {
                    continue;
                };
                let mut callee = resolve(f, func, args, *destination);
                if let Callee::Instance(key) = callee
                    && !cache.contains_key(&key)
                {
                    if let Some(&target) = nodes.get(&key) {
                        graph.add_edge(node, target, ());
                    } else if depth >= MAX_DEPTH {
                        let mut s = WriteSummary::default();
                        s.gaps.truncated = true;
                        callee = Callee::Leaf(Rc::new(s));
                    } else {
                        let target = graph.add_node(key);
                        nodes.insert(key, target);
                        graph.add_edge(node, target, ());
                        work.push_back((target, depth + 1));
                    }
                }
                sites.insert(bb, callee);
            }
            calls.insert(node, sites);
        }

        // Tarjan yields callees before callers. In-progress summaries are local
        // to this query, so another root cannot see a recursive placeholder.
        let mut results = Cache::default();
        for component in tarjan_scc(&graph) {
            let members: FxHashSet<_> = component.iter().copied().collect();
            let mut budget = MAX_ROUNDS * members.len();
            let mut queued = members.clone();
            let mut queue = VecDeque::from(component);
            for &n in &members {
                results.insert(graph[n], Rc::new(WriteSummary::default()));
            }
            while let Some(n) = queue.pop_front() {
                if budget == 0 {
                    for &member in &members {
                        let summary = results.get_mut(&graph[member]).unwrap();
                        Rc::make_mut(summary).gaps.truncated = true;
                    }
                    break;
                }
                budget -= 1;
                queued.remove(&n);
                let key = graph[n];
                let sites: FxHashMap<BasicBlock, _> = calls[&n]
                    .iter()
                    .map(|(&bb, callee)| {
                        (
                            bb,
                            match callee {
                                Callee::Instance(k) => {
                                    results.get(k).unwrap_or_else(|| &cache[k]).clone()
                                }
                                Callee::Leaf(s) => s.clone(),
                            },
                        )
                    })
                    .collect();
                let next = dataflow::run(frame(key), &sites);
                if *results[&key] != next {
                    results.insert(key, Rc::new(next));
                    for caller in graph.neighbors_directed(n, Incoming) {
                        if members.contains(&caller) && queued.insert(caller) {
                            queue.push_back(caller);
                        }
                    }
                }
            }
        }
        let summary = results[&root].clone();
        // A depth cutoff is relative to this root. Never let it poison a later
        // direct query for a nested instance.
        cache.extend(results.into_iter().filter(|(_, s)| !s.gaps.truncated));
        summary
    }
}

fn resolve<'tcx>(
    f: Frame<'tcx>,
    func: &Operand<'tcx>,
    args: &[crate::compat::Spanned<Operand<'tcx>>],
    dest: rustc_middle::mir::Place<'tcx>,
) -> Callee<'tcx> {
    let tcx = f.tcx;
    let Some(ty) = f.try_ty(func.ty(&f.body.local_decls, tcx)) else {
        return Callee::Leaf(Rc::new(models::unknown()));
    };
    let ty::FnDef(id, substs) = ty.kind() else {
        let mut s = WriteSummary::default();
        s.gaps.indirect_call = true;
        return Callee::Leaf(Rc::new(s));
    };
    #[cfg(rapx_ge_99)]
    let substs = substs.skip_binder();
    #[cfg(not(rapx_ge_99))]
    let substs = *substs;
    let (id, substs) = if tcx.trait_of_assoc(*id).is_some() {
        match Instance::try_resolve(tcx, f.env, *id, substs) {
            Ok(Some(Instance {
                def: InstanceKind::Item(did),
                args,
            })) => (did, args),
            _ => return Callee::Leaf(Rc::new(models::unknown())),
        }
    } else {
        (*id, substs)
    };
    if is_std_crate_def_id(tcx, id) {
        Callee::Leaf(Rc::new(models::standard_call(f, id, args, dest)))
    } else if tcx.is_mir_available(id) && tcx.intrinsic(id).is_none() {
        Callee::Instance((id, tcx.erase_and_anonymize_regions(substs)))
    } else {
        Callee::Leaf(Rc::new(models::unknown()))
    }
}
