//! Memoized interprocedural contract query with Kleene-iteration recursion
//! handling (spec §"过程间查询、递归与终止性").
//!
//! Note: on recursive cycles `provenance.path` grows by one prepend per Kleene
//! iteration, so the loop's convergence check compares only Contract keys and
//! flags, ignoring evidence (see [`semantically_same`]).

use std::cell::RefCell;
use std::rc::Rc;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgsRef, TyCtxt, TypingEnv};

use super::contract::{ApiContracts, Incompleteness, contracts_from_property};
use super::dataflow::instantiate_contract_types;
use crate::analysis::mutation::query::MutationQuery;
use crate::compat::FxHashMap;
use crate::helpers::mir_utils::is_std_crate_def_id;
use crate::verify::contract::json::query_json_contracts;

/// Backstop for monomorphization-divergent recursion (`f<T>` -> `f<Vec<T>>`),
/// where cache keys never repeat and cycle detection cannot fire.
pub const MAX_QUERY_DEPTH: usize = 32;

type QueryKey<'tcx> = (DefId, GenericArgsRef<'tcx>, TypingEnv<'tcx>);
type RoundSummaries<'tcx> = FxHashMap<(QueryKey<'tcx>, usize), Rc<ApiContracts<'tcx>>>;

#[derive(Default)]
struct RootQuery<'tcx> {
    // A summary computed with less depth remaining must not mask a shallower query.
    current: RoundSummaries<'tcx>,
    previous: RoundSummaries<'tcx>,
    // Back edges match the instance regardless of depth; each frame tracks (depth, hit).
    active: FxHashMap<QueryKey<'tcx>, (usize, bool)>,
    cyclic: bool,
    truncated: bool,
}

pub(crate) struct ContractQuery<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    // Body summaries are shared only for root lookups, where the depth budget is full.
    cache: RefCell<FxHashMap<QueryKey<'tcx>, Rc<ApiContracts<'tcx>>>>,
    annotations: RefCell<FxHashMap<QueryKey<'tcx>, Option<Rc<ApiContracts<'tcx>>>>>,
    root: RefCell<Option<RootQuery<'tcx>>>,
    /// Shared mutation summaries used to transfer call results backward.
    mutation: MutationQuery<'tcx>,
    /// Apply the sanitize rules during the dataflow (see `sanitize`).
    pub(crate) sanitize: bool,
}

impl<'tcx> ContractQuery<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            cache: RefCell::new(FxHashMap::default()),
            annotations: RefCell::new(FxHashMap::default()),
            root: RefCell::new(None),
            mutation: MutationQuery::new(tcx),
            sanitize: true,
        }
    }

    pub(crate) fn with_sanitize(mut self, sanitize: bool) -> Self {
        self.sanitize = sanitize;
        self
    }

    /// The shared mutation query (cached per analyzer).
    pub(crate) fn mutation(&self) -> &MutationQuery<'tcx> {
        &self.mutation
    }

    /// Entry point for fresh (non-recursive) queries. The typing env is
    /// derived from `def_id` itself; this is only correct when
    /// `generic_args` are well-formed in `def_id`'s own env (e.g. identity
    /// args for the API under analysis).
    pub(crate) fn query_contracts(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> Rc<ApiContracts<'tcx>> {
        let typing_env = TypingEnv::post_analysis(self.tcx, def_id);
        self.query_contracts_in(def_id, generic_args, typing_env)
    }

    /// Recursive query with an explicit typing env.
    ///
    /// `typing_env` must be the env in which `generic_args` are well-formed —
    /// for interprocedural recursion that is the ROOT caller's env, NOT
    /// `def_id`'s own env: the args were instantiated into the caller's
    /// context and may mention the root function's type parameters behind
    /// projections (e.g. `Self := <T as IntoIterator>::IntoIter` when the
    /// root calls `Iterator::for_each`). Normalizing such types in the
    /// nested function's own env ICEs ("Failed to normalize"), because the
    /// bounds that make those projections well-formed live in the root env.
    pub(crate) fn query_contracts_in(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
        typing_env: TypingEnv<'tcx>,
    ) -> Rc<ApiContracts<'tcx>> {
        let key = (def_id, generic_args, typing_env);
        let nested = self.root.borrow().is_some();
        if nested {
            return self.query_in_round(key);
        }
        if let Some(hit) = self.cache.borrow().get(&key).cloned() {
            return hit;
        }

        self.root.replace(Some(RootQuery::default()));
        let mut result = loop {
            let result = self.query_in_round(key);
            let mut root = self.root.borrow_mut();
            let root = root.as_mut().unwrap();
            debug_assert!(root.active.is_empty());
            if !root.cyclic
                || (root.current.len() == root.previous.len()
                    && root.current.iter().all(|(key, summary)| {
                        root.previous
                            .get(key)
                            .is_some_and(|old| semantically_same(old, summary))
                    }))
            {
                break result;
            }
            root.previous = std::mem::take(&mut root.current);
        };
        let root = self.root.take().unwrap();
        if root.truncated {
            Rc::make_mut(&mut result).mark_recursive();
        } else {
            self.cache.borrow_mut().insert(key, result.clone());
        }
        result
    }

    pub(crate) fn query_call_contracts(
        &self,
        declared: (DefId, GenericArgsRef<'tcx>),
        typing_env: TypingEnv<'tcx>,
        resolve: impl FnOnce() -> Option<(DefId, GenericArgsRef<'tcx>)>,
    ) -> Option<Rc<ApiContracts<'tcx>>> {
        // JSON annotations are expressed in the declaration's parameter frame.
        let (def_id, args) = declared;
        let (callee, callee_args) = if self
            .annotated_contracts((def_id, args, typing_env))
            .is_some()
        {
            declared
        } else {
            resolve()?
        };
        Some(self.query_contracts_in(callee, callee_args, typing_env))
    }

    fn query_in_round(&self, key: QueryKey<'tcx>) -> Rc<ApiContracts<'tcx>> {
        let depth = {
            let mut root = self.root.borrow_mut();
            let root = root.as_mut().unwrap();
            if let Some((depth, recursive)) = root.active.get_mut(&key) {
                *recursive = true;
                root.cyclic = true;
                return root
                    .previous
                    .get(&(key, *depth))
                    .cloned()
                    .unwrap_or_else(recursive_bottom);
            }
            let depth = root.active.len();
            if depth >= MAX_QUERY_DEPTH {
                root.truncated = true;
                return recursive_bottom();
            }
            if let Some(hit) = root.current.get(&(key, depth)).cloned() {
                return hit;
            }
            depth
        };

        if let Some(leaf) = self.annotated_contracts(key) {
            return leaf;
        }
        if !self.tcx.is_mir_available(key.0) {
            return Rc::new(ApiContracts::default());
        }

        self.root
            .borrow_mut()
            .as_mut()
            .unwrap()
            .active
            .insert(key, (depth, false));
        let (def_id, generic_args, typing_env) = key;
        let mut result = super::dataflow::run_body_dataflow(self, def_id, generic_args, typing_env);
        let mut root = self.root.borrow_mut();
        let root = root.as_mut().unwrap();
        let (_, recursive) = root.active.remove(&key).unwrap();
        if recursive {
            result.mark_recursive();
        }
        let result = Rc::new(result);
        root.current.insert((key, depth), result.clone());
        result
    }

    fn annotated_contracts(&self, key: QueryKey<'tcx>) -> Option<Rc<ApiContracts<'tcx>>> {
        let (def_id, generic_args, typing_env) = key;
        if !is_std_crate_def_id(self.tcx, def_id) {
            return None;
        }
        if let Some(hit) = self.annotations.borrow().get(&key).cloned() {
            return hit;
        }
        let props = query_json_contracts(self.tcx, def_id);
        let result = (!props.is_empty()).then(|| {
            let contracts = props
                .iter()
                .flat_map(|p| contracts_from_property(self.tcx, p, def_id))
                .map(|(kind, evidence)| {
                    (
                        instantiate_contract_types(self.tcx, generic_args, typing_env, kind),
                        evidence,
                    )
                })
                .collect();
            let sig = self.tcx.fn_sig(def_id).skip_binder();
            Rc::new(ApiContracts::new(
                sig.inputs().skip_binder().len(),
                contracts,
                Incompleteness::default(),
            ))
        });
        self.annotations.borrow_mut().insert(key, result.clone());
        result
    }
}

fn recursive_bottom<'tcx>() -> Rc<ApiContracts<'tcx>> {
    let mut bottom = ApiContracts::default();
    bottom.mark_recursive();
    Rc::new(bottom)
}

// 递归时路径会增长；收敛只看语义键和标志，不删报告中的路径。
fn semantically_same<'a, 'tcx>(a: &'a ApiContracts<'tcx>, b: &'a ApiContracts<'tcx>) -> bool {
    a.same_semantics(b)
}
