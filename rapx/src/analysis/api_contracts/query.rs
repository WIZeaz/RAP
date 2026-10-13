//! Memoized interprocedural contract query with Kleene-iteration recursion
//! handling (spec §"过程间查询、递归与终止性").
//!
//! Note: on recursive cycles `provenance.path` grows by one prepend per Kleene
//! iteration, so the loop's convergence check compares only semantic content
//! (kind+args+flags), ignoring provenance (see [`semantically_same`]).

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgsRef, TyCtxt};

use super::contract::{ApiContracts, Incompleteness, contracts_from_property};
use crate::compat::{FxHashMap, FxHashSet};
use crate::helpers::mir_utils::is_std_crate_def_id;
use crate::verify::contract::json::query_json_contracts;

/// Backstop for monomorphization-divergent recursion (`f<T>` -> `f<Vec<T>>`),
/// where cache keys never repeat and cycle detection cannot fire.
pub const MAX_QUERY_DEPTH: usize = 32;

pub(crate) struct ContractQuery<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    cache: RefCell<FxHashMap<(DefId, GenericArgsRef<'tcx>), Rc<ApiContracts<'tcx>>>>,
    in_progress: RefCell<FxHashSet<(DefId, GenericArgsRef<'tcx>)>>,
    /// Set when a query reads an in-progress entry (i.e. is on a cycle).
    hit_in_progress: Cell<bool>,
    depth: Cell<usize>,
}

impl<'tcx> ContractQuery<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            cache: RefCell::new(FxHashMap::default()),
            in_progress: RefCell::new(FxHashSet::default()),
            hit_in_progress: Cell::new(false),
            depth: Cell::new(0),
        }
    }

    pub(crate) fn query_contracts(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> Rc<ApiContracts<'tcx>> {
        let key = (def_id, generic_args);
        if let Some(hit) = self.cache.borrow().get(&key) {
            if self.in_progress.borrow().contains(&key) {
                self.hit_in_progress.set(true);
            }
            return hit.clone();
        }
        if self.depth.get() >= MAX_QUERY_DEPTH {
            return Rc::new(ApiContracts {
                contracts: Vec::new(),
                flags: Incompleteness {
                    recursion: true,
                    ..Default::default()
                },
            });
        }

        // Modeled getter: whitelisted in `ret_expr_table`. Its own
        // preconditions are empty and its behavior is claimed known — do not
        // dive into its MIR (internal calls would only pollute flags).
        if super::ret_expr_table::return_expr_for(self.tcx, def_id).is_some() {
            let result = Rc::new(ApiContracts::default());
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }

        // Leaf: std/core/alloc with JSON annotations takes priority.
        if is_std_crate_def_id(self.tcx, def_id) {
            let props = query_json_contracts(self.tcx, def_id);
            if !props.is_empty() {
                let contracts = props
                    .iter()
                    .flat_map(|p| contracts_from_property(self.tcx, p, def_id))
                    .collect();
                let result = Rc::new(ApiContracts {
                    contracts,
                    flags: Incompleteness::default(),
                });
                self.cache.borrow_mut().insert(key, result.clone());
                return result;
            }
        }

        // No MIR (extern fns etc.): empty.
        if !self.tcx.is_mir_available(def_id) {
            let result = Rc::new(ApiContracts::default());
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }

        // Kleene iteration from the empty set. Transfers/meets are monotone
        // (union), so iterating to a fixed point yields the least solution.
        self.cache
            .borrow_mut()
            .insert(key, Rc::new(ApiContracts::default()));
        self.in_progress.borrow_mut().insert(key);
        self.depth.set(self.depth.get() + 1);
        let result = loop {
            let outer_hit = self.hit_in_progress.replace(false);
            let new = Rc::new(self.analyze_body(def_id, generic_args));
            let hit = self.hit_in_progress.get();
            self.hit_in_progress.set(outer_hit);
            let changed = !semantically_same(self.cache.borrow().get(&key).unwrap(), &new);
            // Propagate the recursion informational flag.
            let new = if hit {
                let mut n = (*new).clone();
                n.flags.recursion = true;
                Rc::new(n)
            } else {
                new
            };
            self.cache.borrow_mut().insert(key, new.clone());
            if !changed || !hit {
                break new;
            }
        };
        self.depth.set(self.depth.get() - 1);
        self.in_progress.borrow_mut().remove(&key);
        result
    }

    /// Intraprocedural backward dataflow over `def_id`'s optimized MIR,
    /// extracting signature-view contracts at IN[START_BLOCK].
    fn analyze_body(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> ApiContracts<'tcx> {
        super::dataflow::run_body_dataflow(self, def_id, generic_args)
    }
}

/// Semantic convergence check for the Kleene loop: compares kind+args as an
/// unordered SET plus flags, IGNORING provenance. Provenance grows by one
/// prepend per iteration on recursive cycles (and the domain set dedups on the
/// full contract incl. provenance, so one kind may appear with many provenance
/// variants); neither must prevent termination — hence the dedup below.
fn semantically_same<'tcx>(a: &ApiContracts<'tcx>, b: &ApiContracts<'tcx>) -> bool {
    if a.flags != b.flags {
        return false;
    }
    // ApiContractKind derives PartialEq; sort via Debug string for determinism.
    // Equal kinds have equal Debug strings, so duplicates are adjacent after
    // sorting and `dedup` yields set semantics.
    let mut ka: Vec<_> = a.contracts.iter().map(|c| c.kind.clone()).collect();
    let mut kb: Vec<_> = b.contracts.iter().map(|c| c.kind.clone()).collect();
    ka.sort_by(|x, y| format!("{x:?}").cmp(&format!("{y:?}")));
    kb.sort_by(|x, y| format!("{x:?}").cmp(&format!("{y:?}")));
    ka.dedup();
    kb.dedup();
    ka == kb
}
