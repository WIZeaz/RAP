//! Memoized interprocedural contract query with Kleene-iteration recursion
//! handling (spec §"过程间查询、递归与终止性").
//!
//! Note: on recursive cycles `provenance.path` grows by one prepend per Kleene
//! iteration, so the loop's convergence check compares only semantic content
//! (kind+depends+flags), ignoring provenance (see [`semantically_same`]).

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgsRef, TyCtxt, TypingEnv};

use super::contract::{ApiContracts, Incompleteness, contracts_from_property};
use crate::analysis::mutation::query::MutationQuery;
use crate::analysis::mutation::summary::canonical_depend;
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
            in_progress: RefCell::new(FxHashSet::default()),
            hit_in_progress: Cell::new(false),
            depth: Cell::new(0),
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
            let mut new = self.analyze_body(def_id, generic_args, typing_env);
            let hit = self.hit_in_progress.get();
            self.hit_in_progress.set(outer_hit);
            // Apply the recursion informational flag BEFORE the convergence
            // comparison, so the compared value and the cached value go through
            // the same augmentation. Comparing a flagged cached value against an
            // unflagged fresh value never converges on multi-function cycles
            // (A -> B -> A): while B iterates, A's cache entry is still the bare
            // placeholder (A only updates it after B returns), so B's fresh
            // result can never acquire the flag its cached copy carries and the
            // loop spins forever. Direct recursion self-healed only because the
            // callee reads its own already-flagged entry.
            if hit {
                new.flags.recursion = true;
            }
            let changed = !semantically_same(self.cache.borrow().get(&key).unwrap(), &new);
            let new = Rc::new(new);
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
    ///
    /// `typing_env` is the env `generic_args` are well-formed in (see
    /// [`Self::query_contracts_in`]); it — not `def_id`'s own env — is used
    /// for every instantiation/normalization inside the dataflow.
    fn analyze_body(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
        typing_env: TypingEnv<'tcx>,
    ) -> ApiContracts<'tcx> {
        super::dataflow::run_body_dataflow(self, def_id, generic_args, typing_env)
    }
}

/// Semantic convergence check for the Kleene loop: compares kind+depends as an
/// unordered SET plus flags, IGNORING provenance. Provenance grows by one
/// prepend per iteration on recursive cycles (and the domain set dedups on the
/// full contract incl. provenance, so one kind may appear with many provenance
/// variants); neither must prevent termination — hence the dedup below.
fn semantically_same<'tcx>(a: &ApiContracts<'tcx>, b: &ApiContracts<'tcx>) -> bool {
    if a.flags != b.flags {
        return false;
    }
    // ApiContractKind and dependency sets derive PartialEq; sort via Debug
    // strings for determinism. Equal entries have equal Debug strings, so
    // duplicates are adjacent after sorting and `dedup` yields set semantics.
    let mut ka: Vec<_> = a
        .contracts
        .iter()
        .map(|c| (c.kind.clone(), canonical_depend(c.depends.iter().copied())))
        .collect();
    let mut kb: Vec<_> = b
        .contracts
        .iter()
        .map(|c| (c.kind.clone(), canonical_depend(c.depends.iter().copied())))
        .collect();
    ka.sort_by(|x, y| format!("{x:?}").cmp(&format!("{y:?}")));
    kb.sort_by(|x, y| format!("{x:?}").cmp(&format!("{y:?}")));
    ka.dedup();
    kb.dedup();
    ka == kb
}
