//! Memoized interprocedural mutation query with Kleene-iteration recursion
//! handling (spec §"过程间查询、递归与 std 策略").

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgsRef, TyCtxt, TypingEnv};

use super::summary::{Incompleteness, MutationSummary};
use crate::compat::{FxHashMap, FxHashSet};

/// Backstop for monomorphization-divergent recursion (f<T> -> f<Vec<T>>):
/// cache keys never repeat, so cycle detection cannot fire. Over the limit:
/// empty writes + recursion flag (under-approximation, per spec).
pub const MAX_QUERY_DEPTH: usize = 32;

type QueryKey<'tcx> = (DefId, GenericArgsRef<'tcx>, TypingEnv<'tcx>);

pub(crate) struct MutationQuery<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    cache: RefCell<FxHashMap<QueryKey<'tcx>, Rc<MutationSummary<'tcx>>>>,
    in_progress: RefCell<FxHashSet<QueryKey<'tcx>>>,
    hit_in_progress: Cell<bool>,
    depth: Cell<usize>,
}

impl<'tcx> MutationQuery<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            cache: RefCell::new(FxHashMap::default()),
            in_progress: RefCell::new(FxHashSet::default()),
            hit_in_progress: Cell::new(false),
            depth: Cell::new(0),
        }
    }

    /// Entry point for fresh (non-recursive) queries: derives the typing env
    /// from `def_id` itself.
    pub(crate) fn query_mutations(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> Rc<MutationSummary<'tcx>> {
        let typing_env = TypingEnv::post_analysis(self.tcx, def_id);
        self.query_mutations_in(def_id, generic_args, typing_env)
    }

    /// Recursive query with an explicit typing env.
    ///
    /// `typing_env` must be the env in which `generic_args` are well-formed:
    /// when called from contract analysis, that is the ROOT caller's env (the
    /// args may mention its type parameters behind projections), not
    /// `def_id`'s own env. Normalizing them in the callee's env ICEs.
    /// The returned MIR summary is instantiated into this same type frame.
    pub(crate) fn query_mutations_in(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
        typing_env: TypingEnv<'tcx>,
    ) -> Rc<MutationSummary<'tcx>> {
        let key = (def_id, generic_args, typing_env);
        if let Some(hit) = self.cache.borrow().get(&key) {
            if self.in_progress.borrow().contains(&key) {
                self.hit_in_progress.set(true);
            }
            return hit.clone();
        }
        if self.depth.get() >= MAX_QUERY_DEPTH {
            return Rc::new(MutationSummary {
                flags: Incompleteness {
                    recursion: true,
                    ..Default::default()
                },
                ..Default::default()
            });
        }

        // 表优先于 MIR（spec：表项行为确定，且兜住 intrinsic/无 MIR 函数）。
        if let Some(entry) = super::table::lookup(self.tcx, def_id) {
            let result = Rc::new(super::summary::instantiate_templates(
                self.tcx,
                def_id,
                generic_args,
                &entry,
            ));
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }

        // C2(a)：编译器 intrinsic（如 std::intrinsics::atomic_store /
        // volatile_store）。它们的 MIR 只是效果为空的内建桩（真实效果在
        // codegen 后端），照常分析会得到“无写”的假摘要且不带任何 flag ——
        // 违反“未标注即完整”契约。表未收录时一律按无 MIR callee 处理：
        // 空 writes + unknown_callee。
        if self.tcx.intrinsic(def_id).is_some() {
            let result = Rc::new(MutationSummary {
                flags: Incompleteness {
                    unknown_callee: true,
                    ..Default::default()
                },
                ..Default::default()
            });
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }

        if !self.tcx.is_mir_available(def_id) {
            let result = Rc::new(MutationSummary {
                flags: Incompleteness {
                    unknown_callee: true,
                    ..Default::default()
                },
                ..Default::default()
            });
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }

        // Kleene 迭代（同 ContractQuery：从 ∅ 出发，单调递增收敛到最小不动点）。
        self.cache
            .borrow_mut()
            .insert(key, Rc::new(MutationSummary::default()));
        self.in_progress.borrow_mut().insert(key);
        self.depth.set(self.depth.get() + 1);
        let result = loop {
            let outer_hit = self.hit_in_progress.replace(false);
            // Analyze the body in its own parameter frame. Each nested query
            // instantiates its result into this frame at its own boundary.
            let body_args = rustc_middle::ty::GenericArgs::identity_for_item(self.tcx, def_id);
            let body_env = TypingEnv::post_analysis(self.tcx, def_id);
            let raw = super::dataflow::run_body_dataflow(self, def_id, body_args, body_env);
            let mut new =
                super::summary::instantiate_summary(self.tcx, generic_args, typing_env, &raw);
            let hit = self.hit_in_progress.get();
            self.hit_in_progress.set(outer_hit);
            // Augment BEFORE the convergence comparison: the compared value must
            // go through the same recursion-flag augmentation as the cached one.
            // Otherwise a mutual cycle never converges — the nested callee reads
            // this function's ∅ placeholder (always `recursion: false`) while
            // the cache holds `recursion: true`, so `changed` stays true forever.
            if hit {
                new.flags.recursion = true;
            }
            let new = Rc::new(new);
            let changed = self.cache.borrow().get(&key).unwrap() != &new;
            self.cache.borrow_mut().insert(key, new.clone());
            if !changed || !hit {
                break new;
            }
        };
        self.depth.set(self.depth.get() - 1);
        self.in_progress.borrow_mut().remove(&key);
        result
    }
}
