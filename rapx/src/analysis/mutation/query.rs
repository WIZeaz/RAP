//! Memoized interprocedural mutation query (spec §"过程间查询").

use std::cell::RefCell;
use std::rc::Rc;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgsRef, TyCtxt};

use super::summary::{Incompleteness, MutationSummary};
use crate::compat::FxHashMap;

/// Backstop for monomorphization-divergent recursion (f<T> -> f<Vec<T>>).
pub const MAX_QUERY_DEPTH: usize = 32;

pub(crate) struct MutationQuery<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    cache: RefCell<FxHashMap<(DefId, GenericArgsRef<'tcx>), Rc<MutationSummary<'tcx>>>>,
    depth: std::cell::Cell<usize>,
}

impl<'tcx> MutationQuery<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            cache: RefCell::new(FxHashMap::default()),
            depth: std::cell::Cell::new(0),
        }
    }

    pub(crate) fn query_mutations(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> Rc<MutationSummary<'tcx>> {
        let key = (def_id, generic_args);
        if let Some(hit) = self.cache.borrow().get(&key) {
            return hit.clone();
        }
        // 表优先于 MIR（spec §"过程间查询"）：命中即用模板实例化结果，
        // 不再分析其 MIR（std 内部实现随版本变化、底部常为 intrinsic）。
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
        // Depth cap: monomorphization-divergent recursion (f<T> -> f<Vec<T>>)
        // never repeats a cache key; over the limit return empty + recursion
        // flag (under-approximation). (Full Kleene iteration lands in Task 5.)
        if self.depth.get() >= MAX_QUERY_DEPTH {
            return Rc::new(MutationSummary {
                flags: Incompleteness {
                    recursion: true,
                    ..Default::default()
                },
                ..Default::default()
            });
        }
        // Placeholder BEFORE analysis so re-entrant queries on a cycle
        // terminate (they read the empty placeholder). Task 5 replaces this
        // with full Kleene iteration + hit_in_progress tracking.
        self.cache
            .borrow_mut()
            .insert(key, Rc::new(MutationSummary::default()));
        self.depth.set(self.depth.get() + 1);
        let result = Rc::new(if self.tcx.is_mir_available(def_id) {
            super::dataflow::run_body_dataflow(self, def_id, generic_args)
        } else {
            MutationSummary::default()
        });
        self.depth.set(self.depth.get() - 1);
        self.cache.borrow_mut().insert(key, result.clone());
        result
    }
}
