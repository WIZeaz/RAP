//! Intraprocedural forward dataflow (spec §"过程内数据流分析").

use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    Body, Local, Location, Operand, Place, Statement, StatementKind, Terminator, TerminatorKind,
};
use rustc_middle::ty::{GenericArgsRef, TyCtxt, TypingEnv};
use rustc_mir_dataflow::fmt::DebugWithContext;
use rustc_mir_dataflow::{Analysis, Forward, JoinSemiLattice};

use super::query::MutationQuery;
use super::summary::{
    Incompleteness, MutationSummary, ResolveOutcome, is_observable, resolve_place,
};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct MutationDomain<'tcx> {
    /// temp local -> 它作为指针指向的签名 place 集合（pointee 语义）。
    pub(crate) derivation: FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    pub(crate) writes: FxHashSet<Place<'tcx>>,
    pub(crate) flags: Incompleteness,
}

impl<'tcx> JoinSemiLattice for MutationDomain<'tcx> {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (local, set) in &other.derivation {
            let entry = self.derivation.entry(*local).or_default();
            for p in set {
                changed |= entry.insert(*p);
            }
        }
        for w in &other.writes {
            changed |= self.writes.insert(*w);
        }
        let old = self.flags;
        self.flags.or_assign(&other.flags);
        changed || self.flags != old
    }
}

impl<'tcx> DebugWithContext<MutationDataflow<'_, 'tcx>> for MutationDomain<'tcx> {}

pub(crate) struct MutationDataflow<'a, 'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    pub(crate) def_id: DefId,
    pub(crate) generic_args: GenericArgsRef<'tcx>,
    pub(crate) typing_env: TypingEnv<'tcx>,
    pub(crate) arg_count: usize,
    pub(crate) query: &'a MutationQuery<'tcx>,
}

impl<'tcx> Analysis<'tcx> for MutationDataflow<'_, 'tcx> {
    type Domain = MutationDomain<'tcx>;
    const NAME: &'static str = "MutationDataflow";
    type Direction = Forward;

    fn bottom_value(&self, _body: &Body<'tcx>) -> Self::Domain {
        MutationDomain::default()
    }

    fn initialize_start_block(&self, _body: &Body<'tcx>, _state: &mut Self::Domain) {}

    fn apply_primary_statement_effect(
        &self,
        state: &mut Self::Domain,
        statement: &Statement<'tcx>,
        _location: Location,
    ) {
        match &statement.kind {
            StatementKind::Assign(assign) => {
                let (dst, _rvalue) = &**assign;
                let starts_deref =
                    matches!(dst.projection.first(), Some(rustc_middle::mir::PlaceElem::Deref));
                if starts_deref {
                    self.record_write(state, dst);
                } else if dst.projection.is_empty() {
                    // 纯 local 写：kill 旧派生（传播规则在 Task 3 加入）。
                    state.derivation.remove(&dst.local);
                }
                // 投影非空且非 Deref 开头（local 的部分写）：不记录，也不动派生表
                // （may 近似）。
            }
            StatementKind::StorageDead(local) => {
                state.derivation.remove(local);
            }
            _ => {}
        }
    }

    fn apply_primary_terminator_effect<'mir>(
        &self,
        state: &mut Self::Domain,
        terminator: &'mir Terminator<'tcx>,
        _location: Location,
    ) {
        // Task 4/5 填充 call 处理；本 task 仅标记。
        if let TerminatorKind::Call { func, destination, .. } = &terminator.kind {
            state.derivation.remove(&destination.local);
            if !matches!(func, Operand::Constant(c) if matches!(c.ty().kind(), rustc_middle::ty::TyKind::FnDef(..)))
            {
                state.flags.indirect_call = true;
            }
        }
    }
}

impl<'a, 'tcx> MutationDataflow<'a, 'tcx> {
    /// 写入目标解析：deref 开头的 LHS → 签名 place，可观察才记录。
    fn record_write(&self, state: &mut MutationDomain<'tcx>, dst: &Place<'tcx>) {
        match resolve_place(self.tcx, &state.derivation, self.arg_count, dst) {
            ResolveOutcome::Places(ps) => {
                for p in ps {
                    if is_observable(&p, self.arg_count) {
                        state.writes.insert(p);
                    }
                }
            }
            // 透过未派生指针的写入（目标与签名无关，如纯局部堆内存）：静默；
            // 只有本应可解析却失败时才值得 flag——由 Task 3/4 的传播路径补充。
            _ => {}
        }
    }
}

/// Forward 提取：writes 单调不减，取所有 block 出口状态的并集
/// （覆盖 return 与 unwind 路径）。
pub(crate) fn run_body_dataflow<'tcx>(
    query: &MutationQuery<'tcx>,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> MutationSummary<'tcx> {
    let tcx = query.tcx;
    let body = tcx.optimized_mir(def_id);
    let typing_env = TypingEnv::post_analysis(tcx, def_id);
    let analysis = MutationDataflow {
        tcx,
        def_id,
        generic_args,
        typing_env,
        arg_count: body.arg_count,
        query,
    };
    let mut cursor = analysis
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);
    let mut out = MutationSummary::default();
    for (bb, _data) in body.basic_blocks.iter_enumerated() {
        cursor.seek_to_block_end(bb);
        let state: &MutationDomain<'tcx> = cursor.get();
        for w in &state.writes {
            out.writes.insert(*w);
        }
        out.flags.or_assign(&state.flags);
    }
    out
}
