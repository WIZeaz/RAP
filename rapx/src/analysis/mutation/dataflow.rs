//! Intraprocedural forward dataflow (spec §"过程内数据流分析").

use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    Body, Local, Location, Operand, Place, Rvalue, Statement, StatementKind, Terminator,
    TerminatorKind,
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
            // 空集不物化条目：entry() 会插入一个空 set，而那不算“改变”。
            if set.is_empty() {
                continue;
            }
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
    /// 正在分析的 body（`derive_from_rvalue` 需要 `local_decls` 做类型判断）。
    pub(crate) body: &'tcx Body<'tcx>,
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
                let (dst, rvalue) = &**assign;
                let starts_deref =
                    matches!(dst.projection.first(), Some(rustc_middle::mir::PlaceElem::Deref));
                if starts_deref {
                    self.record_write(state, dst);
                } else if dst.projection.is_empty() {
                    // 纯 local 写：先 kill 旧派生，再按 rvalue 重新播种。
                    state.derivation.remove(&dst.local);
                    if let Some(d) = self.derive_from_rvalue(state, rvalue) {
                        if !d.is_empty() {
                            state.derivation.insert(dst.local, d);
                        }
                    }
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
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &terminator.kind
        else {
            return;
        };
        state.derivation.remove(&destination.local);

        use rustc_middle::ty::{self, EarlyBinder};
        let Some((callee, raw_callee_args)) = (match func {
            Operand::Constant(c) => match c.ty().kind() {
                ty::FnDef(def_id, args) => Some((*def_id, *args)),
                _ => None,
            },
            _ => None,
        }) else {
            state.flags.indirect_call = true;
            return;
        };
        #[cfg(rapx_ge_99)]
        let raw_callee_args = raw_callee_args.skip_binder();
        let callee_args = self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, raw_callee_args),
        );
        let summary = self.query.query_mutations(callee, callee_args);
        state.flags.or_assign(&summary.flags);

        // 预先解析每个实际参数的 pointee（callee 的 *arg_k 对应内存）。
        let actuals: Vec<Option<FxHashSet<Place<'tcx>>>> = args
            .iter()
            .map(|a| {
                let p = a.node.place()?;
                let pointee = super::summary::append_projection(
                    self.tcx,
                    &p,
                    &[rustc_middle::mir::PlaceElem::Deref],
                )?;
                match resolve_place(self.tcx, &state.derivation, self.arg_count, &pointee) {
                    ResolveOutcome::Places(s) => Some(s),
                    _ => None, // 常量实参/容器/未知：无法代入
                }
            })
            .collect();

        // 写入代入（单遍）：callee write 剥掉首个 Deref，拼到实际参数 pointee 上。
        for w in &summary.writes {
            let k = w.local.as_usize();
            if k == 0 || k > actuals.len() {
                continue;
            }
            if !matches!(
                w.projection.first(),
                Some(rustc_middle::mir::PlaceElem::Deref)
            ) {
                continue; // callee 局部写，不可观察
            }
            let Some(targets) = &actuals[k - 1] else { continue };
            for a in targets {
                match super::summary::append_projection(self.tcx, a, &w.projection[1..]) {
                    Some(p) if is_observable(&p, self.arg_count) => {
                        state.writes.insert(p);
                    }
                    Some(_) => {}
                    None => state.flags.unresolved_place = true,
                }
            }
        }

        // 返回派生（仅表条目非空）：destination 派生自代入后的来源 place。
        if !summary.ret_derives.is_empty() {
            let mut d = FxHashSet::default();
            for r in &summary.ret_derives {
                let k = r.local.as_usize();
                if k == 0 || k > args.len() {
                    continue;
                }
                let Some(ap) = args[k - 1].node.place() else {
                    continue;
                };
                let Some(combined) =
                    super::summary::append_projection(self.tcx, &ap, &r.projection)
                else {
                    state.flags.unresolved_place = true;
                    continue;
                };
                match resolve_place(self.tcx, &state.derivation, self.arg_count, &combined) {
                    ResolveOutcome::Places(s) => d.extend(s),
                    ResolveOutcome::ContainerOf(cd) => d.extend(cd),
                    ResolveOutcome::Unknown => state.flags.unresolved_place = true,
                }
            }
            if !d.is_empty() {
                state.derivation.insert(destination.local, d);
            }
        }
    }
}

impl<'a, 'tcx> MutationDataflow<'a, 'tcx> {
    /// 写入目标解析：deref 开头的 LHS → 签名 place，可观察才记录。
    fn record_write(&self, state: &mut MutationDomain<'tcx>, dst: &Place<'tcx>) {
        use rustc_middle::mir::PlaceElem;
        // spec 的 unsupported-projection 规则：投影出现 {Deref, Field, Downcast,
        // Index 族} 以外的元素（如 OpaqueCast）时无法安全解析，标记后放弃。
        let supported = dst.projection.iter().all(|e| {
            matches!(
                e,
                PlaceElem::Deref | PlaceElem::Field(..) | PlaceElem::Downcast(..)
            ) || super::summary::is_index_elem(&e)
        });
        if !supported {
            state.flags.unresolved_place = true;
            return;
        }
        match resolve_place(self.tcx, &state.derivation, self.arg_count, dst) {
            ResolveOutcome::Places(ps) => {
                for p in ps {
                    if is_observable(&p, self.arg_count) {
                        state.writes.insert(p);
                    }
                }
            }
            // 透过未派生指针的写入（目标与签名无关，如纯局部堆内存）：静默
            // （缺派生的 Unknown 不是解析失败）。
            _ => {}
        }
    }

    /// 派生传播（spec §"派生传播"）。None = 不支持的 rvalue（kill 即可）。
    fn derive_from_rvalue(
        &self,
        state: &MutationDomain<'tcx>,
        rvalue: &Rvalue<'tcx>,
    ) -> Option<FxHashSet<Place<'tcx>>> {
        let body = self.body;
        match rvalue {
            Rvalue::Ref(_, _, src) | Rvalue::RawPtr(_, src) | Rvalue::CopyForDeref(src) => {
                match resolve_place(self.tcx, &state.derivation, self.arg_count, src) {
                    ResolveOutcome::Places(s) => Some(s),
                    ResolveOutcome::ContainerOf(d) => Some(d),
                    ResolveOutcome::Unknown => None,
                }
            }
            Rvalue::Use(op, ..) | Rvalue::Cast(_, op, _) => {
                let src = op.place()?;
                let ty = src.ty(&body.local_decls, self.tcx).ty;
                let ptr_like = matches!(
                    ty.kind(),
                    rustc_middle::ty::TyKind::Ref(..) | rustc_middle::ty::TyKind::RawPtr(..)
                ) || ty.is_box();
                if !ptr_like {
                    return None;
                }
                match resolve_place(self.tcx, &state.derivation, self.arg_count, &src) {
                    // 从签名 place load 出的指针：pointee = *Q
                    ResolveOutcome::Places(s) => {
                        let mut out = FxHashSet::default();
                        for q in s {
                            out.insert(super::summary::append_projection(
                                self.tcx,
                                &q,
                                &[rustc_middle::mir::PlaceElem::Deref],
                            )?);
                        }
                        Some(out)
                    }
                    // 容器字段 load（如从 RefMut move 出 &mut）：继承容器派生
                    ResolveOutcome::ContainerOf(d) => Some(d),
                    ResolveOutcome::Unknown => None,
                }
            }
            _ => None,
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
        body,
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
