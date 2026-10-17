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
    Incompleteness, MutationSummary, ResolveOutcome, is_observable, is_ptr_like_ty,
    is_ptr_wrapper_ty, resolve_place,
};

#[cfg(not(rapx_has_skip_norm_wip))]
use crate::compat::SkipNormWip;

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
            if set.is_empty() {
                // 空派生条目是 Call transfer 种下的“逃逸指针” marker（I2）。
                // 必须与普通派生一样跨 block 传播，否则写穿逃逸指针的语句
                // 会静默漏 flag；首次物化按 lattice 增长计入 changed。
                if !self.derivation.contains_key(local) {
                    self.derivation.insert(*local, FxHashSet::default());
                    changed = true;
                }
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
                let starts_deref = matches!(
                    dst.projection.first(),
                    Some(rustc_middle::mir::PlaceElem::Deref)
                );
                if starts_deref {
                    self.record_write(state, dst);
                } else if dst.projection.is_empty() {
                    // 纯 local 写：先 kill 旧派生，再按 rvalue 重新播种。
                    // 空集合也写入：它是 Call transfer 种下的“逃逸指针” marker，
                    // 随指针 copy/reborrow 继续传播（I2），由 record_write 消费。
                    state.derivation.remove(&dst.local);
                    if let Some(d) = self.derive_from_rvalue(state, rvalue) {
                        state.derivation.insert(dst.local, d);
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

        // I2：callee 返回指针型值但无表内 ret 派生（表外访问器）→ destination
        // 指向未知内存。种一个空派生条目作为“逃逸指针” marker：写穿它的语句
        // 在 record_write 里置 unresolved_place（spec 的 漏报+flag），并随指针
        // copy/reborrow 继续传播。
        if summary.ret_derives.is_empty() && self.callee_returns_ptr(callee, callee_args) {
            state
                .derivation
                .insert(destination.local, FxHashSet::default());
        }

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
            let Some(targets) = &actuals[k - 1] else {
                continue;
            };
            if targets.is_empty() {
                // 空目标集合仅来自逃逸指针 marker（实参指向未知）：
                // callee 的写无法代入签名 place → 已知缺口。
                state.flags.unresolved_place = true;
                continue;
            }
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
            // 来源实参指向未知（逃逸 marker）时返回指针同样逃逸。
            let mut escaped = false;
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
                    ResolveOutcome::Places(s) => {
                        escaped |= s.is_empty();
                        d.extend(s);
                    }
                    ResolveOutcome::ContainerOf(cd) => {
                        escaped |= cd.is_empty();
                        d.extend(cd);
                    }
                    ResolveOutcome::Unknown => state.flags.unresolved_place = true,
                }
            }
            if !d.is_empty() {
                state.derivation.insert(destination.local, d);
            } else if escaped {
                state
                    .derivation
                    .insert(destination.local, FxHashSet::default());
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
                if ps.is_empty() {
                    // 空派生集合只来自 Call transfer 的逃逸指针 marker（表外
                    // 返回指针的 callee）：写穿它解析不到签名 place → 已知缺口。
                    state.flags.unresolved_place = true;
                    return;
                }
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
                // C1：指针包裹链（Box/Unique/NonNull）也按指针派生 —— Box 解引用
                // 降级为 `load (box.0: Unique<T>)` + `BoxDerefTransmute` cast。
                if !is_ptr_like_ty(self.tcx, ty) {
                    return None;
                }
                // 指针包裹字段 load 规范化：加载出的指针与其包裹者指向同一内存，
                // 剥掉尾部包裹字段 hop（`(*_1).0` → `(*_1)`）再解析，使
                // `++ [Deref]` 落到包裹者 pointee（盒内容），而非 `*b.0`。
                let src = strip_ptr_wrapper_hops(self.tcx, body, src);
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

    /// callee 的返回类型是否为指针型（Ref/RawPtr/Box/指针包裹链）——
    /// I2 逃逸标记的 gate：只有返回指针的表外 callee 才种 marker。
    fn callee_returns_ptr(&self, callee: DefId, callee_args: GenericArgsRef<'tcx>) -> bool {
        let sig = self
            .tcx
            .fn_sig(callee)
            .instantiate(self.tcx, callee_args)
            .skip_norm_wip();
        is_ptr_like_ty(self.tcx, sig.output().skip_binder())
    }
}

/// 指针包裹的字段 load 规范化：`P = Q.f` 中若 `Q` 本身是指针（Box 或单字段
/// 包裹链），则 `P` 与 `Q` 指向同一内存。剥掉尾部这类字段 hop 后再走常规
/// load 解析（`(*_1).0` 解析 `(*_1)` 再 `++ [Deref]` → `*(*_1)` 盒内容），
/// 避免生成 `*b.0` 这类畸形 place。仅当父 place 类型是指针时剥离，普通结构体
/// 的字段（如 `self.boxed`）不受影响。
fn strip_ptr_wrapper_hops<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    mut place: Place<'tcx>,
) -> Place<'tcx> {
    use rustc_middle::mir::PlaceElem;
    while let Some(PlaceElem::Field(..)) = place.projection.last() {
        let parent = Place {
            local: place.local,
            projection: tcx.mk_place_elems(&place.projection[..place.projection.len() - 1]),
        };
        if !is_ptr_wrapper_ty(tcx, parent.ty(&body.local_decls, tcx).ty) {
            break;
        }
        place = parent;
    }
    place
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
