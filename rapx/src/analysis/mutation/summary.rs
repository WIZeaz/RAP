//! Mutation summary types and place utilities (spec §"数据类型").

use rustc_abi::FieldIdx;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Place, PlaceElem};
use rustc_middle::ty::{EarlyBinder, GenericArgsRef, Mutability, Ty, TyCtxt, TyKind, TypingEnv};
use serde::Serialize;

use super::table::{PlaceTemplate, TableEntry, ValueTemplate};
use crate::analysis::alias::adt_from_ty;
use crate::analysis::api_contracts::contract::{AddrKind, CNumExpr, map_expr_types};

#[cfg(not(rapx_has_skip_norm_wip))]
use crate::compat::SkipNormWip;

/// Cap on projection-chain length after substitution: bounds the place
/// universe so loop-carried derivation cannot diverge.
pub(crate) const MAX_PROJ_LEN: usize = 8;

/// Cap on how many single-field ADT hops a pointer-wrapper chain may take.
/// Bounds the walk (`Box -> Unique -> NonNull -> *const`) on pathological
/// self-referential definitions.
pub(crate) const MAX_PTR_WRAPPER_DEPTH: usize = 4;

/// Cap on alternative value expressions kept per place before widening.
pub(crate) const MAX_CANDIDATES: usize = 4;

/// Cap on expression-tree depth before widening.
pub(crate) const MAX_EXPR_DEPTH: usize = 8;

/// Coverage annotations (NOT an error type): `values` always holds; flags only
/// record known gaps. Kept as a struct (not Result) because the dataflow join
/// and call-chain propagation are component-wise unions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub(crate) struct Incompleteness {
    pub recursion: bool,
    pub indirect_call: bool,
    pub unknown_callee: bool,
    pub unresolved_place: bool,
    pub unsupported_rvalue: bool,
    /// Widening happened inside `ValueSet` (candidate overflow / depth cap).
    pub widened: bool,
}

impl Incompleteness {
    pub(crate) fn or_assign(&mut self, other: &Self) {
        self.recursion |= other.recursion;
        self.indirect_call |= other.indirect_call;
        self.unknown_callee |= other.unknown_callee;
        self.unresolved_place |= other.unresolved_place;
        self.unsupported_rvalue |= other.unsupported_rvalue;
        self.widened |= other.widened;
    }
}

/// Value relation of one place: either a small set of precise expressions, or
/// (after widening) a set of dependency places the value may derive from.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ValueSet<'tcx> {
    pub exprs: FxHashSet<CNumExpr<'tcx>>,
    pub impact: FxHashSet<Place<'tcx>>,
    pub widened: bool,
}

impl<'tcx> ValueSet<'tcx> {
    pub(crate) fn from_expr(e: CNumExpr<'tcx>) -> Self {
        match e {
            // `Depend` is output-only: it is materialized from `impact` by
            // `candidates()`, never stored in `exprs`.
            CNumExpr::Depend(ps) => Self::unknown(ps.into_iter().collect()),
            e if expr_depth(&e) > MAX_EXPR_DEPTH => {
                let mut impact = FxHashSet::default();
                visit_leaves(&e, &mut |p| {
                    impact.insert(p);
                });
                Self {
                    exprs: FxHashSet::default(),
                    impact,
                    widened: true,
                }
            }
            e => Self {
                exprs: FxHashSet::from_iter([e]),
                impact: Default::default(),
                widened: false,
            },
        }
    }

    pub(crate) fn from_place(p: Place<'tcx>) -> Self {
        Self::from_expr(CNumExpr::Place(p))
    }

    pub(crate) fn from_const(n: u128) -> Self {
        Self::from_expr(CNumExpr::Const(n))
    }

    pub(crate) fn unknown(impact: FxHashSet<Place<'tcx>>) -> Self {
        Self {
            exprs: FxHashSet::default(),
            impact,
            widened: true,
        }
    }

    pub(crate) fn is_precise(&self) -> bool {
        !self.widened && !self.exprs.is_empty() && self.impact.is_empty()
    }

    pub(crate) fn deps(&self) -> FxHashSet<Place<'tcx>> {
        let mut out = self.impact.clone();
        for e in &self.exprs {
            visit_leaves(e, &mut |p| {
                out.insert(p);
            });
        }
        out
    }

    pub(crate) fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        if !self.widened && (other.widened || other.exprs.len() > MAX_CANDIDATES) {
            let dropped: Vec<_> = self.exprs.drain().collect();
            for e in dropped {
                visit_leaves(&e, &mut |p| {
                    changed |= self.impact.insert(p);
                });
            }
            self.widened = true;
            changed = true;
        }
        if self.widened {
            for e in &other.exprs {
                visit_leaves(e, &mut |p| {
                    changed |= self.impact.insert(p);
                });
            }
        } else {
            for e in &other.exprs {
                if !self.exprs.contains(e) {
                    self.exprs.insert(e.clone());
                    changed = true;
                }
            }
            if self.exprs.len() > MAX_CANDIDATES
                || self.exprs.iter().any(|e| expr_depth(e) > MAX_EXPR_DEPTH)
            {
                let dropped: Vec<_> = self.exprs.drain().collect();
                for e in dropped {
                    visit_leaves(&e, &mut |p| {
                        changed |= self.impact.insert(p);
                    });
                }
                self.widened = true;
                changed = true;
            }
        }
        for p in &other.impact {
            changed |= self.impact.insert(*p);
        }
        changed
    }

    pub(crate) fn candidates(&self) -> Vec<CNumExpr<'tcx>> {
        let mut out: Vec<_> = self.exprs.iter().cloned().collect();
        if self.widened || self.exprs.is_empty() || !self.impact.is_empty() {
            out.push(CNumExpr::Depend(canonical_depend(
                self.impact.iter().copied(),
            )));
        }
        out
    }
}

/// Canonical (deduped, deterministically sorted) dependency list.
pub(crate) fn canonical_depend<'tcx>(
    places: impl IntoIterator<Item = Place<'tcx>>,
) -> Vec<Place<'tcx>> {
    let set: FxHashSet<Place<'tcx>> = places.into_iter().collect();
    let mut out: Vec<_> = set.into_iter().collect();
    out.sort_by_cached_key(|p| (p.local.as_usize(), format!("{:?}", p.projection)));
    out
}

pub(crate) fn expr_depth(e: &CNumExpr<'_>) -> usize {
    match e {
        CNumExpr::Place(_)
        | CNumExpr::Const(_)
        | CNumExpr::SizeOf(_)
        | CNumExpr::AlignOf(_)
        | CNumExpr::Depend(_)
        | CNumExpr::InternalLocal
        | CNumExpr::AddrOf { .. } => 1,
        CNumExpr::Len(x) => 1 + expr_depth(x),
        CNumExpr::Binary { lhs, rhs, .. } => 1 + expr_depth(lhs).max(expr_depth(rhs)),
    }
}

pub(crate) fn visit_leaves<'tcx>(e: &CNumExpr<'tcx>, f: &mut dyn FnMut(Place<'tcx>)) {
    match e {
        CNumExpr::Place(p) => f(*p),
        CNumExpr::AddrOf { place, .. } => f(*place),
        CNumExpr::Depend(ps) => ps.iter().for_each(|p| f(*p)),
        CNumExpr::Len(x) => visit_leaves(x, f),
        CNumExpr::Binary { lhs, rhs, .. } => {
            visit_leaves(lhs, f);
            visit_leaves(rhs, f);
        }
        CNumExpr::Const(_)
        | CNumExpr::SizeOf(_)
        | CNumExpr::AlignOf(_)
        | CNumExpr::InternalLocal => {}
    }
}

/// Mutation summary of one function instance (the memoization unit).
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct MutationSummary<'tcx> {
    /// Place -> value relation. Signature-rooted writes have `local >= 1`;
    /// `local == 0` entries describe the return value.
    pub values: FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
    /// Argument-rooted places `*ret` (pointer deref or `Deref` impl) may
    /// reach. Populated from the hand-written table and, for MIR-analyzed
    /// bodies, auto-derived at extraction from precise ret value candidates
    /// (`AddrOf` / pointer `Place`) and from call-chain derivation of `_0`.
    pub ret_derives: FxHashSet<Place<'tcx>>,
    pub flags: Incompleteness,
}

impl<'tcx> MutationSummary<'tcx> {
    /// No known gaps. Consumers (e.g. a fuzzer) may use this to pick a trust level.
    #[allow(dead_code)]
    pub fn is_complete(&self) -> bool {
        self.flags == Incompleteness::default()
    }

    /// Parameter-rooted writes (local 0 is the return place, excluded here).
    pub(crate) fn writes(&self) -> impl Iterator<Item = &Place<'tcx>> {
        self.values.keys().filter(|p| p.local.as_usize() >= 1)
    }

    /// Return-value facts (`local == 0`, projection included).
    pub(crate) fn ret_values(&self) -> impl Iterator<Item = (&Place<'tcx>, &ValueSet<'tcx>)> {
        self.values.iter().filter(|(p, _)| p.local.as_usize() == 0)
    }
}

/// Instantiate a raw-body summary into the caller's type frame exactly once,
/// at the query boundary. Nested queries therefore never leak callee generics.
pub(crate) fn instantiate_summary<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: GenericArgsRef<'tcx>,
    env: TypingEnv<'tcx>,
    summary: &MutationSummary<'tcx>,
) -> MutationSummary<'tcx> {
    let place = |p: Place<'tcx>| {
        tcx.instantiate_and_normalize_erasing_regions(args, env, EarlyBinder::bind(tcx, p))
    };
    let ty = |t: Ty<'tcx>| {
        tcx.instantiate_and_normalize_erasing_regions(args, env, EarlyBinder::bind(tcx, t))
    };
    let value = |v: &ValueSet<'tcx>| ValueSet {
        exprs: v
            .exprs
            .iter()
            .map(|e| map_expr_types(e, &place, &ty))
            .collect(),
        impact: v.impact.iter().copied().map(&place).collect(),
        widened: v.widened,
    };
    MutationSummary {
        values: summary
            .values
            .iter()
            .map(|(p, v)| (place(*p), value(v)))
            .collect(),
        ret_derives: summary.ret_derives.iter().copied().map(place).collect(),
        flags: summary.flags,
    }
}

/// A write is caller-observable iff it is rooted at a parameter local and its
/// projection goes through at least one Deref (writes to by-value params' own
/// memory are callee-local and never reported).
pub(crate) fn is_observable(place: &Place<'_>, arg_count: usize) -> bool {
    let idx = place.local.as_usize();
    idx >= 1
        && idx <= arg_count
        && place
            .projection
            .iter()
            .any(|e| matches!(e, PlaceElem::Deref))
}

/// Index-family projections are handled by truncation (spec §Index 近似):
/// `(*_1).0[i]` resolves to `(*_1).0`.
pub(crate) fn is_index_elem<'tcx>(e: &PlaceElem<'tcx>) -> bool {
    matches!(
        e,
        PlaceElem::Index(_) | PlaceElem::ConstantIndex { .. } | PlaceElem::Subslice { .. }
    )
}

/// Append `tail` to `place`'s projection, truncating at the first Index-family
/// element and enforcing MAX_PROJ_LEN. None = chain too long.
pub(crate) fn append_projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    place: &Place<'tcx>,
    tail: &[PlaceElem<'tcx>],
) -> Option<Place<'tcx>> {
    let mut elems: Vec<PlaceElem<'tcx>> = place.projection.to_vec();
    for e in tail {
        if is_index_elem(e) {
            break;
        }
        elems.push(*e);
    }
    if elems.len() > MAX_PROJ_LEN {
        return None;
    }
    Some(Place {
        local: place.local,
        projection: tcx.mk_place_elems(&elems),
    })
}

/// 剥一层 Ref/RawPtr/Box，返回内部类型。pub(crate)：Task 6 的类型链 walker 复用。
pub(crate) fn peel_ptr<'tcx>(ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    match ty.kind() {
        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => Some(*inner),
        _ if ty.is_box() => ty.boxed_ty(),
        _ => None,
    }
}

/// 指针包裹链判定（C1）：`Ref`/`RawPtr` 之外，"单字段（非 enum/union）ADT 逐层
/// 下降到 `RawPtr`"的结构也算指针，如 std 的 `Unique -> NonNull -> *const`。
/// `Box` 解引用在这些工具链上降级为 `load (box.0: Unique<T>)` +
/// `BoxDerefTransmute` cast，只认 `Box` 本身会断链。`Box` 自身也计入
/// （`Box -> Unique -> NonNull -> *const`）。
///
/// 同时供三处共用：Use/Cast 派生 gate、表外 callee 的逃逸标记（I2）、显示层
/// 的内部字段 hop 折叠（避免输出 `*b.0` / `boxed::Box::0`）。
pub(crate) fn is_ptr_wrapper_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let peel_pat = |ty: Ty<'tcx>| match ty.kind() {
        TyKind::Pat(inner, _) => *inner,
        _ => ty,
    };
    let mut ty = peel_pat(ty);
    if ty.is_box() {
        return true;
    }
    for _ in 0..MAX_PTR_WRAPPER_DEPTH {
        // 只看顶层 ADT：`adt_from_ty` 会剥 Ref/RawPtr，但“指向包裹的引用”
        // 不是包裹本身。
        let TyKind::Adt(adt, args) = ty.kind() else {
            return false;
        };
        let (adt, args) = (*adt, *args);
        if adt.is_enum() || adt.is_union() {
            return false;
        }
        // PhantomData 标记字段不算数据字段（`Unique<T>` = pointer + PhantomData）。
        let variant = adt.non_enum_variant();
        let mut data_fields = variant.fields.iter().filter(|f| {
            !matches!(
                crate::helpers::mir_utils::field_ty(tcx, f, args).kind(),
                TyKind::Adt(inner, _)
                    if crate::helpers::name::get_cleaned_def_path_name(tcx, inner.did())
                        == "core::marker::PhantomData"
            )
        });
        let Some(field) = data_fields.next() else {
            return false;
        };
        if data_fields.next().is_some() {
            return false;
        }
        let fty = peel_pat(crate::helpers::mir_utils::field_ty(tcx, field, args));
        match fty.kind() {
            // `NonNull<T>` 的字段是 `*const T`（或 `pattern_type!(*const T is !null)`）；
            // 在较新 nightly 上该字段类型也可能被规范化成基础类型。
            TyKind::RawPtr(..) => return true,
            TyKind::Adt(..) => ty = fty,
            _ => return false,
        }
    }
    false
}

/// 指针型判定：`Ref`/`RawPtr`/`Box` 或指针包裹链（见 `is_ptr_wrapper_ty`）。
pub(crate) fn is_ptr_like_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    matches!(ty.kind(), TyKind::Ref(..) | TyKind::RawPtr(..)) || is_ptr_wrapper_ty(tcx, ty)
}

/// Deref target for analysis purposes. Builtin pointers (`&`, raw, `Box`)
/// yield their real pointee type; a pointer-wrapper ADT (`NonNull`,
/// `Unique`, ...) descends its single data field to the raw pointer and
/// yields that pointer's pointee. `None` if `ty` is not pointer-like.
///
/// This is needed because the mutation analysis treats pointer wrappers as
/// pointers (C1) and therefore synthesizes `Deref` on them, which is not a
/// valid MIR projection for rustc's `Place::ty`.
pub(crate) fn peel_ptr_or_wrapper<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    if let Some(inner) = peel_ptr(ty) {
        return Some(inner);
    }
    let peel_pat = |ty: Ty<'tcx>| match ty.kind() {
        TyKind::Pat(inner, _) => *inner,
        _ => ty,
    };
    let mut ty = peel_pat(ty);
    for _ in 0..MAX_PTR_WRAPPER_DEPTH {
        let TyKind::Adt(adt, args) = ty.kind() else {
            return None;
        };
        let (adt, args) = (*adt, *args);
        if adt.is_enum() || adt.is_union() {
            return None;
        }
        let variant = adt.non_enum_variant();
        let mut data_fields = variant.fields.iter().filter(|f| {
            !matches!(
                crate::helpers::mir_utils::field_ty(tcx, f, args).kind(),
                TyKind::Adt(inner, _)
                    if crate::helpers::name::get_cleaned_def_path_name(tcx, inner.did())
                        == "core::marker::PhantomData"
            )
        });
        let Some(field) = data_fields.next() else {
            return None;
        };
        if data_fields.next().is_some() {
            return None;
        }
        let fty = peel_pat(crate::helpers::mir_utils::field_ty(tcx, field, args));
        match fty.kind() {
            TyKind::RawPtr(inner, _) => return Some(*inner),
            TyKind::Adt(..) => ty = fty,
            _ => return None,
        }
    }
    None
}

/// 透明包装（`Cell` / `RefCell` / `UnsafeCell`）的 `value` 字段跳：返回
/// (FieldIdx, 字段类型)。字段名解析而非硬编码下标（`RefCell::value` 是字段 1）。
fn transparent_value_field<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<(FieldIdx, Ty<'tcx>)> {
    let (adt_did, args) = adt_from_ty(ty)?;
    let adt = tcx.adt_def(adt_did);
    // `FieldDef` 无稳定 index 字段，用枚举位置作 FieldIdx（单 variant struct
    // 的 all_fields 顺序即字段下标）。
    let (idx, field) = adt
        .all_fields()
        .enumerate()
        .find(|(_, f)| f.name.as_str() == "value")?;
    // 复用仓库既有 helper（alias 模块同款），避免 FieldDef::ty 的版本差异。
    let fty = crate::helpers::mir_utils::field_ty(tcx, field, args);
    Some((FieldIdx::from_usize(idx), fty))
}

/// 该 ADT 是否为内部可变性透明包装（值链 fold 的目标）：模板实例化、文本渲染
/// 的类型链 walker（`mod.rs`）共用同一判定，避免新增包装类型时两处失同步。
pub(crate) fn is_transparent_wrapper(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    matches!(
        crate::helpers::name::get_cleaned_def_path_name(tcx, def_id).as_str(),
        "core::cell::Cell" | "core::cell::RefCell" | "core::cell::UnsafeCell"
    )
}

/// 从给定 local 与起始类型出发，构建模板的投影链（Deref + 透明包装值链）。
fn template_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    local: Local,
    mut ty: Ty<'tcx>,
    deref: bool,
    value_chain: bool,
) -> Option<Place<'tcx>> {
    let mut elems: Vec<PlaceElem<'tcx>> = Vec::new();
    if deref {
        ty = peel_ptr(ty)?;
        elems.push(PlaceElem::Deref);
    }
    if value_chain {
        // 沿透明包装的 `value` 字段逐层下降，落到内部 T；非包装类型正常止步；
        // 包装上缺 `value` 字段则模板实例化失败（unresolved_place）。
        elems.extend(value_chain_elems(tcx, ty)?);
    }
    Some(Place {
        local,
        projection: tcx.mk_place_elems(&elems),
    })
}

/// 把模板实例化为 callee frame 的 Place（Field 投影需要真实 Ty）。
fn instantiate_template<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    callee_args: GenericArgsRef<'tcx>,
    t: &PlaceTemplate,
) -> Option<Place<'tcx>> {
    // `instantiate` 返回 `Unnormalized<..>`（rustc ≥ 1.99 的 lazy-normalization
    // 包装），需 `skip_norm_wip` 解包为 Binder<FnSig>；inputs 走 Binder 辅助
    // 方法（与 helpers/name.rs parse_outside_signature 同型）。
    let sig = tcx
        .fn_sig(callee)
        .instantiate(tcx, callee_args)
        .skip_norm_wip();
    // `ret` 模板从返回类型出发、落在 `_0`；其余从第 `base` 个入参出发。
    let (local, ty) = if t.ret {
        (Local::from_usize(0), sig.output().skip_binder())
    } else {
        (
            Local::from_usize(t.base + 1),
            *sig.inputs().skip_binder().get(t.base)?,
        )
    };
    template_place(tcx, local, ty, t.deref, t.value_chain)
}

/// 透明包装的 `value` 字段逐层下降投影（不含 Deref）。
fn value_chain_elems<'tcx>(tcx: TyCtxt<'tcx>, mut ty: Ty<'tcx>) -> Option<Vec<PlaceElem<'tcx>>> {
    let mut elems = Vec::new();
    while let Some((adt_did, _)) = adt_from_ty(ty) {
        if !is_transparent_wrapper(tcx, adt_did) {
            break;
        }
        let (idx, fty) = transparent_value_field(tcx, ty)?;
        elems.push(PlaceElem::Field(idx, fty));
        ty = fty;
    }
    Some(elems)
}

/// 由入参类型解出透明包装值链上的完整投影（含首个 Deref）：
/// `arg_k -> *arg_k -> (*arg_k).value...`。
fn wrapped_value_elems<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Vec<PlaceElem<'tcx>>> {
    let ty = peel_ptr(ty)?;
    let mut elems = vec![PlaceElem::Deref];
    elems.extend(value_chain_elems(tcx, ty)?);
    Some(elems)
}

/// 地址种类取自 callee 返回类型。
fn addr_kind(out: Ty<'_>) -> AddrKind {
    match out.kind() {
        TyKind::RawPtr(_, Mutability::Mut) => AddrKind::RawMut,
        TyKind::RawPtr(_, _) => AddrKind::RawConst,
        TyKind::Ref(_, _, Mutability::Mut) => AddrKind::Mut,
        _ => AddrKind::Shared,
    }
}

/// 实例化值模板：结果是 callee frame 中代表该关系的 `ValueSet`。
fn instantiate_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    callee_args: GenericArgsRef<'tcx>,
    v: &ValueTemplate,
) -> Option<ValueSet<'tcx>> {
    let sig = tcx
        .fn_sig(callee)
        .instantiate(tcx, callee_args)
        .skip_norm_wip();
    match v {
        ValueTemplate::Arg(k) => Some(ValueSet::from_place(Place {
            local: Local::from_usize(k + 1),
            projection: tcx.mk_place_elems(&[]),
        })),
        ValueTemplate::Pointee(k) => Some(ValueSet::from_place(Place {
            local: Local::from_usize(k + 1),
            projection: tcx.mk_place_elems(&[PlaceElem::Deref]),
        })),
        ValueTemplate::WrappedValue(k) => {
            let ty = *sig.inputs().skip_binder().get(*k)?;
            let elems = wrapped_value_elems(tcx, ty)?;
            Some(ValueSet::from_place(Place {
                local: Local::from_usize(k + 1),
                projection: tcx.mk_place_elems(&elems),
            }))
        }
        ValueTemplate::AddrOfWrappedValue(k) => {
            let ty = *sig.inputs().skip_binder().get(*k)?;
            let elems = wrapped_value_elems(tcx, ty)?;
            let place = Place {
                local: Local::from_usize(k + 1),
                projection: tcx.mk_place_elems(&elems),
            };
            Some(ValueSet::from_expr(CNumExpr::AddrOf {
                place,
                kind: addr_kind(sig.output().skip_binder()),
            }))
        }
        ValueTemplate::Depend(ts) => {
            let mut places = Vec::new();
            for t in ts {
                places.push(instantiate_template(tcx, callee, callee_args, t)?);
            }
            Some(ValueSet::unknown(FxHashSet::from_iter(places)))
        }
    }
}

/// 表条目 → callee frame 的 MutationSummary。
pub(crate) fn instantiate_templates<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    callee_args: GenericArgsRef<'tcx>,
    entry: &TableEntry,
) -> MutationSummary<'tcx> {
    let mut out = MutationSummary::default();
    for t in &entry.writes {
        let Some(p) = instantiate_template(tcx, callee, callee_args, t) else {
            out.flags.unresolved_place = true;
            continue;
        };
        // 显式值模板优先；无模板时退化为“写入目标依赖自身”。
        let value = match entry.values.iter().find(|(pt, _)| pt == t) {
            Some((_, vt)) => match instantiate_value(tcx, callee, callee_args, vt) {
                Some(v) => v,
                None => {
                    out.flags.unresolved_place = true;
                    ValueSet::unknown(FxHashSet::from_iter([p]))
                }
            },
            None => ValueSet::unknown(FxHashSet::from_iter([p])),
        };
        out.values.insert(p, value);
    }
    // ret 模板的值落在 `_0`（返回 place）。
    for (pt, vt) in &entry.values {
        if !pt.ret {
            continue;
        }
        let place = match instantiate_template(tcx, callee, callee_args, pt) {
            Some(p) => p,
            None => {
                out.flags.unresolved_place = true;
                continue;
            }
        };
        match instantiate_value(tcx, callee, callee_args, vt) {
            Some(v) => {
                out.values.insert(place, v);
            }
            None => out.flags.unresolved_place = true,
        }
    }
    for t in &entry.ret_derives {
        match instantiate_template(tcx, callee, callee_args, t) {
            Some(p) => {
                out.ret_derives.insert(p);
            }
            None => out.flags.unresolved_place = true,
        }
    }
    out
}

/// Result of resolving a MIR place to signature-rooted places.
pub(crate) enum ResolveOutcome<'tcx> {
    /// The place's memory coincides with these signature places.
    Places(FxHashSet<Place<'tcx>>),
    /// The place is a container holding pointers into these signature places
    /// (e.g. a RefMut guard local); used by the container rule.
    ContainerOf(FxHashSet<Place<'tcx>>),
    Unknown,
}

/// Resolve a place through the derivation map (spec 的三态解析).
/// `arg_count` = body.arg_count；`derivation` 只含临时 local（参数不入表）。
/// A rebound parameter is no longer the identity: it resolves through the
/// derivation seeded by the rebinding assignment.
pub(crate) fn resolve_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    derivation: &FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    rebound: &FxHashSet<Local>,
    arg_count: usize,
    place: &Place<'tcx>,
) -> ResolveOutcome<'tcx> {
    let idx = place.local.as_usize();
    let rebound_param = idx >= 1 && idx <= arg_count && rebound.contains(&place.local);
    // case 1: signature-rooted（含参数与 _0），截断后原样返回
    if idx <= arg_count && !rebound_param {
        return match append_projection(tcx, &Place::from(place.local), &place.projection) {
            Some(p) => ResolveOutcome::Places(FxHashSet::from_iter([p])),
            None => ResolveOutcome::Unknown,
        };
    }
    let starts_deref = matches!(place.projection.first(), Some(PlaceElem::Deref));
    if let Some(d) = derivation.get(&place.local) {
        if starts_deref {
            // case 2: 透过派生指针：pointee ++ 剩余投影（截断/投影帽）
            let mut out = FxHashSet::default();
            for q in d {
                match append_projection(tcx, q, &place.projection[1..]) {
                    Some(p) => {
                        out.insert(p);
                    }
                    None => return ResolveOutcome::Unknown,
                }
            }
            return ResolveOutcome::Places(out);
        }
        // case 3: 容器规则
        return ResolveOutcome::ContainerOf(d.clone());
    }
    ResolveOutcome::Unknown
}
