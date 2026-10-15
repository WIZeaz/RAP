//! Mutation summary types and place utilities (spec §"数据类型").

use rustc_abi::FieldIdx;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Place, PlaceElem};
use rustc_middle::ty::{GenericArgsRef, Ty, TyCtxt, TyKind};
use serde::Serialize;

use super::table::{PlaceTemplate, TableEntry};
use crate::analysis::alias::adt_from_ty;

#[cfg(not(rapx_has_skip_norm_wip))]
use crate::compat::SkipNormWip;

/// Cap on projection-chain length after substitution: bounds the place
/// universe so loop-carried derivation cannot diverge.
pub(crate) const MAX_PROJ_LEN: usize = 8;

/// Cap on how many single-field ADT hops a pointer-wrapper chain may take.
/// Bounds the walk (`Box -> Unique -> NonNull -> *const`) on pathological
/// self-referential definitions.
pub(crate) const MAX_PTR_WRAPPER_DEPTH: usize = 4;

/// Coverage annotations (NOT an error type): `writes` always holds; flags only
/// record known gaps. Kept as a struct (not Result) because the dataflow join
/// and call-chain propagation are component-wise unions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub(crate) struct Incompleteness {
    pub recursion: bool,
    pub indirect_call: bool,
    pub unknown_callee: bool,
    pub unresolved_place: bool,
    pub unsupported_rvalue: bool,
}

impl Incompleteness {
    pub(crate) fn or_assign(&mut self, other: &Self) {
        self.recursion |= other.recursion;
        self.indirect_call |= other.indirect_call;
        self.unknown_callee |= other.unknown_callee;
        self.unresolved_place |= other.unresolved_place;
        self.unsupported_rvalue |= other.unsupported_rvalue;
    }
}

/// Mutation summary of one function instance (the memoization unit).
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct MutationSummary<'tcx> {
    /// Signature-rooted places that may be written (observable writes only).
    pub writes: FxHashSet<Place<'tcx>>,
    /// Argument-rooted places the return value may point into. ONLY populated
    /// from the hand-written table (interior-mutability accessors); MIR
    /// analysis never produces ret derivations in v1.
    pub ret_derives: FxHashSet<Place<'tcx>>,
    pub flags: Incompleteness,
}

impl MutationSummary<'_> {
    /// No known gaps. Consumers (e.g. a fuzzer) may use this to pick a trust level.
    #[allow(dead_code)]
    pub fn is_complete(&self) -> bool {
        self.flags == Incompleteness::default()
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
        PlaceElem::Index(_)
            | PlaceElem::ConstantIndex { .. }
            | PlaceElem::Subslice { .. }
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

/// 透明包装（`Cell` / `RefCell` / `UnsafeCell`）的 `value` 字段跳：返回
/// (FieldIdx, 字段类型)。字段名解析而非硬编码下标（`RefCell::value` 是字段 1）。
fn transparent_value_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
) -> Option<(FieldIdx, Ty<'tcx>)> {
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
    let sig = tcx.fn_sig(callee).instantiate(tcx, callee_args).skip_norm_wip();
    let inputs = sig.inputs().skip_binder();
    let mut ty = *inputs.get(t.base)?;
    let mut elems: Vec<PlaceElem<'tcx>> = Vec::new();
    if t.deref {
        ty = peel_ptr(ty)?;
        elems.push(PlaceElem::Deref);
    }
    if t.value_chain {
        // 沿透明包装的 `value` 字段逐层下降，落到内部 T；非包装类型正常止步；
        // 包装上缺 `value` 字段则模板实例化失败（unresolved_place）。
        while let Some((adt_did, _)) = adt_from_ty(ty) {
            if !is_transparent_wrapper(tcx, adt_did) {
                break;
            }
            let (idx, fty) = transparent_value_field(tcx, ty)?;
            elems.push(PlaceElem::Field(idx, fty));
            ty = fty;
        }
    }
    Some(Place {
        local: Local::from_usize(t.base + 1),
        projection: tcx.mk_place_elems(&elems),
    })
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
        match instantiate_template(tcx, callee, callee_args, t) {
            Some(p) => {
                out.writes.insert(p);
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
pub(crate) fn resolve_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    derivation: &FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    arg_count: usize,
    place: &Place<'tcx>,
) -> ResolveOutcome<'tcx> {
    let idx = place.local.as_usize();
    // case 1: signature-rooted（含参数与 _0），截断后原样返回
    if idx <= arg_count {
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
