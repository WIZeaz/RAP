//! Contract sanitization: drop contracts already guaranteed by how the
//! pointer value was produced (reference and `NonNull` sources). A contract is
//! removed only when it is guaranteed for every defined Rust execution;
//! otherwise it is kept unchanged. Sanitization never touches
//! `Incompleteness` flags.
//! See docs/superpowers/specs/2026-11-25-contract-sanitize-design.md.

use rustc_hash::FxHashSet;
use rustc_middle::mir::{Body, Local, Place, PlaceElem};
use rustc_middle::ty::{
    EarlyBinder, GenericArgsRef, PseudoCanonicalInput, Ty, TyCtxt, TyKind, TypingEnv,
};

use super::contract::{ApiContract, ApiContractKind, CNumExpr};
use crate::helpers::mir_utils::{catch_panic, eval_array_len, is_std_crate_def_id};

pub(crate) struct SanitizeCx<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub body: &'tcx Body<'tcx>,
    pub generic_args: GenericArgsRef<'tcx>,
    pub typing_env: TypingEnv<'tcx>,
}

pub(crate) enum SanitizeFact<'tcx> {
    /// `destination` was just assigned a pointer derived from the reference
    /// value in `source` (a `&T`/`&mut T` place).
    Reference {
        destination: Local,
        source: Place<'tcx>,
    },
    /// `destination` was just assigned `NonNull::as_ptr`'s result.
    NonNullGetter { destination: Local },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SanitizeReason {
    ReferenceNonNull,
    ReferenceAlign,
    ReferenceRange,
    NonNullGetter,
    NonNullTypeInvariant,
}

/// Element-range fact of an array/slice reference: the element type, plus
/// the length a valid reference guarantees — a constant `N` for `[E; N]`,
/// the exact `Len(source)` for `[E]`.
enum ElementSource<'tcx> {
    Array { elem: Ty<'tcx>, count: u64 },
    Slice { elem: Ty<'tcx>, len: CNumExpr<'tcx> },
}

impl<'tcx> ElementSource<'tcx> {
    fn elem(&self) -> Ty<'tcx> {
        match self {
            Self::Array { elem, .. } | Self::Slice { elem, .. } => *elem,
        }
    }
}

impl<'tcx> SanitizeCx<'tcx> {
    fn inst_ty(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, t),
        )
    }

    /// Instantiate a place into the query frame. The array/slice
    /// element-range rule needs it for `Len(source)`.
    fn inst_place(&self, p: Place<'tcx>) -> Place<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, p),
        )
    }

    /// The instantiated referent `T` when `place` has type `&T`/`&mut T`.
    /// MIR local types live in the analyzed body's generic frame; instantiate
    /// into the current query frame before comparing with contract types.
    fn reference_referent(&self, place: &Place<'tcx>) -> Option<Ty<'tcx>> {
        let ty = place.ty(&self.body.local_decls, self.tcx).ty;
        match self.inst_ty(ty).kind() {
            TyKind::Ref(_, referent, _) => Some(*referent),
            _ => None,
        }
    }

    /// The element-range fact when the (already instantiated) referent is an
    /// array or slice. `source` is the reference place the slice length fact
    /// names; it is instantiated into the query frame before being compared
    /// with contract expressions.
    fn element_source(
        &self,
        referent: Ty<'tcx>,
        source: &Place<'tcx>,
    ) -> Option<ElementSource<'tcx>> {
        match referent.kind() {
            TyKind::Array(elem, count) => Some(ElementSource::Array {
                elem: *elem,
                count: eval_array_len(self.tcx, count)?,
            }),
            TyKind::Slice(elem) => Some(ElementSource::Slice {
                elem: *elem,
                len: CNumExpr::Len(Box::new(CNumExpr::Place(self.inst_place(*source)))),
            }),
            _ => None,
        }
    }

    /// Layout in the CURRENT query env. Unknown layout is `None` — never
    /// treat it as 0/1, which would fabricate alignment proofs.
    fn layout_of(&self, ty: Ty<'tcx>) -> Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>> {
        catch_panic(|| {
            self.tcx.layout_of(PseudoCanonicalInput {
                typing_env: self.typing_env,
                value: ty,
            })
        })
        .ok()
        .and_then(|r| r.ok())
    }
}

/// Transfer-time sanitize: remove contracts on `fact`'s destination that the
/// source fact already guarantees. Contracts not matched by the fact go
/// through the regular transfer unchanged.
pub(crate) fn sanitize_destination<'tcx>(
    cx: &SanitizeCx<'tcx>,
    set: &mut FxHashSet<ApiContract<'tcx>>,
    fact: &SanitizeFact<'tcx>,
) {
    set.retain(|c| sanitize_contract(cx, &c.kind, fact).is_none());
}

/// Final fallback sanitize on the entry domain: retry the rules that are
/// provable from the surviving expression structure alone.
pub(crate) fn sanitize_final<'tcx>(cx: &SanitizeCx<'tcx>, set: &mut FxHashSet<ApiContract<'tcx>>) {
    set.retain(|c| sanitize_final_contract(cx, &c.kind).is_none());
}

fn sanitize_contract<'tcx>(
    cx: &SanitizeCx<'tcx>,
    kind: &ApiContractKind<'tcx>,
    fact: &SanitizeFact<'tcx>,
) -> Option<SanitizeReason> {
    match fact {
        SanitizeFact::Reference {
            destination,
            source,
        } => {
            let referent = cx.reference_referent(source)?;
            // Only a pointer expression that is EXACTLY the bare destination
            // is covered; occurrences in `depends`, under projections, or
            // nested in other expressions are not.
            let target = CNumExpr::Place(Place::from(*destination));
            reference_verdict(cx, kind, &target, referent, source)
        }
        SanitizeFact::NonNullGetter { destination } => {
            let target = CNumExpr::Place(Place::from(*destination));
            match kind {
                ApiContractKind::NonNull { ptr } if ptr == &target => {
                    Some(SanitizeReason::NonNullGetter)
                }
                _ => None,
            }
        }
    }
}

fn sanitize_final_contract<'tcx>(
    cx: &SanitizeCx<'tcx>,
    kind: &ApiContractKind<'tcx>,
) -> Option<SanitizeReason> {
    let ptr = match kind {
        ApiContractKind::NonNull { ptr }
        | ApiContractKind::Allocated { ptr, .. }
        | ApiContractKind::InBound { ptr, .. }
        | ApiContractKind::Init { ptr, .. }
        | ApiContractKind::Align { ptr, .. } => ptr,
        ApiContractKind::ValidNum { .. } => return None,
    };
    // Address-of convention: the pointer expression still IS a reference
    // place (`r`, `s.f`, `(*s).f`), possibly behind Field/Deref projections.
    let CNumExpr::Place(place) = ptr else {
        return None;
    };
    if matches!(kind, ApiContractKind::NonNull { .. }) && nonnull_type_invariant(cx, place) {
        return Some(SanitizeReason::NonNullTypeInvariant);
    }
    let referent = cx.reference_referent(place)?;
    reference_verdict(cx, kind, ptr, referent, place)
}

fn nonnull_type_invariant<'tcx>(cx: &SanitizeCx<'tcx>, place: &Place<'tcx>) -> bool {
    let ty = cx.inst_ty(place.ty(&cx.body.local_decls, cx.tcx).ty);
    if is_std_nonnull(cx, ty) {
        return true;
    }
    let mut peeled = ty;
    while let TyKind::Pat(inner, _) = peeled.kind() {
        peeled = *inner;
    }
    if !matches!(peeled.kind(), TyKind::RawPtr(..)) {
        return false;
    }
    (0..place.projection.len()).any(|prefix_len| {
        if !place.projection[prefix_len..]
            .iter()
            .all(|elem| matches!(elem, PlaceElem::Field(..)))
        {
            return false;
        }
        let prefix = Place {
            local: place.local,
            projection: cx.tcx.mk_place_elems(&place.projection[..prefix_len]),
        };
        let ty = cx.inst_ty(prefix.ty(&cx.body.local_decls, cx.tcx).ty);
        is_std_nonnull(cx, ty)
    })
}

fn is_std_nonnull<'tcx>(cx: &SanitizeCx<'tcx>, ty: Ty<'tcx>) -> bool {
    let TyKind::Adt(adt, _) = ty.kind() else {
        return false;
    };
    let did = adt.did();
    crate::def_id::nonnull_types().contains(&did) && is_std_crate_def_id(cx.tcx, did)
}

/// The shared reference-source verdict: a pointer known to derive from a
/// valid `&T`/`&mut T` is non-null, aligned for `T`, and valid for one `T`;
/// when `T` is an array/slice the element pointer is also aligned for the
/// element type and valid for the guaranteed element range. `target` is the
/// pointer expression a contract must match exactly; `referent` is the
/// instantiated `T`; `source` is the reference place behind the pointer.
fn reference_verdict<'tcx>(
    cx: &SanitizeCx<'tcx>,
    kind: &ApiContractKind<'tcx>,
    target: &CNumExpr<'tcx>,
    referent: Ty<'tcx>,
    source: &Place<'tcx>,
) -> Option<SanitizeReason> {
    match kind {
        ApiContractKind::NonNull { ptr } if ptr == target => Some(SanitizeReason::ReferenceNonNull),
        ApiContractKind::Align { ptr, ty } if ptr == target => {
            // Same type proves alignment even when no layout is available
            // (e.g. a generic `T` under identity args).
            if *ty == referent {
                return Some(SanitizeReason::ReferenceAlign);
            }
            // An element pointer of a valid array/slice reference is aligned
            // for the element type.
            if let Some(elem) = cx.element_source(referent, source).map(|e| e.elem()) {
                if *ty == elem {
                    return Some(SanitizeReason::ReferenceAlign);
                }
            }
            let src = cx.layout_of(referent)?;
            let dst = cx.layout_of(*ty)?;
            (src.align.abi >= dst.align.abi).then_some(SanitizeReason::ReferenceAlign)
        }
        ApiContractKind::Allocated { ptr, ty, len }
        | ApiContractKind::InBound { ptr, ty, len }
        | ApiContractKind::Init { ptr, ty, len }
            if ptr == target =>
        {
            // A reference guarantees exactly one initialized/allocated/
            // in-bounds element of its referent type. Unsized referents
            // (slices) are excluded: `len == 1` is unproved for them.
            if *ty == referent
                && *len == CNumExpr::Const(1)
                && referent.is_sized(cx.tcx, cx.typing_env)
            {
                return Some(SanitizeReason::ReferenceRange);
            }
            // Array/slice element ranges: an array guarantees a constant
            // prefix of its `N` elements; a slice guarantees exactly
            // `Len(source)` — a constant `1` stays unproved for a possibly
            // empty slice.
            match cx.element_source(referent, source)? {
                ElementSource::Array { elem, count } => (*ty == elem
                    && matches!(*len, CNumExpr::Const(n) if n <= u128::from(count)))
                .then_some(SanitizeReason::ReferenceRange),
                ElementSource::Slice { elem, len: exact } => {
                    (*ty == elem && *len == exact).then_some(SanitizeReason::ReferenceRange)
                }
            }
        }
        _ => None,
    }
}

/// Split a final `Deref` off `place`; the prefix is the reference value whose
/// referent's address the raw pointer denotes (`&raw const (*r)` or
/// `&raw const *(*s).f`). `None` when the final projection is not a plain
/// dereference of a reference — notably `&raw const (*s).f`, which takes the
/// address of the field STORAGE, not of a reference's referent.
pub(crate) fn reference_deref_source<'tcx>(
    cx: &SanitizeCx<'tcx>,
    place: &Place<'tcx>,
) -> Option<Place<'tcx>> {
    let (last, prefix) = place.projection.split_last()?;
    if !matches!(last, PlaceElem::Deref) {
        return None;
    }
    // The prefix only fetches the reference value: Deref/Field are allowed,
    // Index/Downcast/etc. are not.
    if !prefix
        .iter()
        .all(|e| matches!(e, PlaceElem::Deref | PlaceElem::Field(..)))
    {
        return None;
    }
    let prefix = Place {
        local: place.local,
        projection: cx.tcx.mk_place_elems(prefix),
    };
    let ty = prefix.ty(&cx.body.local_decls, cx.tcx).ty;
    ty.is_ref().then_some(prefix)
}
