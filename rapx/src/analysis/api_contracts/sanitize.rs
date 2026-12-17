//! Contract sanitization: drop contracts already guaranteed by how the
//! pointer value was produced (reference and `NonNull` sources). A contract is
//! removed only when it is guaranteed for every defined Rust execution;
//! otherwise it is kept unchanged. Sanitization never touches
//! `Incompleteness` flags.
//! See docs/superpowers/specs/2026-11-25-contract-sanitize-design.md.

use rustc_middle::mir::{Body, Local, Place, PlaceElem};
use rustc_middle::ty::{
    EarlyBinder, GenericArgsRef, PseudoCanonicalInput, Ty, TyCtxt, TyKind, TypingEnv,
};

use super::contract::{Contract, ContractSet};
use super::expr::Expr;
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

impl<'tcx> SanitizeCx<'tcx> {
    fn inst_ty(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, t),
        )
    }

    // Contract projections already carry root-frame field types; only the local declaration is raw MIR.
    fn place_ty(&self, place: &Place<'tcx>) -> Ty<'tcx> {
        let base = self.inst_ty(self.body.local_decls[place.local].ty);
        place
            .projection
            .iter()
            .fold(rustc_middle::mir::PlaceTy::from_ty(base), |ty, elem| {
                ty.projection_ty(self.tcx, elem)
            })
            .ty
    }

    fn reference_referent(&self, place: &Place<'tcx>) -> Option<Ty<'tcx>> {
        match self.place_ty(place).kind() {
            TyKind::Ref(_, referent, _) => Some(*referent),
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
    set: &mut ContractSet<'tcx>,
    fact: &SanitizeFact<'tcx>,
) {
    set.retain(|kind| sanitize_contract(cx, kind, fact).is_none());
}

/// Final fallback sanitize on the entry domain: retry the rules that are
/// provable from the surviving expression structure alone.
pub(crate) fn sanitize_final<'tcx>(cx: &SanitizeCx<'tcx>, set: &mut ContractSet<'tcx>) {
    set.retain(|kind| sanitize_final_contract(cx, kind).is_none());
}

fn sanitize_contract<'tcx>(
    cx: &SanitizeCx<'tcx>,
    kind: &Contract<'tcx>,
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
            let target = Expr::read(cx.tcx, Place::from(*destination));
            reference_verdict(cx, kind, &target, referent, source)
        }
        SanitizeFact::NonNullGetter { destination } => {
            let target = Expr::read(cx.tcx, Place::from(*destination));
            match kind {
                Contract::NonNull { ptr } if ptr == &target => Some(SanitizeReason::NonNullGetter),
                _ => None,
            }
        }
    }
}

fn sanitize_final_contract<'tcx>(
    cx: &SanitizeCx<'tcx>,
    kind: &Contract<'tcx>,
) -> Option<SanitizeReason> {
    let ptr = match kind {
        Contract::NonNull { ptr }
        | Contract::Allocated { ptr, .. }
        | Contract::InBound { ptr, .. }
        | Contract::Init { ptr, .. }
        | Contract::Align { ptr, .. } => ptr,
        _ => return None,
    };
    let source = match ptr {
        Expr::Read(place) => {
            let place = place.mir()?;
            if matches!(kind, Contract::NonNull { .. }) && nonnull_type_invariant(cx, &place) {
                return Some(SanitizeReason::NonNullTypeInvariant);
            }
            place
        }
        Expr::Ref(_, place) | Expr::RawPtr(_, place) => reference_deref_source(cx, &place.mir()?)?,
        _ => return None,
    };
    let TyKind::Ref(_, referent, _) = cx.place_ty(&source).kind() else {
        return None;
    };
    reference_verdict(cx, kind, ptr, *referent, &source)
}

fn nonnull_type_invariant<'tcx>(cx: &SanitizeCx<'tcx>, place: &Place<'tcx>) -> bool {
    let ty = cx.place_ty(place);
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
        let ty = cx.place_ty(&prefix);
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
    kind: &Contract<'tcx>,
    target: &Expr<'tcx>,
    referent: Ty<'tcx>,
    source: &Place<'tcx>,
) -> Option<SanitizeReason> {
    match kind {
        Contract::NonNull { ptr } if ptr == target => Some(SanitizeReason::ReferenceNonNull),
        Contract::Align { ptr, ty } if ptr == target => {
            // Same type proves alignment even when no layout is available
            // (e.g. a generic `T` under identity args).
            if *ty == referent {
                return Some(SanitizeReason::ReferenceAlign);
            }
            // 数组长度未知也不影响元素对齐，不能据此推断元素个数。
            if matches!(referent.kind(), TyKind::Array(elem, _) | TyKind::Slice(elem) if ty == elem)
            {
                return Some(SanitizeReason::ReferenceAlign);
            }
            let src = cx.layout_of(referent)?;
            let dst = cx.layout_of(*ty)?;
            (src.align.abi >= dst.align.abi).then_some(SanitizeReason::ReferenceAlign)
        }
        Contract::Allocated { ptr, ty, len }
        | Contract::InBound { ptr, ty, len }
        | Contract::Init { ptr, ty, len }
            if ptr == target =>
        {
            // A reference guarantees exactly one initialized/allocated/
            // in-bounds element of its referent type. Unsized referents
            // (slices) are excluded: `len == 1` is unproved for them.
            if *ty == referent
                && len.integer() == Some(1)
                && referent.is_sized(cx.tcx, cx.typing_env)
            {
                return Some(SanitizeReason::ReferenceRange);
            }
            let covered = match referent.kind() {
                TyKind::Array(elem, count) if ty == elem => {
                    len.integer()? <= u128::from(eval_array_len(cx.tcx, count)?)
                }
                TyKind::Slice(elem) if ty == elem => {
                    matches!(len, Expr::Len(e) if **e == Expr::read(cx.tcx, *source))
                }
                _ => false,
            };
            covered.then_some(SanitizeReason::ReferenceRange)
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
    let ty = cx.place_ty(&prefix);
    ty.is_ref().then_some(prefix)
}
