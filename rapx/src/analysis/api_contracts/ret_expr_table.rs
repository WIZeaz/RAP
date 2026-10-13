//! Whitelisted call penetration: for known std getters, the return value is a
//! direct projection/copy of an argument, so contracts mentioning the call
//! destination can be substituted backward through the call instead of being
//! killed.
//!
//! The table is a *whitelist of (type, method) names only*; the return
//! expression itself is read from the callee's MIR body (assignments of the
//! form `place = copy|move place2` or a pointer cast thereof, with temps
//! resolved transitively), so std layout changes (field indices, cast
//! wrappers) are picked up automatically instead of silently going stale.

use rustc_middle::mir::{Body, Local, Place, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::TyCtxt;

use crate::compat::FxHashMap;
use crate::helpers::mir_utils::is_std_crate_def_id;

use super::contract::CNumExpr;
use super::dataflow::{MAX_PROJ_LEN, projections_supported};

/// Whitelisted (type-name fragment, method name) getter pairs. Matched
/// against `def_path_str` loosely (contains + ends_with) because the rendered
/// path varies with generics (`std::vec::Vec::<T, A>::len`); the MIR shape
/// check below is the actual safety net.
const PENETRABLE: &[(&str, &str)] = &[("NonNull", "as_ptr"), ("Vec", "as_ptr"), ("Vec", "len")];

/// The return expression of `def_id` if it is whitelisted and its body is a
/// simple forwarder. The expression is in the callee's local space
/// (`Local(n+1)` = n-th parameter) and rooted at a parameter.
pub(crate) fn return_expr_for<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: rustc_hir::def_id::DefId,
) -> Option<CNumExpr<'tcx>> {
    if !is_std_crate_def_id(tcx, def_id) {
        return None;
    }
    let path = tcx.def_path_str(def_id);
    if !PENETRABLE
        .iter()
        .any(|(ty_name, method)| path.contains(ty_name) && path.ends_with(method))
    {
        return None;
    }
    if !tcx.is_mir_available(def_id) {
        return None;
    }
    extract_simple_forward(tcx, tcx.optimized_mir(def_id))
}

/// Simple-forwarding shape: no calls, no branches, no memory writes besides
/// plain `dst = copy|move place` / pointer-cast assignments; `_0` resolves
/// (through single-assignment temps) to a place rooted at a parameter.
/// Semantics-free statements (storage markers, debug info, retag, deinit of
/// temps, etc.) are ignored.
fn extract_simple_forward<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<CNumExpr<'tcx>> {
    let mut assigns: FxHashMap<Local, Place<'tcx>> = FxHashMap::default();
    let mut written: rustc_hash::FxHashSet<Local> = rustc_hash::FxHashSet::default();
    for block in body.basic_blocks.iter() {
        for stmt in &block.statements {
            match &stmt.kind {
                // Semantics-free statements (no writes to memory we track).
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop
                | StatementKind::ConstEvalCounter
                | StatementKind::PlaceMention(..)
                | StatementKind::AscribeUserType(..)
                | StatementKind::FakeRead(..)
                | StatementKind::Coverage(..)
                | StatementKind::Intrinsic(..)
                | StatementKind::BackwardIncompatibleDropHint { .. } => {}
                StatementKind::Assign(assign) => {
                    let (dst, rval) = &**assign;
                    if !dst.projection.is_empty() {
                        return None;
                    }
                    // A local written twice is not a single-assignment
                    // forwarder, even if one write is unresolvable.
                    if !written.insert(dst.local) {
                        return None;
                    }
                    // Unsupported rvalue (e.g. a BinaryOp bound-check temp for
                    // `assume`): simply not recorded; `_0`'s resolution fails
                    // if it ever depends on this local.
                    if let Some(place) = cast_transparent_place(tcx, body, rval) {
                        assigns.insert(dst.local, place);
                    }
                }
                _ => return None,
            }
        }
        match &block.terminator().kind {
            TerminatorKind::Return | TerminatorKind::Goto { .. } => {}
            _ => return None,
        }
    }

    // Resolve _0 through temp chains: `_0 = _2.f` with `_2 = _1.g` resolves
    // to `_1.g.f`.
    let mut place = *assigns.get(&Local::ZERO)?;
    let mut seen = FxHashMap::default();
    while place.local != Local::ZERO && place.local.as_usize() > body.arg_count {
        if seen.insert(place.local, ()).is_some() {
            return None; // cycle
        }
        let base = assigns.get(&place.local)?;
        if base.projection.len() + place.projection.len() > MAX_PROJ_LEN {
            return None;
        }
        let elems: Vec<_> = base
            .projection
            .iter()
            .chain(place.projection.iter())
            .collect();
        place = Place {
            local: base.local,
            projection: tcx.mk_place_elems(&elems),
        };
    }
    if place.local == Local::ZERO || !projections_supported(&place) {
        return None;
    }
    Some(CNumExpr::Place(place))
}

/// The place a rvalue copies, accepting pointer casts transparently (a raw
/// pointer/reference cast preserves the address the contracts constrain);
/// integer casts change values and are rejected.
fn cast_transparent_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    rval: &Rvalue<'tcx>,
) -> Option<Place<'tcx>> {
    match rval {
        Rvalue::Use(op, ..) => op.place(),
        Rvalue::Cast(_, op, cast_ty) => {
            let place = op.place()?;
            let op_ty = place.ty(&body.local_decls, tcx).ty;
            if cast_ty.is_raw_ptr() || op_ty.is_raw_ptr() || op_ty.is_ref() {
                Some(place)
            } else {
                None
            }
        }
        _ => None,
    }
}
