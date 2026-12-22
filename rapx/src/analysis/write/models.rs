//! Leaf summaries for standard container views. Resolve the actual impl first:
//! a user-defined IndexMut or DerefMut may have its own writes.
use rustc_abi::FieldIdx;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Local, Operand, Place, RETURN_PLACE},
    ty::{self, Ty},
};
use rustc_span::sym;

use super::{AccessPath, Projection, Targets, WriteSummary, types::Frame};
use crate::compat::Spanned;

pub(super) fn standard_call<'tcx>(
    frame: Frame<'tcx>,
    id: DefId,
    args: &[Spanned<Operand<'tcx>>],
    dest: Place<'tcx>,
) -> WriteSummary {
    let tcx = frame.tcx;
    let mut summary = WriteSummary::default();
    let arg_ty = |i: usize| {
        args.get(i)
            .map(|a| frame.ty(a.node.ty(&frame.body.local_decls, tcx)))
    };
    let receiver = arg_ty(0).map(Ty::peel_refs);
    let name = tcx.item_name(id);
    let path = tcx.def_path_str(id);
    let receiver_item = receiver
        .and_then(|t| t.ty_adt_def())
        .and_then(|adt| tcx.get_diagnostic_name(adt.did()));
    // The printed path can use a re-export such as std::sync::Mutex.
    if matches!(
        receiver_item,
        Some(
            sym::Mutex
                | sym::MutexGuard
                | sym::RwLock
                | sym::RwLockReadGuard
                | sym::RwLockWriteGuard
                | sym::Cell
                | sym::RefCell
        )
    ) || path.contains("::cell::")
        || path.contains("::sync::atomic::")
        || path.contains("::sync::poison::")
        || path.contains("::sync::nonpoison::")
    {
        summary.gaps.interior_mutability = true;
        return summary;
    }
    let vec = receiver_item == Some(sym::Vec);
    let slice = matches!(
        receiver.map(|t| t.kind()),
        Some(ty::Slice(_) | ty::Array(..))
    );
    let integer = arg_ty(1).is_some_and(|t| t.is_usize());
    let mut ret = AccessPath::new(RETURN_PLACE);
    let element = match name.as_str() {
        "index_mut" | "index" if vec || slice => integer,
        "as_mut_slice" | "as_slice" | "deref_mut" | "deref" if vec => false,
        "get_mut" | "get" | "first_mut" | "last_mut" if slice => {
            let ty::Adt(adt, _) = frame.place_ty(dest).kind() else {
                return unknown();
            };
            let Some((variant, _)) = adt
                .variants()
                .iter_enumerated()
                .find(|(_, v)| v.name == sym::Some)
            else {
                return unknown();
            };
            ret.projection = vec![
                Projection::Downcast(variant),
                Projection::Field(FieldIdx::ZERO),
            ];
            integer || args.len() == 1
        }
        "len" | "is_empty" | "capacity" if vec || slice => return summary,
        _ => {
            let mut s = unknown();
            s.gaps.raw_pointer = receiver.is_some_and(|t| t.is_raw_ptr());
            return s;
        }
    };
    let mut target = AccessPath::new(Local::from_usize(1));
    target.projection.push(Projection::Deref);
    if element {
        target.projection.push(Projection::IndexAny);
    }
    summary.ret_refs.insert(ret, Targets::one(target));
    summary
}

pub(super) fn unknown() -> WriteSummary {
    let mut s = WriteSummary::default();
    s.gaps.unknown_callee = true;
    s
}
