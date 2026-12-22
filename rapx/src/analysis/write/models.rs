//! Leaf summaries are relative to the callee's input slots. The caller binds
//! all of them in the pre-call RefMap before invalidating any reference.
use rustc_abi::FieldIdx;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{Local, RETURN_PLACE},
    ty::{self, FnSig, Ty, TyCtxt, TypingEnv},
};
use rustc_span::sym;

use super::{AccessPath, Projection, QueryKey, Targets, WriteSummary, types::References};
#[cfg(not(rapx_has_skip_norm_wip))]
use crate::compat::SkipNormWip;
use crate::helpers::mir_utils::is_std_crate_def_id;

/// An explicit model takes precedence. For every other ordinary function,
/// availability of MIR determines whether we need a signature approximation.
pub(super) fn leaf<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    (id, args): QueryKey<'tcx>,
) -> Option<WriteSummary> {
    let has_mir = tcx.is_mir_available(id);
    if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn) {
        return (!has_mir).then(unknown);
    }
    let std = is_std_crate_def_id(tcx, id);
    let intrinsic = tcx.intrinsic(id).is_some();
    if has_mir && !std && !intrinsic {
        return None;
    }

    let sig = tcx.fn_sig(id);
    let sig = tcx
        .try_instantiate_and_normalize_erasing_regions(args, env, sig)
        .unwrap_or_else(|_| sig.instantiate(tcx, args).skip_norm_wip())
        .skip_binder();
    if std && let Some(summary) = standard_call(tcx, id, sig) {
        return Some(summary);
    }
    if !has_mir {
        let mut summary = unknown();
        for (i, &ty) in sig.inputs().iter().enumerate() {
            for projection in References::MutableTargets.collect(tcx, env, ty, &mut summary.gaps) {
                summary.may_write.insert(AccessPath {
                    local: Local::from_usize(i + 1),
                    projection,
                });
            }
        }
        return Some(summary);
    }
    // Intrinsic fallback bodies need not describe the operation performed.
    if intrinsic {
        let mut summary = unknown();
        summary.gaps.raw_pointer = sig.inputs().iter().any(|ty| ty.is_raw_ptr());
        return Some(summary);
    }
    None
}

fn standard_call<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, sig: FnSig<'tcx>) -> Option<WriteSummary> {
    let mut summary = WriteSummary::default();
    let arg_ty = |i: usize| sig.inputs().get(i).copied();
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
        return Some(summary);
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
            let ty::Adt(adt, _) = sig.output().kind() else {
                return None;
            };
            let Some((variant, _)) = adt
                .variants()
                .iter_enumerated()
                .find(|(_, v)| v.name == sym::Some)
            else {
                return None;
            };
            ret.projection = vec![
                Projection::Downcast(variant),
                Projection::Field(FieldIdx::ZERO),
            ];
            integer || sig.inputs().len() == 1
        }
        "len" | "is_empty" | "capacity" if vec || slice => return Some(summary),
        _ => return None,
    };
    let mut target = AccessPath::new(Local::from_usize(1));
    target.projection.push(Projection::Deref);
    if element {
        target.projection.push(Projection::IndexAny);
    }
    summary.ret_refs.insert(ret, Targets::one(target));
    Some(summary)
}

fn unknown() -> WriteSummary {
    let mut s = WriteSummary::default();
    s.gaps.unknown_callee = true;
    s
}
