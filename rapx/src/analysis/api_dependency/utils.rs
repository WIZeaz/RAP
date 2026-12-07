#![allow(warnings, unused)]
use super::fuzzable;
#[cfg(not(rapx_has_skip_norm_wip))]
use crate::compat::SkipNormWip;

#[cfg(not(rapx_ge_100))]
use rustc_hir::LangItem;
#[cfg(rapx_ge_100)]
use rustc_hir::attrs::lang_items::LangItem;
use rustc_hir::{
    Block, BlockCheckMode,
    def_id::DefId,
    intravisit::{self, Visitor, walk_block},
};
use rustc_middle::hir::nested_filter;
use rustc_middle::ty::{self, FnSig, GenericArgKind, GenericArgsRef, Ty, TyCtxt, TyKind};
use rustc_span::sym;

pub fn is_def_id_public(fn_def_id: impl Into<DefId>, tcx: TyCtxt<'_>) -> bool {
    let fn_def_id: DefId = fn_def_id.into();
    let local_id = fn_def_id.expect_local();
    rap_trace!(
        "vis: {:?} (path: {}) => {:?}",
        fn_def_id,
        tcx.def_path_str(fn_def_id),
        tcx.effective_visibilities(()).effective_vis(local_id)
    );

    tcx.effective_visibilities(()).is_directly_public(local_id)
        || tcx.effective_visibilities(()).is_exported(local_id)
}

pub fn is_fuzzable_ty<'tcx>(ty: Ty<'tcx>, tcx: TyCtxt<'tcx>) -> bool {
    rap_trace!("check fuzzable ty: {}.", ty);
    let is_fuzzable = fuzzable::is_fuzzable_ty(ty, tcx, 0);
    rap_trace!("is_fuzzable({}) = {}.", ty, is_fuzzable);
    is_fuzzable
}

pub fn is_fuzzable_api<'tcx>(fn_did: DefId, args: GenericArgsRef<'tcx>, tcx: TyCtxt<'tcx>) -> bool {
    let fn_sig = fn_sig_with_generic_args(fn_did, args, tcx);
    fn_sig
        .inputs()
        .iter()
        .copied()
        .all(|ty| is_fuzzable_ty(ty, tcx))
}

pub fn fn_sig_with_generic_args<'tcx>(
    fn_did: DefId,
    args: &[ty::GenericArg<'tcx>],
    tcx: TyCtxt<'tcx>,
) -> FnSig<'tcx> {
    let early_fn_sig = tcx.fn_sig(fn_did);
    let binder_fn_sig = early_fn_sig.instantiate(tcx, args);
    #[cfg(rapx_ge_99)]
    let binder_fn_sig = binder_fn_sig.skip_norm_wip();
    let result = tcx.liberate_late_bound_regions(fn_did, binder_fn_sig);
    result
}

pub fn fn_requires_monomorphization<'tcx>(fn_did: DefId, tcx: TyCtxt<'_>) -> bool {
    tcx.generics_of(fn_did).requires_monomorphization(tcx)
}

/// A safe `fn` whose body contains an unsafe block (nested bodies included).
pub fn is_safe_encap_fn(fn_did: DefId, tcx: TyCtxt<'_>) -> bool {
    if tcx.fn_sig(fn_did).skip_binder().safety().is_unsafe() {
        return false;
    }
    let Some(local_id) = fn_did.as_local() else {
        return false;
    };
    let Some(body) = tcx.hir_maybe_body_owned_by(local_id) else {
        return false;
    };

    struct UnsafeBlockFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        found: bool,
    }

    impl<'tcx> Visitor<'tcx> for UnsafeBlockFinder<'tcx> {
        type NestedFilter = nested_filter::OnlyBodies;

        fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
            self.tcx
        }

        fn visit_block(&mut self, block: &'tcx Block<'tcx>) {
            if matches!(block.rules, BlockCheckMode::UnsafeBlock(_)) {
                self.found = true;
            }
            walk_block(self, block);
        }
    }

    let mut finder = UnsafeBlockFinder { tcx, found: false };
    intravisit::walk_body(&mut finder, body);
    finder.found
}

pub fn is_ty_eq<'tcx>(ty1: Ty<'tcx>, ty2: Ty<'tcx>, tcx: TyCtxt<'tcx>) -> bool {
    let ty1 = tcx.erase_and_anonymize_regions(ty1);
    let ty2 = tcx.erase_and_anonymize_regions(ty2);
    return ty1 == ty2;
}

pub fn ty_complexity<'tcx>(ty: Ty<'tcx>) -> usize {
    match ty.kind() {
        // Reference, Array, Slice
        TyKind::Ref(_, inner_ty, _) | TyKind::Array(inner_ty, _) | TyKind::Slice(inner_ty) => {
            ty_complexity(*inner_ty) + 1
        }

        // Tuple
        TyKind::Tuple(tys) => tys.iter().fold(0, |ans, ty| ans.max(ty_complexity(ty))) + 1,

        // ADT
        TyKind::Adt(_, args) => {
            args.iter().fold(0, |ans, arg| {
                if let GenericArgKind::Type(ty) = arg.kind() {
                    ans.max(ty_complexity(ty))
                } else {
                    ans
                }
            }) + 1
        }

        // the depth of other primitive type default to 1
        _ => 1,
    }
}

pub fn is_ty_unstable<'tcx>(ty: Ty<'tcx>, tcx: TyCtxt<'tcx>) -> bool {
    ty == tcx.types.f16
}
