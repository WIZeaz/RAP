//! Type queries in the root caller's environment. Only enumerate fields of
//! values being copied or overwritten, stopping at the first reference.
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_middle::mir::{Body, Place};
use rustc_middle::ty::{self, EarlyBinder, GenericArgsRef, Ty, TyCtxt, TypingEnv};
use rustc_span::sym;

use super::{AccessPath, Projection, WriteGaps, path::MAX_PATH};
use crate::helpers::mir_utils::field_ty;

#[derive(Clone, Copy)]
pub(super) struct Frame<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub body: &'tcx Body<'tcx>,
    pub args: GenericArgsRef<'tcx>,
    pub env: TypingEnv<'tcx>,
}

impl<'tcx> Frame<'tcx> {
    pub fn try_ty(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        self.tcx
            .try_instantiate_and_normalize_erasing_regions(
                self.args,
                self.env,
                EarlyBinder::bind(self.tcx, ty),
            )
            .ok()
    }

    pub fn ty(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        self.try_ty(ty).unwrap_or(ty)
    }

    pub fn place_ty(&self, p: Place<'tcx>) -> Ty<'tcx> {
        self.ty(p.ty(&self.body.local_decls, self.tcx).ty)
    }

    pub fn path_ty(&self, path: &AccessPath) -> Option<Ty<'tcx>> {
        let mut ty = self.ty(self.body.local_decls[path.local].ty);
        let mut variant = None;
        for p in &path.projection {
            ty = match (*p, ty.kind()) {
                (Projection::Deref, ty::Ref(_, inner, _)) => *inner,
                (Projection::Downcast(v), _) => {
                    variant = Some(v);
                    continue;
                }
                (Projection::Field(i), ty::Adt(adt, args)) => {
                    let v = variant.take().unwrap_or(VariantIdx::ZERO);
                    field_ty(self.tcx, adt.variants().get(v)?.fields.get(i)?, args)
                }
                (Projection::Field(i), ty::Tuple(ts)) => *ts.get(i.as_usize())?,
                (Projection::IndexAny, ty::Array(t, _) | ty::Slice(t)) => *t,
                (Projection::IndexAny, ty::Adt(adt, args))
                    if self.tcx.is_diagnostic_item(sym::Vec, adt.did()) =>
                {
                    args.type_at(0)
                }
                _ => return None,
            }
        }
        Some(ty)
    }
}

pub(super) fn slots<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    gaps: &mut WriteGaps,
) -> Vec<Vec<Projection>> {
    let mut out = Vec::new();
    // Bound work even for branching, recursive Vec<Node> layouts with no
    // reference fields at all.
    let mut budget = 256;
    walk(tcx, ty, &mut vec![], &mut out, gaps, &mut budget);
    out
}

fn walk<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    path: &mut Vec<Projection>,
    out: &mut Vec<Vec<Projection>>,
    gaps: &mut WriteGaps,
    budget: &mut usize,
) {
    if path.len() >= MAX_PATH || *budget == 0 {
        gaps.truncated = true;
        return;
    }
    *budget -= 1;
    match ty.kind() {
        ty::Ref(..) => out.push(path.clone()),
        ty::Tuple(ts) => {
            for (i, t) in ts.iter().enumerate() {
                path.push(Projection::Field(FieldIdx::from_usize(i)));
                walk(tcx, t, path, out, gaps, budget);
                path.pop();
            }
        }
        ty::Array(t, _) | ty::Slice(t) => {
            path.push(Projection::IndexAny);
            walk(tcx, *t, path, out, gaps, budget);
            path.pop();
        }
        ty::Adt(adt, args) if tcx.is_diagnostic_item(sym::Vec, adt.did()) => {
            path.push(Projection::IndexAny);
            walk(tcx, args.type_at(0), path, out, gaps, budget);
            path.pop();
        }
        ty::Adt(adt, args) if !adt.is_union() && !ty.is_box() => {
            for (v, variant) in adt.variants().iter_enumerated() {
                if adt.is_enum() {
                    path.push(Projection::Downcast(v));
                }
                for (i, f) in variant.fields.iter_enumerated() {
                    path.push(Projection::Field(i));
                    walk(tcx, field_ty(tcx, f, args), path, out, gaps, budget);
                    path.pop();
                }
                if adt.is_enum() {
                    path.pop();
                }
            }
        }
        _ => {}
    }
}
