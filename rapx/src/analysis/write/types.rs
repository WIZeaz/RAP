//! Type queries in the root caller's environment. Walk aggregate layouts to
//! find reference slots or the mutable pointees reachable through them.
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_middle::mir::{Body, Place};
use rustc_middle::ty::{self, EarlyBinder, GenericArgsRef, Ty, TyCtxt, TypingEnv};
use rustc_span::sym;

use super::{AccessPath, Projection, WriteGaps, path::MAX_PATH};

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
                    let field = adt.variants().get(v)?.fields.get(i)?;
                    self.tcx
                        .try_normalize_erasing_regions(self.env, field.ty(self.tcx, args))
                        .ok()?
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

    pub fn slots(&self, ty: Ty<'tcx>, gaps: &mut WriteGaps) -> Vec<Vec<Projection>> {
        References::Slots.collect(self.tcx, self.env, ty, gaps)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum References {
    // Assignment copies the first reference in each field, not its pointee.
    Slots,
    // A callee can reach further mutable references through a mutable borrow.
    MutableTargets,
}

impl References {
    pub fn collect<'tcx>(
        self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        ty: Ty<'tcx>,
        gaps: &mut WriteGaps,
    ) -> Vec<Vec<Projection>> {
        let mut walk = Walk {
            tcx,
            env,
            mode: self,
            gaps,
            budget: 256,
            out: vec![],
        };
        walk.visit(ty, &mut vec![]);
        walk.out
    }
}

struct Walk<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    mode: References,
    gaps: &'a mut WriteGaps,
    budget: usize,
    out: Vec<Vec<Projection>>,
}

impl<'tcx> Walk<'_, 'tcx> {
    fn visit(&mut self, ty: Ty<'tcx>, path: &mut Vec<Projection>) {
        // Bound recursive reference chains and branching Vec<Node> layouts.
        if path.len() >= MAX_PATH || self.budget == 0 {
            self.gaps.truncated = true;
            return;
        }
        self.budget -= 1;
        match ty.kind() {
            ty::Ref(..) if self.mode == References::Slots => self.out.push(path.clone()),
            ty::Ref(_, inner, m) if m.is_mut() => {
                path.push(Projection::Deref);
                self.out.push(path.clone());
                self.visit(*inner, path);
                path.pop();
            }
            // Shared borrows do not expose mutable fields through safe references.
            ty::Ref(..) => {}
            ty::RawPtr(..) if self.mode == References::MutableTargets => {
                self.gaps.raw_pointer = true
            }
            ty::Tuple(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    path.push(Projection::Field(FieldIdx::from_usize(i)));
                    self.visit(t, path);
                    path.pop();
                }
            }
            ty::Array(t, _) | ty::Slice(t) => {
                path.push(Projection::IndexAny);
                self.visit(*t, path);
                path.pop();
            }
            ty::Adt(adt, args) if self.tcx.is_diagnostic_item(sym::Vec, adt.did()) => {
                path.push(Projection::IndexAny);
                self.visit(args.type_at(0), path);
                path.pop();
            }
            ty::Adt(adt, args) if !adt.is_union() && !ty.is_box() => {
                for (v, variant) in adt.variants().iter_enumerated() {
                    if adt.is_enum() {
                        path.push(Projection::Downcast(v));
                    }
                    for (i, f) in variant.fields.iter_enumerated() {
                        if self.budget == 0 {
                            self.gaps.truncated = true;
                            return;
                        }
                        // An associated type can become a reference after substitution.
                        let Ok(field) = self
                            .tcx
                            .try_normalize_erasing_regions(self.env, f.ty(self.tcx, args))
                        else {
                            self.gaps.unresolved_ref = true;
                            continue;
                        };
                        path.push(Projection::Field(i));
                        self.visit(field, path);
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
}
