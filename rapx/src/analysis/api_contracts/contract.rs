//! API-signature-view contract types, converted from `verify::contract::Property`.
//!
//! Places reuse `mir::Place` with the standard local-numbering convention:
//! `Local(0)` = return value, `Local(n+1)` = n-th parameter.
//! Each kind's argument shape is fixed inline in its enum variant.

use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hash::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Location, Place, PlaceElem};
use rustc_middle::ty::{Ty, TyCtxt};

use crate::analysis::mutation::summary::{canonical_depend, visit_leaves};
use crate::verify::contract::types::{
    ContractExpr, ContractOrigin, ContractPlace, ContractProjection, NumericBinOp, PlaceBase,
    Property, PropertyArg, PropertyKind, RelOp,
};

/// Which kind of address `AddrOf` denotes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum AddrKind {
    Shared,
    Mut,
    RawConst,
    RawMut,
}

/// Numeric/value expression: places, constants, size/align arithmetic, plus
/// `AddrOf` (address of a place), `Depend` (a value that cannot be expressed
/// precisely, described by the places it data-depends on), and opaque
/// `InternalLocal` placeholders. Place arguments and numeric exprs are one
/// tree so WP substitution is a single recursive traversal. Contract analysis
/// constructs everything except `AddrOf`/`Depend`; `AddrOf` enters a contract
/// through mutation-driven call-result transfer, while `Depend` stays
/// mutation-output-only.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CNumExpr<'tcx> {
    Place(Place<'tcx>),
    Const(u128),
    SizeOf(Ty<'tcx>),
    AlignOf(Ty<'tcx>),
    Len(Box<CNumExpr<'tcx>>),
    Binary {
        op: NumericBinOp,
        lhs: Box<CNumExpr<'tcx>>,
        rhs: Box<CNumExpr<'tcx>>,
    },
    AddrOf {
        place: Place<'tcx>,
        kind: AddrKind,
    },
    Depend(Vec<Place<'tcx>>),
    /// A value that cannot be expressed in the API signature: a non-arg/ret
    /// local, or a place invalidated by a write / unresolvable reduction.
    /// Opaque: never substituted, never counted as a signature place, and
    /// rendered as `?`. Contract analysis is the only producer; a contract
    /// containing it is a *partial* contract (not a checkable precondition).
    InternalLocal,
}

pub(crate) fn map_expr_types<'tcx>(
    expr: &CNumExpr<'tcx>,
    place: &impl Fn(Place<'tcx>) -> Place<'tcx>,
    ty: &impl Fn(Ty<'tcx>) -> Ty<'tcx>,
) -> CNumExpr<'tcx> {
    match expr {
        CNumExpr::Place(p) => CNumExpr::Place(place(*p)),
        CNumExpr::AddrOf { place: p, kind } => CNumExpr::AddrOf {
            place: place(*p),
            kind: *kind,
        },
        CNumExpr::Depend(ps) => CNumExpr::Depend(ps.iter().copied().map(place).collect()),
        CNumExpr::SizeOf(t) => CNumExpr::SizeOf(ty(*t)),
        CNumExpr::AlignOf(t) => CNumExpr::AlignOf(ty(*t)),
        CNumExpr::Len(x) => CNumExpr::Len(Box::new(map_expr_types(x, place, ty))),
        CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(map_expr_types(lhs, place, ty)),
            rhs: Box::new(map_expr_types(rhs, place, ty)),
        },
        _ => expr.clone(),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct CNumericPredicate<'tcx> {
    pub lhs: CNumExpr<'tcx>,
    pub op: RelOp,
    pub rhs: CNumExpr<'tcx>,
}

/// Supported safety-property kinds, with argument shapes fixed per variant.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ApiContractKind<'tcx> {
    NonNull {
        ptr: CNumExpr<'tcx>,
    },
    Allocated {
        ptr: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
        len: CNumExpr<'tcx>,
    },
    InBound {
        ptr: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
        len: CNumExpr<'tcx>,
    },
    Init {
        ptr: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
        len: CNumExpr<'tcx>,
    },
    Align {
        ptr: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
    },
    Typed {
        target: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
    },
    NonOverlap {
        left: CNumExpr<'tcx>,
        right: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
        count: CNumExpr<'tcx>,
    },
    NonOverlapIndices {
        indices: CNumExpr<'tcx>,
    },
    ValidString {
        target: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
        len: CNumExpr<'tcx>,
    },
    ValidCStr {
        target: CNumExpr<'tcx>,
        len: CNumExpr<'tcx>,
    },
    Unwrap {
        target: CNumExpr<'tcx>,
        variant: String,
    },
    /// `ValidNum(size_of(T)*len <= MAX)` => target=None;
    /// `ValidNum(place, [lo, hi])` => target=Some.
    ValidNum {
        target: Option<CNumExpr<'tcx>>,
        predicates: Vec<CNumericPredicate<'tcx>>,
    },
}

impl<'tcx> ApiContractKind<'tcx> {
    /// Visit every expression in this contract (target + predicates included).
    pub fn for_each_expr(&self, f: &mut dyn FnMut(&CNumExpr<'tcx>)) {
        match self {
            Self::NonNull { ptr } => f(ptr),
            Self::Allocated { ptr, len, .. }
            | Self::InBound { ptr, len, .. }
            | Self::Init { ptr, len, .. }
            | Self::ValidString {
                target: ptr, len, ..
            }
            | Self::ValidCStr { target: ptr, len } => {
                f(ptr);
                f(len);
            }
            Self::Align { ptr, .. } => f(ptr),
            Self::Typed { target, .. } | Self::Unwrap { target, .. } => f(target),
            Self::NonOverlap {
                left, right, count, ..
            } => {
                f(left);
                f(right);
                f(count);
            }
            Self::NonOverlapIndices { indices } => f(indices),
            Self::ValidNum { target, predicates } => {
                if let Some(t) = target {
                    f(t);
                }
                for p in predicates {
                    f(&p.lhs);
                    f(&p.rhs);
                }
            }
        }
    }

    /// Does this contract contain an `InternalLocal` (i.e. is it partial)?
    pub fn contains_internal_local(&self) -> bool {
        let mut found = false;
        self.for_each_expr(&mut |e| found |= expr_contains_internal_local(e));
        found
    }

    /// Does this contract constrain at least one signature place
    /// (`Local(0)` or a parameter)? Constants-only and all-`InternalLocal`
    /// contracts constrain nothing at the API boundary.
    pub fn has_signature_place(&self, arg_count: usize) -> bool {
        let mut found = false;
        self.for_each_expr(&mut |e| found |= expr_has_signature_place(e, arg_count));
        found
    }

    /// Map every expression (fe; None = drop the whole contract) and every
    /// type (ft) in this contract.
    pub fn map_exprs_tys(
        &self,
        fe: &mut dyn FnMut(&CNumExpr<'tcx>) -> Option<CNumExpr<'tcx>>,
        ft: &mut dyn FnMut(Ty<'tcx>) -> Ty<'tcx>,
    ) -> Option<ApiContractKind<'tcx>> {
        Some(match self {
            Self::NonNull { ptr } => Self::NonNull { ptr: fe(ptr)? },
            Self::Allocated { ptr, ty, len } => Self::Allocated {
                ptr: fe(ptr)?,
                ty: ft(*ty),
                len: fe(len)?,
            },
            Self::InBound { ptr, ty, len } => Self::InBound {
                ptr: fe(ptr)?,
                ty: ft(*ty),
                len: fe(len)?,
            },
            Self::Init { ptr, ty, len } => Self::Init {
                ptr: fe(ptr)?,
                ty: ft(*ty),
                len: fe(len)?,
            },
            Self::Align { ptr, ty } => Self::Align {
                ptr: fe(ptr)?,
                ty: ft(*ty),
            },
            Self::Typed { target, ty } => Self::Typed {
                target: fe(target)?,
                ty: ft(*ty),
            },
            Self::NonOverlap {
                left,
                right,
                ty,
                count,
            } => Self::NonOverlap {
                left: fe(left)?,
                right: fe(right)?,
                ty: ft(*ty),
                count: fe(count)?,
            },
            Self::NonOverlapIndices { indices } => Self::NonOverlapIndices {
                indices: fe(indices)?,
            },
            Self::ValidString { target, ty, len } => Self::ValidString {
                target: fe(target)?,
                ty: ft(*ty),
                len: fe(len)?,
            },
            Self::ValidCStr { target, len } => Self::ValidCStr {
                target: fe(target)?,
                len: fe(len)?,
            },
            Self::Unwrap { target, variant } => Self::Unwrap {
                target: fe(target)?,
                variant: variant.clone(),
            },
            Self::ValidNum { target, predicates } => Self::ValidNum {
                target: match target {
                    Some(t) => Some(fe(t)?),
                    None => None,
                },
                predicates: predicates
                    .iter()
                    .map(|p| {
                        Some(CNumericPredicate {
                            lhs: fe(&p.lhs)?,
                            op: p.op,
                            rhs: fe(&p.rhs)?,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            },
        })
    }
}

/// Display metadata from a compound-property expansion (own copy of
/// `ContractOrigin` so we can derive Eq/Hash).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct COrigin {
    pub name: String,
    pub args: Vec<String>,
    pub meaning: Option<String>,
}

/// Where a contract came from: `source` is the leaf (usually std) function;
/// `path[i] = (caller, callsite)` from the queried root down to `source`'s
/// direct caller.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Provenance {
    pub source: DefId,
    pub path: Vec<(DefId, Location)>,
}

/// One inferred contract, And-related to all others in an `ApiContracts`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ApiContract<'tcx> {
    pub kind: ApiContractKind<'tcx>,
    /// Every place that may affect this contract. During backward propagation
    /// these live in the current function frame; extraction keeps inputs only.
    pub depends: FxHashSet<Place<'tcx>>,
    pub origin: Option<COrigin>,
    pub provenance: Provenance,
}

impl<'tcx> ApiContract<'tcx> {
    pub(crate) fn depends(&self) -> impl Iterator<Item = Place<'tcx>> + '_ {
        self.depends.iter().copied()
    }
}

impl std::hash::Hash for ApiContract<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.kind, state);
        std::hash::Hash::hash(&self.origin, state);
        std::hash::Hash::hash(&self.provenance, state);
        std::hash::Hash::hash(&canonical_depend(self.depends.iter().copied()), state);
    }
}

/// Collect every place leaf in an expression, including opaque dependencies.
pub(crate) fn expr_dependencies<'tcx>(e: &CNumExpr<'tcx>) -> FxHashSet<Place<'tcx>> {
    let mut out = FxHashSet::default();
    visit_leaves(e, &mut |p| {
        out.insert(p);
    });
    out
}

pub(crate) fn kind_dependencies<'tcx>(kind: &ApiContractKind<'tcx>) -> FxHashSet<Place<'tcx>> {
    let mut out = FxHashSet::default();
    kind.for_each_expr(&mut |e| out.extend(expr_dependencies(e)));
    out
}

/// Why a result may be incomplete. Propagates up the call chain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, serde::Serialize)]
pub(crate) struct Incompleteness {
    pub recursion: bool,
    pub indirect_call: bool,
    pub unresolved_local: bool,
    pub unsupported_assign: bool,
    /// A contract needed a call's return-value relation that could not be
    /// expressed precisely (degraded to `InternalLocal`).
    pub unknown_return: bool,
    /// At least one output contract contains `InternalLocal` (partial).
    pub partial_contract: bool,
}

/// Contracts of one API instance: a flat, And-related set plus flags.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct ApiContracts<'tcx> {
    pub contracts: Vec<ApiContract<'tcx>>,
    pub flags: Incompleteness,
}

/// Does the expression contain an opaque `InternalLocal`?
pub(crate) fn expr_contains_internal_local(e: &CNumExpr<'_>) -> bool {
    match e {
        CNumExpr::InternalLocal => true,
        CNumExpr::Len(inner) => expr_contains_internal_local(inner),
        CNumExpr::Binary { lhs, rhs, .. } => {
            expr_contains_internal_local(lhs) || expr_contains_internal_local(rhs)
        }
        CNumExpr::Place(_)
        | CNumExpr::Const(_)
        | CNumExpr::SizeOf(_)
        | CNumExpr::AlignOf(_)
        | CNumExpr::AddrOf { .. }
        | CNumExpr::Depend(_) => false,
    }
}

/// Does the expression constrain a signature place (`local <= arg_count`,
/// i.e. `Local(0)`/parameters)? `InternalLocal` deliberately does not count.
pub(crate) fn expr_has_signature_place(e: &CNumExpr<'_>, arg_count: usize) -> bool {
    match e {
        CNumExpr::Place(p) => p.local.as_usize() <= arg_count,
        CNumExpr::AddrOf { place, .. } => place.local.as_usize() <= arg_count,
        CNumExpr::Len(inner) => expr_has_signature_place(inner, arg_count),
        CNumExpr::Binary { lhs, rhs, .. } => {
            expr_has_signature_place(lhs, arg_count) || expr_has_signature_place(rhs, arg_count)
        }
        CNumExpr::Const(_)
        | CNumExpr::SizeOf(_)
        | CNumExpr::AlignOf(_)
        | CNumExpr::Depend(_)
        | CNumExpr::InternalLocal => false,
    }
}

/// ContractPlace -> mir::Place. None = drop the whole contract silently:
/// `ForEach` (element quantification) is unsupported by design, and a `Field`
/// projection without its `Ty` cannot be built in MIR.
fn convert_place<'tcx>(tcx: TyCtxt<'tcx>, place: &ContractPlace<'tcx>) -> Option<Place<'tcx>> {
    let local = match place.base {
        PlaceBase::Arg(n) => Local::from_usize(n + 1),
        PlaceBase::Return => Local::from_usize(0),
        PlaceBase::Local(n) => Local::from_usize(n),
    };
    let mut elems: Vec<PlaceElem<'tcx>> = Vec::new();
    for proj in &place.projections {
        match proj {
            ContractProjection::Field {
                index,
                ty: Some(ty),
            } => elems.push(PlaceElem::Field(FieldIdx::from_usize(*index), *ty)),
            ContractProjection::Field { ty: None, .. } => return None,
            ContractProjection::Downcast { variant_index } => elems.push(PlaceElem::Downcast(
                None,
                VariantIdx::from_usize(*variant_index),
            )),
            ContractProjection::ForEach => return None,
        }
    }
    Some(Place {
        local,
        projection: tcx.mk_place_elems(&elems),
    })
}

/// None = unsupported expression variant (ConstParam / IndexAccess / Unary):
/// the whole contract is silently dropped.
fn convert_expr<'tcx>(tcx: TyCtxt<'tcx>, expr: &ContractExpr<'tcx>) -> Option<CNumExpr<'tcx>> {
    Some(match expr {
        ContractExpr::Place(p) => CNumExpr::Place(convert_place(tcx, p)?),
        ContractExpr::Const(n) => CNumExpr::Const(*n),
        ContractExpr::SizeOf(ty) => CNumExpr::SizeOf(*ty),
        ContractExpr::AlignOf(ty) => CNumExpr::AlignOf(*ty),
        ContractExpr::Len(inner) => CNumExpr::Len(Box::new(convert_expr(tcx, inner)?)),
        ContractExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(convert_expr(tcx, lhs)?),
            rhs: Box::new(convert_expr(tcx, rhs)?),
        },
        _ => return None,
    })
}

fn convert_predicates<'tcx>(
    tcx: TyCtxt<'tcx>,
    preds: &[crate::verify::contract::types::NumericPredicate<'tcx>],
) -> Option<Vec<CNumericPredicate<'tcx>>> {
    preds
        .iter()
        .map(|p| {
            Some(CNumericPredicate {
                lhs: convert_expr(tcx, &p.lhs)?,
                op: p.op,
                rhs: convert_expr(tcx, &p.rhs)?,
            })
        })
        .collect()
}

/// Match the atom's args against the fixed shape of its kind.
/// Shape mismatch (or any unsupported arg) drops the contract silently.
fn convert_atom<'tcx>(
    tcx: TyCtxt<'tcx>,
    atom: &crate::verify::contract::types::AtomProperty<'tcx>,
    source: DefId,
    inherited_origin: Option<&ContractOrigin>,
) -> Option<ApiContract<'tcx>> {
    use ApiContractKind as K;
    use PropertyArg as A;
    let args = &atom.args;
    let kind = match atom.kind {
        PropertyKind::NonNull => match args.as_slice() {
            [A::Expr(ptr)] => K::NonNull {
                ptr: convert_expr(tcx, ptr)?,
            },
            _ => return None,
        },
        PropertyKind::Allocated
        | PropertyKind::InBound
        | PropertyKind::Init
        | PropertyKind::ValidString => {
            let (ptr, ty, len) = match args.as_slice() {
                [A::Expr(ptr), A::Ty(ty), A::Expr(len)] => {
                    (convert_expr(tcx, ptr)?, *ty, convert_expr(tcx, len)?)
                }
                _ => return None,
            };
            match atom.kind {
                PropertyKind::Allocated => K::Allocated { ptr, ty, len },
                PropertyKind::InBound => K::InBound { ptr, ty, len },
                PropertyKind::ValidString => K::ValidString {
                    target: ptr,
                    ty,
                    len,
                },
                _ => K::Init { ptr, ty, len },
            }
        }
        PropertyKind::Align => match args.as_slice() {
            [A::Expr(ptr), A::Ty(ty)] => K::Align {
                ptr: convert_expr(tcx, ptr)?,
                ty: *ty,
            },
            _ => return None,
        },
        PropertyKind::Typed => match args.as_slice() {
            [A::Expr(target), A::Ty(ty)] => K::Typed {
                target: convert_expr(tcx, target)?,
                ty: *ty,
            },
            // A type-only target has no value dependency to propagate.
            _ => return None,
        },
        PropertyKind::NonOverlap => match args.as_slice() {
            [A::Expr(left), A::Expr(right), A::Ty(ty), A::Expr(count)] => K::NonOverlap {
                left: convert_expr(tcx, left)?,
                right: convert_expr(tcx, right)?,
                ty: *ty,
                count: convert_expr(tcx, count)?,
            },
            [A::Expr(indices)] => K::NonOverlapIndices {
                indices: convert_expr(tcx, indices)?,
            },
            _ => return None,
        },
        PropertyKind::ValidCStr => match args.as_slice() {
            [A::Expr(target), A::Expr(len)] => K::ValidCStr {
                target: convert_expr(tcx, target)?,
                len: convert_expr(tcx, len)?,
            },
            _ => return None,
        },
        PropertyKind::Unwrap => match args.as_slice() {
            [A::Expr(target), A::Ident(variant)] => K::Unwrap {
                target: convert_expr(tcx, target)?,
                variant: variant.clone(),
            },
            _ => return None,
        },
        PropertyKind::ValidNum => match args.as_slice() {
            [A::Predicates(ps)] => K::ValidNum {
                target: None,
                predicates: convert_predicates(tcx, ps)?,
            },
            [A::Expr(target), A::Predicates(ps)] => K::ValidNum {
                target: Some(convert_expr(tcx, target)?),
                predicates: convert_predicates(tcx, ps)?,
            },
            _ => return None,
        },
        _ => return None, // unsupported kind: silently dropped
    };
    let depends = kind_dependencies(&kind);
    Some(ApiContract {
        kind,
        depends,
        origin: inherited_origin.or(atom.origin.as_ref()).map(|o| COrigin {
            name: o.name.clone(),
            args: o.args.clone(),
            meaning: o.meaning.clone(),
        }),
        provenance: Provenance {
            source,
            path: Vec::new(),
        },
    })
}

/// Convert one `Property` into zero or more candidate `ApiContract`s.
/// Both `And` and `Or` flatten into an over-approximated candidate set; boolean
/// semantics are not preserved. Unsupported kinds/shapes and `for_each` properties
/// are silently dropped without affecting their sibling branches.
pub(crate) fn contracts_from_property<'tcx>(
    tcx: TyCtxt<'tcx>,
    prop: &Property<'tcx>,
    source: DefId,
) -> Vec<ApiContract<'tcx>> {
    fn collect<'tcx>(
        tcx: TyCtxt<'tcx>,
        prop: &Property<'tcx>,
        source: DefId,
        inherited_origin: Option<&ContractOrigin>,
        out: &mut Vec<ApiContract<'tcx>>,
    ) {
        // The outermost compound describes the whole expansion, so its origin
        // takes precedence over origins on nested compounds and leaves.
        let origin = inherited_origin.or_else(|| prop.origin());
        let children = match prop {
            Property::And(and) => &and.conjuncts,
            Property::Or(or) => &or.disjuncts,
            Property::Atom(atom) => {
                if atom.for_each.is_none() {
                    out.extend(convert_atom(tcx, atom, source, origin));
                }
                return;
            }
        };
        for child in children {
            collect(tcx, child, source, origin, out);
        }
    }

    let mut out = Vec::new();
    collect(tcx, prop, source, None, &mut out);
    out
}

/// Render a place, resolving field projections to field *names* by walking
/// the base type along the projection chain (params/locals types come from
/// `body.local_decls`). Falls back to the numeric index for tuples, enums
/// without a preceding `Downcast`, or any type we cannot resolve.
pub(crate) fn render_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
    place: &Place<'tcx>,
    param_names: &[String],
) -> String {
    use rustc_middle::ty::TyKind;
    let idx = place.local.as_usize();
    let mut s = if idx == 0 {
        "ret".to_string()
    } else {
        param_names
            .get(idx - 1)
            .cloned()
            .unwrap_or_else(|| format!("arg{}", idx - 1))
    };
    let mut ty = body.local_decls[place.local].ty;
    // Variant selected by a preceding Downcast (for enum field lookup).
    let mut variant: Option<rustc_abi::VariantIdx> = None;
    for elem in place.projection.iter() {
        match elem {
            PlaceElem::Field(i, field_ty) => {
                let base = ty.peel_refs();
                let name = if let TyKind::Adt(adt, _) = base.kind() {
                    let v = match (variant, adt.is_enum()) {
                        (Some(v), _) => Some(v),
                        (None, false) => Some(rustc_abi::VariantIdx::ZERO),
                        (None, true) => None,
                    };
                    v.and_then(|v| {
                        adt.variant(v)
                            .fields
                            .get(rustc_abi::FieldIdx::from_usize(i.as_usize()))
                    })
                    .map(|f| f.name.to_string())
                } else {
                    None
                };
                match name {
                    Some(n) => s.push_str(&format!(".{n}")),
                    None => s.push_str(&format!(".{}", i.as_usize())),
                }
                variant = None;
                ty = field_ty;
            }
            PlaceElem::Deref => {
                s = format!("*({s})");
                ty = ty.builtin_deref(true).unwrap_or(ty);
            }
            PlaceElem::Downcast(_, v) => {
                variant = Some(v);
                s.push_str(&format!(" as variant#{}", v.as_usize()));
            }
            _ => s.push_str(".?"),
        }
    }
    let _ = tcx;
    s
}

pub(crate) fn render_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
    expr: &CNumExpr<'tcx>,
    param_names: &[String],
) -> String {
    match expr {
        CNumExpr::Place(p) => render_place(tcx, body, p, param_names),
        CNumExpr::Const(n) => n.to_string(),
        CNumExpr::SizeOf(t) => format!("size_of({t})"),
        CNumExpr::AlignOf(t) => format!("align_of({t})"),
        CNumExpr::Len(inner) => format!("len({})", render_expr(tcx, body, inner, param_names)),
        CNumExpr::Binary { op, lhs, rhs } => format!(
            "{} {:?} {}",
            render_expr(tcx, body, lhs, param_names),
            op,
            render_expr(tcx, body, rhs, param_names)
        ),
        CNumExpr::AddrOf { place, kind } => {
            let p = render_place(tcx, body, place, param_names);
            match kind {
                AddrKind::Shared => format!("&{p}"),
                AddrKind::Mut => format!("&mut {p}"),
                AddrKind::RawConst => format!("&raw const {p}"),
                AddrKind::RawMut => format!("&raw mut {p}"),
            }
        }
        CNumExpr::Depend(places) => {
            let parts: Vec<String> = places
                .iter()
                .map(|p| render_place(tcx, body, p, param_names))
                .collect();
            format!("Depend([{}])", parts.join(", "))
        }
        CNumExpr::InternalLocal => "?".to_string(),
    }
}

/// `Kind(arg0, arg1, ...)`; ValidNum renders its predicates.
pub(crate) fn render_contract<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
    c: &ApiContract<'tcx>,
    param_names: &[String],
) -> String {
    use ApiContractKind as K;
    match &c.kind {
        K::NonNull { ptr } => format!("NonNull({})", render_expr(tcx, body, ptr, param_names)),
        K::Allocated { ptr, ty, len } => format!(
            "Allocated({}, {}, {})",
            render_expr(tcx, body, ptr, param_names),
            ty,
            render_expr(tcx, body, len, param_names)
        ),
        K::InBound { ptr, ty, len } => format!(
            "InBound({}, {}, {})",
            render_expr(tcx, body, ptr, param_names),
            ty,
            render_expr(tcx, body, len, param_names)
        ),
        K::Init { ptr, ty, len } => format!(
            "Init({}, {}, {})",
            render_expr(tcx, body, ptr, param_names),
            ty,
            render_expr(tcx, body, len, param_names)
        ),
        K::Align { ptr, ty } => format!(
            "Align({}, {})",
            render_expr(tcx, body, ptr, param_names),
            ty
        ),
        K::Typed { target, ty } => {
            format!(
                "Typed({}, {ty})",
                render_expr(tcx, body, target, param_names)
            )
        }
        K::NonOverlap {
            left,
            right,
            ty,
            count,
        } => format!(
            "NonOverlap({}, {}, {}, {})",
            render_expr(tcx, body, left, param_names),
            render_expr(tcx, body, right, param_names),
            ty,
            render_expr(tcx, body, count, param_names)
        ),
        K::NonOverlapIndices { indices } => {
            format!(
                "NonOverlap({})",
                render_expr(tcx, body, indices, param_names)
            )
        }
        K::ValidString { target, ty, len } => format!(
            "ValidString({}, {ty}, {})",
            render_expr(tcx, body, target, param_names),
            render_expr(tcx, body, len, param_names)
        ),
        K::ValidCStr { target, len } => format!(
            "ValidCStr({}, {})",
            render_expr(tcx, body, target, param_names),
            render_expr(tcx, body, len, param_names)
        ),
        K::Unwrap { target, variant } => {
            format!(
                "Unwrap({}, {variant})",
                render_expr(tcx, body, target, param_names)
            )
        }
        K::ValidNum { target, predicates } => {
            let preds = predicates
                .iter()
                .map(|p| {
                    format!(
                        "{} {:?} {}",
                        render_expr(tcx, body, &p.lhs, param_names),
                        p.op,
                        render_expr(tcx, body, &p.rhs, param_names)
                    )
                })
                .collect::<Vec<_>>()
                .join(" && ");
            match target {
                Some(t) => format!(
                    "ValidNum({}, {})",
                    render_expr(tcx, body, t, param_names),
                    preds
                ),
                None => format!("ValidNum({preds})"),
            }
        }
    }
}

pub(crate) fn render_provenance(tcx: TyCtxt<'_>, prov: &Provenance) -> String {
    let mut parts: Vec<String> = prov
        .path
        .iter()
        .map(|(caller, loc)| format!("{}@bb{}", tcx.def_path_str(*caller), loc.block.as_usize()))
        .collect();
    parts.push(tcx.def_path_str(prov.source));
    parts.join(" -> ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_driver::{Callbacks, Compilation};
    use rustc_hir::def_id::LOCAL_CRATE;
    use rustc_interface::{Config, interface::Compiler};
    use rustc_session::config::Input;
    use rustc_span::FileName;

    #[test]
    fn contract_typed_skips_type_targets_before_signature_filtering() {
        struct Check;
        impl Callbacks for Check {
            fn config(&mut self, config: &mut Config) {
                let input = "#![feature(no_core)] #![no_core]";
                config.input = Input::Str {
                    name: FileName::anon_source_code(input),
                    input: input.into(),
                };
            }

            fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
                use PropertyArg::{Expr, Ident, Ty};
                let ty = Ty(tcx.types.u8);
                let src = Expr(ContractExpr::Place(ContractPlace {
                    base: PlaceBase::Arg(0),
                    projections: vec![],
                }));
                let typed =
                    |target| Property::new_atom(PropertyKind::Typed, vec![target, ty.clone()]);
                let init = Property::new_atom(
                    PropertyKind::Init,
                    vec![src.clone(), ty.clone(), Expr(ContractExpr::Const(1))],
                );
                let property = Property::new_and(vec![
                    typed(Ident("T".into())),
                    typed(src),
                    typed(ty.clone()),
                    init,
                ]);
                let candidates = contracts_from_property(tcx, &property, LOCAL_CRATE.as_def_id());
                assert_eq!(candidates.len(), 2);
                assert!(matches!(candidates[0].kind, ApiContractKind::Typed { .. }));
                assert!(matches!(candidates[1].kind, ApiContractKind::Init { .. }));
                Compilation::Stop
            }
        }
        // A file name lets `config` replace the input before rustc reads it.
        rustc_driver::run_compiler(
            &[
                "rustc".into(),
                "--crate-type=lib".into(),
                "contract_test.rs".into(),
            ],
            &mut Check,
        );
    }
}
