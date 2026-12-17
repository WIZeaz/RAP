//! Symbolic values shared by contracts and mutation. Exact locations retain
//! their native MIR identity for the store and for signature consumers.
use rustc_hash::FxHashSet;
use rustc_middle::mir::{self, BinOp, BorrowKind, CastKind, Place, PlaceElem, RawPtrKind, UnOp};
use rustc_middle::ty::{EarlyBinder, GenericArgsRef, Ty, TyCtxt, TypingEnv};
use std::hash::{Hash, Hasher};

use crate::verify::contract::types::NumericBinOp;

pub(crate) const MAX_PROJ_LEN: usize = 8;
pub(crate) const MAX_EXPR_DEPTH: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Op {
    Mir(BinOp),
    Min,
    Max,
}

impl From<NumericBinOp> for Op {
    fn from(op: NumericBinOp) -> Self {
        use NumericBinOp as N;
        Self::Mir(match op {
            N::Add => BinOp::Add,
            N::Sub => BinOp::Sub,
            N::Mul => BinOp::Mul,
            N::Div => BinOp::Div,
            N::Rem => BinOp::Rem,
            N::BitXor => BinOp::BitXor,
            N::BitAnd => BinOp::BitAnd,
            N::BitOr => BinOp::BitOr,
            N::Shl => BinOp::Shl,
            N::Shr => BinOp::Shr,
            N::Min => return Self::Min,
            N::Max => return Self::Max,
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Dependencies<'tcx>(FxHashSet<Place<'tcx>>);

impl Hash for Dependencies<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // MIR places are not Ord. Equality is structural, independent of presentation order.
        let mut hashes: Vec<_> = self
            .0
            .iter()
            .map(|p| {
                let mut h = rustc_hash::FxHasher::default();
                p.hash(&mut h);
                h.finish()
            })
            .collect();
        hashes.sort_unstable();
        hashes.hash(state);
    }
}

impl<'tcx> Dependencies<'tcx> {
    pub(crate) fn iter(&self) -> impl Iterator<Item = Place<'tcx>> + '_ {
        self.0.iter().copied()
    }
}

pub(crate) fn canonical_depend<'tcx>(
    places: impl IntoIterator<Item = Place<'tcx>>,
) -> Vec<Place<'tcx>> {
    let mut out: Vec<_> = FxHashSet::from_iter(places).into_iter().collect();
    out.sort_by_cached_key(|p| (p.local.as_usize(), format!("{:?}", p.projection)));
    out
}

fn supported(e: PlaceElem<'_>) -> bool {
    matches!(
        e,
        PlaceElem::Deref | PlaceElem::Field(..) | PlaceElem::Downcast(..)
    )
}

pub(crate) fn projections_supported(place: &Place<'_>) -> bool {
    place.projection.len() <= MAX_PROJ_LEN && place.projection.iter().all(supported)
}

pub(crate) fn insert_place_dependency<'tcx>(
    tcx: TyCtxt<'tcx>,
    place: &Place<'tcx>,
    out: &mut FxHashSet<Place<'tcx>>,
) {
    let len = place
        .projection
        .iter()
        .take(MAX_PROJ_LEN)
        .take_while(|e| supported(*e))
        .count();
    out.insert(Place {
        local: place.local,
        projection: tcx.mk_place_elems(&place.projection[..len]),
    });
    for e in &place.projection[len..] {
        if let PlaceElem::Index(i) = e {
            out.insert(Place::from(*i));
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum PlaceBase<'tcx> {
    Mir(Place<'tcx>),
    // `x = y` changes the observed contents of &x, not the identity of its slot.
    Observed(Place<'tcx>, Box<Dependencies<'tcx>>),
    // Only when the pointer expression cannot be represented by a native place.
    Deref {
        ptr: Box<Expr<'tcx>>,
        tail: Vec<PlaceElem<'tcx>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct PlaceExpr<'tcx>(PlaceBase<'tcx>);

impl<'tcx> PlaceExpr<'tcx> {
    #[cfg(test)]
    pub(crate) fn local(local: mir::Local) -> Self {
        Self(PlaceBase::Mir(Place::from(local)))
    }

    pub(crate) fn mir(&self) -> Option<Place<'tcx>> {
        match self.0 {
            PlaceBase::Mir(p) | PlaceBase::Observed(p, _) => Some(p),
            PlaceBase::Deref { .. } => None,
        }
    }

    fn symbolic_base(&self) -> Option<&Expr<'tcx>> {
        match &self.0 {
            PlaceBase::Deref { ptr, .. } => Some(ptr),
            PlaceBase::Mir(_) | PlaceBase::Observed(..) => None,
        }
    }

    fn tail(&self) -> &[PlaceElem<'tcx>] {
        match &self.0 {
            PlaceBase::Deref { tail, .. } => tail,
            PlaceBase::Mir(p) | PlaceBase::Observed(p, _) => p.projection,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Expr<'tcx> {
    Read(PlaceExpr<'tcx>),
    Ref(BorrowKind, PlaceExpr<'tcx>),
    RawPtr(RawPtrKind, PlaceExpr<'tcx>),
    Const(mir::Const<'tcx>),
    Literal(u128),
    SizeOf(Ty<'tcx>),
    AlignOf(Ty<'tcx>),
    Len(Box<Self>),
    Cast(CastKind, Box<Self>, Ty<'tcx>),
    Unary(UnOp, Box<Self>),
    Binary {
        op: Op,
        lhs: Box<Self>,
        rhs: Box<Self>,
    },
    Unknown(Dependencies<'tcx>),
}

impl<'tcx> Expr<'tcx> {
    pub(crate) fn unknown(places: impl IntoIterator<Item = Place<'tcx>>) -> Self {
        Self::Unknown(Dependencies(places.into_iter().collect()))
    }

    pub(crate) fn at(
        tcx: TyCtxt<'tcx>,
        p: Place<'tcx>,
        access: impl FnOnce(PlaceExpr<'tcx>) -> Self,
    ) -> Self {
        if !projections_supported(&p) {
            let mut deps = FxHashSet::default();
            insert_place_dependency(tcx, &p, &mut deps);
            return Self::unknown(deps);
        }
        access(PlaceExpr(PlaceBase::Mir(p)))
    }

    pub(crate) fn read(tcx: TyCtxt<'tcx>, p: Place<'tcx>) -> Self {
        Self::at(tcx, p, Self::Read)
    }

    pub(crate) fn place(&self) -> Option<&PlaceExpr<'tcx>> {
        match self {
            Self::Read(p) | Self::Ref(_, p) | Self::RawPtr(_, p) => Some(p),
            _ => None,
        }
    }

    pub(crate) fn mir_place(&self) -> Option<Place<'tcx>> {
        self.place()?.mir()
    }

    pub(crate) fn address(&self) -> Option<Place<'tcx>> {
        match self {
            Self::Ref(_, p) | Self::RawPtr(_, p) => p.mir(),
            _ => None,
        }
    }

    // Without a dereference, a native place names storage in this frame; `_0` remains reportable.
    pub(crate) fn is_stack_slot_address(&self) -> bool {
        self.address().is_some_and(|p| {
            p.local != mir::Local::ZERO && !p.projection.contains(&PlaceElem::Deref)
        })
    }

    pub(crate) fn with_place(&self, p: PlaceExpr<'tcx>) -> Self {
        match self {
            Self::Read(_) => Self::Read(p),
            Self::Ref(k, _) => Self::Ref(*k, p),
            Self::RawPtr(k, _) => Self::RawPtr(*k, p),
            _ => unreachable!("not a place access"),
        }
    }

    pub(super) fn hidden(&self) -> Option<&Dependencies<'tcx>> {
        match self {
            Self::Unknown(ps) => Some(ps),
            _ => match &self.place()?.0 {
                PlaceBase::Observed(_, ps) => Some(ps),
                _ => None,
            },
        }
    }

    pub(super) fn with_observation(&self, deps: FxHashSet<Place<'tcx>>) -> Self {
        let Some(p) = self.address() else {
            debug_assert!(matches!(self, Self::Unknown(_)));
            return Self::Unknown(Dependencies(deps));
        };
        self.with_place(PlaceExpr(if deps.len() == 1 && deps.contains(&p) {
            PlaceBase::Mir(p)
        } else {
            PlaceBase::Observed(p, Box::new(Dependencies(deps)))
        }))
    }

    pub(crate) fn is_fixed_address(&self) -> bool {
        match self {
            Self::Const(c) => matches!(c.try_to_scalar(), Some(mir::interpret::Scalar::Ptr(..))),
            Self::Cast(_, inner, ty) => ty.is_raw_ptr() && matches!(**inner, Self::Const(_)),
            _ => false,
        }
    }

    pub(crate) fn integer(&self) -> Option<u128> {
        match self {
            Self::Literal(n) => Some(*n),
            Self::Const(c) => c.try_to_scalar_int().map(|v| v.to_bits(v.size())),
            _ => None,
        }
    }

    // Project a value, not the slot containing that value. Rebuild native paths
    // whenever possible so a symbolic dereference cannot create a second key.
    pub(crate) fn project(&self, tcx: TyCtxt<'tcx>, suffix: &[PlaceElem<'tcx>]) -> Option<Self> {
        if suffix.is_empty() {
            return Some(self.clone());
        }
        if !suffix.iter().copied().all(supported) {
            return None;
        }
        let (mut value, rest) = match self {
            Self::Ref(_, p) | Self::RawPtr(_, p) => (
                Self::Read(p.clone()),
                suffix.strip_prefix(&[PlaceElem::Deref])?,
            ),
            Self::Unknown(_) => return Some(self.clone()),
            _ => (self.clone(), suffix),
        };
        if let Some(p) = value.mir_place() {
            if p.projection.len() + rest.len() > MAX_PROJ_LEN {
                return None;
            }
            return Some(Self::read(tcx, p.project_deeper(rest, tcx)));
        }
        if rest.len() > MAX_PROJ_LEN {
            return None;
        }
        // Symbolic projections do not have a MIR local declaration to validate them.
        let mut ty = value.fold(
            &mut |leaf| match leaf {
                Self::Const(c) => Some(c.ty()),
                _ => None,
            },
            &|e, child_ty| match e {
                Self::Cast(_, _, ty) => Some(*ty),
                Self::Read(p) => match p.tail().last() {
                    Some(PlaceElem::Field(_, ty)) => Some(*ty),
                    None => child_ty?.builtin_deref(true),
                    _ => None,
                },
                _ => None,
            },
            &|_, _, _| None,
        );
        for &elem in rest {
            if elem == PlaceElem::Deref {
                ty = Some(ty?.builtin_deref(true)?);
                value = Self::Read(PlaceExpr(PlaceBase::Deref {
                    ptr: Box::new(value),
                    tail: vec![],
                }));
            } else {
                let Self::Read(PlaceExpr(PlaceBase::Deref { tail, .. })) = &mut value else {
                    return None;
                };
                tail.push(elem);
                ty = match elem {
                    PlaceElem::Field(_, t) => Some(t),
                    _ => None,
                };
            }
        }
        value.within_limits().then_some(value)
    }

    pub(crate) fn fold<R>(
        &self,
        leaf: &mut impl FnMut(&Self) -> R,
        unary: &impl Fn(&Self, R) -> R,
        binary: &impl Fn(Op, R, R) -> R,
    ) -> R {
        let child = match self {
            Self::Len(x) | Self::Cast(_, x, _) | Self::Unary(_, x) => Some(&**x),
            Self::Binary { op, lhs, rhs } => {
                return binary(
                    *op,
                    lhs.fold(leaf, unary, binary),
                    rhs.fold(leaf, unary, binary),
                );
            }
            Self::Read(p) | Self::Ref(_, p) | Self::RawPtr(_, p) => p.symbolic_base(),
            _ => None,
        };
        match child {
            Some(x) => unary(self, x.fold(leaf, unary, binary)),
            None => leaf(self),
        }
    }

    pub(crate) fn for_each_leaf(&self, f: &mut impl FnMut(&Self)) {
        self.fold(f, &|_, _| (), &|_, _, _| ());
    }

    pub(crate) fn visit_places(&self, mut f: impl FnMut(Place<'tcx>)) {
        self.for_each_leaf(&mut |e| {
            if let Some(ps) = e.hidden() {
                ps.iter().for_each(&mut f);
            } else if let Some(p) = e.mir_place() {
                f(p);
            }
        });
    }

    pub(crate) fn deps(&self) -> FxHashSet<Place<'tcx>> {
        let mut out = FxHashSet::default();
        self.visit_places(|p| {
            out.insert(p);
        });
        out
    }

    pub(crate) fn within_limits(&self) -> bool {
        let (depth, projections) = self.fold(
            &mut |leaf| (1, leaf.mir_place().map_or(0, |p| p.projection.len())),
            &|e, (d, n)| (d + 1, n + e.place().map_or(0, |p| p.tail().len() + 1)),
            &|_, (a, n), (b, m)| (1 + a.max(b), n.max(m)),
        );
        depth <= MAX_EXPR_DEPTH && projections <= MAX_PROJ_LEN
    }

    pub(crate) fn is_exact(&self) -> bool {
        self.within_limits()
            && self.fold(
                &mut |e| !matches!(e, Self::Unknown(_)),
                &|_, x| x,
                &|_, a, b| a && b,
            )
    }

    pub(crate) fn with_child(
        &self,
        tcx: TyCtxt<'tcx>,
        x: Self,
        ty: impl Fn(Ty<'tcx>) -> Ty<'tcx>,
    ) -> Option<Self> {
        Some(match self {
            Self::Len(_) => Self::Len(Box::new(x)),
            Self::Unary(op, _) => Self::Unary(*op, Box::new(x)),
            Self::Cast(kind, _, t) => Self::Cast(*kind, Box::new(x), ty(*t)),
            _ => {
                let mut suffix = vec![PlaceElem::Deref];
                suffix.extend(self.place()?.tail().iter().map(|e| match e {
                    PlaceElem::Field(i, t) => PlaceElem::Field(*i, ty(*t)),
                    e => *e,
                }));
                match x
                    .project(tcx, &suffix)
                    .unwrap_or_else(|| Self::unknown(x.deps()))
                {
                    Self::Read(p) => self.with_place(p),
                    other => other,
                }
            }
        })
    }

    pub(crate) fn try_map_leaves(
        &self,
        tcx: TyCtxt<'tcx>,
        f: &mut impl FnMut(&Self, bool) -> Option<Self>,
    ) -> Option<Self> {
        self.try_map_leaves_observing(tcx, f, |_| false)
    }

    pub(super) fn try_map_leaves_observing(
        &self,
        tcx: TyCtxt<'tcx>,
        f: &mut impl FnMut(&Self, bool) -> Option<Self>,
        keep_slot: impl Fn(Place<'tcx>) -> bool,
    ) -> Option<Self> {
        self.fold(
            &mut |leaf| {
                let Some(ps) = leaf.hidden() else {
                    return f(leaf, false);
                };
                let mut deps = FxHashSet::default();
                for p in ps.iter() {
                    f(&Self::read(tcx, p), true)?.visit_places(|q| {
                        deps.insert(q);
                    });
                }
                Some(if matches!(leaf, Self::Unknown(_)) {
                    Self::Unknown(Dependencies(deps))
                } else {
                    let mapped = f(leaf, false)?;
                    if let Some(slot) = leaf.address()
                        && mapped.address() == Some(slot)
                        && keep_slot(slot)
                    {
                        deps.insert(slot);
                    }
                    mapped.with_observation(deps)
                })
            },
            &|e, x| e.with_child(tcx, x?, |t| t),
            &|op, a, b| {
                Some(Self::Binary {
                    op,
                    lhs: Box::new(a?),
                    rhs: Box::new(b?),
                })
            },
        )
    }

    pub(crate) fn instantiate(
        &self,
        tcx: TyCtxt<'tcx>,
        args: GenericArgsRef<'tcx>,
        env: TypingEnv<'tcx>,
    ) -> Self {
        let place = |p: Place<'tcx>| {
            tcx.instantiate_and_normalize_erasing_regions(args, env, EarlyBinder::bind(tcx, p))
        };
        let ty = |t: Ty<'tcx>| {
            tcx.instantiate_and_normalize_erasing_regions(args, env, EarlyBinder::bind(tcx, t))
        };
        self.fold(
            &mut |e| match e {
                Self::Const(c) => Self::Const(tcx.instantiate_and_normalize_erasing_regions(
                    args,
                    env,
                    EarlyBinder::bind(tcx, *c),
                )),
                Self::Literal(_) => e.clone(),
                Self::SizeOf(t) => Self::SizeOf(ty(*t)),
                Self::AlignOf(t) => Self::AlignOf(ty(*t)),
                Self::Unknown(ps) => Self::unknown(ps.iter().map(place)),
                _ => {
                    let result = Self::at(tcx, place(e.mir_place().unwrap()), |p| e.with_place(p));
                    match e.hidden() {
                        Some(ps) => result.with_observation(ps.iter().map(place).collect()),
                        None => result,
                    }
                }
            },
            &|e, x| {
                e.with_child(tcx, x, ty)
                    .expect("type substitution preserves shape")
            },
            &|op, a, b| Self::Binary {
                op,
                lhs: Box::new(a),
                rhs: Box::new(b),
            },
        )
    }

    pub(crate) fn render(
        &self,
        place: impl Fn(&Place<'tcx>) -> String,
        op_text: impl Fn(Op) -> String,
        const_text: impl Fn(mir::Const<'tcx>) -> Option<String>,
        mutation: bool,
    ) -> String {
        fn access(e: &Expr<'_>, p: String) -> String {
            match e {
                Expr::Ref(BorrowKind::Mut { .. }, _) => format!("&mut {p}"),
                Expr::Ref(_, _) => format!("&{p}"),
                Expr::RawPtr(RawPtrKind::Mut, _) => format!("&raw mut {p}"),
                Expr::RawPtr(_, _) => format!("&raw const {p}"),
                _ => p,
            }
        }
        let operand = |(s, binary)| if binary { format!("({s})") } else { s };
        self.fold(
            &mut |e| {
                (
                    match e {
                        Self::Const(c) => const_text(*c).unwrap_or_else(|| {
                            e.integer()
                                .map_or_else(|| format!("{c}"), |n| n.to_string())
                        }),
                        Self::Literal(n) => n.to_string(),
                        Self::SizeOf(t) => format!("size_of({t})"),
                        Self::AlignOf(t) => format!("align_of({t})"),
                        Self::Unknown(ps) if mutation => {
                            let parts: Vec<_> =
                                canonical_depend(ps.iter()).iter().map(&place).collect();
                            format!("Depend([{}])", parts.join(", "))
                        }
                        Self::Unknown(_) => "?".to_string(),
                        _ => access(e, place(&e.mir_place().unwrap())),
                    },
                    false,
                )
            },
            &|e, child| {
                (
                    match e {
                        Self::Len(_) => format!("len({})", child.0),
                        Self::Cast(_, _, ty) => format!("({} as {ty})", child.0),
                        Self::Unary(UnOp::Neg, _) => format!("-{}", operand(child)),
                        Self::Unary(UnOp::Not, _) => format!("!{}", operand(child)),
                        Self::Unary(UnOp::PtrMetadata, _) => format!("ptr_metadata({})", child.0),
                        _ => {
                            let mut s = format!("*({})", child.0);
                            for elem in e.place().unwrap().tail() {
                                match elem {
                                    PlaceElem::Field(i, _) => {
                                        s.push_str(&format!(".{}", i.as_usize()))
                                    }
                                    PlaceElem::Downcast(_, v) => {
                                        s.push_str(&format!(" as variant#{}", v.as_usize()))
                                    }
                                    _ => unreachable!(),
                                }
                            }
                            access(e, s)
                        }
                    },
                    false,
                )
            },
            &|op, a, b| {
                (
                    format!("{} {} {}", operand(a), op_text(op), operand(b)),
                    true,
                )
            },
        )
        .0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_middle::mir::Local;

    #[test]
    fn unknown_is_a_set_not_a_candidate() {
        let a = Place::from(Local::from_usize(1));
        let b = Place::from(Local::from_usize(2));
        let unknown = Expr::unknown([a, b, a]);
        let keys =
            FxHashSet::from_iter([unknown.clone(), Expr::unknown([b, a]), Expr::unknown([b])]);
        assert_eq!(keys.len(), 2);
        assert!(!Expr::Len(Box::new(unknown.clone())).is_exact());
        assert_eq!(
            unknown.render(
                |p| format!("{}", p.local.as_usize()),
                |_| unreachable!(),
                |_| None,
                true
            ),
            "Depend([1, 2])"
        );
        assert!(!Expr::unknown([]).is_exact());
    }

    #[test]
    fn depth_and_operator_identity() {
        let binary = |op| Expr::Binary {
            op,
            lhs: Box::new(Expr::Literal(u128::MAX)),
            rhs: Box::new(Expr::Literal(1)),
        };
        assert_ne!(
            binary(Op::Mir(BinOp::Add)),
            binary(Op::Mir(BinOp::AddWithOverflow))
        );
        assert_ne!(
            binary(NumericBinOp::Min.into()),
            binary(NumericBinOp::Max.into())
        );
        let mut e = binary(Op::Max);
        for _ in 2..MAX_EXPR_DEPTH {
            e = Expr::Unary(UnOp::Neg, Box::new(e));
        }
        assert!(e.is_exact());
        assert!(!Expr::Len(Box::new(e)).within_limits());
    }
}
