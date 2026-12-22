//! API-signature-view contract types, converted from `verify::contract::Property`.
//!
//! Places reuse `mir::Place` with the standard local-numbering convention:
//! `Local(0)` = return value, `Local(n+1)` = n-th parameter.
//! Each kind's argument shape is fixed inline in its enum variant.

use indexmap::{IndexMap, IndexSet};
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hash::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    Local, Location, Place, PlaceElem,
    interpret::{GlobalAlloc, Scalar},
};
use rustc_middle::ty::{Ty, TyCtxt};

use super::expr::{Expr, Op, projections_supported};
use crate::verify::contract::types::{
    ContractExpr, ContractOrigin, ContractPlace, ContractProjection, PlaceBase, Property,
    PropertyArg, PropertyKind, RelOp,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct CNumericPredicate<'tcx> {
    pub lhs: Expr<'tcx>,
    pub op: RelOp,
    pub rhs: Expr<'tcx>,
}

/// `Alias` and `Alive` take one or more targets, including named lifetimes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum RelationTarget<'tcx> {
    Value(Expr<'tcx>),
    Ident(String),
}

/// Representable conditions. Only `is_candidate` variants are published.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Contract<'tcx> {
    NonNull {
        ptr: Expr<'tcx>,
    },
    Allocated {
        ptr: Expr<'tcx>,
        ty: Ty<'tcx>,
        len: Expr<'tcx>,
    },
    InBound {
        ptr: Expr<'tcx>,
        ty: Ty<'tcx>,
        len: Expr<'tcx>,
    },
    Init {
        ptr: Expr<'tcx>,
        ty: Ty<'tcx>,
        len: Expr<'tcx>,
    },
    Align {
        ptr: Expr<'tcx>,
        ty: Ty<'tcx>,
    },
    Typed {
        target: Expr<'tcx>,
        ty: Ty<'tcx>,
    },
    NonOverlap {
        left: Expr<'tcx>,
        right: Expr<'tcx>,
        ty: Ty<'tcx>,
        count: Expr<'tcx>,
    },
    NonOverlapIndices {
        indices: Expr<'tcx>,
    },
    ValidString {
        target: Expr<'tcx>,
        ty: Ty<'tcx>,
        len: Expr<'tcx>,
    },
    ValidCStr {
        target: Expr<'tcx>,
        len: Expr<'tcx>,
    },
    Unwrap {
        target: Expr<'tcx>,
        variant: String,
    },
    /// `ValidNum(size_of(T)*len <= MAX)` => target=None;
    /// `ValidNum(place, [lo, hi])` => target=Some.
    ValidNum {
        target: Option<Expr<'tcx>>,
        predicates: Vec<CNumericPredicate<'tcx>>,
    },
    Null {
        ptr: Expr<'tcx>,
    },
    Owning {
        ptr: Expr<'tcx>,
    },
    Opened {
        fd: Expr<'tcx>,
    },
    Unreachable,
    NonVolatile {
        ptr: Expr<'tcx>,
        ty: Ty<'tcx>,
        len: Expr<'tcx>,
    },
    Alias {
        targets: Vec<RelationTarget<'tcx>>,
    },
    Alive {
        targets: Vec<RelationTarget<'tcx>>,
    },
    Pinned {
        ptr: Expr<'tcx>,
        lifetime: String,
    },
    Size {
        ty: Ty<'tcx>,
        bytes: Expr<'tcx>,
    },
    Sizedness {
        ty: Ty<'tcx>,
        sized: bool,
    },
    NoPadding {
        ty: Ty<'tcx>,
    },
    Trait {
        ty: Ty<'tcx>,
        bound: String,
    },
    ValidTransmute {
        src: Ty<'tcx>,
        dst: Ty<'tcx>,
    },
    SplitTransmute {
        src_elem: Ty<'tcx>,
        dst_elem: Ty<'tcx>,
    },
    ContainNoType {
        ty: Ty<'tcx>,
        excluded: Vec<String>,
    },
    NoRawPtr {
        ty: Ty<'tcx>,
    },
    NoInternalMut {
        ty: Ty<'tcx>,
    },
    UniInternalMut {
        ty: Ty<'tcx>,
    },
    AtomicUpdate {
        ty: Ty<'tcx>,
    },
    RefSend {
        ty: Ty<'tcx>,
    },
}

impl<'tcx> Contract<'tcx> {
    /// 契约依赖的输入位置，保留字段投影，不包含返回槽。
    pub(crate) fn params(&self) -> impl Iterator<Item = Place<'tcx>> {
        kind_dependencies(self)
            .into_iter()
            .filter(|place| place.local != Local::ZERO)
    }

    // Flattened candidates cannot yet express guards, hazards or state/lifetime
    // effects. Type-only conditions also need a separate publication policy.
    fn is_candidate(&self) -> bool {
        matches!(
            self,
            Self::NonNull { .. }
                | Self::Allocated { .. }
                | Self::InBound { .. }
                | Self::Init { .. }
                | Self::Align { .. }
                | Self::Typed { .. }
                | Self::NonOverlap { .. }
                | Self::NonOverlapIndices { .. }
                | Self::ValidString { .. }
                | Self::ValidCStr { .. }
                | Self::Unwrap { .. }
                | Self::ValidNum { .. }
        )
    }

    /// Visit every expression in this contract (target + predicates included).
    pub fn for_each_expr(&self, f: &mut dyn FnMut(&Expr<'tcx>)) {
        match self {
            Self::NonNull { ptr }
            | Self::Null { ptr }
            | Self::Owning { ptr }
            | Self::Opened { fd: ptr }
            | Self::Pinned { ptr, .. }
            | Self::Size { bytes: ptr, .. } => f(ptr),
            Self::Alias { targets } | Self::Alive { targets } => {
                for target in targets {
                    if let RelationTarget::Value(e) = target {
                        f(e);
                    }
                }
            }
            Self::Unreachable
            | Self::Sizedness { .. }
            | Self::NoPadding { .. }
            | Self::Trait { .. }
            | Self::ValidTransmute { .. }
            | Self::SplitTransmute { .. }
            | Self::ContainNoType { .. }
            | Self::NoRawPtr { .. }
            | Self::NoInternalMut { .. }
            | Self::UniInternalMut { .. }
            | Self::AtomicUpdate { .. }
            | Self::RefSend { .. } => {}
            Self::NonVolatile { ptr, len, .. }
            | Self::Allocated { ptr, len, .. }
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

    pub(super) fn for_each_leaf(&self, mut f: impl FnMut(&Expr<'tcx>)) {
        self.for_each_expr(&mut |e| e.for_each_leaf(&mut f));
    }

    pub(super) fn try_map_leaves(
        &self,
        tcx: TyCtxt<'tcx>,
        mut f: impl FnMut(&Expr<'tcx>, bool) -> Option<Expr<'tcx>>,
    ) -> Option<Self> {
        self.map_exprs_tys(&mut |e| e.try_map_leaves(tcx, &mut f), &mut |ty| ty)
    }

    pub(super) fn map_leaves(
        &self,
        tcx: TyCtxt<'tcx>,
        f: impl FnMut(&Expr<'tcx>, bool) -> Expr<'tcx>,
    ) -> Self {
        self.map_leaves_observing(tcx, |_| false, f)
    }

    pub(super) fn map_leaves_observing(
        &self,
        tcx: TyCtxt<'tcx>,
        keep_slot: impl Fn(Place<'tcx>) -> bool,
        mut f: impl FnMut(&Expr<'tcx>, bool) -> Expr<'tcx>,
    ) -> Self {
        self.map_exprs_tys(
            &mut |e| e.try_map_leaves_observing(tcx, &mut |e, dep| Some(f(e, dep)), &keep_slot),
            &mut |ty| ty,
        )
        .expect("infallible leaf mapping")
    }

    pub fn contains_unknown(&self) -> bool {
        let mut partial = false;
        self.for_each_leaf(|e| partial |= matches!(e, Expr::Unknown(_)));
        partial
    }

    /// Map every expression (fe; None = drop the whole contract) and every
    /// type (ft) in this contract.
    pub fn map_exprs_tys(
        &self,
        fe: &mut dyn FnMut(&Expr<'tcx>) -> Option<Expr<'tcx>>,
        ft: &mut dyn FnMut(Ty<'tcx>) -> Ty<'tcx>,
    ) -> Option<Self> {
        // Match and rebuild the same variant, with every field checked by rustc.
        macro_rules! map_fields {
            ($($kind:ident { $($field:ident: $value:expr),* $(,)? }),* $(,)?) => {
                Some(match self {
                    Self::Unreachable => Self::Unreachable,
                    $(Self::$kind { $($field),* } => Self::$kind { $($field: $value),* },)*
                })
            };
        }
        let mut map_targets = |targets: &[RelationTarget<'tcx>]| {
            targets
                .iter()
                .map(|t| {
                    Some(match t {
                        RelationTarget::Value(e) => RelationTarget::Value(fe(e)?),
                        RelationTarget::Ident(name) => RelationTarget::Ident(name.clone()),
                    })
                })
                .collect::<Option<Vec<_>>>()
        };
        map_fields! {
            NonNull { ptr: fe(ptr)? },
            Null { ptr: fe(ptr)? },
            Owning { ptr: fe(ptr)? },
            Opened { fd: fe(fd)? },
            Allocated { ptr: fe(ptr)?, ty: ft(*ty), len: fe(len)? },
            InBound { ptr: fe(ptr)?, ty: ft(*ty), len: fe(len)? },
            Init { ptr: fe(ptr)?, ty: ft(*ty), len: fe(len)? },
            NonVolatile { ptr: fe(ptr)?, ty: ft(*ty), len: fe(len)? },
            Align { ptr: fe(ptr)?, ty: ft(*ty) },
            Typed { target: fe(target)?, ty: ft(*ty) },
            NonOverlap { left: fe(left)?, right: fe(right)?, ty: ft(*ty), count: fe(count)? },
            NonOverlapIndices { indices: fe(indices)? },
            ValidString { target: fe(target)?, ty: ft(*ty), len: fe(len)? },
            ValidCStr { target: fe(target)?, len: fe(len)? },
            Unwrap { target: fe(target)?, variant: variant.clone() },
            ValidNum {
                target: match target { Some(t) => Some(fe(t)?), None => None },
                predicates: predicates.iter().map(|p| Some(CNumericPredicate {
                    lhs: fe(&p.lhs)?, op: p.op, rhs: fe(&p.rhs)?,
                })).collect::<Option<Vec<_>>>()?,
            },
            Alias { targets: map_targets(targets)? },
            Alive { targets: map_targets(targets)? },
            Pinned { ptr: fe(ptr)?, lifetime: lifetime.clone() },
            Size { ty: ft(*ty), bytes: fe(bytes)? },
            Sizedness { ty: ft(*ty), sized: *sized },
            NoPadding { ty: ft(*ty) },
            Trait { ty: ft(*ty), bound: bound.clone() },
            ValidTransmute { src: ft(*src), dst: ft(*dst) },
            SplitTransmute { src_elem: ft(*src_elem), dst_elem: ft(*dst_elem) },
            ContainNoType { ty: ft(*ty), excluded: excluded.clone() },
            NoRawPtr { ty: ft(*ty) },
            NoInternalMut { ty: ft(*ty) },
            UniInternalMut { ty: ft(*ty) },
            AtomicUpdate { ty: ft(*ty) },
            RefSend { ty: ft(*ty) },
        }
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

/// Origin and call path are one witness; neither participates in semantic identity.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Evidence {
    pub origin: Option<COrigin>,
    pub provenance: Provenance,
}

impl Evidence {
    pub(crate) fn new(source: DefId) -> Self {
        Self {
            origin: None,
            provenance: Provenance {
                source,
                path: Vec::new(),
            },
        }
    }
}

pub(crate) type EvidenceSet = IndexSet<Evidence>;

/// Semantic keys and their independent witnesses, in deterministic insertion order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ContractSet<'tcx> {
    map: IndexMap<Contract<'tcx>, EvidenceSet>,
}

impl<'tcx> ContractSet<'tcx> {
    pub(super) fn insert(&mut self, kind: Contract<'tcx>, evidence: Evidence) -> bool {
        self.map.entry(kind).or_default().insert(evidence)
    }

    pub(super) fn insert_all(&mut self, kind: Contract<'tcx>, evidence: &EvidenceSet) -> bool {
        let is_new = !self.map.contains_key(&kind);
        let current = self.map.entry(kind).or_default();
        let old = current.len();
        current.extend(evidence.iter().cloned());
        is_new || current.len() != old
    }

    pub(super) fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (kind, evidence) in &other.map {
            changed |= self.insert_all(kind.clone(), evidence);
        }
        changed
    }

    pub(super) fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (&Contract<'tcx>, &EvidenceSet)> {
        self.map.iter()
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &Contract<'tcx>> {
        self.map.keys()
    }

    pub(super) fn retain(&mut self, mut f: impl FnMut(&Contract<'tcx>) -> bool) {
        self.map.retain(|kind, _| f(kind));
    }

    pub(super) fn map_keys(self, mut f: impl FnMut(Contract<'tcx>) -> Vec<Contract<'tcx>>) -> Self {
        let mut out = Self::default();
        for (kind, evidence) in self {
            for kind in f(kind) {
                out.insert_all(kind, &evidence);
            }
        }
        out
    }
}

impl<'tcx> IntoIterator for ContractSet<'tcx> {
    type Item = (Contract<'tcx>, EvidenceSet);
    type IntoIter = indexmap::map::IntoIter<Contract<'tcx>, EvidenceSet>;

    fn into_iter(self) -> Self::IntoIter {
        self.map.into_iter()
    }
}

pub(crate) fn kind_dependencies<'tcx>(kind: &Contract<'tcx>) -> FxHashSet<Place<'tcx>> {
    let mut out = FxHashSet::default();
    kind.for_each_expr(&mut |e| {
        e.visit_places(|p| {
            out.insert(p);
        })
    });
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
    /// expressed precisely (degraded to `Unknown`).
    pub unknown_return: bool,
    /// At least one output contract contains `Unknown` (partial).
    pub partial_contract: bool,
}

/// 单个实例的候选集合，不代表原属性的布尔结构。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ApiContracts<'tcx> {
    contracts: ContractSet<'tcx>,
    flags: Incompleteness,
}

impl<'tcx> ApiContracts<'tcx> {
    pub(super) fn new(
        arg_count: usize,
        contracts: Vec<(Contract<'tcx>, Evidence)>,
        mut flags: Incompleteness,
    ) -> Self {
        let in_signature =
            |p: &Place<'tcx>| p.local.as_usize() <= arg_count && projections_supported(p);
        let mut set = ContractSet::default();
        for (kind, evidence) in contracts {
            set.insert(kind, evidence);
        }
        set.retain(|kind| {
            let depends = kind_dependencies(kind);
            let mut valid = depends.iter().all(in_signature);
            let mut has_anchor = false;
            let mut partial = false;
            kind.for_each_expr(&mut |e| valid &= e.within_limits());
            kind.for_each_leaf(|e| {
                partial |= matches!(e, Expr::Unknown(_));
                if let Some(p) = e.mir_place() {
                    has_anchor |= !e.is_stack_slot_address();
                    valid &= in_signature(&p);
                }
                if let Some(ps) = e.hidden() {
                    valid &= ps.iter().all(|p| in_signature(&p));
                }
            });
            // 标准库标注可含纯标量条件；隐藏依赖不能替代已知的签名位置。
            if !valid || (!has_anchor && (partial || !depends.is_empty())) {
                flags.unresolved_local = true;
                return false;
            }
            flags.partial_contract |= partial;
            true
        });
        Self {
            contracts: set,
            flags,
        }
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (&Contract<'tcx>, &EvidenceSet)> {
        self.contracts.iter()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.contracts.is_empty()
    }

    pub(super) fn flags(&self) -> Incompleteness {
        self.flags
    }

    pub(super) fn same_semantics(&self, other: &Self) -> bool {
        self.flags == other.flags
            && self.contracts.keys().collect::<FxHashSet<_>>()
                == other.contracts.keys().collect::<FxHashSet<_>>()
    }

    pub(super) fn mark_recursive(&mut self) {
        self.flags.recursion = true;
    }

    pub(crate) fn contracts(&self) -> impl Iterator<Item = &Contract<'tcx>> {
        self.contracts.keys()
    }
}

/// Projection whitelist: only Deref/Field/Downcast can appear in contracts.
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
fn convert_expr<'tcx>(tcx: TyCtxt<'tcx>, expr: &ContractExpr<'tcx>) -> Option<Expr<'tcx>> {
    Some(match expr {
        ContractExpr::Place(p) => Expr::read(tcx, convert_place(tcx, p)?),
        ContractExpr::Const(n) => Expr::Literal(*n),
        ContractExpr::SizeOf(ty) => Expr::SizeOf(*ty),
        ContractExpr::AlignOf(ty) => Expr::AlignOf(*ty),
        ContractExpr::Len(inner) => Expr::Len(Box::new(convert_expr(tcx, inner)?)),
        ContractExpr::Binary { op, lhs, rhs } => Expr::Binary {
            op: (*op).into(),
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
) -> Option<Contract<'tcx>> {
    use PropertyArg as A;
    use PropertyKind as P;
    if atom.for_each.is_some() {
        return None;
    }
    let args = atom.args.as_slice();
    let expr = |e| convert_expr(tcx, e);
    // Short forms (including InBound's single IndexAccess) and allocator
    // arguments cannot be represented by these three fields.
    let range = || match args {
        [A::Expr(ptr), A::Ty(ty), A::Expr(len)] => Some((expr(ptr)?, *ty, expr(len)?)),
        _ => None,
    };
    let value = || match args {
        [A::Expr(e)] => expr(e),
        _ => None,
    };
    let ty = || match args {
        [A::Ty(t)] => Some(*t),
        _ => None,
    };
    // BuildKind::Targets uses parse_target_arg for every position, not just a pair.
    let targets = || {
        args.first()?;
        args.iter()
            .map(|arg| match arg {
                A::Expr(e) => Some(RelationTarget::Value(expr(e)?)),
                A::Ident(name) => Some(RelationTarget::Ident(name.clone())),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
    };
    Some(match atom.kind {
        P::NonNull => Contract::NonNull { ptr: value()? },
        P::Null => Contract::Null { ptr: value()? },
        P::Owning => Contract::Owning { ptr: value()? },
        P::Opened => Contract::Opened { fd: value()? },
        P::Unreachable => match args {
            [] => Contract::Unreachable,
            _ => return None,
        },
        P::Alias => Contract::Alias {
            targets: targets()?,
        },
        P::Alive => Contract::Alive {
            targets: targets()?,
        },
        P::Pinned => match args {
            [A::Expr(ptr), A::Ident(lifetime)] => Contract::Pinned {
                ptr: expr(ptr)?,
                lifetime: lifetime.clone(),
            },
            _ => return None,
        },
        P::NonVolatile => {
            let (ptr, ty, len) = range()?;
            Contract::NonVolatile { ptr, ty, len }
        }
        P::Allocated => {
            let (ptr, ty, len) = range()?;
            Contract::Allocated { ptr, ty, len }
        }
        P::InBound => {
            let (ptr, ty, len) = range()?;
            Contract::InBound { ptr, ty, len }
        }
        P::Init => {
            let (ptr, ty, len) = range()?;
            Contract::Init { ptr, ty, len }
        }
        P::ValidString => {
            let (target, ty, len) = range()?;
            Contract::ValidString { target, ty, len }
        }
        P::Align => match args {
            [A::Expr(ptr), A::Ty(ty)] => Contract::Align {
                ptr: expr(ptr)?,
                ty: *ty,
            },
            _ => return None,
        },
        P::Typed => match args {
            [A::Expr(target), A::Ty(ty)] => Contract::Typed {
                target: expr(target)?,
                ty: *ty,
            },
            // A type-only target has no value dependency to propagate.
            _ => return None,
        },
        P::NonOverlap => match args {
            [A::Expr(left), A::Expr(right), A::Ty(ty), A::Expr(count)] => Contract::NonOverlap {
                left: expr(left)?,
                right: expr(right)?,
                ty: *ty,
                count: expr(count)?,
            },
            [A::Expr(indices)] => Contract::NonOverlapIndices {
                indices: expr(indices)?,
            },
            _ => return None,
        },
        P::ValidCStr => match args {
            [A::Expr(target), A::Expr(len)] => Contract::ValidCStr {
                target: expr(target)?,
                len: expr(len)?,
            },
            _ => return None,
        },
        P::Unwrap => match args {
            [A::Expr(target), A::Ident(variant)] => Contract::Unwrap {
                target: expr(target)?,
                variant: variant.clone(),
            },
            _ => return None,
        },
        P::ValidNum => {
            let (target, ps) = match args {
                [A::Predicates(ps)] if !ps.is_empty() => (None, ps),
                [A::Expr(target), A::Predicates(ps)] if !ps.is_empty() => (Some(expr(target)?), ps),
                _ => return None,
            };
            Contract::ValidNum {
                target,
                predicates: convert_predicates(tcx, ps)?,
            }
        }
        P::Size => match args {
            [A::Ty(t), A::Expr(bytes)] => Contract::Size {
                ty: *t,
                bytes: expr(bytes)?,
            },
            [A::Ty(t), A::Ident(name)] => Contract::Sizedness {
                ty: *t,
                sized: match name.as_str() {
                    "sized" => true,
                    "unsized" => false,
                    _ => return None,
                },
            },
            _ => return None,
        },
        P::Trait => match args {
            [A::Ty(t), A::Ident(bound)] => Contract::Trait {
                ty: *t,
                bound: bound.clone(),
            },
            _ => return None,
        },
        P::ValidTransmute => match args {
            [A::Ty(src), A::Ty(dst)] => Contract::ValidTransmute {
                src: *src,
                dst: *dst,
            },
            _ => return None,
        },
        P::SplitTransmute => match args {
            [A::Ty(src), A::Ty(dst)] => Contract::SplitTransmute {
                src_elem: *src,
                dst_elem: *dst,
            },
            _ => return None,
        },
        P::ContainNoType => match args {
            [A::Ty(t), rest @ ..] if !rest.is_empty() => Contract::ContainNoType {
                ty: *t,
                excluded: rest
                    .iter()
                    .map(|arg| match arg {
                        A::Ident(name) => Some(name.clone()),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?,
            },
            _ => return None,
        },
        P::NoPadding => Contract::NoPadding { ty: ty()? },
        P::NoRawPtr => Contract::NoRawPtr { ty: ty()? },
        P::NoInternalMut => Contract::NoInternalMut { ty: ty()? },
        P::UniInternalMut => Contract::UniInternalMut { ty: ty()? },
        P::AtomicUpdate => Contract::AtomicUpdate { ty: ty()? },
        P::RefSend => Contract::RefSend { ty: ty()? },
        P::Unknown => return None,
    })
}

/// Convert one `Property` into zero or more semantic keys with their initial evidence.
/// Both `And` and `Or` flatten into an over-approximated candidate set; boolean
/// semantics are not preserved. Unsupported kinds/shapes and `for_each` properties
/// are silently dropped without affecting their sibling branches.
pub(crate) fn contracts_from_property<'tcx>(
    tcx: TyCtxt<'tcx>,
    prop: &Property<'tcx>,
    source: DefId,
) -> Vec<(Contract<'tcx>, Evidence)> {
    fn collect<'tcx>(
        tcx: TyCtxt<'tcx>,
        prop: &Property<'tcx>,
        source: DefId,
        inherited_origin: Option<&ContractOrigin>,
        out: &mut Vec<(Contract<'tcx>, Evidence)>,
    ) {
        // The outermost compound describes the whole expansion, so its origin
        // takes precedence over origins on nested compounds and leaves.
        let origin = inherited_origin.or_else(|| prop.origin());
        let children = match prop {
            Property::And(and) => &and.conjuncts,
            Property::Or(or) => &or.disjuncts,
            Property::Atom(atom) => {
                let Some(kind) = convert_atom(tcx, atom).filter(Contract::is_candidate) else {
                    return;
                };
                let mut evidence = Evidence::new(source);
                evidence.origin = origin.map(|o| COrigin {
                    name: o.name.clone(),
                    args: o.args.clone(),
                    meaning: o.meaning.clone(),
                });
                out.push((kind, evidence));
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
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| {
                // 解构参数没有标识符；生成的名字也不能遮蔽其他具名参数。
                let mut name = format!("arg{}", idx - 1);
                while param_names.contains(&name) {
                    name.insert(0, '_');
                }
                name
            })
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

fn render_const(tcx: TyCtxt<'_>, c: rustc_middle::mir::Const<'_>) -> Option<String> {
    let Scalar::Ptr(ptr, _) = c.try_to_scalar()? else {
        return None;
    };
    let GlobalAlloc::Static(def_id) = tcx.global_alloc(ptr.provenance.alloc_id()) else {
        return Some("<const>".to_string());
    };
    let name = tcx.def_path_str(def_id);
    let (_, offset) = ptr.prov_and_relative_offset();
    Some(if offset.bytes() == 0 {
        name
    } else {
        format!("{name} + {} bytes", offset.bytes())
    })
}

pub(crate) fn render_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
    expr: &Expr<'tcx>,
    param_names: &[String],
) -> String {
    use rustc_middle::mir::BinOp;
    expr.render(
        |p| render_place(tcx, body, p, param_names),
        |op| match op {
            // Keep the report spelling; the key retains the actual MIR operation.
            Op::Mir(BinOp::AddUnchecked | BinOp::AddWithOverflow) => "Add".into(),
            Op::Mir(BinOp::SubUnchecked | BinOp::SubWithOverflow) => "Sub".into(),
            Op::Mir(BinOp::MulUnchecked | BinOp::MulWithOverflow) => "Mul".into(),
            Op::Mir(BinOp::ShlUnchecked) => "Shl".into(),
            Op::Mir(BinOp::ShrUnchecked) => "Shr".into(),
            Op::Mir(op) => format!("{op:?}"),
            Op::Min | Op::Max => format!("{op:?}"),
        },
        |c| render_const(tcx, c),
        false,
    )
}

/// `Kind(arg0, arg1, ...)`; ValidNum renders its predicates.
pub(crate) fn render_contract<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
    c: &Contract<'tcx>,
    param_names: &[String],
) -> String {
    use Contract as K;
    let expr = |e: &Expr<'tcx>| render_expr(tcx, body, e, param_names);
    let targets = |ts: &[RelationTarget<'tcx>]| {
        ts.iter()
            .map(|t| match t {
                RelationTarget::Value(e) => expr(e),
                RelationTarget::Ident(name) => name.clone(),
            })
            .collect::<Vec<_>>()
            .join(", ")
    };
    match c {
        K::Null { ptr } => format!("Null({})", expr(ptr)),
        K::Owning { ptr } => format!("Owning({})", expr(ptr)),
        K::Opened { fd } => format!("Opened({})", expr(fd)),
        K::Unreachable => "Unreachable()".into(),
        K::NonVolatile { ptr, ty, len } => {
            format!("NonVolatile({}, {ty}, {})", expr(ptr), expr(len))
        }
        K::Alias { targets: ts } => format!("Alias({})", targets(ts)),
        K::Alive { targets: ts } => format!("Alive({})", targets(ts)),
        K::Pinned { ptr, lifetime } => format!("Pinned({}, {lifetime})", expr(ptr)),
        K::Size { ty, bytes } => format!("Size({ty}, {})", expr(bytes)),
        K::Sizedness { ty, sized } => {
            format!("Size({ty}, {})", if *sized { "sized" } else { "unsized" })
        }
        K::NoPadding { ty } => format!("NoPadding({ty})"),
        K::Trait { ty, bound } => format!("Trait({ty}, {bound})"),
        K::ValidTransmute { src, dst } => format!("ValidTransmute({src}, {dst})"),
        K::SplitTransmute { src_elem, dst_elem } => {
            format!("SplitTransmute({src_elem}, {dst_elem})")
        }
        K::ContainNoType { ty, excluded } => {
            format!("ContainNoType({ty}, {})", excluded.join(", "))
        }
        K::NoRawPtr { ty } => format!("NoRawPtr({ty})"),
        K::NoInternalMut { ty } => format!("NoInternalMut({ty})"),
        K::UniInternalMut { ty } => format!("UniInternalMut({ty})"),
        K::AtomicUpdate { ty } => format!("AtomicUpdate({ty})"),
        K::RefSend { ty } => format!("RefSend({ty})"),
        K::NonNull { ptr } => format!("NonNull({})", expr(ptr)),
        K::Allocated { ptr, ty, len } => format!("Allocated({}, {ty}, {})", expr(ptr), expr(len)),
        K::InBound { ptr, ty, len } => format!("InBound({}, {ty}, {})", expr(ptr), expr(len)),
        K::Init { ptr, ty, len } => format!("Init({}, {ty}, {})", expr(ptr), expr(len)),
        K::Align { ptr, ty } => format!("Align({}, {ty})", expr(ptr)),
        K::Typed { target, ty } => format!("Typed({}, {ty})", expr(target)),
        K::NonOverlap {
            left,
            right,
            ty,
            count,
        } => format!(
            "NonOverlap({}, {}, {ty}, {})",
            expr(left),
            expr(right),
            expr(count)
        ),
        K::NonOverlapIndices { indices } => format!("NonOverlap({})", expr(indices)),
        K::ValidString { target, ty, len } => {
            format!("ValidString({}, {ty}, {})", expr(target), expr(len))
        }
        K::ValidCStr { target, len } => format!("ValidCStr({}, {})", expr(target), expr(len)),
        K::Unwrap { target, variant } => format!("Unwrap({}, {variant})", expr(target)),
        K::ValidNum { target, predicates } => {
            let preds = predicates
                .iter()
                .map(|p| format!("{} {:?} {}", expr(&p.lhs), p.op, expr(&p.rhs)))
                .collect::<Vec<_>>()
                .join(" && ");
            match target {
                Some(t) => format!("ValidNum({}, {preds})", expr(t)),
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
    use super::super::expr::PlaceExpr;
    use super::*;
    use crate::verify::contract::types::NumericBinOp;
    use rustc_driver::{Callbacks, Compilation};
    use rustc_hir::def_id::LOCAL_CRATE;
    use rustc_interface::{Config, interface::Compiler};
    use rustc_session::config::Input;
    use rustc_span::FileName;

    #[test]
    fn empty_contracts_preserve_flags() {
        let empty = ApiContracts::default();
        assert!(empty.is_empty());
        assert_eq!(empty.flags(), Incompleteness::default());
        assert_eq!(empty.contracts().count(), 0);

        let flags = Incompleteness {
            indirect_call: true,
            ..Default::default()
        };
        let mut only_flags = ApiContracts::new(0, vec![], flags);
        only_flags.mark_recursive();
        assert!(only_flags.is_empty());
        assert_eq!(
            only_flags.flags(),
            Incompleteness {
                recursion: true,
                ..flags
            }
        );
        assert_eq!(only_flags.contracts().count(), 0);
    }

    #[test]
    fn evidence_growth_does_not_change_query_semantics() {
        let kind = Contract::NonNull {
            ptr: Expr::Read(PlaceExpr::local(Local::from_usize(1))),
        };
        let first = Evidence::new(LOCAL_CRATE.as_def_id());
        let mut second = first.clone();
        second
            .provenance
            .path
            .push((LOCAL_CRATE.as_def_id(), Location::START));
        let a = ApiContracts::new(1, vec![(kind.clone(), first)], Incompleteness::default());
        let b = ApiContracts::new(1, vec![(kind, second)], Incompleteness::default());
        assert!(a.same_semantics(&b));
        let mut flagged = b.clone();
        flagged.mark_recursive();
        assert!(!a.same_semantics(&flagged));
    }

    #[test]
    fn contracts_reject_temporaries_but_keep_the_return_slot() {
        let ret = Place::from(Local::ZERO);
        let arg = Place::from(Local::from_usize(1));
        let tmp = Place::from(Local::from_usize(2));
        let non_null = |ptr| Contract::NonNull { ptr };
        let candidate = |kind| (kind, Evidence::new(LOCAL_CRATE.as_def_id()));
        let hidden_tmp = non_null(Expr::Binary {
            op: Op::Min,
            lhs: Box::new(Expr::Read(PlaceExpr::local(arg.local))),
            rhs: Box::new(Expr::Read(PlaceExpr::local(tmp.local))),
        });
        let invalid = [
            candidate(non_null(Expr::Read(PlaceExpr::local(tmp.local)))),
            candidate(hidden_tmp),
            candidate(non_null(Expr::RawPtr(
                rustc_middle::mir::RawPtrKind::Const,
                PlaceExpr::local(arg.local),
            ))),
            candidate(non_null(Expr::unknown([]))),
            candidate(non_null(Expr::unknown(vec![arg]))),
        ];
        for invalid in invalid {
            let result = ApiContracts::new(1, vec![invalid], Default::default());
            assert!(result.is_empty());
            assert!(result.flags().unresolved_local);
        }
        let leaves = vec![
            candidate(non_null(Expr::Read(PlaceExpr::local(ret.local)))),
            candidate(non_null(Expr::RawPtr(
                rustc_middle::mir::RawPtrKind::Const,
                PlaceExpr::local(ret.local),
            ))),
            candidate(non_null(Expr::Literal(1))),
        ];
        let result = ApiContracts::new(0, leaves, Default::default());
        assert_eq!(result.iter().count(), 3);
        assert_eq!(result.flags(), Incompleteness::default());
        assert!(result.contracts().all(|c| c.params().next().is_none()));
    }

    fn check_input_places<'tcx>(tcx: TyCtxt<'tcx>, template: &Evidence) {
        let arg = Place::from(Local::from_usize(1));
        let tmp = Local::from_usize(2);
        let field = |i| {
            arg.project_deeper(
                &[PlaceElem::Field(FieldIdx::from_usize(i), tcx.types.u8)],
                tcx,
            )
        };
        let (a, b) = (field(0), field(1));
        let candidate = |len| {
            (
                Contract::Init {
                    ptr: Expr::read(tcx, a),
                    ty: tcx.types.u8,
                    len,
                },
                template.clone(),
            )
        };
        let inputs = vec![
            candidate(Expr::Literal(1)),
            candidate(Expr::unknown([b])),
            candidate(Expr::unknown(vec![Place::from(tmp)])),
            candidate(Expr::read(
                tcx,
                arg.project_deeper(&[PlaceElem::Index(tmp)], tcx),
            )),
        ];
        let result = ApiContracts::new(1, inputs, Default::default());
        assert_eq!(result.iter().count(), 2);
        assert!(result.flags().partial_contract && result.flags().unresolved_local);
        let places: FxHashSet<_> = result.contracts().flat_map(Contract::params).collect();
        assert_eq!(places.len(), 2);
        assert!(places.contains(&a) && places.contains(&b));
    }

    fn check_expr_places(tcx: TyCtxt<'_>) {
        use super::super::expr::MAX_PROJ_LEN;
        use rustc_middle::mir::{BorrowKind, CastKind, Const, RawPtrKind, UnOp};
        use rustc_middle::ty::{GenericArgs, TypingEnv};
        let p = Place::from(Local::from_usize(1));
        let q = Place::from(Local::from_usize(2));
        let read = Expr::read(tcx, p);
        let field = PlaceElem::Field(FieldIdx::ZERO, tcx.types.u8);
        let deref = PlaceElem::Deref;
        let path = p.project_deeper(&[deref, field], tcx);
        let exact = Expr::read(tcx, path);
        assert_eq!(read.project(tcx, &[deref, field]), Some(exact.clone()));
        assert_ne!(read.project(tcx, &[field, deref]), Some(exact.clone()));
        let raw = Expr::at(tcx, path, |p| Expr::RawPtr(RawPtrKind::Const, p));
        let borrowed = Expr::at(tcx, path, |p| Expr::Ref(BorrowKind::Shared, p));
        assert_ne!(raw, borrowed);
        assert_ne!(
            raw,
            Expr::at(tcx, path, |p| Expr::RawPtr(
                RawPtrKind::FakeForPtrMetadata,
                p
            ))
        );
        assert_eq!(raw.project(tcx, &[deref]), Some(exact));
        assert_eq!(borrowed.address(), Some(path));
        let indexed =
            path.project_deeper(&[PlaceElem::Index(p.local), PlaceElem::Index(q.local)], tcx);
        assert_eq!(Expr::read(tcx, indexed), Expr::unknown([path, p, q]));
        assert!(
            read.project(tcx, &[deref; MAX_PROJ_LEN])
                .unwrap()
                .project(tcx, &[field])
                .is_none()
        );

        let one = Expr::Const(Const::from_usize(tcx, 1));
        assert_eq!(one.integer(), Expr::Literal(1).integer());
        for value in [
            one,
            Expr::Literal(1),
            Expr::SizeOf(tcx.types.u8),
            Expr::Len(Box::new(read.clone())),
            Expr::Unary(UnOp::Not, Box::new(read.clone())),
            Expr::Cast(CastKind::IntToInt, Box::new(read.clone()), tcx.types.usize),
        ] {
            assert!(value.project(tcx, &[deref]).is_none());
        }
        let ptr = Ty::new_imm_ptr(tcx, tcx.types.u8);
        let cast = Expr::Cast(CastKind::PtrToPtr, Box::new(read.clone()), ptr);
        let symbolic = cast.project(tcx, &[deref]).unwrap();
        assert!(symbolic.mir_place().is_none());
        assert!(symbolic.project(tcx, &[deref]).is_none());
        assert_eq!(symbolic.deps(), FxHashSet::from_iter([p]));
        assert_eq!(
            symbolic.instantiate(tcx, GenericArgs::empty(), TypingEnv::fully_monomorphized()),
            symbolic
        );
        let mut calls = 0;
        let mapped = symbolic
            .try_map_leaves(tcx, &mut |e, _| {
                calls += 1;
                assert_eq!(e, &read);
                Some(Expr::read(tcx, q))
            })
            .unwrap();
        assert_eq!(calls, 1);
        assert_eq!(mapped.deps(), FxHashSet::from_iter([q]));
        let unknown = Expr::unknown([p]);
        let mapped = unknown.try_map_leaves(tcx, &mut |_, dependency| {
            assert!(dependency);
            Some(Expr::Binary {
                op: Op::Min,
                lhs: Box::new(read.clone()),
                rhs: Box::new(Expr::read(tcx, q)),
            })
        });
        assert_eq!(mapped, Some(Expr::unknown([p, q])));
        assert_eq!(
            unknown.try_map_leaves(tcx, &mut |_, _| Some(Expr::Literal(1))),
            Some(Expr::unknown([]))
        );
    }

    fn check_atom_shapes(tcx: TyCtxt<'_>) {
        use crate::verify::contract::types::NumericPredicate;
        use PropertyArg::{Expr as ValueExpr, Predicates, Ty};
        use PropertyKind as P;

        let convert = |kind, args| {
            let prop = Property::new_atom(kind, args);
            let mut candidates = contracts_from_property(tcx, &prop, LOCAL_CRATE.as_def_id());
            assert_eq!(candidates.len(), 1, "{kind:?}");
            candidates.pop().unwrap().0
        };
        let ty = tcx.types.u8;
        let arg = ContractExpr::Place(ContractPlace::arg(0));
        let ptr = Expr::read(tcx, Place::from(Local::from_usize(1)));
        let n = |v| ValueExpr(ContractExpr::Const(v));
        let range = |kind| convert(kind, vec![ValueExpr(arg.clone()), Ty(ty), n(3)]);
        assert!(matches!(range(P::Allocated), Contract::Allocated { .. }));
        assert!(matches!(range(P::InBound), Contract::InBound { .. }));
        assert!(matches!(
            range(P::ValidString),
            Contract::ValidString { .. }
        ));
        assert_eq!(
            convert(P::NonOverlap, vec![ValueExpr(arg.clone())]),
            Contract::NonOverlapIndices {
                indices: ptr.clone()
            },
        );
        assert_eq!(
            convert(
                P::NonOverlap,
                vec![ValueExpr(arg.clone()), n(2), Ty(ty), n(3)]
            ),
            Contract::NonOverlap {
                left: ptr.clone(),
                right: Expr::Literal(2),
                ty,
                count: Expr::Literal(3),
            },
        );

        let lhs = ContractExpr::Binary {
            op: NumericBinOp::Mul,
            lhs: Box::new(ContractExpr::SizeOf(ty)),
            rhs: Box::new(ContractExpr::Len(Box::new(arg.clone()))),
        };
        let ps = Predicates(vec![
            NumericPredicate::new(lhs, RelOp::Le, ContractExpr::Const(9)),
            NumericPredicate::new(arg.clone(), RelOp::Ne, ContractExpr::Const(0)),
        ]);
        for (args, target) in [
            (vec![ps.clone()], None),
            (vec![ValueExpr(arg), ps], Some(ptr.clone())),
        ] {
            let Contract::ValidNum {
                target: actual,
                predicates,
            } = convert(P::ValidNum, args)
            else {
                panic!("expected a numeric contract");
            };
            assert_eq!(actual, target);
            assert_eq!(
                predicates,
                [
                    CNumericPredicate {
                        lhs: Expr::Binary {
                            op: NumericBinOp::Mul.into(),
                            lhs: Box::new(Expr::SizeOf(ty)),
                            rhs: Box::new(Expr::Len(Box::new(ptr.clone()))),
                        },
                        op: RelOp::Le,
                        rhs: Expr::Literal(9),
                    },
                    CNumericPredicate {
                        lhs: ptr.clone(),
                        op: RelOp::Ne,
                        rhs: Expr::Literal(0)
                    },
                ]
            );
        }
    }

    fn check_unpublished_atoms(tcx: TyCtxt<'_>) {
        use PropertyArg::{Expr as ValueExpr, Ident, Ty};
        use PropertyKind as P;
        use RelationTarget::Value;

        let convert = |kind, args| {
            let prop = Property::new_atom(kind, args);
            assert!(contracts_from_property(tcx, &prop, LOCAL_CRATE.as_def_id()).is_empty());
            match &prop {
                Property::Atom(atom) => convert_atom(tcx, atom),
                _ => None,
            }
        };
        let arg = |i| ValueExpr(ContractExpr::Place(ContractPlace::arg(i)));
        let ty = Ty(tcx.types.u8);
        assert!(matches!(
            convert(P::Null, vec![arg(0)]),
            Some(Contract::Null { .. })
        ));
        assert!(
            matches!(convert(P::Alias, vec![arg(0)]), Some(Contract::Alias { targets }) if targets.len() == 1)
        );
        let alive = convert(P::Alive, vec![arg(1), Ident("a".into()), arg(0)]).unwrap();
        let mut locals = vec![];
        alive.for_each_expr(&mut |e| {
            if let Some(p) = e.mir_place() {
                locals.push(p.local.as_usize());
            }
        });
        assert_eq!(locals, [2, 1]);
        assert_eq!(
            alive.map_leaves(tcx, |_, _| Expr::Literal(1)),
            Contract::Alive {
                targets: vec![
                    Value(Expr::Literal(1)),
                    RelationTarget::Ident("a".into()),
                    Value(Expr::Literal(1))
                ],
            }
        );
        let layout = convert(
            P::ContainNoType,
            vec![ty.clone(), Ident("A".into()), Ident("B".into())],
        )
        .unwrap();
        assert!(kind_dependencies(&layout).is_empty());
        assert_eq!(
            layout.map_exprs_tys(&mut |_| None, &mut |_| tcx.types.u16),
            Some(Contract::ContainNoType {
                ty: tcx.types.u16,
                excluded: vec!["A".into(), "B".into()]
            })
        );
        assert!(matches!(
            convert(P::Size, vec![ty.clone(), Ident("unsized".into())]),
            Some(Contract::Sizedness { sized: false, .. })
        ));
        assert!(matches!(
            convert(P::Size, vec![ty.clone(), arg(0)]),
            Some(Contract::Size { .. })
        ));
        for (kind, args) in [
            (P::Null, vec![ty.clone()]),
            (P::Alias, vec![]),
            (P::Alive, vec![arg(0), ty.clone()]),
            (P::Size, vec![ty.clone(), Ident("other".into())]),
            (P::ContainNoType, vec![ty]),
            (P::Unreachable, vec![arg(0)]),
            (P::ValidNum, vec![PropertyArg::Predicates(vec![])]),
            (P::Unknown, vec![]),
        ] {
            assert!(convert(kind, args).is_none(), "{kind:?}");
        }
    }

    fn check_skipped_branches(tcx: TyCtxt<'_>) {
        use PropertyArg::{Expr, Ident, Ty};
        use PropertyKind as P;

        let atom = Property::new_atom;
        let ptr = Expr(ContractExpr::Place(ContractPlace::arg(0)));
        let ty = Ty(tcx.types.u8);
        let len = Expr(ContractExpr::Const(1));
        let mut each = atom(P::NonNull, vec![ptr.clone()]);
        each.set_for_each(Some(ContractPlace::arg(0)));
        let mut leaf = atom(P::Unwrap, vec![ptr.clone(), Ident("Some".into())]);
        leaf.set_origin("leaf".into(), vec![], None);
        let mut inner = Property::new_or(vec![
            atom(P::Null, vec![ptr.clone()]),
            atom(P::Alias, vec![ptr.clone()]),
            atom(P::Size, vec![ty.clone(), Ident("sized".into())]),
            each,
            leaf.clone(),
            atom(P::Unknown, vec![]),
        ]);
        inner.set_origin("inner".into(), vec![], None);
        let mut outer = Property::new_and(vec![
            atom(P::Allocated, vec![ptr.clone()]),
            atom(
                P::Allocated,
                vec![ptr.clone(), ty.clone(), len.clone(), Ident("global".into())],
            ),
            atom(P::Init, vec![ptr.clone(), len.clone()]),
            atom(
                P::InBound,
                vec![Expr(ContractExpr::IndexAccess {
                    slice: Box::new(ContractExpr::Place(ContractPlace::arg(0))),
                    index: Box::new(ContractExpr::Const(0)),
                })],
            ),
            inner,
            atom(P::NonOverlap, vec![ty]),
            atom(P::Unwrap, vec![ptr, len.clone()]),
            atom(P::ValidNum, vec![len]),
            atom(P::NonNull, vec![Expr(ContractExpr::Unknown)]),
        ]);
        outer.set_origin("outer".into(), vec!["p".into()], Some("meaning".into()));
        let root = Property::new_or(vec![outer, leaf]);
        let source = LOCAL_CRATE.as_def_id();
        let candidates = contracts_from_property(tcx, &root, source);
        assert_eq!(candidates.len(), 2);
        for (kind, evidence) in &candidates {
            assert!(matches!(kind, Contract::Unwrap { variant, .. } if variant == "Some"));
            assert_eq!(evidence.provenance.source, source);
            assert!(evidence.provenance.path.is_empty());
        }
        let first = candidates[0].1.origin.as_ref().unwrap();
        assert_eq!(first.name, "outer");
        assert_eq!(first.args, ["p"]);
        assert_eq!(first.meaning.as_deref(), Some("meaning"));
        assert_eq!(candidates[1].1.origin.as_ref().unwrap().name, "leaf");
    }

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
                check_expr_places(tcx);
                crate::analysis::mutation::dataflow::check_call_frame(tcx);
                check_atom_shapes(tcx);
                check_unpublished_atoms(tcx);
                check_skipped_branches(tcx);
                let ty = Ty(tcx.types.u8);
                let src = Expr(ContractExpr::Place(ContractPlace::arg(0)));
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
                assert!(matches!(&candidates[0].0, Contract::Typed { .. }));
                assert!(matches!(&candidates[1].0, Contract::Init { .. }));
                check_input_places(tcx, &candidates[1].1);
                super::super::dataflow::tests::check_transfers(tcx);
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
