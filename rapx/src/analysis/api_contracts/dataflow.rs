//! Intraprocedural backward dataflow (spec §"过程内数据流分析").

use rustc_hash::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, BorrowKind, Local, Location, Operand, Place, PlaceElem, RawPtrKind, Rvalue,
    Statement, StatementKind, Terminator, TerminatorKind,
};
use rustc_middle::ty::{self, EarlyBinder, GenericArgsRef, TyCtxt, TypingEnv};

pub(crate) fn instantiate_contract_types<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: GenericArgsRef<'tcx>,
    env: TypingEnv<'tcx>,
    contract: &ApiContract<'tcx>,
) -> ApiContract<'tcx> {
    let place = |p: Place<'tcx>| {
        tcx.instantiate_and_normalize_erasing_regions(args, env, EarlyBinder::bind(tcx, p))
    };
    let ty = |t: ty::Ty<'tcx>| {
        tcx.instantiate_and_normalize_erasing_regions(args, env, EarlyBinder::bind(tcx, t))
    };
    let mut contract = contract.clone();
    contract.kind = contract
        .kind
        .map_exprs_tys(&mut |e| Some(map_expr_types(e, &place, &ty)), &mut |t| {
            ty(t)
        })
        .unwrap();
    contract.depends = contract.depends.into_iter().map(place).collect();
    contract
}

fn map_expr_types<'tcx>(
    expr: &CNumExpr<'tcx>,
    place: &impl Fn(Place<'tcx>) -> Place<'tcx>,
    ty: &impl Fn(ty::Ty<'tcx>) -> ty::Ty<'tcx>,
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
use rustc_mir_dataflow::fmt::DebugWithContext;
use rustc_mir_dataflow::{Analysis, Backward, JoinSemiLattice};

use super::contract::{
    AddrKind, ApiContract, ApiContractKind, ApiContracts, CNumExpr, Incompleteness,
    expr_dependencies, kind_dependencies,
};
use super::query::ContractQuery;
use super::sanitize::{self, SanitizeCx, SanitizeFact};
use crate::analysis::mutation::summary::{
    MAX_EXPR_DEPTH, MutationSummary, ValueSet, canonical_depend, expr_depth,
};

fn bound_contract<'tcx>(
    mut contract: ApiContract<'tcx>,
    flags: &mut Incompleteness,
) -> ApiContract<'tcx> {
    contract.kind = contract
        .kind
        .map_exprs_tys(
            &mut |expr| {
                if expr_depth(expr) > MAX_EXPR_DEPTH {
                    contract.depends.extend(expr_dependencies(expr));
                    flags.partial_contract = true;
                    Some(CNumExpr::InternalLocal)
                } else {
                    Some(expr.clone())
                }
            },
            &mut |ty| ty,
        )
        .unwrap();
    contract
}

/// Cap on projection-chain length after substitution: bounds the contract
/// universe so loop-carried substitution (`_3=_4; _4=_3`) cannot diverge.
/// (Approximates the spec's "substitution depth 8".)
pub(crate) const MAX_PROJ_LEN: usize = 8;

/// Cap on the Cartesian product of multi-valued destination projections
/// expanded into contracts for one call.
pub(crate) const MAX_TRANSFER_COMBOS: usize = 64;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ContractDomain<'tcx> {
    pub(crate) set: FxHashSet<ApiContract<'tcx>>,
    pub(crate) flags: Incompleteness,
}

impl<'tcx> JoinSemiLattice for ContractDomain<'tcx> {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for c in &other.set {
            changed |= self.set.insert(c.clone());
        }
        let old = self.flags;
        self.flags.recursion |= other.flags.recursion;
        self.flags.indirect_call |= other.flags.indirect_call;
        self.flags.unresolved_local |= other.flags.unresolved_local;
        self.flags.unsupported_assign |= other.flags.unsupported_assign;
        self.flags.unknown_return |= other.flags.unknown_return;
        self.flags.partial_contract |= other.flags.partial_contract;
        changed || self.flags != old
    }
}

impl<'tcx> DebugWithContext<ContractDataflow<'_, 'tcx>> for ContractDomain<'tcx> {}

/// Projection whitelist: only Deref/Field/Downcast can appear in contracts.
pub(crate) fn projections_supported<'tcx>(place: &Place<'tcx>) -> bool {
    place.projection.iter().all(|e| {
        matches!(
            e,
            PlaceElem::Deref | PlaceElem::Field(..) | PlaceElem::Downcast(..)
        )
    })
}

/// Call operand -> expression. Constants become `CNumExpr::Const`;
/// places with unsupported projections yield None (caller drops the contract
/// and sets `unresolved_local`).
fn operand_to_cexpr<'tcx>(op: &Operand<'tcx>) -> Option<CNumExpr<'tcx>> {
    match op {
        Operand::Copy(p) | Operand::Move(p) if projections_supported(p) => {
            Some(CNumExpr::Place(*p))
        }
        Operand::Constant(c) => c
            .const_
            .try_to_scalar_int()
            .map(|int| CNumExpr::Const(int.to_bits(int.size()))),
        _ => None,
    }
}

fn insert_place_dependency<'tcx>(
    tcx: TyCtxt<'tcx>,
    place: &Place<'tcx>,
    out: &mut FxHashSet<Place<'tcx>>,
) {
    let mut prefix = Vec::new();
    let mut extend_prefix = true;
    for elem in place.projection.iter() {
        match elem {
            PlaceElem::Deref | PlaceElem::Field(..) | PlaceElem::Downcast(..) if extend_prefix => {
                prefix.push(elem);
            }
            PlaceElem::Index(local) => {
                extend_prefix = false;
                out.insert(Place::from(local));
            }
            _ => extend_prefix = false,
        }
    }
    if prefix.len() == place.projection.len() {
        out.insert(*place);
    } else {
        // Unsupported projections still depend on their longest supported
        // base prefix; a dynamic Index additionally depends on its index.
        out.insert(Place {
            local: place.local,
            projection: tcx.mk_place_elems(&prefix),
        });
    }
}

fn insert_operand_dependency<'tcx>(
    tcx: TyCtxt<'tcx>,
    op: &Operand<'tcx>,
    out: &mut FxHashSet<Place<'tcx>>,
) {
    if let Operand::Copy(p) | Operand::Move(p) = op {
        insert_place_dependency(tcx, p, out);
    }
}

/// Conservative value/address inputs for assignments that cannot be expressed
/// precisely in a contract. Constants contribute no signature place.
fn rvalue_dependencies<'tcx>(tcx: TyCtxt<'tcx>, rvalue: &Rvalue<'tcx>) -> FxHashSet<Place<'tcx>> {
    let mut out = FxHashSet::default();
    match rvalue {
        Rvalue::Use(op, ..)
        | Rvalue::Repeat(op, _)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::Cast(_, op, _)
        | Rvalue::WrapUnsafeBinder(op, _) => insert_operand_dependency(tcx, op, &mut out),
        Rvalue::BinaryOp(_, ops) => {
            insert_operand_dependency(tcx, &ops.0, &mut out);
            insert_operand_dependency(tcx, &ops.1, &mut out);
        }
        Rvalue::Aggregate(_, ops) => {
            for op in ops {
                insert_operand_dependency(tcx, op, &mut out);
            }
        }
        Rvalue::Ref(_, _, p)
        | Rvalue::RawPtr(_, p)
        | Rvalue::Discriminant(p)
        | Rvalue::CopyForDeref(p)
        | Rvalue::Reborrow(_, _, p) => insert_place_dependency(tcx, p, &mut out),
        _ => {}
    }
    out
}

/// What a local stands for in a WP substitution.
pub(crate) enum Replacement<'tcx> {
    /// Plain value/place copy (`_3 = _1`, casts, penetration templates).
    Place(Place<'tcx>),
    /// A leading dereference cancels the borrow; a bare use keeps the address.
    BorrowOf(Place<'tcx>, AddrKind),
    /// A scalar constant.
    Const(u128),
    /// A slice length read `_3 = s.len()`: the value `Len(s)`.
    Len(Place<'tcx>),
}

#[derive(Clone)]
struct TransferCandidate<'tcx> {
    expr: CNumExpr<'tcx>,
    /// Inputs to use when `expr` is `InternalLocal`, or when composing it
    /// into the caller contract otherwise fails.
    depends: FxHashSet<Place<'tcx>>,
}

/// Substitute every place with local == `target` inside one contract.
/// None = substitution impossible (const under projections / chain too
/// long): the caller drops the contract.
fn subst_contract_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    c: &ApiContract<'tcx>,
    target: Local,
    replacement: &Replacement<'tcx>,
) -> Option<ApiContract<'tcx>> {
    let kind = c.kind.map_exprs_tys(
        &mut |expr| subst_expr_local(tcx, expr, target, replacement),
        &mut |ty| ty,
    )?;
    let mut depends = FxHashSet::default();
    for p in &c.depends {
        match subst_place_local(tcx, p, target, replacement) {
            Some(q) => {
                depends.insert(q);
            }
            None => match replacement {
                // A bare scalar replaced by a constant has no input dependency.
                Replacement::Const(_) if p.projection.is_empty() => {}
                Replacement::Const(_) => {
                    depends.insert(*p);
                }
                // A bare dependency on the length is a dependency on the
                // slice itself; never drop it with the overwritten temp.
                Replacement::Len(src) if p.projection.is_empty() => {
                    depends.insert(*src);
                }
                Replacement::Place(src) | Replacement::BorrowOf(src, _) | Replacement::Len(src) => {
                    // Projection caps and unrepresentable borrow shapes are not
                    // evidence of independence. Keep both sides conservatively;
                    // temporary bases are filtered or reduced later.
                    depends.insert(*p);
                    depends.insert(*src);
                }
            },
        }
    }
    Some(ApiContract {
        kind,
        depends,
        origin: c.origin.clone(),
        provenance: c.provenance.clone(),
    })
}

fn subst_place_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    p: &Place<'tcx>,
    target: Local,
    replacement: &Replacement<'tcx>,
) -> Option<Place<'tcx>> {
    if p.local != target {
        return Some(*p);
    }
    let (src_proj, rest): (&[PlaceElem<'tcx>], &[PlaceElem<'tcx>]) = match replacement {
        Replacement::Place(src) => (src.projection, p.projection),
        Replacement::BorrowOf(src, _) => match p.projection.split_first() {
            // `*(&X).rest` ≡ `X.rest`: cancel one leading Deref.
            Some((PlaceElem::Deref, rest)) => (src.projection, rest),
            // Address-of convention: the borrow's address value is the
            // referent's address. For a bare deref, `&raw mut (*q)` is
            // exactly the value stored in `q`; keep the pointer value rather
            // than the deref place (which conflates address and pointee and
            // blocks call-result transfer).
            None => {
                if src.projection.len() == 1
                    && matches!(src.projection.first(), Some(PlaceElem::Deref))
                {
                    (&src.projection[..0], &[])
                } else {
                    (src.projection, &[])
                }
            }
            // A field/variant of the reference value itself: not
            // expressible.
            Some(_) => return None,
        },
        Replacement::Const(_) => return None,
        // A length value is not a place; only bare expression occurrences are
        // substitutable (handled in `subst_expr_local`).
        Replacement::Len(_) => return None,
    };
    if src_proj.len() + rest.len() > MAX_PROJ_LEN {
        return None;
    }
    let elems: Vec<PlaceElem<'tcx>> = src_proj.iter().chain(rest.iter()).copied().collect();
    Some(Place {
        local: match replacement {
            Replacement::Place(src) | Replacement::BorrowOf(src, _) => src.local,
            Replacement::Const(_) | Replacement::Len(_) => unreachable!(),
        },
        projection: tcx.mk_place_elems(&elems),
    })
}

fn subst_expr_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    expr: &CNumExpr<'tcx>,
    target: Local,
    replacement: &Replacement<'tcx>,
) -> Option<CNumExpr<'tcx>> {
    Some(match expr {
        CNumExpr::Place(p) => match replacement {
            Replacement::Const(n) if p.local == target => {
                if !p.projection.is_empty() {
                    return None;
                }
                CNumExpr::Const(*n)
            }
            Replacement::Len(src) if p.local == target => {
                if !p.projection.is_empty() {
                    return None;
                }
                CNumExpr::Len(Box::new(CNumExpr::Place(*src)))
            }
            Replacement::BorrowOf(src, kind)
                if p.local == target
                    && p.projection.is_empty()
                    && !matches!(&src.projection[..], [PlaceElem::Deref]) =>
            {
                CNumExpr::AddrOf {
                    place: *src,
                    kind: *kind,
                }
            }
            _ => CNumExpr::Place(subst_place_local(tcx, p, target, replacement)?),
        },
        CNumExpr::AddrOf { place, kind } => CNumExpr::AddrOf {
            place: if place.local == target && !place.projection.contains(&PlaceElem::Deref) {
                *place // A local's storage address does not depend on its assigned value.
            } else {
                subst_place_local(tcx, place, target, replacement)?
            },
            kind: *kind,
        },
        CNumExpr::Depend(places) => {
            let mut out = Vec::with_capacity(places.len());
            for p in places {
                if let Replacement::Len(src) = replacement {
                    if p.local == target {
                        // A length is not a place: a bare dependency on the
                        // length becomes a dependency on the slice itself. A
                        // projected one is not expressible — reject the whole
                        // substitution so the caller's fallback keeps the
                        // contract on the regular transfer path instead of
                        // silently dropping the dependency.
                        if !p.projection.is_empty() {
                            return None;
                        }
                        out.push(*src);
                        continue;
                    }
                }
                // A Depend dependency that cannot be substituted is dropped
                // (the expression remains a sound dependency set).
                if let Some(q) = subst_place_local(tcx, p, target, replacement) {
                    out.push(q);
                }
            }
            CNumExpr::Depend(out)
        }
        CNumExpr::Const(n) => CNumExpr::Const(*n),
        CNumExpr::SizeOf(t) => CNumExpr::SizeOf(*t),
        CNumExpr::AlignOf(t) => CNumExpr::AlignOf(*t),
        CNumExpr::Len(inner) => {
            CNumExpr::Len(Box::new(subst_expr_local(tcx, inner, target, replacement)?))
        }
        CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(subst_expr_local(tcx, lhs, target, replacement)?),
            rhs: Box::new(subst_expr_local(tcx, rhs, target, replacement)?),
        },
        CNumExpr::InternalLocal => CNumExpr::InternalLocal,
    })
}

/// Replace callee parameter slots with call-site operands in ONE pass
/// (simultaneous substitution — sequential per-arg passes would re-match
/// freshly written caller locals). `operands[i]` is the replacement for
/// `Local(i+1)`; None operand = unsupported actual: drop the contract.
/// `Local(0)` (callee return value) in a precondition: drop the contract.
fn instantiate_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    c: &ApiContract<'tcx>,
    operands: &[Option<CNumExpr<'tcx>>],
    actual_deps: &FxHashSet<Place<'tcx>>,
) -> Option<ApiContract<'tcx>> {
    let kind = c.kind.map_exprs_tys(
        &mut |expr| instantiate_expr_args(tcx, expr, operands),
        &mut |ty| ty,
    )?;
    let mut depends = FxHashSet::default();
    for p in &c.depends {
        match instantiate_place(tcx, p, operands) {
            Some(q) => {
                depends.insert(q);
            }
            None => {
                let i = p.local.as_usize();
                let bare_const = i != 0
                    && p.projection.is_empty()
                    && matches!(operands.get(i - 1), Some(Some(CNumExpr::Const(_))));
                if i != 0 && !bare_const {
                    // Unlike a constant, an unrepresentable/capped actual does
                    // not prove independence. Fall back to all caller actuals.
                    depends.extend(actual_deps.iter().copied());
                }
            }
        }
    }
    Some(ApiContract {
        kind,
        depends,
        origin: c.origin.clone(),
        provenance: c.provenance.clone(),
    })
}

fn instantiate_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    p: &Place<'tcx>,
    operands: &[Option<CNumExpr<'tcx>>],
) -> Option<Place<'tcx>> {
    let i = p.local.as_usize();
    if i == 0 {
        return None;
    }
    let Some(operand) = operands.get(i - 1) else {
        return Some(*p);
    };
    match operand {
        Some(CNumExpr::Const(_)) => return None,
        Some(CNumExpr::Place(src)) => {
            if src.projection.len() + p.projection.len() > MAX_PROJ_LEN {
                return None;
            }
            let elems: Vec<PlaceElem<'tcx>> =
                src.projection.iter().chain(p.projection.iter()).collect();
            Some(Place {
                local: src.local,
                projection: tcx.mk_place_elems(&elems),
            })
        }
        _ => return None,
    }
}

fn instantiate_expr_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    expr: &CNumExpr<'tcx>,
    operands: &[Option<CNumExpr<'tcx>>],
) -> Option<CNumExpr<'tcx>> {
    Some(match expr {
        CNumExpr::Place(p) => {
            let i = p.local.as_usize();
            if i != 0 {
                if let Some(Some(CNumExpr::Const(n))) = operands.get(i - 1) {
                    if !p.projection.is_empty() {
                        return None;
                    }
                    return Some(CNumExpr::Const(*n));
                }
            }
            CNumExpr::Place(instantiate_place(tcx, p, operands)?)
        }
        CNumExpr::AddrOf { place, kind } => CNumExpr::AddrOf {
            place: instantiate_place(tcx, place, operands)?,
            kind: *kind,
        },
        CNumExpr::Depend(places) => {
            let mut out = Vec::with_capacity(places.len());
            for p in places {
                if let Some(q) = instantiate_place(tcx, p, operands) {
                    out.push(q);
                }
            }
            CNumExpr::Depend(out)
        }
        CNumExpr::Const(n) => CNumExpr::Const(*n),
        CNumExpr::SizeOf(t) => CNumExpr::SizeOf(*t),
        CNumExpr::AlignOf(t) => CNumExpr::AlignOf(*t),
        CNumExpr::Len(inner) => {
            CNumExpr::Len(Box::new(instantiate_expr_args(tcx, inner, operands)?))
        }
        CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(instantiate_expr_args(tcx, lhs, operands)?),
            rhs: Box::new(instantiate_expr_args(tcx, rhs, operands)?),
        },
        CNumExpr::InternalLocal => CNumExpr::InternalLocal,
    })
}

pub(crate) struct ContractDataflow<'a, 'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    pub(crate) def_id: DefId,
    pub(crate) generic_args: GenericArgsRef<'tcx>,
    pub(crate) typing_env: TypingEnv<'tcx>,
    pub(crate) body: &'tcx Body<'tcx>,
    pub(crate) query: &'a ContractQuery<'tcx>,
}

impl<'tcx> Analysis<'tcx> for ContractDataflow<'_, 'tcx> {
    type Domain = ContractDomain<'tcx>;

    const NAME: &'static str = "ContractDataflow";
    type Direction = Backward;

    fn bottom_value(&self, _body: &Body<'tcx>) -> Self::Domain {
        ContractDomain::default()
    }

    fn initialize_start_block(&self, _body: &Body<'tcx>, _state: &mut Self::Domain) {}

    fn apply_primary_statement_effect(
        &self,
        state: &mut Self::Domain,
        statement: &Statement<'tcx>,
        _location: Location,
    ) {
        self.statement_effect(state, statement);
    }

    fn apply_primary_terminator_effect<'mir>(
        &self,
        state: &mut Self::Domain,
        terminator: &'mir Terminator<'tcx>,
        location: Location,
    ) {
        self.terminator_effect(state, terminator, location);
    }

    fn apply_call_return_effect(
        &self,
        state: &mut Self::Domain,
        block: BasicBlock,
        return_places: rustc_middle::mir::CallReturnPlaces<'_, 'tcx>,
    ) {
        // `block` is the block holding the Call terminator (backward
        // direction passes the predecessor; see framework/direction.rs).
        self.sanitize_nonnull_getter(state, block);
        self.sanitize_slice_getter(state, block);
        let penetrated = self.try_penetration(state, block);
        if !penetrated {
            // The call writes its destination: contracts mentioning it
            // constrain the POST-call value and must not flow backward
            // past the call. Keep a conservative dependency fallback even
            // when the value expression itself has to be internalized.
            let mut sources = FxHashSet::default();
            if let TerminatorKind::Call { func, args, .. } = &self.body[block].terminator().kind {
                insert_operand_dependency(self.tcx, func, &mut sources);
                for arg in args {
                    insert_operand_dependency(self.tcx, &arg.node, &mut sources);
                }
            }
            return_places.for_each(|place| self.kill_overwritten(state, &place, &sources));
        }
    }
}

impl<'a, 'tcx> ContractDataflow<'a, 'tcx> {
    /// Resolve a call's func operand to `(callee_def_id, callee_args)` with
    /// the callee's generic args already instantiated into this caller's
    /// generic context.
    fn declared_callee(&self, func: &Operand<'tcx>) -> Option<(DefId, GenericArgsRef<'tcx>)> {
        let (def_id, raw_args) = match func {
            Operand::Constant(c) => match c.ty().kind() {
                ty::FnDef(def_id, args) => (*def_id, *args),
                _ => return None,
            },
            _ => return None,
        };
        // rustc >= 1.99 wraps FnDef generic args in a Binder (see compat::args_get).
        #[cfg(rapx_ge_99)]
        let raw_args = raw_args.skip_binder();
        let callee_args = self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, raw_args),
        );
        Some((def_id, callee_args))
    }

    fn resolve_callee(
        &self,
        (def_id, callee_args): (DefId, GenericArgsRef<'tcx>),
    ) -> Option<(DefId, GenericArgsRef<'tcx>)> {
        if self
            .tcx
            .opt_associated_item(def_id)
            .is_some_and(|item| item.trait_container(self.tcx).is_some())
        {
            let instance =
                ty::Instance::try_resolve(self.tcx, self.typing_env, def_id, callee_args)
                    .ok()??;
            let ty::InstanceKind::Item(def_id) = instance.def else {
                return None;
            };
            return Some((def_id, instance.args));
        }
        Some((def_id, callee_args))
    }

    fn sanitize_nonnull_getter(&self, state: &mut ContractDomain<'tcx>, block: BasicBlock) {
        if !self.query.sanitize {
            return;
        }
        let TerminatorKind::Call {
            func, destination, ..
        } = &self.body[block].terminator().kind
        else {
            return;
        };
        if !destination.projection.is_empty() {
            return;
        }
        let Some((callee, _)) = self.declared_callee(func) else {
            return;
        };
        if Some(callee) != crate::def_id::nonnull_as_ptr() {
            return;
        }
        let cx = self.sanitize_cx();
        sanitize::sanitize_destination(
            &cx,
            &mut state.set,
            &SanitizeFact::NonNullGetter {
                destination: destination.local,
            },
        );
    }

    /// Slice-reference getter calls (R3). `p = s.as_ptr()`/`s.as_mut_ptr()`
    /// exposes the element pointer of the reference `s`: drop the contracts
    /// the reference source already guarantees, then carry the survivors
    /// onto the reference place — the same substitution R1 applies to the
    /// cast form `p = r as *const T`; the generic penetration summary of
    /// these getters is a deliberate dependency-only approximation and would
    /// degrade them instead. `n = s.len()` reduces to `Len(s)` so exact
    /// element-range contracts can match. The substitutions keep every
    /// contract they cannot express on the destination, so those flow
    /// through the regular penetration/kill path below unchanged.
    fn sanitize_slice_getter(&self, state: &mut ContractDomain<'tcx>, block: BasicBlock) {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &self.body[block].terminator().kind
        else {
            return;
        };
        // Partial writes are not transferred (same gate as penetration).
        if !destination.projection.is_empty() {
            return;
        }
        let Some((callee, _)) = self.declared_callee(func) else {
            return;
        };
        let is_as_ptr = Some(callee) == crate::def_id::slice_as_ptr()
            || Some(callee) == crate::def_id::slice_as_mut_ptr();
        let is_len = Some(callee) == crate::def_id::slice_len();
        if !is_as_ptr && !is_len {
            return;
        }
        let Some(receiver) = args.first().and_then(|a| a.node.place()) else {
            return;
        };
        if !receiver.ty(&self.body.local_decls, self.tcx).ty.is_ref() {
            return;
        }
        if is_len {
            self.subst_or_keep(state, destination.local, &Replacement::Len(receiver));
            return;
        }
        if self.query.sanitize {
            let cx = self.sanitize_cx();
            sanitize::sanitize_destination(
                &cx,
                &mut state.set,
                &SanitizeFact::Reference {
                    destination: destination.local,
                    source: receiver,
                },
            );
        }
        self.subst_or_keep(state, destination.local, &Replacement::Place(receiver));
    }

    /// Call-result penetration: substitute contracts mentioning the call
    /// destination with the callee's precise return relation (mutation
    /// summary, instantiated at the call site) instead of killing them.
    /// Returns true iff the destination was handled (transferred or
    /// degraded); false lets the caller run the kill path.
    fn try_penetration(&self, state: &mut ContractDomain<'tcx>, block: BasicBlock) -> bool {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &self.body[block].terminator().kind
        else {
            return false;
        };
        let Some((callee, callee_args)) = self
            .declared_callee(func)
            .and_then(|target| self.resolve_callee(target))
        else {
            return false;
        };
        // Partial writes are not transferred; the kill path degrades them.
        if !destination.projection.is_empty() {
            return false;
        }
        // Gate: only query mutation when a contract constrains the
        // destination value. The kill path is a no-op otherwise.
        if !state.set.iter().any(|c| {
            contract_mentions_local(&c.kind, destination.local)
                || c.depends.iter().any(|p| p.local == destination.local)
        }) {
            return true;
        }
        let operands: Vec<Option<CNumExpr<'tcx>>> =
            args.iter().map(|a| self.local_operand(&a.node)).collect();
        let mut all_operand_deps = FxHashSet::default();
        for arg in args {
            insert_operand_dependency(self.tcx, &arg.node, &mut all_operand_deps);
        }

        let all_operand_deps = all_operand_deps
            .into_iter()
            .map(|p| self.local_place(p))
            .collect();
        // Mutation-driven transfer. Untransferable value identities degrade
        // to `InternalLocal` in place (never a may-set substitution).
        let summary =
            self.query
                .mutation()
                .query_mutations_in(callee, callee_args, self.typing_env);
        let mut new_set = FxHashSet::default();
        let mut unknown_return = false;
        for c in state.set.iter() {
            if !contract_mentions_local(&c.kind, destination.local)
                && !c.depends.iter().any(|p| p.local == destination.local)
            {
                new_set.insert(c.clone());
                continue;
            }
            let (transferred, unknown) = self.transfer_contract(
                c,
                destination.local,
                &summary,
                &operands,
                callee_args,
                &all_operand_deps,
            );
            new_set.extend(
                transferred
                    .into_iter()
                    .map(|c| bound_contract(c, &mut state.flags)),
            );
            unknown_return |= unknown;
        }
        state.set = new_set;
        state.flags.unknown_return |= unknown_return;
        true
    }

    /// Transfer one contract across a call using the callee's precise return
    /// relation. Returns `(contracts, any_degraded)`; unresolvable value
    /// identities become `InternalLocal` and set `unknown_return`.
    fn transfer_contract(
        &self,
        c: &ApiContract<'tcx>,
        dst: Local,
        summary: &MutationSummary<'tcx>,
        operands: &[Option<CNumExpr<'tcx>>],
        callee_args: GenericArgsRef<'tcx>,
        all_operand_deps: &FxHashSet<Place<'tcx>>,
    ) -> (Vec<ApiContract<'tcx>>, bool) {
        let mut identities: Vec<Place<'tcx>> = Vec::new();
        let mut addrof_places: Vec<Place<'tcx>> = Vec::new();
        c.kind.for_each_expr(&mut |e| {
            collect_dst_places(e, dst, &mut identities, &mut addrof_places)
        });
        // Address-of places need the destination value itself (empty
        // projection) to compose the pointer value into the place chain.
        if !addrof_places.is_empty() && !identities.iter().any(|p| p.projection.is_empty()) {
            identities.push(Place::from(dst));
        }

        // Resolve a precise candidate list per value identity. An identity
        // that cannot be resolved precisely degrades to `InternalLocal`; its
        // mutation-summary dependencies still provide an input-level fallback.
        let mut failed = false;
        let mut groups: Vec<(Place<'tcx>, Vec<TransferCandidate<'tcx>>)> = Vec::new();
        for identity in &identities {
            let mut candidates = Vec::new();
            match ret_value_for(self.tcx, summary, &identity.projection) {
                Some(value) if value.is_precise() => {
                    let mut exprs: Vec<_> = value.exprs.iter().cloned().collect();
                    exprs.sort_by_cached_key(|e| format!("{e:?}"));
                    // Candidates are instantiated alone (callee params -> call
                    // operands), never the whole caller contract. Any candidate
                    // that cannot be expressed invalidates the whole set (the
                    // remaining candidates would not be exhaustive).
                    let mut ok = true;
                    for cand in exprs {
                        let cand = self.inst_expr(callee_args, &cand);
                        match instantiate_expr_args(self.tcx, &cand, operands) {
                            Some(cand) => {
                                let depends = expr_dependencies(&cand);
                                candidates.push(TransferCandidate {
                                    expr: cand,
                                    depends,
                                });
                            }
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        failed = true;
                        candidates = vec![TransferCandidate {
                            expr: CNumExpr::InternalLocal,
                            depends: self.return_dependency_fallback(
                                &value,
                                operands,
                                callee_args,
                                all_operand_deps,
                            ),
                        }];
                    }
                }
                Some(value) => {
                    failed = true;
                    candidates.push(TransferCandidate {
                        expr: CNumExpr::InternalLocal,
                        depends: self.return_dependency_fallback(
                            &value,
                            operands,
                            callee_args,
                            all_operand_deps,
                        ),
                    });
                }
                None => {
                    failed = true;
                    candidates.push(TransferCandidate {
                        expr: CNumExpr::InternalLocal,
                        depends: all_operand_deps.clone(),
                    });
                }
            }
            groups.push((*identity, candidates));
        }

        let mut combos: usize = 1;
        for (_, candidates) in &groups {
            combos = combos.saturating_mul(candidates.len());
        }
        if combos > MAX_TRANSFER_COMBOS {
            failed = true;
            for (_, candidates) in &mut groups {
                let mut depends = FxHashSet::default();
                for candidate in candidates.iter() {
                    depends.extend(candidate.depends.iter().copied());
                }
                if depends.is_empty() {
                    depends = all_operand_deps.clone();
                }
                *candidates = vec![TransferCandidate {
                    expr: CNumExpr::InternalLocal,
                    depends,
                }];
            }
        }
        let mut assignments = Vec::new();
        let mut current = Vec::new();
        enumerate_assignments(&groups, 0, &mut current, &mut assignments);

        let mut out = Vec::with_capacity(assignments.len());
        for assignment in assignments {
            let mut subst_failed = false;
            let kind = c
                .kind
                .map_exprs_tys(
                    &mut |e| {
                        Some(subst_dst_expr(
                            self.tcx,
                            e,
                            dst,
                            &assignment,
                            &mut subst_failed,
                        ))
                    },
                    &mut |t| t,
                )
                .expect("substitution is infallible");
            failed |= subst_failed;
            let mut depends = kind_dependencies(&kind);
            for p in &c.depends {
                if p.local == dst {
                    depends.extend(self.transfer_dependency_place(
                        p,
                        summary,
                        operands,
                        callee_args,
                        &assignment,
                        all_operand_deps,
                    ));
                } else {
                    depends.insert(*p);
                }
            }
            for (_, candidate) in &assignment {
                if subst_failed || matches!(&candidate.expr, CNumExpr::InternalLocal) {
                    depends.extend(candidate.depends.iter().copied());
                }
            }
            // Keep the contract even if it currently has no signature place:
            // earlier statements in this block may still substitute caller
            // temps. Extraction internalizes/drops it once the fixpoint is
            // reached.
            out.push(ApiContract {
                kind,
                depends,
                origin: c.origin.clone(),
                provenance: c.provenance.clone(),
            });
        }
        (out, failed)
    }

    /// Transfer one destination-rooted dependency even after the contract
    /// expression itself has become `InternalLocal`. Exact expression
    /// identities reuse the selected candidate; dependency-only identities
    /// union all precise candidates without expanding the contract product.
    fn transfer_dependency_place(
        &self,
        place: &Place<'tcx>,
        summary: &MutationSummary<'tcx>,
        operands: &[Option<CNumExpr<'tcx>>],
        callee_args: GenericArgsRef<'tcx>,
        assignment: &[(Place<'tcx>, TransferCandidate<'tcx>)],
        all_operand_deps: &FxHashSet<Place<'tcx>>,
    ) -> FxHashSet<Place<'tcx>> {
        if let Some((_, candidate)) = assignment.iter().find(|(identity, _)| identity == place) {
            return candidate.depends.clone();
        }
        let Some(value) = ret_value_for(self.tcx, summary, &place.projection) else {
            return all_operand_deps.clone();
        };
        if !value.is_precise() {
            return self.return_dependency_fallback(
                &value,
                operands,
                callee_args,
                all_operand_deps,
            );
        }

        let mut out = FxHashSet::default();
        let mut failed = false;
        let mut exprs: Vec<_> = value.exprs.iter().cloned().collect();
        exprs.sort_by_cached_key(|e| format!("{e:?}"));
        for cand in exprs {
            let cand = self.inst_expr(callee_args, &cand);
            match instantiate_expr_args(self.tcx, &cand, operands) {
                Some(cand) => out.extend(expr_dependencies(&cand)),
                None => failed = true,
            }
        }
        if failed {
            out.extend(self.return_dependency_fallback(
                &value,
                operands,
                callee_args,
                all_operand_deps,
            ));
        }
        out
    }

    fn return_dependency_fallback(
        &self,
        value: &ValueSet<'tcx>,
        operands: &[Option<CNumExpr<'tcx>>],
        callee_args: GenericArgsRef<'tcx>,
        all_operand_deps: &FxHashSet<Place<'tcx>>,
    ) -> FxHashSet<Place<'tcx>> {
        let deps = value.deps();
        if deps.is_empty() {
            return all_operand_deps.clone();
        }
        let mut out = FxHashSet::default();
        let mut failed = false;
        for p in deps {
            let p = self.inst_place(callee_args, &p);
            let i = p.local.as_usize();
            if i == 0 {
                failed = true;
                continue;
            }
            match instantiate_place(self.tcx, &p, operands) {
                Some(q) => {
                    out.insert(q);
                }
                None => {
                    let bare_const = p.projection.is_empty()
                        && matches!(operands.get(i - 1), Some(Some(CNumExpr::Const(_))));
                    failed |= !bare_const;
                }
            }
        }
        if failed {
            // A single failed formal-to-actual mapping must not be hidden by
            // other successful dependencies.
            out.extend(all_operand_deps.iter().copied());
        }
        out
    }

    /// Substitute every contract place rooted at `dst_local` with `expr`;
    /// contracts where substitution is impossible are dropped + flagged.
    fn subst_or_drop(
        &self,
        state: &mut ContractDomain<'tcx>,
        dst_local: Local,
        replacement: &Replacement<'tcx>,
    ) {
        let tcx = self.tcx;
        let mut new_set = FxHashSet::default();
        for c in state.set.drain() {
            match subst_contract_local(tcx, &c, dst_local, replacement) {
                Some(nc) => {
                    new_set.insert(bound_contract(nc, &mut state.flags));
                }
                None => state.flags.unresolved_local = true,
            }
        }
        state.set = new_set;
    }

    /// Special-transfer substitution that never drops: a contract the
    /// replacement cannot express stays untouched (still naming
    /// `dst_local`), so the regular penetration/kill path degrades it
    /// exactly as it did before the special transfer existed. Used by the
    /// slice-getter equations, which must never be less conservative than
    /// the path they replace.
    fn subst_or_keep(
        &self,
        state: &mut ContractDomain<'tcx>,
        dst_local: Local,
        replacement: &Replacement<'tcx>,
    ) {
        let tcx = self.tcx;
        let mut new_set = FxHashSet::default();
        for c in state.set.drain() {
            match subst_contract_local(tcx, &c, dst_local, replacement) {
                Some(nc) => new_set.insert(bound_contract(nc, &mut state.flags)),
                None => new_set.insert(c),
            };
        }
        state.set = new_set;
    }

    /// Degrade every place overlapping the just-overwritten `dst` to
    /// `InternalLocal`. Contracts are kept even if they currently have no
    /// signature place: earlier statements in this block may still resolve
    /// their caller temps. Extraction internalizes/drops what remains.
    /// Shared by partial-write statement effects, unsupported rvalues, and
    /// the call-return kill path.
    fn kill_overwritten(
        &self,
        state: &mut ContractDomain<'tcx>,
        dst: &Place<'tcx>,
        sources: &FxHashSet<Place<'tcx>>,
    ) {
        let mut replacement_sources = sources.clone();
        if !dst.projection.is_empty() && projections_supported(dst) {
            // A partial write also carries the address of the overwritten
            // field. Keep it when the rvalue has no place inputs (notably a
            // constant), otherwise an address-based contract would lose all
            // dependency on the base parameter.
            replacement_sources.insert(*dst);
        }
        let mut new_set = FxHashSet::default();
        let mut changed = false;
        let mut kept_partial = false;
        for c in state.set.drain() {
            let mut internalized = false;
            let kind = c
                .kind
                .map_exprs_tys(
                    &mut |e| {
                        let (new_e, changed_e) = internalize_overlapping(e, dst);
                        internalized |= changed_e;
                        Some(new_e)
                    },
                    &mut |t| t,
                )
                .expect("internalization never drops an expression");
            let mut depends = FxHashSet::default();
            for p in c.depends {
                if p.local != dst.local {
                    depends.insert(p);
                    continue;
                }
                match dependency_overwrite_relation(p.projection, dst.projection) {
                    Some(DependencyOverwrite::StrictParent) => {
                        // The write covers only part of this parent place.
                        // Its untouched fields still feed the post-write value;
                        // only the newly written field comes from `sources`.
                        depends.insert(p);
                        depends.extend(sources.iter().copied());
                    }
                    Some(DependencyOverwrite::Overwritten) => {
                        depends.extend(replacement_sources.iter().copied());
                    }
                    Some(DependencyOverwrite::Alias) => {
                        // Wildcard-Deref compatibility alone does not prove
                        // which side was overwritten. Preserve both sides.
                        depends.insert(p);
                        depends.extend(replacement_sources.iter().copied());
                    }
                    None => {
                        depends.insert(p);
                    }
                }
            }
            changed |= internalized;
            kept_partial |= internalized && kind.contains_internal_local();
            new_set.insert(ApiContract {
                kind,
                depends,
                origin: c.origin,
                provenance: c.provenance,
            });
        }
        state.set = new_set;
        if changed {
            state.flags.unsupported_assign = true;
        }
        if kept_partial {
            state.flags.partial_contract = true;
        }
    }

    /// WP-style substitution for Copy/Move/reborrow/const assignments:
    /// `IN = OUT[dst := src]`; any other rvalue kills contracts mentioning dst.
    fn statement_effect(&self, state: &mut ContractDomain<'tcx>, statement: &Statement<'tcx>) {
        let StatementKind::Assign(assign) = &statement.kind else {
            return;
        };
        let (dst, rvalue) = &**assign;
        let sources = rvalue_dependencies(self.tcx, rvalue)
            .into_iter()
            .map(|p| self.local_place(p))
            .collect();
        if !dst.projection.is_empty() {
            // Partial write: kill contracts on places overlapping the
            // overwritten projection (prefix-compatible); contracts on
            // forked-off fields/variants survive.
            self.kill_overwritten(state, dst, &sources);
            return;
        }
        // Transfer-time sanitize: drop contracts the just-established source
        // fact already guarantees, BEFORE the remaining contracts go through
        // substitution/kill (which would degrade them instead).
        if self.query.sanitize {
            let cx = self.sanitize_cx();
            let fact = match rvalue {
                // `p = r as *const T` with `r: &T`/`&mut T` (R1).
                Rvalue::Cast(_, Operand::Copy(p) | Operand::Move(p), cast_ty)
                    if cast_ty.is_raw_ptr()
                        && p.ty(&self.body.local_decls, self.tcx).ty.is_ref() =>
                {
                    Some(SanitizeFact::Reference {
                        destination: dst.local,
                        source: *p,
                    })
                }
                // `p = &raw const (*r)` — raw address-of a reference's referent (R2).
                Rvalue::RawPtr(_, p) => {
                    sanitize::reference_deref_source(&cx, p).map(|source| SanitizeFact::Reference {
                        destination: dst.local,
                        source,
                    })
                }
                _ => None,
            };
            if let Some(fact) = fact {
                sanitize::sanitize_destination(&cx, &mut state.set, &fact);
            }
        }
        let replacement: Option<Replacement<'tcx>> = match rvalue {
            Rvalue::Use(op, ..) => match self.local_operand(op) {
                Some(CNumExpr::Place(p)) => Some(Replacement::Place(p)),
                Some(CNumExpr::Const(n)) => Some(Replacement::Const(n)),
                _ => None,
            },
            // Pointer/reference casts preserve the address; integer casts
            // change the value and are not substituted through.
            Rvalue::Cast(_, op, cast_ty) => match op {
                Operand::Copy(p) | Operand::Move(p) if projections_supported(p) => {
                    let op_ty = p.ty(&self.body.local_decls, self.tcx).ty;
                    if cast_ty.is_raw_ptr() || op_ty.is_raw_ptr() || op_ty.is_ref() {
                        Some(Replacement::Place(*p))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            Rvalue::Ref(_, kind, p) if projections_supported(p) => {
                let kind = if matches!(kind, BorrowKind::Mut { .. }) {
                    AddrKind::Mut
                } else {
                    AddrKind::Shared
                };
                Some(Replacement::BorrowOf(self.local_place(*p), kind))
            }
            Rvalue::RawPtr(kind, p) if projections_supported(p) => {
                let kind = if matches!(kind, RawPtrKind::Mut) {
                    AddrKind::RawMut
                } else {
                    AddrKind::RawConst
                };
                Some(Replacement::BorrowOf(self.local_place(*p), kind))
            }
            Rvalue::CopyForDeref(p) if projections_supported(p) => {
                Some(Replacement::Place(self.local_place(*p)))
            }
            _ => None,
        };
        let dst_local = dst.local;
        match replacement {
            Some(target_expr) => {
                self.subst_or_drop(state, dst_local, &target_expr);
            }
            None => {
                // Unsupported rvalue: degrade places rooted at dst instead of
                // dropping the whole contract.
                self.kill_overwritten(state, &Place::from(dst_local), &sources);
            }
        }
    }

    fn terminator_effect(
        &self,
        state: &mut ContractDomain<'tcx>,
        terminator: &Terminator<'tcx>,
        location: Location,
    ) {
        let TerminatorKind::Call { func, args, .. } = &terminator.kind else {
            return;
        };
        let Some(callee_contracts) = self.declared_callee(func).and_then(|target| {
            self.query
                .query_call_contracts(target, self.typing_env, || self.resolve_callee(target))
        }) else {
            state.flags.indirect_call = true;
            return;
        };
        // Propagate flags upward.
        state.flags.recursion |= callee_contracts.flags.recursion;
        state.flags.indirect_call |= callee_contracts.flags.indirect_call;
        state.flags.unresolved_local |= callee_contracts.flags.unresolved_local;
        state.flags.unsupported_assign |= callee_contracts.flags.unsupported_assign;
        state.flags.unknown_return |= callee_contracts.flags.unknown_return;
        state.flags.partial_contract |= callee_contracts.flags.partial_contract;

        let operands: Vec<Option<CNumExpr<'tcx>>> =
            args.iter().map(|a| self.local_operand(&a.node)).collect();
        let mut actual_deps = FxHashSet::default();
        for arg in args {
            insert_operand_dependency(self.tcx, &arg.node, &mut actual_deps);
        }
        let actual_deps = actual_deps
            .into_iter()
            .map(|p| self.local_place(p))
            .collect();
        for c in &callee_contracts.contracts {
            // The queried summary is already in the root caller's type frame.
            let Some(mut substituted) = instantiate_args(self.tcx, c, &operands, &actual_deps)
            else {
                state.flags.unresolved_local = true;
                continue;
            };
            // Prepend this call edge to the provenance path.
            substituted
                .provenance
                .path
                .insert(0, (self.def_id, location));
            state
                .set
                .insert(bound_contract(substituted, &mut state.flags));
        }
    }

    fn local_place(&self, p: Place<'tcx>) -> Place<'tcx> {
        self.inst_place(self.generic_args, &p)
    }

    fn local_operand(&self, operand: &Operand<'tcx>) -> Option<CNumExpr<'tcx>> {
        operand_to_cexpr(operand).map(|expr| self.inst_expr(self.generic_args, &expr))
    }

    fn inst_ty(&self, args: GenericArgsRef<'tcx>, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(
            args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, t),
        )
    }

    fn sanitize_cx(&self) -> SanitizeCx<'tcx> {
        SanitizeCx {
            tcx: self.tcx,
            body: self.body,
            generic_args: self.generic_args,
            typing_env: self.typing_env,
        }
    }

    fn inst_place(&self, args: GenericArgsRef<'tcx>, p: &Place<'tcx>) -> Place<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(
            args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, *p),
        )
    }

    fn inst_expr(&self, args: GenericArgsRef<'tcx>, e: &CNumExpr<'tcx>) -> CNumExpr<'tcx> {
        match e {
            CNumExpr::Place(p) => CNumExpr::Place(self.inst_place(args, p)),
            CNumExpr::SizeOf(t) => CNumExpr::SizeOf(self.inst_ty(args, *t)),
            CNumExpr::AlignOf(t) => CNumExpr::AlignOf(self.inst_ty(args, *t)),
            CNumExpr::AddrOf { place, kind } => CNumExpr::AddrOf {
                place: self.inst_place(args, place),
                kind: *kind,
            },
            CNumExpr::Depend(places) => {
                CNumExpr::Depend(places.iter().map(|p| self.inst_place(args, p)).collect())
            }
            CNumExpr::Len(inner) => CNumExpr::Len(Box::new(self.inst_expr(args, inner))),
            CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
                op: *op,
                lhs: Box::new(self.inst_expr(args, lhs)),
                rhs: Box::new(self.inst_expr(args, rhs)),
            },
            CNumExpr::Const(n) => CNumExpr::Const(*n),
            CNumExpr::InternalLocal => CNumExpr::InternalLocal,
        }
    }
}

/// The value relation of `_0 ++ proj`, or `None`.
///
/// Exact fact keys win and may be imprecise, allowing callers to recover their
/// dependency sets. Otherwise the longest strict projection prefix is
/// projected by the remaining suffix (`project_expr`) and must be precise.
/// `Field` types are ignored when matching: mutation facts live in the
/// callee's generic frame, the query in the caller's.
fn ret_value_for<'tcx>(
    tcx: TyCtxt<'tcx>,
    summary: &MutationSummary<'tcx>,
    proj: &[PlaceElem<'tcx>],
) -> Option<ValueSet<'tcx>> {
    for (p, v) in &summary.values {
        if p.local != Local::ZERO {
            continue;
        }
        let fact = &p.projection[..];
        if fact.len() == proj.len()
            && fact
                .iter()
                .zip(proj.iter())
                .all(|(a, b)| elem_eq_ignore_ty(a, b))
        {
            return Some(v.clone());
        }
    }

    let mut best: Option<usize> = None;
    for (p, _) in &summary.values {
        if p.local != Local::ZERO {
            continue;
        }
        if let Some(len) = proj_prefix_len(&p.projection[..], proj) {
            if len < proj.len() && best.map_or(true, |b| len > b) {
                best = Some(len);
            }
        }
    }
    let len = best?;
    let value = summary.values.iter().find_map(|(p, v)| {
        (p.local == Local::ZERO && proj_prefix_len(&p.projection[..], proj) == Some(len))
            .then_some(v)
    })?;
    if !value.is_precise() {
        return None;
    }
    let suffix = &proj[len..];
    let mut exprs = FxHashSet::default();
    for candidate in &value.exprs {
        exprs.insert(project_expr(tcx, candidate, suffix)?);
    }
    Some(ValueSet {
        exprs,
        impact: FxHashSet::default(),
        widened: false,
    })
}

fn elem_eq_ignore_ty(a: &PlaceElem<'_>, b: &PlaceElem<'_>) -> bool {
    match (a, b) {
        (PlaceElem::Deref, PlaceElem::Deref) => true,
        (PlaceElem::Field(i, _), PlaceElem::Field(j, _)) => i == j,
        (PlaceElem::Downcast(_, v), PlaceElem::Downcast(_, w)) => v == w,
        _ => false,
    }
}

/// Is `a` a prefix of `b` (ignoring `Field` Ty)? Returns `a.len()`.
fn proj_prefix_len(a: &[PlaceElem<'_>], b: &[PlaceElem<'_>]) -> Option<usize> {
    if a.len() > b.len() {
        return None;
    }
    a.iter()
        .zip(b.iter())
        .all(|(x, y)| elem_eq_ignore_ty(x, y))
        .then_some(a.len())
}

/// Apply a projection suffix to a candidate value expression.
fn project_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    candidate: &CNumExpr<'tcx>,
    suffix: &[PlaceElem<'tcx>],
) -> Option<CNumExpr<'tcx>> {
    if suffix.is_empty() {
        return Some(candidate.clone());
    }
    match candidate {
        CNumExpr::Place(q) => {
            if q.projection.len() + suffix.len() > MAX_PROJ_LEN {
                return None;
            }
            let elems: Vec<PlaceElem<'tcx>> =
                q.projection.iter().chain(suffix.iter().copied()).collect();
            Some(CNumExpr::Place(Place {
                local: q.local,
                projection: tcx.mk_place_elems(&elems),
            }))
        }
        // `*(&q).rest` is `q.rest`: one leading Deref cancels the address.
        CNumExpr::AddrOf { place: q, .. } if matches!(suffix.first(), Some(PlaceElem::Deref)) => {
            let rest = &suffix[1..];
            if q.projection.len() + rest.len() > MAX_PROJ_LEN {
                return None;
            }
            let elems: Vec<PlaceElem<'tcx>> =
                q.projection.iter().chain(rest.iter().copied()).collect();
            Some(CNumExpr::Place(Place {
                local: q.local,
                projection: tcx.mk_place_elems(&elems),
            }))
        }
        _ => None,
    }
}

/// Collect destination-rooted value identities and address-of places.
fn collect_dst_places<'tcx>(
    e: &CNumExpr<'tcx>,
    dst: Local,
    identities: &mut Vec<Place<'tcx>>,
    addrof_places: &mut Vec<Place<'tcx>>,
) {
    match e {
        CNumExpr::Place(p) if p.local == dst => {
            if !identities.contains(p) {
                identities.push(*p);
            }
        }
        CNumExpr::AddrOf { place, .. } if place.local == dst => {
            if !addrof_places.contains(place) {
                addrof_places.push(*place);
            }
        }
        CNumExpr::Len(inner) => collect_dst_places(inner, dst, identities, addrof_places),
        CNumExpr::Binary { lhs, rhs, .. } => {
            collect_dst_places(lhs, dst, identities, addrof_places);
            collect_dst_places(rhs, dst, identities, addrof_places);
        }
        _ => {}
    }
}

fn contract_mentions_local(kind: &ApiContractKind<'_>, local: Local) -> bool {
    let mut mentions = false;
    kind.for_each_expr(&mut |e| mentions |= expr_mentions_local(e, local));
    mentions
}

fn expr_mentions_local(e: &CNumExpr<'_>, local: Local) -> bool {
    match e {
        CNumExpr::Place(p) => p.local == local,
        CNumExpr::AddrOf { place, .. } => place.local == local,
        CNumExpr::Depend(places) => places.iter().any(|p| p.local == local),
        CNumExpr::Len(inner) => expr_mentions_local(inner, local),
        CNumExpr::Binary { lhs, rhs, .. } => {
            expr_mentions_local(lhs, local) || expr_mentions_local(rhs, local)
        }
        _ => false,
    }
}

/// Enumerate every candidate assignment (Cartesian product). The caller has
/// already bounded the product by `MAX_TRANSFER_COMBOS`.
fn enumerate_assignments<'tcx>(
    groups: &[(Place<'tcx>, Vec<TransferCandidate<'tcx>>)],
    index: usize,
    current: &mut Vec<(Place<'tcx>, TransferCandidate<'tcx>)>,
    out: &mut Vec<Vec<(Place<'tcx>, TransferCandidate<'tcx>)>>,
) {
    if index == groups.len() {
        out.push(current.clone());
        return;
    }
    let (place, candidates) = &groups[index];
    for candidate in candidates {
        current.push((*place, candidate.clone()));
        enumerate_assignments(groups, index + 1, current, out);
        current.pop();
    }
}

/// Substitute destination occurrences with the chosen candidates. All
/// occurrences of one identity share the same candidate; different
/// identities were combined by the caller.
fn subst_dst_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    e: &CNumExpr<'tcx>,
    dst: Local,
    assignment: &[(Place<'tcx>, TransferCandidate<'tcx>)],
    failed: &mut bool,
) -> CNumExpr<'tcx> {
    match e {
        CNumExpr::Place(p) if p.local == dst => {
            match assignment.iter().find(|(identity, _)| identity == p) {
                Some((_, candidate)) => candidate.expr.clone(),
                None => {
                    *failed = true;
                    CNumExpr::InternalLocal
                }
            }
        }
        CNumExpr::AddrOf { place, kind } if place.local == dst => {
            // Value equality only implies memory identity through a pointer
            // deref: require a leading Deref and a Place candidate.
            if !matches!(place.projection.first(), Some(PlaceElem::Deref)) {
                *failed = true;
                return CNumExpr::InternalLocal;
            }
            let candidate = assignment
                .iter()
                .find(|(identity, _)| identity.local == dst && identity.projection.is_empty())
                .map(|(_, candidate)| candidate);
            let Some(candidate) = candidate else {
                *failed = true;
                return CNumExpr::InternalLocal;
            };
            let CNumExpr::Place(q) = &candidate.expr else {
                *failed = true;
                return CNumExpr::InternalLocal;
            };
            if q.projection.len() + place.projection.len() > MAX_PROJ_LEN {
                *failed = true;
                return CNumExpr::InternalLocal;
            }
            let elems: Vec<PlaceElem<'tcx>> =
                q.projection.iter().chain(place.projection.iter()).collect();
            CNumExpr::AddrOf {
                place: Place {
                    local: q.local,
                    projection: tcx.mk_place_elems(&elems),
                },
                kind: *kind,
            }
        }
        CNumExpr::Len(inner) => CNumExpr::Len(Box::new(subst_dst_expr(
            tcx, inner, dst, assignment, failed,
        ))),
        CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(subst_dst_expr(tcx, lhs, dst, assignment, failed)),
            rhs: Box::new(subst_dst_expr(tcx, rhs, dst, assignment, failed)),
        },
        _ => e.clone(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DependencyOverwrite {
    StrictParent,
    Overwritten,
    Alias,
}

fn dependency_overwrite_relation(
    dependency: &[PlaceElem<'_>],
    destination: &[PlaceElem<'_>],
) -> Option<DependencyOverwrite> {
    if !projections_compatible(dependency, destination) {
        return None;
    }
    if dependency.len() < destination.len() && proj_prefix_len(dependency, destination).is_some() {
        Some(DependencyOverwrite::StrictParent)
    } else if proj_prefix_len(destination, dependency).is_some() {
        Some(DependencyOverwrite::Overwritten)
    } else {
        Some(DependencyOverwrite::Alias)
    }
}

/// Prefix compatibility: one projection is a prefix of the other. `Field`
/// compares by index, `Downcast` by variant; a `Deref` is conservatively
/// compatible with anything (it may reach memory the other chain touches).
fn projections_compatible(a: &[PlaceElem<'_>], b: &[PlaceElem<'_>]) -> bool {
    for (ea, eb) in a.iter().zip(b.iter()) {
        let compatible = match (ea, eb) {
            (PlaceElem::Deref, _) | (_, PlaceElem::Deref) => true,
            (PlaceElem::Field(i, _), PlaceElem::Field(j, _)) => i == j,
            (PlaceElem::Downcast(_, v), PlaceElem::Downcast(_, w)) => v == w,
            _ => false,
        };
        if !compatible {
            return false;
        }
    }
    true // one side ran out: it is a prefix of the other
}

/// Run the fixpoint over `def_id`'s optimized MIR and extract the
/// signature-view contracts from IN[START_BLOCK].
///
/// `typing_env` is the env `generic_args` are well-formed in (the ROOT
/// caller's env for nested queries — see `query_contracts_in`), NOT
/// necessarily `def_id`'s own env; every instantiation/normalization below
/// happens in it.
///
/// Survival rule: out-of-signature places (`local > arg_count`) become
/// `InternalLocal`; the contract survives iff it still constrains at least
/// one signature place (Local(0)=return, Local(1..=arg_count)=parameters).
/// Surviving partial contracts are marked with `partial_contract`; contracts
/// with no signature place are dropped with `unresolved_local`.
pub(crate) fn run_body_dataflow<'tcx>(
    query: &ContractQuery<'tcx>,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> ApiContracts<'tcx> {
    let tcx = query.tcx;
    let body = tcx.optimized_mir(def_id);
    let analysis = ContractDataflow {
        tcx,
        def_id,
        generic_args,
        typing_env,
        body,
        query,
    };
    let sanitize_cx = analysis.sanitize_cx();
    let mut cursor = analysis
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);
    cursor.seek_to_block_start(BasicBlock::ZERO);
    let domain = cursor.get().clone();

    // Final type-invariant sanitize: retry the rules on the surviving
    // expression structure, BEFORE out-of-signature internalization and the
    // signature-place survival check (a satisfied contract must not be
    // degraded to `InternalLocal` or set incompleteness flags).
    let mut set = domain.set;
    if query.sanitize {
        sanitize::sanitize_final(&sanitize_cx, &mut set);
    }

    let arg_count = body.arg_count;
    let mut flags = domain.flags;
    let mut contracts: Vec<ApiContract<'tcx>> = Vec::new();
    for c in set {
        let mut internalized = false;
        let kind = c
            .kind
            .map_exprs_tys(
                &mut |e| {
                    let (new_e, changed) = internalize_out_of_signature(e, arg_count);
                    internalized |= changed;
                    Some(new_e)
                },
                &mut |t| t,
            )
            .expect("internalization never drops an expression");
        if !kind.has_signature_place(arg_count) {
            flags.unresolved_local = true;
            continue;
        }
        if internalized || kind.contains_internal_local() {
            flags.partial_contract = true;
        }
        let depends = c
            .depends
            .into_iter()
            .filter(|p| {
                let local = p.local.as_usize();
                (1..=arg_count).contains(&local)
            })
            .collect();
        contracts.push(ApiContract {
            kind,
            depends,
            origin: c.origin,
            provenance: c.provenance,
        });
    }
    contracts.sort_by_cached_key(|c| {
        let depends = canonical_depend(c.depends.iter().copied());
        format!(
            "{:?}|{:?}|{:?}|{:?}",
            c.kind, depends, c.origin, c.provenance
        )
    });
    ApiContracts { contracts, flags }
}

/// Replace every place in `e` that may alias the overwritten `dst` with an
/// opaque `InternalLocal`, preserving the surrounding expression structure.
fn internalize_overlapping<'tcx>(e: &CNumExpr<'tcx>, dst: &Place<'tcx>) -> (CNumExpr<'tcx>, bool) {
    match e {
        CNumExpr::Place(p)
            if p.local == dst.local && projections_compatible(p.projection, dst.projection) =>
        {
            (CNumExpr::InternalLocal, true)
        }
        CNumExpr::AddrOf { place, .. }
            if place.local == dst.local
                && projections_compatible(place.projection, dst.projection) =>
        {
            (CNumExpr::InternalLocal, true)
        }
        CNumExpr::Len(inner) => {
            let (inner, changed) = internalize_overlapping(inner, dst);
            (CNumExpr::Len(Box::new(inner)), changed)
        }
        CNumExpr::Binary { op, lhs, rhs } => {
            let (lhs, lhs_changed) = internalize_overlapping(lhs, dst);
            let (rhs, rhs_changed) = internalize_overlapping(rhs, dst);
            (
                CNumExpr::Binary {
                    op: *op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                lhs_changed || rhs_changed,
            )
        }
        _ => (e.clone(), false),
    }
}

/// Replace out-of-signature places (`local > arg_count`) with `InternalLocal`.
fn internalize_out_of_signature<'tcx>(
    e: &CNumExpr<'tcx>,
    arg_count: usize,
) -> (CNumExpr<'tcx>, bool) {
    match e {
        CNumExpr::Place(p) if p.local.as_usize() > arg_count => (CNumExpr::InternalLocal, true),
        CNumExpr::AddrOf { place, .. } if place.local.as_usize() > arg_count => {
            (CNumExpr::InternalLocal, true)
        }
        CNumExpr::Len(inner) => {
            let (inner, changed) = internalize_out_of_signature(inner, arg_count);
            (CNumExpr::Len(Box::new(inner)), changed)
        }
        CNumExpr::Binary { op, lhs, rhs } => {
            let (lhs, lhs_changed) = internalize_out_of_signature(lhs, arg_count);
            let (rhs, rhs_changed) = internalize_out_of_signature(rhs, arg_count);
            (
                CNumExpr::Binary {
                    op: *op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                lhs_changed || rhs_changed,
            )
        }
        _ => (e.clone(), false),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_abi::VariantIdx;

    #[test]
    fn deref_alias_is_not_definite_prefix() {
        let variant = PlaceElem::Downcast(None, VariantIdx::ZERO);
        let parent = [PlaceElem::Deref];
        let child = [PlaceElem::Deref, variant];
        assert_eq!(
            dependency_overwrite_relation(&parent, &child),
            Some(DependencyOverwrite::StrictParent)
        );
        assert_eq!(
            dependency_overwrite_relation(&child, &parent),
            Some(DependencyOverwrite::Overwritten)
        );

        // Deref's wildcard compatibility does not make either chain a real
        // prefix of the other, regardless of which chain is shorter.
        let short_alias = [variant];
        let long_alias = [PlaceElem::Deref, variant];
        assert!(projections_compatible(&short_alias, &long_alias));
        assert_eq!(
            dependency_overwrite_relation(&short_alias, &long_alias),
            Some(DependencyOverwrite::Alias)
        );
        assert_eq!(
            dependency_overwrite_relation(&long_alias, &short_alias),
            Some(DependencyOverwrite::Alias)
        );
    }
}
