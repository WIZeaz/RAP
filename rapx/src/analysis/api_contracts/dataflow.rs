//! Intraprocedural backward dataflow (spec §"过程内数据流分析").

use rustc_hash::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, Location, Operand, Place, PlaceElem, Rvalue, Statement, StatementKind,
    Terminator, TerminatorKind,
};
use rustc_middle::ty::{self, EarlyBinder, GenericArgsRef, TyCtxt, TypingEnv};
use rustc_mir_dataflow::fmt::DebugWithContext;
use rustc_mir_dataflow::{Analysis, Backward, JoinSemiLattice};

use super::contract::{ApiContract, ApiContractKind, ApiContracts, CNumExpr, Incompleteness};
use super::query::ContractQuery;
use super::ret_expr_table;
use crate::analysis::mutation::summary::{MutationSummary, ValueSet};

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

/// What a local stands for in a WP substitution.
pub(crate) enum Replacement<'tcx> {
    /// Plain value/place copy (`_3 = _1`, casts, penetration templates).
    Place(Place<'tcx>),
    /// A (re)borrow `_3 = &X` / `&raw X`: a contract on `_3` with a leading
    /// `Deref` cancels the borrow (`*(&X) ≡ X`); without a leading `Deref`
    /// the contract talks about the address value itself, so `_3 ≡ X` under
    /// the address-of convention.
    BorrowOf(Place<'tcx>),
    /// A scalar constant.
    Const(u128),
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
    Some(ApiContract {
        kind,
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
        Replacement::BorrowOf(src) => match p.projection.split_first() {
            // `*(&X).rest` ≡ `X.rest`: cancel one leading Deref.
            Some((PlaceElem::Deref, rest)) => (src.projection, rest),
            // Address-of convention: the borrow's address value is
            // the referent's address.
            None => (src.projection, &[]),
            // A field/variant of the reference value itself: not
            // expressible.
            Some(_) => return None,
        },
        Replacement::Const(_) => return None,
    };
    if src_proj.len() + rest.len() > MAX_PROJ_LEN {
        return None;
    }
    let elems: Vec<PlaceElem<'tcx>> = src_proj.iter().chain(rest.iter()).copied().collect();
    Some(Place {
        local: match replacement {
            Replacement::Place(src) | Replacement::BorrowOf(src) => src.local,
            Replacement::Const(_) => unreachable!(),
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
            _ => CNumExpr::Place(subst_place_local(tcx, p, target, replacement)?),
        },
        CNumExpr::AddrOf { place, kind } => CNumExpr::AddrOf {
            place: subst_place_local(tcx, place, target, replacement)?,
            kind: *kind,
        },
        CNumExpr::Depend(places) => {
            let mut out = Vec::with_capacity(places.len());
            for p in places {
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
) -> Option<ApiContract<'tcx>> {
    let kind = c.kind.map_exprs_tys(
        &mut |expr| instantiate_expr_args(tcx, expr, operands),
        &mut |ty| ty,
    )?;
    Some(ApiContract {
        kind,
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
        let penetrated = self.try_penetration(state, block);
        if !penetrated {
            // The call writes its destination: contracts mentioning it
            // constrain the POST-call value and must not flow backward
            // past the call.
            return_places.for_each(|place| self.kill_overwritten(state, &place));
        }
    }
}

impl<'a, 'tcx> ContractDataflow<'a, 'tcx> {
    /// Resolve a call's func operand to `(callee_def_id, callee_args)` with
    /// the callee's generic args already instantiated into this caller's
    /// generic context.
    fn resolve_callee(&self, func: &Operand<'tcx>) -> Option<(DefId, GenericArgsRef<'tcx>)> {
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

    /// Penetration through whitelisted std getters (see `ret_expr_table`):
    /// substitute the call destination with the callee's return expression
    /// (instantiated at the call site) instead of killing. Returns true iff
    /// penetration happened.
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
        let Some((callee, callee_args)) = self.resolve_callee(func) else {
            return false;
        };
        // Partial writes are not transferred; the kill path degrades them.
        if !destination.projection.is_empty() {
            return false;
        }
        // Gate: only query mutation when a contract constrains the
        // destination value. The kill path is a no-op otherwise.
        if !state
            .set
            .iter()
            .any(|c| contract_mentions_local(&c.kind, destination.local))
        {
            return true;
        }
        let operands: Vec<Option<CNumExpr<'tcx>>> =
            args.iter().map(|a| operand_to_cexpr(&a.node)).collect();

        // Fast path: whitelisted getters with one exact return expression.
        if let Some(template) = ret_expr_table::return_expr_for(self.tcx, callee) {
            // Instantiate types embedded in the template (e.g. Field
            // projection types mention the callee's generic params).
            let template = self.inst_expr(callee_args, &template);
            let Some(expr) = instantiate_expr_args(self.tcx, &template, &operands) else {
                return false;
            };
            let replacement = match expr {
                CNumExpr::Place(p) => Replacement::Place(p),
                CNumExpr::Const(n) => Replacement::Const(n),
                _ => return false,
            };
            self.subst_or_drop(state, destination.local, &replacement);
            return true;
        }

        // Mutation-driven transfer. Build the replacement set first: if any
        // affected contract cannot be transferred, leave `state` untouched
        // and let the kill path degrade it.
        let summary = self.query.mutation().query_mutations_in(
            callee,
            callee_args,
            self.typing_env,
        );
        let mut new_set = FxHashSet::default();
        for c in state.set.iter() {
            if !contract_mentions_local(&c.kind, destination.local) {
                new_set.insert(c.clone());
                continue;
            }
            let Some(transferred) = self.transfer_contract(
                c,
                destination.local,
                &summary,
                &operands,
                callee_args,
            ) else {
                return false;
            };
            new_set.extend(transferred);
        }
        state.set = new_set;
        true
    }

    /// Transfer one contract across a call using the callee's precise return
    /// relation. `None` = not expressible; the caller falls back to the
    /// kill/degrade path.
    fn transfer_contract(
        &self,
        c: &ApiContract<'tcx>,
        dst: Local,
        summary: &MutationSummary<'tcx>,
        operands: &[Option<CNumExpr<'tcx>>],
        callee_args: GenericArgsRef<'tcx>,
    ) -> Option<Vec<ApiContract<'tcx>>> {
        let mut identities: Vec<Place<'tcx>> = Vec::new();
        let mut has_addrof = false;
        c.kind
            .for_each_expr(&mut |e| collect_dst_places(e, dst, &mut identities, &mut has_addrof));
        if identities.is_empty() {
            return Some(vec![c.clone()]);
        }
        // Whole-destination values only in this task; projections and
        // address-of places are handled later.
        if has_addrof || identities.iter().any(|p| !p.projection.is_empty()) {
            return None;
        }
        let value = ret_value_for(self.tcx, summary, &[])?;
        let mut candidates: Vec<CNumExpr<'tcx>> = value.exprs.iter().cloned().collect();
        candidates.sort_by_cached_key(|e| format!("{e:?}"));
        if candidates.len() > MAX_TRANSFER_COMBOS {
            return None;
        }
        let mut instantiated = Vec::with_capacity(candidates.len());
        for cand in candidates {
            let cand = self.inst_expr(callee_args, &cand);
            // Instantiate the CANDIDATE only (callee params -> call
            // operands). Never run this over the whole caller contract.
            let cand = instantiate_expr_args(self.tcx, &cand, operands)?;
            instantiated.push(cand);
        }
        let mut out = Vec::with_capacity(instantiated.len());
        for cand in instantiated {
            let kind = c
                .kind
                .map_exprs_tys(&mut |e| Some(subst_dst_expr(e, dst, &cand)), &mut |t| t)
                .expect("ret substitution never drops an expression");
            out.push(ApiContract {
                kind,
                origin: c.origin.clone(),
                provenance: c.provenance.clone(),
            });
        }
        Some(out)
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
                    new_set.insert(nc);
                }
                None => state.flags.unresolved_local = true,
            }
        }
        state.set = new_set;
    }

    /// Degrade every place overlapping the just-overwritten `dst` to
    /// `InternalLocal`; drop contracts that lose every signature place.
    /// Shared by partial-write statement effects, unsupported rvalues, and
    /// the call-return kill path.
    fn kill_overwritten(&self, state: &mut ContractDomain<'tcx>, dst: &Place<'tcx>) {
        let arg_count = self.body.arg_count;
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
            if !internalized {
                new_set.insert(c);
                continue;
            }
            changed = true;
            if kind.has_signature_place(arg_count) {
                kept_partial |= kind.contains_internal_local();
                new_set.insert(ApiContract {
                    kind,
                    origin: c.origin,
                    provenance: c.provenance,
                });
            }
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
        if !dst.projection.is_empty() {
            // Partial write: kill contracts on places overlapping the
            // overwritten projection (prefix-compatible); contracts on
            // forked-off fields/variants survive.
            self.kill_overwritten(state, dst);
            return;
        }
        let replacement: Option<Replacement<'tcx>> = match rvalue {
            Rvalue::Use(op, ..) => match operand_to_cexpr(op) {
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
            Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) | Rvalue::CopyForDeref(p)
                if projections_supported(p) =>
            {
                Some(Replacement::BorrowOf(*p))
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
                self.kill_overwritten(state, &Place::from(dst_local));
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
        let Some((callee, callee_args)) = self.resolve_callee(func) else {
            state.flags.indirect_call = true;
            return;
        };
        let callee_contracts = self
            .query
            .query_contracts_in(callee, callee_args, self.typing_env);
        // Propagate flags upward.
        state.flags.recursion |= callee_contracts.flags.recursion;
        state.flags.indirect_call |= callee_contracts.flags.indirect_call;
        state.flags.unresolved_local |= callee_contracts.flags.unresolved_local;
        state.flags.unsupported_assign |= callee_contracts.flags.unsupported_assign;
        state.flags.unknown_return |= callee_contracts.flags.unknown_return;
        state.flags.partial_contract |= callee_contracts.flags.partial_contract;

        let operands: Vec<Option<CNumExpr<'tcx>>> =
            args.iter().map(|a| operand_to_cexpr(&a.node)).collect();
        for c in &callee_contracts.contracts {
            // Instantiate types (incl. Tys embedded in place projections) with
            // the call-site (callee) args: callee contracts may carry the
            // callee's own generic params (e.g. from JSON leaf annotations),
            // and `callee_args` is their replacement source already expressed
            // in this caller's context.
            let Some(instantiated) = c
                .kind
                .map_exprs_tys(&mut |e| Some(self.inst_expr(callee_args, e)), &mut |t| {
                    self.inst_ty(callee_args, t)
                })
            else {
                continue; // inst_expr never fails today
            };
            let c = ApiContract {
                kind: instantiated,
                origin: c.origin.clone(),
                provenance: c.provenance.clone(),
            };
            // Simultaneous arg substitution (see Global Constraints).
            let Some(mut substituted) = instantiate_args(self.tcx, &c, &operands) else {
                state.flags.unresolved_local = true;
                continue;
            };
            // Prepend this call edge to the provenance path.
            substituted
                .provenance
                .path
                .insert(0, (self.def_id, location));
            state.set.insert(substituted);
        }
    }

    fn inst_ty(&self, args: GenericArgsRef<'tcx>, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(
            args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, t),
        )
    }

    fn inst_expr(&self, args: GenericArgsRef<'tcx>, e: &CNumExpr<'tcx>) -> CNumExpr<'tcx> {
        match e {
            CNumExpr::Place(p) => {
                CNumExpr::Place(self.tcx.instantiate_and_normalize_erasing_regions(
                    args,
                    self.typing_env,
                    EarlyBinder::bind(self.tcx, *p),
                ))
            }
            CNumExpr::SizeOf(t) => CNumExpr::SizeOf(self.inst_ty(args, *t)),
            CNumExpr::AlignOf(t) => CNumExpr::AlignOf(self.inst_ty(args, *t)),
            CNumExpr::AddrOf { place, kind } => CNumExpr::AddrOf {
                place: self.tcx.instantiate_and_normalize_erasing_regions(
                    args,
                    self.typing_env,
                    EarlyBinder::bind(self.tcx, *place),
                ),
                kind: *kind,
            },
            CNumExpr::Depend(places) => CNumExpr::Depend(
                places
                    .iter()
                    .map(|p| {
                        self.tcx.instantiate_and_normalize_erasing_regions(
                            args,
                            self.typing_env,
                            EarlyBinder::bind(self.tcx, *p),
                        )
                    })
                    .collect(),
            ),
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

/// The precise value of `_0 ++ proj`, or `None`. This task supports only the
/// whole return value; Task 3 adds prefix/projection lookup.
fn ret_value_for<'tcx>(
    _tcx: TyCtxt<'tcx>,
    summary: &MutationSummary<'tcx>,
    proj: &[PlaceElem<'tcx>],
) -> Option<ValueSet<'tcx>> {
    if !proj.is_empty() {
        return None;
    }
    summary
        .values
        .iter()
        .find(|(p, _)| p.local == Local::ZERO && p.projection.is_empty())
        .map(|(_, v)| v)
        .filter(|v| v.is_precise())
        .cloned()
}

/// Collect destination-rooted value identities (places). `has_addrof` marks
/// an occurrence inside an `AddrOf` place, which needs place-level transfer.
fn collect_dst_places<'tcx>(
    e: &CNumExpr<'tcx>,
    dst: Local,
    out: &mut Vec<Place<'tcx>>,
    has_addrof: &mut bool,
) {
    match e {
        CNumExpr::Place(p) if p.local == dst => {
            if !out.contains(p) {
                out.push(*p);
            }
        }
        CNumExpr::AddrOf { place, .. } if place.local == dst => {
            *has_addrof = true;
        }
        CNumExpr::Len(inner) => collect_dst_places(inner, dst, out, has_addrof),
        CNumExpr::Binary { lhs, rhs, .. } => {
            collect_dst_places(lhs, dst, out, has_addrof);
            collect_dst_places(rhs, dst, out, has_addrof);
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

/// Replace every `Place(dst)` occurrence with the same candidate (one
/// candidate per value identity in this task, i.e. simultaneous choice).
fn subst_dst_expr<'tcx>(
    e: &CNumExpr<'tcx>,
    dst: Local,
    candidate: &CNumExpr<'tcx>,
) -> CNumExpr<'tcx> {
    match e {
        CNumExpr::Place(p) if p.local == dst => candidate.clone(),
        CNumExpr::AddrOf { place, .. } if place.local == dst => CNumExpr::InternalLocal,
        CNumExpr::Len(inner) => {
            CNumExpr::Len(Box::new(subst_dst_expr(inner, dst, candidate)))
        }
        CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(subst_dst_expr(lhs, dst, candidate)),
            rhs: Box::new(subst_dst_expr(rhs, dst, candidate)),
        },
        _ => e.clone(),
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
    let mut cursor = analysis
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);
    cursor.seek_to_block_start(BasicBlock::ZERO);
    let domain = cursor.get().clone();

    let arg_count = body.arg_count;
    let mut flags = domain.flags;
    let mut contracts: Vec<ApiContract<'tcx>> = Vec::new();
    for c in domain.set {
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
        contracts.push(ApiContract {
            kind,
            origin: c.origin,
            provenance: c.provenance,
        });
    }
    contracts.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
    ApiContracts { contracts, flags }
}

/// Replace every place in `e` that may alias the overwritten `dst` with an
/// opaque `InternalLocal`, preserving the surrounding expression structure.
fn internalize_overlapping<'tcx>(
    e: &CNumExpr<'tcx>,
    dst: &Place<'tcx>,
) -> (CNumExpr<'tcx>, bool) {
    match e {
        CNumExpr::Place(p)
            if p.local == dst.local
                && projections_compatible(p.projection, dst.projection) =>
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
        CNumExpr::Place(p) if p.local.as_usize() > arg_count => {
            (CNumExpr::InternalLocal, true)
        }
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
