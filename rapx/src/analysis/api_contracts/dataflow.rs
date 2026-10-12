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

use super::contract::{ApiContract, ApiContracts, CNumExpr, Incompleteness};
use super::query::ContractQuery;

/// Cap on projection-chain length after substitution: bounds the contract
/// universe so loop-carried substitution (`_3=_4; _4=_3`) cannot diverge.
/// (Approximates the spec's "substitution depth 8".)
pub(crate) const MAX_PROJ_LEN: usize = 8;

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
        changed || self.flags != old
    }
}

impl<'tcx> DebugWithContext<ContractDataflow<'_, 'tcx>> for ContractDomain<'tcx> {}

/// Projection whitelist: only Deref/Field/Downcast can appear in contracts.
fn projections_supported<'tcx>(place: &Place<'tcx>) -> bool {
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

/// Substitute every place with local == `target` inside one contract.
/// None = substitution impossible (const under projections / chain too
/// long): the caller drops the contract.
fn subst_contract_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    c: &ApiContract<'tcx>,
    target: Local,
    replacement: &CNumExpr<'tcx>,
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

fn subst_expr_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    expr: &CNumExpr<'tcx>,
    target: Local,
    replacement: &CNumExpr<'tcx>,
) -> Option<CNumExpr<'tcx>> {
    Some(match expr {
        CNumExpr::Place(p) => {
            if p.local != target {
                return Some(CNumExpr::Place(*p));
            }
            match replacement {
                CNumExpr::Place(src) => {
                    if src.projection.len() + p.projection.len() > MAX_PROJ_LEN {
                        return None;
                    }
                    let elems: Vec<PlaceElem<'tcx>> =
                        src.projection.iter().chain(p.projection.iter()).collect();
                    let projection = tcx.mk_place_elems(&elems);
                    CNumExpr::Place(Place {
                        local: src.local,
                        projection,
                    })
                }
                CNumExpr::Const(n) => {
                    if !p.projection.is_empty() {
                        return None;
                    }
                    CNumExpr::Const(*n)
                }
                _ => unreachable!("replacements are only Place/Const"),
            }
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

fn instantiate_expr_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    expr: &CNumExpr<'tcx>,
    operands: &[Option<CNumExpr<'tcx>>],
) -> Option<CNumExpr<'tcx>> {
    Some(match expr {
        CNumExpr::Place(p) => {
            let i = p.local.as_usize();
            if i == 0 {
                return None; // callee return value
            }
            if i <= operands.len() {
                match &operands[i - 1] {
                    None => return None,
                    Some(CNumExpr::Const(n)) => {
                        if !p.projection.is_empty() {
                            return None;
                        }
                        CNumExpr::Const(*n)
                    }
                    Some(CNumExpr::Place(src)) => {
                        if src.projection.len() + p.projection.len() > MAX_PROJ_LEN {
                            return None;
                        }
                        let elems: Vec<PlaceElem<'tcx>> =
                            src.projection.iter().chain(p.projection.iter()).collect();
                        let projection = tcx.mk_place_elems(&elems);
                        CNumExpr::Place(Place {
                            local: src.local,
                            projection,
                        })
                    }
                    _ => unreachable!("operands are only Place/Const"),
                }
            } else {
                // Not a parameter slot (already a caller local): untouched.
                CNumExpr::Place(*p)
            }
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
    })
}

pub(crate) struct ContractDataflow<'a, 'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    pub(crate) def_id: DefId,
    pub(crate) generic_args: GenericArgsRef<'tcx>,
    pub(crate) typing_env: TypingEnv<'tcx>,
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
        _block: BasicBlock,
        return_places: rustc_middle::mir::CallReturnPlaces<'_, 'tcx>,
    ) {
        // The call writes its destination: contracts mentioning it constrain
        // the POST-call value and must not flow backward past the call.
        return_places.for_each(|place| self.kill_overwritten(state, &place));
    }
}

impl<'a, 'tcx> ContractDataflow<'a, 'tcx> {
    /// Kill every contract whose place overlaps the just-overwritten `dst`
    /// (same local, projection-prefix-compatible); flag the kill. Shared by
    /// the partial-write statement effect and the call-return effect.
    fn kill_overwritten(&self, state: &mut ContractDomain<'tcx>, dst: &Place<'tcx>) {
        let before = state.set.len();
        state.set.retain(|c| {
            let mut overlaps = false;
            c.kind
                .for_each_expr(&mut |e| overlaps |= expr_overlaps_place(e, dst));
            !overlaps
        });
        if state.set.len() != before {
            state.flags.unsupported_assign = true;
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
        let replacement: Option<CNumExpr<'tcx>> = match rvalue {
            Rvalue::Use(op, ..) => operand_to_cexpr(op),
            Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) | Rvalue::CopyForDeref(p)
                if projections_supported(p) =>
            {
                Some(CNumExpr::Place(*p))
            }
            _ => None,
        };
        let dst_local = dst.local;
        match replacement {
            Some(target_expr) => {
                let tcx = self.tcx;
                let mut new_set = FxHashSet::default();
                for c in state.set.drain() {
                    match subst_contract_local(tcx, &c, dst_local, &target_expr) {
                        Some(nc) => {
                            new_set.insert(nc);
                        }
                        None => state.flags.unresolved_local = true,
                    }
                }
                state.set = new_set;
            }
            None => {
                // Unsupported rvalue: kill contracts mentioning dst.
                let before = state.set.len();
                state.set.retain(|c| {
                    let mut mentions = false;
                    c.kind
                        .for_each_expr(&mut |e| mentions |= expr_mentions_local(e, dst_local));
                    !mentions
                });
                if state.set.len() != before {
                    state.flags.unsupported_assign = true;
                }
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
        let Some((callee, raw_callee_args)) = (match func {
            Operand::Constant(c) => match c.ty().kind() {
                ty::FnDef(def_id, args) => Some((*def_id, *args)),
                _ => None,
            },
            _ => None,
        }) else {
            state.flags.indirect_call = true;
            return;
        };
        // rustc >= 1.99 wraps FnDef generic args in a Binder (see compat::args_get).
        #[cfg(rapx_ge_99)]
        let raw_callee_args = raw_callee_args.skip_binder();
        let callee_args = self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, raw_callee_args),
        );
        let callee_contracts = self.query.query_contracts(callee, callee_args);
        // Propagate flags upward.
        state.flags.recursion |= callee_contracts.flags.recursion;
        state.flags.indirect_call |= callee_contracts.flags.indirect_call;
        state.flags.unresolved_local |= callee_contracts.flags.unresolved_local;
        state.flags.unsupported_assign |= callee_contracts.flags.unsupported_assign;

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
            CNumExpr::Len(inner) => CNumExpr::Len(Box::new(self.inst_expr(args, inner))),
            CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
                op: *op,
                lhs: Box::new(self.inst_expr(args, lhs)),
                rhs: Box::new(self.inst_expr(args, rhs)),
            },
            CNumExpr::Const(n) => CNumExpr::Const(*n),
        }
    }
}

fn expr_mentions_local(e: &CNumExpr<'_>, local: Local) -> bool {
    match e {
        CNumExpr::Place(p) => p.local == local,
        CNumExpr::Len(inner) => expr_mentions_local(inner, local),
        CNumExpr::Binary { lhs, rhs, .. } => {
            expr_mentions_local(lhs, local) || expr_mentions_local(rhs, local)
        }
        _ => false,
    }
}

/// Does the expression hold a place overlapping `dst` (same local and
/// projection-prefix-compatible)?
fn expr_overlaps_place(e: &CNumExpr<'_>, dst: &Place<'_>) -> bool {
    match e {
        CNumExpr::Place(p) => {
            p.local == dst.local && projections_compatible(p.projection, dst.projection)
        }
        CNumExpr::Len(inner) => expr_overlaps_place(inner, dst),
        CNumExpr::Binary { lhs, rhs, .. } => {
            expr_overlaps_place(lhs, dst) || expr_overlaps_place(rhs, dst)
        }
        _ => false,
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
/// Survival rule: every place in the contract must have `local <= arg_count`
/// (Local(0)=return, Local(1..=arg_count)=parameters) and at least one place
/// must exist; otherwise the contract constrains nothing at the API boundary
/// and is dropped with `unresolved_local`.
pub(crate) fn run_body_dataflow<'tcx>(
    query: &ContractQuery<'tcx>,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> ApiContracts<'tcx> {
    let tcx = query.tcx;
    let body = tcx.optimized_mir(def_id);
    let typing_env = TypingEnv::post_analysis(tcx, def_id);
    let analysis = ContractDataflow {
        tcx,
        def_id,
        generic_args,
        typing_env,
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
        let mut has_place = false;
        let mut out_of_signature = false;
        c.kind.for_each_expr(&mut |e| {
            visit_expr_places(e, &mut |p| {
                has_place = true;
                if p.local.as_usize() > arg_count {
                    out_of_signature = true;
                }
            })
        });
        if out_of_signature || !has_place {
            flags.unresolved_local = true;
            continue;
        }
        contracts.push(c);
    }
    contracts.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
    ApiContracts { contracts, flags }
}

fn visit_expr_places<'tcx>(e: &CNumExpr<'tcx>, f: &mut dyn FnMut(&Place<'tcx>)) {
    match e {
        CNumExpr::Place(p) => f(p),
        CNumExpr::Len(inner) => visit_expr_places(inner, f),
        CNumExpr::Binary { lhs, rhs, .. } => {
            visit_expr_places(lhs, f);
            visit_expr_places(rhs, f);
        }
        _ => {}
    }
}
