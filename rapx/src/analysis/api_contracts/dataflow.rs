//! Intraprocedural backward dataflow (spec §"过程内数据流分析").

use itertools::Itertools;
use rustc_abi::Size;
use rustc_hash::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, CastKind, Const, ConstValue, Local, Location, Operand, Place, PlaceElem,
    Rvalue, Statement, StatementKind, Terminator, TerminatorKind,
    interpret::{GlobalAlloc, Scalar},
};
use rustc_middle::ty::{self, EarlyBinder, GenericArgsRef, TyCtxt, TypingEnv};

use rustc_mir_dataflow::fmt::DebugWithContext;
use rustc_mir_dataflow::{Analysis, Backward, JoinSemiLattice};

use super::contract::{ApiContracts, Contract, ContractSet, Incompleteness, kind_dependencies};
use super::expr::{
    Expr, MAX_PROJ_LEN, canonical_depend, insert_place_dependency, projections_supported,
};
use super::query::ContractQuery;
use super::sanitize::{self, SanitizeCx, SanitizeFact};
use crate::analysis::mutation::summary::{MutationSummary, ValueSet};
use crate::compat::Spanned;

pub(crate) fn instantiate_contract_types<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: GenericArgsRef<'tcx>,
    env: TypingEnv<'tcx>,
    contract: Contract<'tcx>,
) -> Contract<'tcx> {
    contract
        .map_exprs_tys(&mut |e| Some(e.instantiate(tcx, args, env)), &mut |t| {
            tcx.instantiate_and_normalize_erasing_regions(args, env, EarlyBinder::bind(tcx, t))
        })
        .unwrap()
}

fn bound_contract<'tcx>(contract: &mut Contract<'tcx>, flags: &mut Incompleteness) -> bool {
    // 大多数代入不会超限，不必再克隆整棵表达式树。
    let mut exceeds = false;
    contract.for_each_expr(&mut |e| exceeds |= !e.within_limits());
    if !exceeds {
        return false;
    }
    *contract = contract
        .map_exprs_tys(
            &mut |expr| {
                if !expr.within_limits() {
                    flags.partial_contract = true;
                    Some(Expr::unknown(expr.deps()))
                } else {
                    Some(expr.clone())
                }
            },
            &mut |ty| ty,
        )
        .unwrap();
    true
}

// 与 mutation 共用长度上限；这里需要精确投影，不能把索引截断成其父位置。
fn project<'tcx>(
    tcx: TyCtxt<'tcx>,
    base: Place<'tcx>,
    suffix: &[PlaceElem<'tcx>],
) -> Option<Place<'tcx>> {
    (base.projection.len() + suffix.len() <= MAX_PROJ_LEN).then(|| base.project_deeper(suffix, tcx))
}

/// Cap on the Cartesian product of multi-valued destination projections
/// expanded into contracts for one call.
const MAX_TRANSFER_COMBOS: usize = 64;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct ContractDomain<'tcx> {
    set: ContractSet<'tcx>,
    flags: Incompleteness,
}

impl Incompleteness {
    fn merge(&mut self, other: Self) {
        self.recursion |= other.recursion;
        self.indirect_call |= other.indirect_call;
        self.unresolved_local |= other.unresolved_local;
        self.unsupported_assign |= other.unsupported_assign;
        self.unknown_return |= other.unknown_return;
        self.partial_contract |= other.partial_contract;
    }
}

impl<'tcx> JoinSemiLattice for ContractDomain<'tcx> {
    fn join(&mut self, other: &Self) -> bool {
        let changed = self.set.join(&other.set);
        let old_flags = self.flags;
        self.flags.merge(other.flags);
        changed || old_flags != self.flags
    }
}

impl<'tcx> DebugWithContext<ContractDataflow<'_, 'tcx>> for ContractDomain<'tcx> {}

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

enum Substitution {
    Assignment,
    Getter,
}

struct TransferCandidate<'tcx> {
    expr: Expr<'tcx>,
}

fn subst_contract_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    c: &Contract<'tcx>,
    target: Local,
    replacement: &Expr<'tcx>,
    mode: &Substitution,
    flags: &mut Incompleteness,
) -> Option<Contract<'tcx>> {
    c.try_map_leaves(tcx, |leaf, dependency| {
        let Some(p) = leaf.mir_place().filter(|p| p.local == target) else {
            return Some(leaf.clone());
        };
        let stable_address = leaf.address().is_some() && !p.projection.contains(&PlaceElem::Deref);
        let value = if p.projection.is_empty()
            && let Some(src) = replacement.address()
            && matches!(&src.projection[..], [PlaceElem::Deref])
        {
            // Preserve the existing &*q simplification during the equivalence pass.
            Expr::read(tcx, Place::from(src.local))
        } else if (p.projection.is_empty() || replacement.mir_place().is_some())
            && let Some(v) = replacement.project(tcx, p.projection)
        {
            v
        } else {
            if matches!(mode, Substitution::Getter) {
                return None;
            }
            flags.unresolved_local |= !dependency && !stable_address;
            Expr::unknown(replacement.deps().into_iter().chain([p]))
        };
        Some(match value {
            _ if stable_address => leaf.with_observation(value.deps()),
            Expr::Read(q) => leaf.with_place(q),
            v => v,
        })
    })
}

// 对同一调用点，前置条件和返回值都只用原始实参同时代入一次。
struct CallInputs<'tcx> {
    tcx: TyCtxt<'tcx>,
    operands: Vec<Option<Expr<'tcx>>>,
    deps: FxHashSet<Place<'tcx>>,
}

impl<'tcx> CallInputs<'tcx> {
    fn operand(&self, p: Place<'tcx>) -> Option<&Expr<'tcx>> {
        // `_0` 是被调方的返回槽，不是调用方的局部变量。
        self.operands
            .get(p.local.as_usize().checked_sub(1)?)?
            .as_ref()
    }

    fn place(&self, p: Place<'tcx>) -> Option<Place<'tcx>> {
        let Expr::Read(src) = self.operand(p)? else {
            return None;
        };
        project(self.tcx, src.mir()?, p.projection)
    }

    // Return candidates must all succeed. Preconditions may lose a leaf, but
    // never keep a callee return slot or interpret it as a caller argument.
    fn leaf(
        &self,
        e: &Expr<'tcx>,
        dependency: bool,
        flags: Option<&mut Incompleteness>,
    ) -> Option<Expr<'tcx>> {
        let Some(p) = e.mir_place() else {
            return Some(e.clone());
        };
        if dependency {
            return Some(Expr::unknown(
                self.dependencies([p].into_iter().filter(|p| p.local != Local::ZERO)),
            ));
        }
        if p.local == Local::ZERO || p.local.as_usize() > self.operands.len() {
            return None;
        }
        if p.projection.is_empty()
            && matches!(e, Expr::Read(_))
            && let Some(v) = self.operand(p)
        {
            return Some(v.clone());
        }
        if let Some(place) = self.place(p) {
            return Some(Expr::at(self.tcx, place, |p| e.with_place(p)));
        }
        flags?.unresolved_local = true;
        Some(Expr::unknown(self.dependencies([p])))
    }

    fn dependencies(
        &self,
        places: impl IntoIterator<Item = Place<'tcx>>,
    ) -> FxHashSet<Place<'tcx>> {
        let mut out = FxHashSet::default();
        let mut missing = false;
        for p in places {
            if let Some(q) = self.place(p) {
                out.insert(q);
            } else if !p.projection.is_empty() || !matches!(self.operand(p), Some(Expr::Const(_))) {
                missing = true;
            }
        }
        // 即使其他形参成功映射，也不能漏掉无法精确表示的实参依赖。
        if missing {
            out.extend(self.deps.iter().copied());
        }
        out
    }

    fn return_deps(&self, value: Option<&ValueSet<'tcx>>) -> FxHashSet<Place<'tcx>> {
        let Some(value) = value else {
            return self.deps.clone();
        };
        let deps = value.deps();
        if deps.is_empty() && !value.is_precise() {
            return self.deps.clone();
        }
        self.dependencies(deps)
    }

    fn instantiate(
        &self,
        c: &Contract<'tcx>,
        flags: &mut Incompleteness,
    ) -> Option<Contract<'tcx>> {
        c.try_map_leaves(self.tcx, |e, dependency| {
            self.leaf(e, dependency, Some(flags))
        })
    }

    fn bound_groups(&self, groups: &mut [(Place<'tcx>, Vec<TransferCandidate<'tcx>>)]) -> bool {
        let combos = groups
            .iter()
            .fold(1usize, |n, (_, g)| n.saturating_mul(g.len()));
        if combos <= MAX_TRANSFER_COMBOS {
            return false;
        }
        for (_, candidates) in groups {
            let fallback = |ps: FxHashSet<_>| if ps.is_empty() { self.deps.clone() } else { ps };
            let inputs = fallback(candidates.iter().flat_map(|c| c.expr.deps()).collect());
            *candidates = vec![TransferCandidate {
                expr: Expr::unknown(inputs),
            }];
        }
        true
    }

    /// Transfer one contract across a call using the callee's precise return
    /// relation. Returns `(contracts, any_degraded)`; unresolvable value
    /// identities become `Unknown` and set `unknown_return`.
    fn transfer_contract(
        &self,
        c: &Contract<'tcx>,
        dst: Local,
        summary: &MutationSummary<'tcx>,
    ) -> (Vec<Contract<'tcx>>, bool) {
        let mut identities = Vec::new();
        c.for_each_leaf(|leaf| {
            let Some(p) = leaf.mir_place().filter(|p| p.local == dst) else {
                return;
            };
            let identity = if matches!(leaf, Expr::Read(_)) {
                p
            } else {
                Place::from(dst)
            };
            if !identities.contains(&identity) {
                identities.push(identity);
            }
        });

        let mut failed = false;
        let mut groups = Vec::new();
        for identity in identities {
            let value = ret_value_for(self.tcx, summary, &identity.projection);
            // 任一候选代入失败都意味着不再穷尽；不能只用成功的部分。
            let candidates = value
                .as_ref()
                .filter(|v| v.is_precise())
                .and_then(|v| {
                    v.exprs
                        .iter()
                        .sorted_by_cached_key(|e| format!("{e:?}"))
                        .map(|e| {
                            let expr = e
                                .try_map_leaves(self.tcx, &mut |leaf, dependency| {
                                    self.leaf(leaf, dependency, None)
                                })
                                .filter(Expr::is_exact)?;
                            Some(TransferCandidate { expr })
                        })
                        .collect::<Option<Vec<_>>>()
                })
                .unwrap_or_else(|| {
                    failed = true;
                    let depends = self.return_deps(value.as_ref());
                    vec![TransferCandidate {
                        expr: Expr::unknown(depends.iter().copied()),
                    }]
                });
            groups.push((identity, candidates));
        }

        failed |= self.bound_groups(&mut groups);
        // 空积也有一个空赋值；隐藏依赖仍须转移。
        let assignments = groups
            .iter()
            .map(|(place, candidates)| candidates.iter().map(move |c| (*place, c)))
            .multi_cartesian_product();
        let mut out = Vec::new();
        for assignment in assignments {
            let mut subst_failed = false;
            let selected = |p| {
                assignment
                    .iter()
                    .find(|(id, _)| *id == p)
                    .map(|(_, c)| &c.expr)
            };
            let sources = |p: Place<'tcx>| {
                if let Some(value) = selected(p) {
                    return value.deps();
                }
                let v = ret_value_for(self.tcx, summary, p.projection);
                self.return_deps(v.as_ref())
            };
            // P2b re-reads surviving slots only when transferring a return.
            let keep_slot = |p: Place<'tcx>| p.local != dst;
            let kind = c.map_leaves_observing(self.tcx, keep_slot, |leaf, dependency| {
                let Some(p) = leaf.mir_place().filter(|p| p.local == dst) else {
                    return leaf.clone();
                };
                if dependency {
                    // An opaque use has no value identity, even when an exact
                    // sibling reads the same slot in this assignment.
                    let v = ret_value_for(self.tcx, summary, p.projection);
                    return Expr::unknown(self.return_deps(v.as_ref()));
                }
                if matches!(leaf, Expr::Read(_)) {
                    return selected(p).expect("one choice per identity").clone();
                }
                // The address uses the returned base, but the projected contents
                // can have a more specific return relation.
                let base = selected(Place::from(dst)).expect("address base");
                let mut deps = sources(p);
                if p.projection.first() == Some(&PlaceElem::Deref)
                    && let Expr::Read(q) = base
                    && let Some(place) = q.mir().and_then(|q| project(self.tcx, q, p.projection))
                {
                    deps.insert(place);
                    return Expr::at(self.tcx, place, |q| leaf.with_place(q))
                        .with_observation(deps);
                }
                subst_failed = true;
                deps.extend(base.deps());
                Expr::unknown(deps)
            });
            failed |= subst_failed;
            // Keep the contract even if it currently has no signature place:
            // earlier statements in this block may still substitute caller
            // temps. Extraction internalizes/drops it once the fixpoint is
            // reached.
            out.push(kind);
        }
        (out, failed)
    }
}

#[derive(Clone, Copy)]
enum OverwriteMode<'tcx> {
    DirectAssign(ty::Ty<'tcx>),
    Conservative,
}

struct ContractDataflow<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &'tcx Body<'tcx>,
    query: &'a ContractQuery<'tcx>,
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
        location: Location,
    ) {
        self.statement_effect(state, statement, location);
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
        if state.set.is_empty() {
            return;
        }
        let location = self.body.terminator_loc(block);
        let mut sources = FxHashSet::default();
        if let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &self.body[block].terminator().kind
        {
            if destination.projection.is_empty()
                && let Some(target) = self.declared_callee(func)
                && self.transfer_return(state, destination.local, target, args)
            {
                return;
            }
            insert_operand_dependency(self.tcx, func, &mut sources);
            for arg in args {
                insert_operand_dependency(self.tcx, &arg.node, &mut sources);
            }
        }
        // 间接调用、部分写和其他返回边不能反推值，但仍须保留可能的输入。
        let sources = sources.into_iter().map(|p| self.local_place(p)).collect();
        return_places.for_each(|place| {
            self.kill_overwritten(
                state,
                &self.local_place(place),
                &sources,
                location,
                OverwriteMode::Conservative,
            )
        });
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

    fn transfer_getter(
        &self,
        state: &mut ContractDomain<'tcx>,
        destination: Local,
        callee: DefId,
        args: &[Spanned<Operand<'tcx>>],
    ) {
        if self.query.sanitize && Some(callee) == crate::def_id::nonnull_as_ptr() {
            sanitize::sanitize_destination(
                &self.sanitize_cx(),
                &mut state.set,
                &SanitizeFact::NonNullGetter { destination },
            );
            return;
        }
        let is_as_ptr = Some(callee) == crate::def_id::slice_as_ptr()
            || Some(callee) == crate::def_id::slice_as_mut_ptr();
        let is_len = Some(callee) == crate::def_id::slice_len();
        if !is_as_ptr && !is_len {
            return;
        }
        let Some(receiver) = args.first().and_then(|a| a.node.place()) else {
            return;
        };
        if !projections_supported(&receiver)
            || !receiver.ty(&self.body.local_decls, self.tcx).ty.is_ref()
        {
            return;
        }
        let receiver = self.local_place(receiver);
        // `--disable-sanitize` 只禁用消除，不禁用切片地址和长度的精确代入。
        if is_as_ptr && self.query.sanitize {
            sanitize::sanitize_destination(
                &self.sanitize_cx(),
                &mut state.set,
                &SanitizeFact::Reference {
                    destination,
                    source: receiver,
                },
            );
        }
        let receiver = Expr::read(self.tcx, receiver);
        let replacement = if is_len {
            Expr::Len(Box::new(receiver))
        } else {
            receiver
        };
        self.substitute(state, destination, replacement, Substitution::Getter);
    }

    fn transfer_return(
        &self,
        state: &mut ContractDomain<'tcx>,
        dst: Local,
        declared: (DefId, GenericArgsRef<'tcx>),
        args: &[Spanned<Operand<'tcx>>],
    ) -> bool {
        self.transfer_getter(state, dst, declared.0, args);
        if !state.set.keys().any(|c| mentions_local(c, dst)) {
            return true;
        }
        let Some((callee, callee_args)) = self.resolve_callee(declared) else {
            return false;
        };
        let inputs = self.call_inputs(args);
        // Mutation-driven transfer. Untransferable value identities degrade
        // to `Unknown` in place (never a may-set substitution).
        let summary =
            self.query
                .mutation()
                .query_mutations_in(callee, callee_args, self.typing_env);
        let mut unknown_return = false;
        let mut flags = state.flags;
        state.set = std::mem::take(&mut state.set).map_keys(|kind| {
            if !mentions_local(&kind, dst) {
                return vec![kind];
            }
            let (transferred, unknown) = inputs.transfer_contract(&kind, dst, &summary);
            unknown_return |= unknown;
            transferred
                .into_iter()
                .map(|kind| self.finish_transfer(kind, &mut flags))
                .collect()
        });
        state.flags = flags;
        state.flags.unknown_return |= unknown_return;
        true
    }

    fn finish_transfer(
        &self,
        mut kind: Contract<'tcx>,
        flags: &mut Incompleteness,
    ) -> Contract<'tcx> {
        bound_contract(&mut kind, flags);
        kind
    }

    fn substitute(
        &self,
        state: &mut ContractDomain<'tcx>,
        target: Local,
        replacement: Expr<'tcx>,
        mode: Substitution,
    ) {
        let mut flags = state.flags;
        state.set = std::mem::take(&mut state.set).map_keys(|kind| {
            if !mentions_local(&kind, target) {
                return vec![kind];
            }
            let result =
                subst_contract_local(self.tcx, &kind, target, &replacement, &mode, &mut flags);
            match result {
                Some(kind) => vec![self.finish_transfer(kind, &mut flags)],
                // getter 无法精确处理时保留原式，继续走正常返回值转移。
                None if matches!(mode, Substitution::Getter) => vec![kind],
                None => {
                    flags.unresolved_local = true;
                    Vec::new()
                }
            }
        });
        state.flags = flags;
    }

    /// Apply `mode` to places overlapping the just-overwritten `dst`.
    /// Conservative writes degrade them to `Unknown`; direct assignments can
    /// retain address facts and drop exactly satisfied content conditions.
    /// Contracts are kept even if they currently have no signature place:
    /// Shared by partial-write statement effects, unsupported rvalues, and
    /// the call-return kill path.
    fn kill_overwritten(
        &self,
        state: &mut ContractDomain<'tcx>,
        dst: &Place<'tcx>,
        sources: &FxHashSet<Place<'tcx>>,
        _location: Location,
        mode: OverwriteMode<'tcx>,
    ) {
        let mut replacement_sources = sources.clone();
        if !dst.projection.is_empty() && projections_supported(dst) {
            // A partial write also carries the address of the overwritten
            // field. Keep it when the rvalue has no place inputs (notably a
            // constant), otherwise an address-based contract would lose all
            // dependency on the base parameter.
            replacement_sources.insert(*dst);
        }
        let mut changed = false;
        state.set = std::mem::take(&mut state.set).map_keys(|kind| {
            let (kind, internalized) =
                overwrite_kind(self.tcx, &kind, dst, sources, &replacement_sources, mode);
            changed |= internalized;
            kind.into_iter().collect()
        });
        state.flags.unsupported_assign |= changed;
        state.flags.partial_contract |= changed;
    }

    /// WP-style substitution for Copy/Move/reborrow/const assignments:
    /// `IN = OUT[dst := src]`; any other rvalue kills contracts mentioning dst.
    fn statement_effect(
        &self,
        state: &mut ContractDomain<'tcx>,
        statement: &Statement<'tcx>,
        location: Location,
    ) {
        let StatementKind::Assign(assign) = &statement.kind else {
            return;
        };
        let (dst, rvalue) = &**assign;
        if state.set.is_empty() {
            return;
        }
        let sources = || {
            rvalue_dependencies(self.tcx, rvalue)
                .into_iter()
                .map(|p| self.local_place(p))
                .collect()
        };
        if !dst.projection.is_empty() {
            // A direct MIR write changes the contents at this location, not
            // its address or allocation. Other overwrite kinds stay conservative.
            let dst = self.local_place(*dst);
            let ty = dst.ty(&self.body.local_decls, self.tcx).ty;
            let ty = self.tcx.instantiate_and_normalize_erasing_regions(
                self.generic_args,
                self.typing_env,
                EarlyBinder::bind(self.tcx, ty),
            );
            self.kill_overwritten(
                state,
                &dst,
                &sources(),
                location,
                OverwriteMode::DirectAssign(ty),
            );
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
                        source: self.local_place(*p),
                    })
                }
                // `p = &raw const (*r)` — raw address-of a reference's referent (R2).
                Rvalue::RawPtr(_, p) => {
                    sanitize::reference_deref_source(&cx, &self.local_place(*p)).map(|source| {
                        SanitizeFact::Reference {
                            destination: dst.local,
                            source,
                        }
                    })
                }
                _ => None,
            };
            if let Some(fact) = fact {
                sanitize::sanitize_destination(&cx, &mut state.set, &fact);
            }
        }
        let replacement = match rvalue {
            Rvalue::Use(op, ..) => self.local_operand(op),
            Rvalue::Cast(kind, op @ Operand::Constant(_), cast_ty)
                if matches!(
                    kind,
                    CastKind::PtrToPtr | CastKind::PointerWithExposedProvenance
                ) && cast_ty.is_raw_ptr() =>
            {
                let ty = self.tcx.instantiate_and_normalize_erasing_regions(
                    self.generic_args,
                    self.typing_env,
                    EarlyBinder::bind(self.tcx, *cast_ty),
                );
                self.local_operand(op)
                    .map(|operand| Expr::Cast(*kind, Box::new(operand), ty))
            }
            // Pointer/reference casts preserve the address; integer casts
            // change the value and are not substituted through.
            Rvalue::Cast(_, op, cast_ty) => match op {
                Operand::Copy(p) | Operand::Move(p) if projections_supported(p) => {
                    let op_ty = p.ty(&self.body.local_decls, self.tcx).ty;
                    if cast_ty.is_raw_ptr() || op_ty.is_raw_ptr() || op_ty.is_ref() {
                        Some(Expr::read(self.tcx, self.local_place(*p)))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            Rvalue::Ref(_, kind, p) if projections_supported(p) => {
                Some(Expr::at(self.tcx, self.local_place(*p), |p| {
                    Expr::Ref(*kind, p)
                }))
            }
            Rvalue::RawPtr(kind, p) => {
                let raw_ty = self.body.local_decls[dst.local].ty;
                self.constant_raw_pointer(*p, raw_ty).or_else(|| {
                    projections_supported(p).then(|| {
                        Expr::at(self.tcx, self.local_place(*p), |p| Expr::RawPtr(*kind, p))
                    })
                })
            }
            Rvalue::CopyForDeref(p) if projections_supported(p) => {
                Some(Expr::read(self.tcx, self.local_place(*p)))
            }
            _ => None,
        };
        let dst_local = dst.local;
        match replacement {
            Some(target_expr) => {
                self.substitute(state, dst_local, target_expr, Substitution::Assignment);
            }
            None => {
                // Unsupported rvalue: degrade places rooted at dst instead of
                // dropping the whole contract.
                self.kill_overwritten(
                    state,
                    dst,
                    &sources(),
                    location,
                    OverwriteMode::Conservative,
                );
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
        state.flags.merge(callee_contracts.flags());
        if callee_contracts.is_empty() {
            return;
        }
        let inputs = self.call_inputs(args);
        for (kind, evidence) in callee_contracts.iter() {
            let Some(kind) = inputs.instantiate(kind, &mut state.flags) else {
                state.flags.unresolved_local = true;
                continue;
            };
            let kind = self.finish_transfer(kind, &mut state.flags);
            for evidence in evidence {
                let mut evidence = evidence.clone();
                // Prepend this call edge to every witness for the one semantic transfer.
                evidence.provenance.path.insert(0, (self.def_id, location));
                state.set.insert(kind.clone(), evidence);
            }
        }
    }

    fn call_inputs(&self, args: &[Spanned<Operand<'tcx>>]) -> CallInputs<'tcx> {
        let mut deps = FxHashSet::default();
        let operands = args
            .iter()
            .map(|arg| {
                insert_operand_dependency(self.tcx, &arg.node, &mut deps);
                self.local_operand(&arg.node)
            })
            .collect();
        CallInputs {
            tcx: self.tcx,
            operands,
            deps: deps.into_iter().map(|p| self.local_place(p)).collect(),
        }
    }

    fn local_place(&self, p: Place<'tcx>) -> Place<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, p),
        )
    }

    /// A local has a fixed constant value if its only write is one constant
    /// assignment and its own storage is never borrowed. A leading `Deref`
    /// borrows the pointee, not the pointer local's storage.
    fn constant_local(&self, local: Local) -> Option<Const<'tcx>> {
        let mut result = None;
        for data in self.body.basic_blocks.iter() {
            for statement in &data.statements {
                match &statement.kind {
                    StatementKind::Assign(assign) if assign.0.local == local => {
                        if result.is_some() || !assign.0.projection.is_empty() {
                            return None;
                        }
                        let Rvalue::Use(Operand::Constant(c), ..) = &assign.1 else {
                            return None;
                        };
                        result = Some(c.const_);
                    }
                    StatementKind::Assign(assign) => {
                        if let Rvalue::Ref(_, _, p)
                        | Rvalue::RawPtr(_, p)
                        | Rvalue::Reborrow(_, _, p) = &assign.1
                            && p.local == local
                            && p.projection.first() != Some(&PlaceElem::Deref)
                        {
                            return None;
                        }
                    }
                    StatementKind::SetDiscriminant { place, .. } if place.local == local => {
                        return None;
                    }
                    _ => {}
                }
            }
            match &data.terminator().kind {
                TerminatorKind::Call { destination, .. } if destination.local == local => {
                    return None;
                }
                TerminatorKind::Yield { .. } | TerminatorKind::InlineAsm { .. } => return None,
                _ => {}
            }
        }
        result
    }

    fn constant_raw_pointer(&self, place: Place<'tcx>, raw_ty: ty::Ty<'tcx>) -> Option<Expr<'tcx>> {
        let raw_ty = self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, raw_ty),
        );
        let ty::TyKind::RawPtr(pointee, _) = raw_ty.kind() else {
            return None;
        };
        if !pointee.is_sized(self.tcx, self.typing_env) {
            return None;
        }
        let base = self.constant_local(place.local)?;
        let Scalar::Ptr(ptr, size) = base.try_to_scalar()? else {
            return None;
        };
        let GlobalAlloc::Static(static_id) = self.tcx.global_alloc(ptr.provenance.alloc_id())
        else {
            return None;
        };
        if self.tcx.is_thread_local_static(static_id) {
            return None;
        }
        let byte_offset = match &place.projection[..] {
            [PlaceElem::Deref] => 0,
            [PlaceElem::Deref, elem] => {
                let index = match elem {
                    PlaceElem::Index(local) => {
                        let value = self.constant_local(*local)?.try_to_scalar_int()?;
                        u64::try_from(value.to_bits(value.size())).ok()?
                    }
                    PlaceElem::ConstantIndex {
                        offset,
                        from_end: false,
                        ..
                    } => *offset,
                    _ => return None,
                };
                let referent = base.ty().builtin_deref(true)?;
                let (ty::TyKind::Array(elem, _) | ty::TyKind::Slice(elem)) = referent.kind() else {
                    return None;
                };
                let layout = self
                    .tcx
                    .layout_of(self.typing_env.as_query_input(*elem))
                    .ok()?;
                index.checked_mul(layout.size.bytes())?
            }
            _ => return None,
        };
        ptr.prov_and_relative_offset()
            .1
            .bytes()
            .checked_add(byte_offset)?;
        let ptr = ptr.wrapping_offset(Size::from_bytes(byte_offset), &self.tcx);
        Some(Expr::Const(Const::Val(
            ConstValue::Scalar(Scalar::Ptr(ptr, size)),
            raw_ty,
        )))
    }

    fn local_operand(&self, operand: &Operand<'tcx>) -> Option<Expr<'tcx>> {
        match operand {
            Operand::Copy(p) | Operand::Move(p) if projections_supported(p) => {
                Some(Expr::read(self.tcx, self.local_place(*p)))
            }
            Operand::Constant(c)
                if c.const_.try_to_scalar().is_some_and(|scalar| match scalar {
                    Scalar::Int(_) => true,
                    Scalar::Ptr(ptr, _) => matches!(
                        self.tcx.global_alloc(ptr.provenance.alloc_id()),
                        GlobalAlloc::Static(def_id)
                            if !self.tcx.is_thread_local_static(def_id)
                    ),
                }) =>
            {
                Some(Expr::Const(c.const_).instantiate(
                    self.tcx,
                    self.generic_args,
                    self.typing_env,
                ))
            }
            _ => None,
        }
    }

    fn sanitize_cx(&self) -> SanitizeCx<'tcx> {
        SanitizeCx {
            tcx: self.tcx,
            body: self.body,
            generic_args: self.generic_args,
            typing_env: self.typing_env,
        }
    }
}

/// The value relation of `_0 ++ proj`, or `None`.
///
/// Exact fact keys win and may be imprecise, allowing callers to recover their
/// dependency sets. Otherwise the longest strict projection prefix is
/// projected by the remaining suffix (`project_expr`) and must be precise.
/// 按字段索引和枚举分支匹配，不把字段的类型注释当作位置身份。
fn ret_value_for<'tcx>(
    tcx: TyCtxt<'tcx>,
    summary: &MutationSummary<'tcx>,
    proj: &[PlaceElem<'tcx>],
) -> Option<ValueSet<'tcx>> {
    // 精确键优先，否则取最长前缀；有损的精确键也保留其依赖。
    let (suffix, value) = summary
        .ret_values()
        .filter_map(|(p, v)| {
            let len = proj_prefix_len(p.projection, proj)?;
            Some((&proj[len..], v))
        })
        .min_by_key(|(suffix, _)| suffix.len())?;
    if suffix.is_empty() {
        return Some(value.clone());
    }
    if !value.is_precise() {
        return None;
    }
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
    candidate: &Expr<'tcx>,
    suffix: &[PlaceElem<'tcx>],
) -> Option<Expr<'tcx>> {
    candidate.project(tcx, suffix)
}

fn mentions_local(c: &Contract<'_>, local: Local) -> bool {
    let mut found = false;
    c.for_each_expr(&mut |e| e.visit_places(|p| found |= p.local == local));
    found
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
/// `Unknown`; the contract survives iff it still constrains at least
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
    // degraded to `Unknown` or set incompleteness flags).
    let mut set = domain.set;
    if query.sanitize {
        sanitize::sanitize_final(&sanitize_cx, &mut set);
    }

    let arg_count = body.arg_count;
    let mut flags = domain.flags;
    let mut contracts = Vec::new();
    for (kind, evidence) in set {
        let Some(kind) = signature_kind(tcx, &kind, arg_count) else {
            flags.unresolved_local = true;
            continue;
        };
        for evidence in evidence {
            contracts.push((kind.clone(), evidence));
        }
    }
    contracts.sort_by_cached_key(|(kind, evidence)| {
        let depends = canonical_depend(kind_dependencies(kind));
        // Presentation order predates Expr: arithmetic, partial values, then reads.
        let kind_text = format!("{kind:?}");
        let name = kind_text
            .split_whitespace()
            .next()
            .unwrap_or_default()
            .to_owned();
        let mut order = Vec::new();
        kind.for_each_expr(&mut |expr| {
            order.push(match expr {
                Expr::Unknown(_) => 1,
                Expr::Read(_) | Expr::Len(_) | Expr::SizeOf(_) => 2,
                _ => 0,
            })
        });
        (
            name,
            order,
            format!(
                "{kind_text}|{depends:?}|{:?}|{:?}",
                evidence.origin, evidence.provenance
            ),
        )
    });
    ApiContracts::new(arg_count, contracts, flags)
}

fn signature_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    kind: &Contract<'tcx>,
    arg_count: usize,
) -> Option<Contract<'tcx>> {
    let mut anchor = false;
    kind.for_each_expr(&mut |e| anchor |= e.is_fixed_address());
    let kind = kind.map_leaves(tcx, |e, dependency| {
        if e.is_stack_slot_address() {
            let slot = e.address();
            // An observed slot is address identity, not an additional content source.
            return Expr::unknown(e.deps().into_iter().filter(|p| {
                p.local.as_usize() <= arg_count && (e.hidden().is_none() || Some(*p) != slot)
            }));
        }
        if let Some(p) = e.mir_place() {
            if p.local.as_usize() > arg_count || (dependency && p.local == Local::ZERO) {
                return Expr::unknown([]);
            }
            anchor |= !dependency;
        }
        e.clone()
    });
    anchor.then_some(kind)
}

fn overwrite_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    expr: &Expr<'tcx>,
    dst: &Place<'tcx>,
    sources: &FxHashSet<Place<'tcx>>,
    replacement_sources: &FxHashSet<Place<'tcx>>,
    preserve_address: bool,
) -> (Expr<'tcx>, bool) {
    let mut changed = false;
    let expr = expr
        .try_map_leaves(tcx, &mut |e: &Expr<'tcx>, dependency: bool| {
            let Some(p) = e.mir_place().filter(|p| p.local == dst.local) else {
                return Some(e.clone());
            };
            let Some(relation) = dependency_overwrite_relation(p.projection, dst.projection) else {
                return Some(e.clone());
            };
            if preserve_address && !dependency && e.address().is_some() {
                return Some(e.clone());
            }
            changed |= !dependency;
            let mut deps = match relation {
                DependencyOverwrite::StrictParent => sources.clone(),
                _ => replacement_sources.clone(),
            };
            if relation != DependencyOverwrite::Overwritten {
                deps.insert(p);
            }
            Some(Expr::unknown(deps))
        })
        .expect("infallible overwrite");
    (expr, changed)
}

fn exact_write_place<'tcx>(expr: &Expr<'tcx>, dst: &Place<'tcx>) -> bool {
    expr.address().is_some_and(|p| {
        p.local == dst.local
            && p.projection.len() == dst.projection.len()
            && proj_prefix_len(p.projection, dst.projection).is_some()
    })
}

fn overwrite_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    kind: &Contract<'tcx>,
    dst: &Place<'tcx>,
    sources: &FxHashSet<Place<'tcx>>,
    replacement_sources: &FxHashSet<Place<'tcx>>,
    mode: OverwriteMode<'tcx>,
) -> (Option<Contract<'tcx>>, bool) {
    let mut changed = false;
    let mut overwrite = |expr: &Expr<'tcx>, preserve_address: bool| {
        let (expr, degraded) = overwrite_expr(
            tcx,
            expr,
            dst,
            sources,
            replacement_sources,
            preserve_address,
        );
        changed |= degraded;
        expr
    };
    if let OverwriteMode::DirectAssign(write_ty) = mode {
        match kind {
            Contract::Init { ptr, ty, len }
                if *ty == write_ty && len.integer() == Some(1) && exact_write_place(ptr, dst) =>
            {
                return (None, false);
            }
            Contract::Typed { target, ty } if *ty == write_ty && exact_write_place(target, dst) => {
                return (None, false);
            }
            Contract::NonNull { ptr } => {
                let ptr = overwrite(ptr, true);
                return (Some(Contract::NonNull { ptr }), changed);
            }
            Contract::Align { ptr, ty } => {
                let ptr = overwrite(ptr, true);
                return (Some(Contract::Align { ptr, ty: *ty }), changed);
            }
            Contract::Allocated { ptr, ty, len } => {
                let ptr = overwrite(ptr, true);
                let len = overwrite(len, false);
                return (Some(Contract::Allocated { ptr, ty: *ty, len }), changed);
            }
            Contract::InBound { ptr, ty, len } => {
                let ptr = overwrite(ptr, true);
                let len = overwrite(len, false);
                return (Some(Contract::InBound { ptr, ty: *ty, len }), changed);
            }
            _ => {}
        }
    }
    let kind = kind
        .map_exprs_tys(&mut |expr| Some(overwrite(expr, false)), &mut |ty| ty)
        .expect("infallible overwrite");
    (Some(kind), changed)
}

#[cfg(test)]
pub(super) mod tests {
    use super::super::contract::{COrigin, ContractSet, Evidence, EvidenceSet};
    use super::*;
    use rustc_abi::VariantIdx;
    use rustc_hir::def_id::LOCAL_CRATE;

    fn witness(name: &str, block: usize) -> Evidence {
        let mut evidence = Evidence::new(LOCAL_CRATE.as_def_id());
        evidence.origin = Some(COrigin {
            name: name.into(),
            args: vec![],
            meaning: None,
        });
        evidence.provenance.path = vec![(
            LOCAL_CRATE.as_def_id(),
            Location {
                block: BasicBlock::from_usize(block),
                statement_index: 0,
            },
        )];
        evidence
    }

    #[test]
    fn evidence_join_changes_without_repeating_key_transfers() {
        let key = Contract::NonNull {
            ptr: Expr::Read(super::super::expr::PlaceExpr::local(Local::from_usize(1))),
        };
        let a = witness("a", 0);
        let b = witness("b", 1);
        let mut left = ContractDomain::default();
        let mut right = ContractDomain::default();
        left.set.insert(key.clone(), a.clone());
        right.set.insert(key.clone(), b.clone());
        assert!(left.join(&right));
        assert!(!left.join(&right));
        let (joined_key, evidence) = left.set.iter().next().unwrap();
        assert_eq!(joined_key, &key);
        assert_eq!(evidence, &EvidenceSet::from_iter([a.clone(), b.clone()]));
        assert_eq!(evidence.iter().collect::<Vec<_>>(), vec![&a, &b]);

        let mut transfers = 0;
        let mapped = left.set.clone().map_keys(|kind| {
            transfers += 1;
            vec![kind]
        });
        assert_eq!(transfers, 1);
        assert_eq!(mapped, left.set);

        left.set.retain(|_| false);
        assert!(left.set.is_empty());
    }

    #[test]
    fn unknown_dependencies_are_normalized_semantic_keys() {
        let a = Place::from(Local::from_usize(1));
        let b = Place::from(Local::from_usize(2));
        let key = |places: Vec<_>| Contract::NonNull {
            ptr: Expr::unknown(places),
        };
        let mut set = ContractSet::default();
        set.insert(key(vec![a, b, a]), witness("ab", 0));
        set.insert(key(vec![b, a]), witness("ba", 1));
        set.insert(key(vec![a]), witness("a", 2));
        assert_eq!(set.iter().count(), 2);
        assert_eq!(set.iter().next().unwrap().1.len(), 2);
        assert_eq!(set.iter().nth(1).unwrap().1.len(), 1);
    }

    pub(in super::super) fn check_transfers<'tcx>(tcx: TyCtxt<'tcx>) {
        use super::super::expr::MAX_EXPR_DEPTH;
        use rustc_middle::mir::{Const, RawPtrKind};
        let place = |i| Place::from(Local::from_usize(i));
        let (ret, a, b, x) = (place(0), place(1), place(2), place(3));
        let read = |p| Expr::read(tcx, p);
        let init = |ptr, len| Contract::Init {
            ptr,
            ty: tcx.types.u8,
            len,
        };
        let inputs = CallInputs {
            tcx,
            operands: vec![Some(read(b)), Some(read(a)), None],
            deps: [a, b, x].into_iter().collect(),
        };
        let mut flags = Incompleteness::default();
        let partial = init(read(a), Expr::unknown([b, x]));
        let mapped = inputs.instantiate(&partial, &mut flags).unwrap();
        assert_eq!(mapped, init(read(b), Expr::unknown([a, b, x])));
        assert!(
            inputs
                .instantiate(&init(read(ret), read(a)), &mut flags)
                .is_none()
        );
        let one = Expr::Const(Const::from_usize(tcx, 1));
        let mapped = subst_contract_local(
            tcx,
            &partial,
            x.local,
            &one,
            &Substitution::Assignment,
            &mut flags,
        )
        .unwrap();
        assert_eq!(mapped, init(read(a), Expr::unknown([b])));
        assert!(signature_kind(tcx, &init(read(x), Expr::unknown([a])), 2).is_none());

        let address = Expr::at(tcx, x, |p| Expr::RawPtr(RawPtrKind::Const, p));
        let copied = subst_contract_local(
            tcx,
            &init(address, read(a)),
            x.local,
            &read(b),
            &Substitution::Assignment,
            &mut flags,
        )
        .unwrap();
        let Contract::Init { ptr, .. } = &copied else {
            unreachable!()
        };
        assert_eq!(ptr.address(), Some(x));
        let partial = init(Expr::unknown([b]), read(a));
        assert_eq!(signature_kind(tcx, &copied, 3), Some(partial.clone()));
        assert_eq!(kind_dependencies(&copied), [a, b].into_iter().collect());
        assert_eq!(signature_kind(tcx, &copied, 2), Some(partial));

        let external = init(
            Expr::at(tcx, b.project_deeper(&[PlaceElem::Deref], tcx), |p| {
                Expr::RawPtr(RawPtrKind::Const, p)
            }),
            read(a),
        );
        assert_eq!(signature_kind(tcx, &external, 2), Some(external));

        // Backwards order: get(a); x = b; sink(&x, count) crosses the
        // return with an observed slot. Reversing the statements does not.
        let mut get = MutationSummary::default();
        get.values.insert(ret, ValueSet::from_expr(read(b))); // formal 2 maps to a
        let through_get = |c: &Contract<'tcx>| {
            let (mut out, failed) = inputs.transfer_contract(c, a.local, &get);
            assert!(!failed && out.len() == 1);
            out.pop().unwrap()
        };
        let write = |c: &Contract<'tcx>, value: &Expr<'tcx>| {
            subst_contract_local(
                tcx,
                c,
                x.local,
                value,
                &Substitution::Assignment,
                &mut Incompleteness::default(),
            )
            .unwrap()
        };
        let sink = init(
            Expr::at(tcx, x, |p| Expr::RawPtr(RawPtrKind::Const, p)),
            read(a),
        );
        assert_eq!(
            kind_dependencies(&through_get(&copied)),
            [a, b, x].into_iter().collect()
        );
        assert_eq!(
            kind_dependencies(&through_get(&write(&sink, &one))),
            [a, x].into_iter().collect()
        );
        assert_eq!(write(&through_get(&sink), &read(b)), copied);
        assert_eq!(write(&copied, &one), copied);

        let deep = x.project_deeper(&[PlaceElem::Deref; MAX_PROJ_LEN], tcx);
        let src = b.project_deeper(&[PlaceElem::Deref], tcx);
        let projected = init(read(a), read(deep));
        let project = |mode| {
            subst_contract_local(
                tcx,
                &projected,
                x.local,
                &read(src),
                mode,
                &mut Incompleteness::default(),
            )
        };
        assert!(project(&Substitution::Getter).is_none());
        let mapped = project(&Substitution::Assignment).unwrap();
        assert_eq!(mapped, init(read(a), Expr::unknown([deep, src])));
        assert_eq!(
            signature_kind(tcx, &mapped, 2),
            Some(init(read(a), Expr::unknown([src])))
        );
        let long = (0..MAX_EXPR_DEPTH).fold(Expr::unknown([b]), |e, _| Expr::Len(Box::new(e)));
        let mut contract = init(read(a), long);
        assert!(bound_contract(&mut contract, &mut flags));
        assert_eq!(contract, init(read(a), Expr::unknown([b])));

        let field =
            |i| b.project_deeper(&[PlaceElem::Downcast(None, VariantIdx::from_usize(i))], tcx);
        let (dst, sibling) = (field(0), field(1));
        let overwrite = |len| {
            overwrite_kind(
                tcx,
                &init(read(sibling), len),
                &dst,
                &[a].into_iter().collect(),
                &[dst, a].into_iter().collect(),
                OverwriteMode::Conservative,
            )
        };
        for (before, after) in [
            (b, vec![b, a]),
            (dst, vec![dst, a]),
            (src, vec![src, dst, a]),
        ] {
            let expected = init(read(sibling), Expr::unknown(after));
            assert_eq!(overwrite(read(before)), (Some(expected.clone()), true));
            assert_eq!(overwrite(Expr::unknown([before])), (Some(expected), false));
        }
        check_returns(&inputs, &init(read(a), Expr::unknown([x])), x);
    }

    fn check_returns<'tcx>(inputs: &CallInputs<'tcx>, hidden: &Contract<'tcx>, x: Place<'tcx>) {
        let tcx = inputs.tcx;
        let ret = Place::from(Local::ZERO);
        let a = Place::from(Local::from_usize(1));
        let b = Place::from(Local::from_usize(2));
        let read = |p| Expr::read(tcx, p);
        let mut summary = MutationSummary::default();
        let mut values = ValueSet::from_expr(read(a));
        values.join(&ValueSet::from_expr(read(b)));
        summary.values.insert(ret, values.clone());
        let (out, failed) = inputs.transfer_contract(hidden, x.local, &summary);
        assert!(!failed && out.len() == 1); // empty product
        assert_eq!(kind_dependencies(&out[0]), [a, b].into_iter().collect());
        let exact = Contract::Init {
            ptr: read(x),
            ty: tcx.types.u8,
            len: Expr::unknown([x]),
        };
        let (out, failed) = inputs.transfer_contract(&exact, x.local, &summary);
        assert!(!failed && out.len() == 2);
        // pick(a,b) is both a precise pointer and an opaque length input.
        // The two witnesses differ, but both opaque lengths depend on a and b.
        for ptr in [a, b] {
            let expected = Contract::Init {
                ptr: read(ptr),
                ty: tcx.types.u8,
                len: Expr::unknown([a, b]),
            };
            assert_eq!(kind_dependencies(&expected), [a, b].into_iter().collect());
            assert!(out.contains(&expected));
        }
        values.join(&ValueSet::from_expr(read(x))); // one unmappable actual
        summary.values.insert(ret, values);
        let (out, failed) = inputs.transfer_contract(&exact, x.local, &summary);
        assert!(failed && out.len() == 1);
        assert_eq!(kind_dependencies(&out[0]), inputs.deps);

        let group = |n: usize| {
            (0..n)
                .map(|i| TransferCandidate {
                    expr: read(if i == 0 { a } else { b }),
                })
                .collect::<Vec<_>>()
        };
        let mut groups = [(a, group(4)), (b, group(4)), (x, group(4))];
        assert!(!inputs.bound_groups(&mut groups));
        assert_eq!(groups.iter().map(|(_, g)| g.len()).product::<usize>(), 64);
        let mut groups = [(a, group(5)), (b, group(13))];
        assert!(inputs.bound_groups(&mut groups));
        for (_, candidates) in groups {
            assert_eq!(candidates.len(), 1);
            assert_eq!(candidates[0].expr, Expr::unknown([a, b]));
        }
    }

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
