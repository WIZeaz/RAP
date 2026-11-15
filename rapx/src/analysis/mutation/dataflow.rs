//! Intraprocedural forward dataflow (spec §"过程内数据流分析").
//!
//! The domain is a flow-sensitive value store: every place assigned in the
//! body gets a `ValueSet` describing where its value came from. Signature
//! places (`local >= 1`, through a `Deref`) that are written become the
//! caller-visible mutation facts of the summary.

use rustc_abi::FieldIdx;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    AggregateKind, BinOp, Body, BorrowKind, Local, Location, Operand, Place, PlaceElem, RawPtrKind,
    Rvalue, Statement, StatementKind, Terminator, TerminatorKind, UnOp,
};
use rustc_middle::ty::{GenericArgsRef, Ty, TyCtxt, TyKind, TypingEnv};
use rustc_mir_dataflow::fmt::DebugWithContext;
use rustc_mir_dataflow::{Analysis, Forward, JoinSemiLattice};

use super::query::MutationQuery;
use super::summary::{
    Incompleteness, MAX_CANDIDATES, MAX_EXPR_DEPTH, MutationSummary, ResolveOutcome, ValueSet,
    append_projection, canonical_depend, expr_depth, is_observable, is_ptr_like_ty,
    is_ptr_wrapper_ty, resolve_place, visit_leaves,
};
use crate::analysis::api_contracts::contract::{AddrKind, CNumExpr};
use crate::verify::contract::types::NumericBinOp;

#[cfg(not(rapx_has_skip_norm_wip))]
use crate::compat::SkipNormWip;

#[derive(Clone)]
pub(crate) struct MutationDomain<'tcx> {
    /// The query context (only used by joins to resolve one-sided keys).
    pub(crate) tcx: TyCtxt<'tcx>,
    pub(crate) arg_count: usize,
    /// True only for the uninitialized lattice bottom (`bottom_value`), where
    /// a missing key is "no information" rather than "the parameter's initial
    /// value". The entry block is a real (non-bottom) empty state.
    pub(crate) is_bottom: bool,
    /// temp local -> 它作为指针指向的签名 place 集合（pointee 语义）。
    pub(crate) derivation: FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    /// Flow-sensitive value store: MIR place -> value relation.
    pub(crate) store: FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
    /// Parameters that have been rebound by an assignment (no longer identity).
    pub(crate) rebound: FxHashSet<Local>,
    pub(crate) flags: Incompleteness,
}

// `tcx`/`arg_count` are query context, not lattice content: equality and
// debugging ignore them. (`DebugWithContext` requires `Debug`; `TyCtxt` has
// no `Debug` impl, hence the manual implementation.)
impl std::fmt::Debug for MutationDomain<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MutationDomain")
            .field("is_bottom", &self.is_bottom)
            .field("derivation", &self.derivation)
            .field("store", &self.store)
            .field("rebound", &self.rebound)
            .field("flags", &self.flags)
            .finish()
    }
}

impl PartialEq for MutationDomain<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.is_bottom == other.is_bottom && self.content_eq(other)
    }
}
impl Eq for MutationDomain<'_> {}

impl<'tcx> JoinSemiLattice for MutationDomain<'tcx> {
    fn join(&mut self, other: &Self) -> bool {
        // Bottom is the lattice identity. It must not be treated as "the
        // entry state": reading a missing parameter key there would inject
        // the parameter's initial value into every block's first join.
        if other.is_bottom {
            return false;
        }
        if self.is_bottom {
            let changed = !self.content_eq(other);
            *self = other.clone();
            return changed;
        }
        let mut changed = false;

        // Join the value store BEFORE touching derivation/rebound: a key
        // missing on one side is read using that side's pre-join arrays.
        let keys: FxHashSet<Place<'tcx>> = self
            .store
            .keys()
            .chain(other.store.keys())
            .copied()
            .collect();
        let mut new_store = FxHashMap::default();
        for k in keys {
            let read_self = MutationDomain::read_direct_in(
                self.tcx,
                self.arg_count,
                &self.store,
                &self.derivation,
                &self.rebound,
                &k,
                0,
            );
            let read_other = MutationDomain::read_direct_in(
                other.tcx,
                other.arg_count,
                &other.store,
                &other.derivation,
                &other.rebound,
                &k,
                0,
            );
            let v = match (self.store.get(&k), other.store.get(&k)) {
                (Some(a), Some(b)) => {
                    let mut v = a.clone();
                    v.join(b);
                    v
                }
                (Some(a), None) => {
                    let mut v = a.clone();
                    if let Some(m) = read_other {
                        v.join(&m);
                    }
                    v
                }
                (None, Some(b)) => {
                    let mut v = b.clone();
                    if let Some(m) = read_self {
                        v.join(&m);
                    }
                    v
                }
                (None, None) => continue,
            };
            new_store.insert(k, v);
        }
        if new_store != self.store {
            changed = true;
            self.store = new_store;
        }

        for (local, set) in &other.derivation {
            if set.is_empty() {
                // 空派生条目是 Call transfer 种下的“逃逸指针” marker（I2）。
                // 必须与普通派生一样跨 block 传播，否则写穿逃逸指针的语句
                // 会静默漏 flag；首次物化按 lattice 增长计入 changed。
                if !self.derivation.contains_key(local) {
                    self.derivation.insert(*local, FxHashSet::default());
                    changed = true;
                }
                continue;
            }
            let entry = self.derivation.entry(*local).or_default();
            for p in set {
                changed |= entry.insert(*p);
            }
        }
        for r in &other.rebound {
            changed |= self.rebound.insert(*r);
        }
        let old = self.flags;
        self.flags.or_assign(&other.flags);
        changed || self.flags != old
    }
}

impl<'tcx> DebugWithContext<MutationDataflow<'_, 'tcx>> for MutationDomain<'tcx> {}

pub(crate) struct MutationDataflow<'a, 'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    pub(crate) generic_args: GenericArgsRef<'tcx>,
    pub(crate) typing_env: TypingEnv<'tcx>,
    pub(crate) arg_count: usize,
    /// 正在分析的 body（`derive_from_rvalue` 需要 `local_decls` 做类型判断）。
    pub(crate) body: &'tcx Body<'tcx>,
    pub(crate) query: &'a MutationQuery<'tcx>,
}

impl<'tcx> Analysis<'tcx> for MutationDataflow<'_, 'tcx> {
    type Domain = MutationDomain<'tcx>;
    const NAME: &'static str = "MutationDataflow";
    type Direction = Forward;

    fn bottom_value(&self, _body: &Body<'tcx>) -> Self::Domain {
        let mut bottom = self.empty();
        bottom.is_bottom = true;
        bottom
    }

    fn initialize_start_block(&self, _body: &Body<'tcx>, state: &mut Self::Domain) {
        // The entry block state is a real (initial-value) state, not bottom.
        state.is_bottom = false;
        // Seed the derivation of pointer parameters with their pointee. The
        // identity fast path in `resolve_place` still applies while the
        // parameter is not rebound.
        for k in 1..=self.arg_count {
            let local = Local::from_usize(k);
            let ty = self.body.local_decls[local].ty;
            if is_ptr_like_ty(self.tcx, ty) {
                let pointee = Place {
                    local,
                    projection: self.tcx.mk_place_elems(&[PlaceElem::Deref]),
                };
                state
                    .derivation
                    .insert(local, FxHashSet::from_iter([pointee]));
            }
        }
    }

    fn apply_primary_statement_effect(
        &self,
        state: &mut Self::Domain,
        statement: &Statement<'tcx>,
        _location: Location,
    ) {
        match &statement.kind {
            StatementKind::Assign(assign) => {
                let (dst, rvalue) = &**assign;
                let starts_deref = matches!(dst.projection.first(), Some(PlaceElem::Deref));
                match rvalue {
                    Rvalue::Aggregate(kind, ops) if self.aggregate_supported(kind) => {
                        self.decompose_aggregate(state, dst, kind, ops.iter());
                    }
                    // Checked arithmetic is `BinaryOp` with a `*WithOverflow`
                    // op and a `(T, bool)` destination (this toolchain has no
                    // separate `Rvalue::CheckedBinaryOp`).
                    Rvalue::BinaryOp(op, ops) if is_overflow_bin_op(*op) => {
                        let (a, b) = &**ops;
                        let v = self.eval_binary(state, op, a, b);
                        let tup_ty = dst.ty(&self.body.local_decls, self.tcx).ty;
                        let (t0, t1) = match tup_ty.kind() {
                            TyKind::Tuple(ts) => (ts[0], ts[1]),
                            _ => return,
                        };
                        let f0 = self.field_place(*dst, 0, t0);
                        let f1 = self.field_place(*dst, 1, t1);
                        self.write_concrete(state, f0, v);
                        self.write_concrete(state, f1, ValueSet::unknown(Default::default()));
                    }
                    _ => {
                        // Aggregate literals are built in a temp and then
                        // moved to the real destination; propagate the field
                        // facts through that move instead of collapsing the
                        // whole value to unknown.
                        let structural = self.copy_field_facts(state, dst, rvalue);
                        let v = if structural {
                            None
                        } else {
                            Some(self.eval_rvalue(state, rvalue))
                        };
                        if starts_deref {
                            if let Some(v) = v {
                                self.record_write(state, dst, v);
                            }
                        } else {
                            if let Some(v) = v {
                                self.write_concrete(state, *dst, v);
                            }
                            // Only a whole-local write changes what the local
                            // denotes. A partial write (`_3.0 = ...`) leaves
                            // the local's pointer derivation alone (store
                            // invalidation handles the value).
                            if dst.projection.is_empty() {
                                state.derivation.remove(&dst.local);
                                let is_param = (1..=self.arg_count).contains(&dst.local.as_usize());
                                if let Some(d) = self.derive_from_rvalue(state, rvalue) {
                                    state.derivation.insert(dst.local, d);
                                } else if is_param {
                                    state.derivation.insert(dst.local, FxHashSet::default());
                                }
                                if is_param {
                                    state.rebound.insert(dst.local);
                                }
                            }
                        }
                    }
                }
            }
            StatementKind::StorageDead(local) => {
                // Parameters have no storage lifetime; only temps are cleared.
                if local.as_usize() > self.arg_count {
                    state.store.retain(|k, _| k.local != *local);
                    state.derivation.remove(local);
                    state.rebound.remove(local);
                }
            }
            _ => {}
        }
    }

    fn apply_primary_terminator_effect<'mir>(
        &self,
        state: &mut Self::Domain,
        terminator: &'mir Terminator<'tcx>,
        _location: Location,
    ) {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &terminator.kind
        else {
            return;
        };

        // Argument value relations in the caller frame. Read before the
        // destination is invalidated (an argument may name the destination).
        // Constant operands keep their value too: table templates such as
        // `ValueTemplate::Arg(k)` must propagate a literal to the callee write
        // (`Cell::set(1)` -> `mutates: self.cell = 1`).
        let actual_values: Vec<Option<ValueSet<'tcx>>> = args
            .iter()
            .map(|a| Some(self.eval_operand(state, &a.node)))
            .collect();
        let actual_places: Vec<Option<Place<'tcx>>> = args.iter().map(|a| a.node.place()).collect();
        let arg_deps: FxHashSet<Place<'tcx>> = actual_values
            .iter()
            .flatten()
            .flat_map(|v| v.deps())
            .collect();

        state.derivation.remove(&destination.local);

        use rustc_middle::ty::{self, EarlyBinder};
        let Some((callee, raw_callee_args)) = (match func {
            Operand::Constant(c) => match c.ty().kind() {
                ty::FnDef(def_id, args) => Some((*def_id, *args)),
                _ => None,
            },
            _ => None,
        }) else {
            // Indirect call: destination depends on the function pointer and
            // every actual; existing invalidation is extended to the value
            // store.
            state.flags.indirect_call = true;
            let mut func_deps = arg_deps.clone();
            if let Operand::Copy(p) | Operand::Move(p) = func {
                func_deps.extend(self.read(state, p).deps());
            }
            self.invalidate_deref_keys(state, &func_deps);
            self.write_concrete(state, *destination, ValueSet::unknown(func_deps));
            return;
        };
        #[cfg(rapx_ge_99)]
        let raw_callee_args = raw_callee_args.skip_binder();
        let callee_args = self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, raw_callee_args),
        );
        // The callee args were instantiated into THIS body's typing env (the
        // root caller's, for nested contract-driven queries). Deriving the
        // nested callee's own env would fail to normalize root projections.
        // The callee args were instantiated into THIS body's typing env (the
        // root caller's, for nested contract-driven queries). Deriving the
        // nested callee's own env would fail to normalize root projections.
        let summary = self
            .query
            .query_mutations_in(callee, callee_args, self.typing_env);
        state.flags.or_assign(&summary.flags);

        // I2：callee 返回指针型值但无表内 ret 派生（表外访问器）→ destination
        // 指向未知内存。种一个空派生条目作为“逃逸指针” marker：写穿它的语句
        // 在 record_write 里置 unresolved_place（spec 的 漏报+flag），并随指针
        // copy/reborrow 继续传播。
        if summary.ret_derives.is_empty() && self.callee_returns_ptr(callee, callee_args) {
            state
                .derivation
                .insert(destination.local, FxHashSet::default());
        }

        // 预先解析每个实际参数的 pointee（callee 的 *arg_k 对应内存）。
        let actuals: Vec<Option<FxHashSet<Place<'tcx>>>> = args
            .iter()
            .map(|a| {
                let p = a.node.place()?;
                let pointee = append_projection(self.tcx, &p, &[PlaceElem::Deref])?;
                match resolve_place(
                    self.tcx,
                    &state.derivation,
                    &state.rebound,
                    self.arg_count,
                    &pointee,
                ) {
                    ResolveOutcome::Places(s) => Some(s),
                    _ => None, // 常量实参/容器/未知：无法代入
                }
            })
            .collect();

        // Replay the callee's value facts: ret facts land on the destination,
        // parameter facts land on the caller memory the argument points to.
        for (w, v) in &summary.values {
            let k = w.local.as_usize();
            if k == 0 {
                // Aggregate returns are field facts (`_0.0`, `_0.1`): map the
                // field projection onto the destination, not the whole place.
                let value = self.subst_value(v, &actual_values, &actual_places, &actuals);
                match append_projection(self.tcx, destination, &w.projection) {
                    Some(p) => self.write_concrete(state, p, value),
                    None => state.flags.unresolved_place = true,
                }
                continue;
            }
            if k > actuals.len() {
                continue;
            }
            if !matches!(w.projection.first(), Some(PlaceElem::Deref)) {
                continue; // callee 局部写，不可观察
            }
            let Some(targets) = &actuals[k - 1] else {
                continue;
            };
            if targets.is_empty() {
                // 空目标集合仅来自逃逸指针 marker（实参指向未知）：
                // callee 的写无法代入签名 place → 已知缺口。
                state.flags.unresolved_place = true;
                continue;
            }
            let value = self.subst_value(v, &actual_values, &actual_places, &actuals);
            for a in targets {
                match append_projection(self.tcx, a, &w.projection[1..]) {
                    Some(p) => self.write_concrete(state, p, value.clone()),
                    None => state.flags.unresolved_place = true,
                }
            }
        }

        // Unknown callee (intrinsic / no MIR): its return value may depend on
        // any actual.
        if summary.flags.unknown_callee {
            let ret_ty = destination.ty(&self.body.local_decls, self.tcx).ty;
            if !ret_ty.is_unit() {
                self.write_concrete(state, *destination, ValueSet::unknown(arg_deps.clone()));
            }
        }

        // 返回派生（仅表条目非空）：destination 派生自代入后的来源 place。
        if !summary.ret_derives.is_empty() {
            let mut d = FxHashSet::default();
            // 来源实参指向未知（逃逸 marker）时返回指针同样逃逸。
            let mut escaped = false;
            for r in &summary.ret_derives {
                let k = r.local.as_usize();
                if k == 0 || k > args.len() {
                    continue;
                }
                let Some(ap) = args[k - 1].node.place() else {
                    continue;
                };
                let Some(combined) = append_projection(self.tcx, &ap, &r.projection) else {
                    state.flags.unresolved_place = true;
                    continue;
                };
                match resolve_place(
                    self.tcx,
                    &state.derivation,
                    &state.rebound,
                    self.arg_count,
                    &combined,
                ) {
                    ResolveOutcome::Places(s) => {
                        escaped |= s.is_empty();
                        d.extend(s);
                    }
                    ResolveOutcome::ContainerOf(cd) => {
                        escaped |= cd.is_empty();
                        d.extend(cd);
                    }
                    ResolveOutcome::Unknown => state.flags.unresolved_place = true,
                }
            }
            if !d.is_empty() {
                state.derivation.insert(destination.local, d);
            } else if escaped {
                state
                    .derivation
                    .insert(destination.local, FxHashSet::default());
            }
        }

        // If the callee may write through pointers we could not resolve,
        // invalidate every stored value behind a deref with the argument deps.
        let may_miss_writes = summary.flags.unknown_callee
            || summary.flags.unresolved_place
            || summary.flags.indirect_call;
        let has_ptr_arg = args.iter().any(|a| match a.node.place() {
            Some(p) => is_ptr_like_ty(self.tcx, p.ty(&self.body.local_decls, self.tcx).ty),
            None => false,
        });
        if may_miss_writes && (has_ptr_arg || summary.flags.indirect_call) {
            self.invalidate_deref_keys(state, &arg_deps);
        }
    }
}

impl<'tcx> MutationDomain<'tcx> {
    fn content_eq(&self, other: &MutationDomain<'tcx>) -> bool {
        self.derivation == other.derivation
            && self.store == other.store
            && self.rebound == other.rebound
            && self.flags == other.flags
    }

    /// Read the value relation of `place` from raw lattice components.
    /// `None` = the place is a temp with no tracked value.
    pub(crate) fn read_direct_in(
        tcx: TyCtxt<'tcx>,
        arg_count: usize,
        store: &FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
        derivation: &FxHashMap<Local, FxHashSet<Place<'tcx>>>,
        rebound: &FxHashSet<Local>,
        place: &Place<'tcx>,
        depth: usize,
    ) -> Option<ValueSet<'tcx>> {
        if let Some(v) = store.get(place) {
            return Some(v.clone());
        }
        if depth >= MAX_EXPR_DEPTH {
            return Some(ValueSet::unknown(Default::default()));
        }
        let local = place.local;
        // Longest same-local prefix key, plus detection of strictly longer
        // keys (a field write makes the whole value unknown but dependent).
        let mut best: Option<(&Place<'tcx>, &ValueSet<'tcx>)> = None;
        let mut longer_deps = FxHashSet::default();
        for (k, v) in store {
            if k.local != local {
                continue;
            }
            if is_prefix(k, place) {
                if best.map_or(true, |(bk, _)| bk.projection.len() < k.projection.len()) {
                    best = Some((k, v));
                }
            } else if is_prefix(place, k) {
                // Facts behind a Deref describe the pointee, not the value of
                // the pointer place we are reading: `(*p)` says nothing about
                // the pointer `p` itself.
                let suffix = &k.projection[place.projection.len()..];
                if suffix.iter().any(|e| matches!(e, PlaceElem::Deref)) {
                    continue;
                }
                longer_deps.insert(*place);
                longer_deps.extend(v.deps());
            }
        }
        if let Some((k, v)) = best {
            let suffix = &place.projection[k.projection.len()..];
            return Some(Self::project_value(
                tcx, arg_count, store, derivation, rebound, v, suffix, place, depth,
            ));
        }
        if !longer_deps.is_empty() {
            return Some(ValueSet::unknown(longer_deps));
        }
        let idx = local.as_usize();
        if idx == 0 {
            return None;
        }
        if idx <= arg_count {
            let has_deref = place
                .projection
                .first()
                .is_some_and(|e| matches!(e, PlaceElem::Deref));
            if rebound.contains(&local) && has_deref {
                let rest = &place.projection[1..];
                let Some(ps) = derivation.get(&local) else {
                    return Some(ValueSet::unknown(Default::default()));
                };
                if ps.is_empty() {
                    return Some(ValueSet::unknown(Default::default()));
                }
                let mut out = ValueSet::default();
                for q in ps {
                    match append_projection(tcx, q, rest) {
                        Some(target) => match Self::read_direct_in(
                            tcx,
                            arg_count,
                            store,
                            derivation,
                            rebound,
                            &target,
                            depth + 1,
                        ) {
                            Some(v) => {
                                out.join(&v);
                            }
                            None => {
                                out.join(&ValueSet::unknown(FxHashSet::from_iter([target])));
                            }
                        },
                        None => {
                            out.join(&ValueSet::unknown(FxHashSet::from_iter([*q])));
                        }
                    }
                }
                return Some(out);
            }
            return Some(ValueSet::from_place(*place));
        }
        None
    }

    /// Read `v`'s value as seen through `suffix`, re-reading projected places
    /// from the store.
    #[allow(clippy::too_many_arguments)]
    fn project_value(
        tcx: TyCtxt<'tcx>,
        arg_count: usize,
        store: &FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
        derivation: &FxHashMap<Local, FxHashSet<Place<'tcx>>>,
        rebound: &FxHashSet<Local>,
        v: &ValueSet<'tcx>,
        suffix: &[PlaceElem<'tcx>],
        original: &Place<'tcx>,
        depth: usize,
    ) -> ValueSet<'tcx> {
        let mut out = ValueSet::default();
        let mut impact = v.impact.clone();
        for e in &v.exprs {
            match e {
                CNumExpr::Place(q) => match append_projection(tcx, q, suffix) {
                    Some(projected) => match Self::read_direct_in(
                        tcx,
                        arg_count,
                        store,
                        derivation,
                        rebound,
                        &projected,
                        depth + 1,
                    ) {
                        Some(pv) => {
                            out.join(&pv);
                        }
                        None => {
                            impact.insert(projected);
                            out.widened = true;
                        }
                    },
                    None => {
                        impact.insert(*q);
                        impact.insert(*original);
                        out.widened = true;
                    }
                },
                CNumExpr::AddrOf { place, kind: _ } => match suffix.split_first() {
                    Some((PlaceElem::Deref, rest)) => match append_projection(tcx, place, rest) {
                        Some(target) => match Self::read_direct_in(
                            tcx,
                            arg_count,
                            store,
                            derivation,
                            rebound,
                            &target,
                            depth + 1,
                        ) {
                            Some(pv) => {
                                out.join(&pv);
                            }
                            None => {
                                impact.insert(target);
                                out.widened = true;
                            }
                        },
                        None => {
                            impact.insert(*place);
                            out.widened = true;
                        }
                    },
                    None => {
                        out.exprs.insert(e.clone());
                    }
                    Some(_) => {
                        impact.insert(*original);
                        out.widened = true;
                    }
                },
                _ if suffix.is_empty() => {
                    out.exprs.insert(e.clone());
                }
                _ => {
                    visit_leaves(e, &mut |p| {
                        impact.insert(p);
                    });
                    impact.insert(*original);
                    out.widened = true;
                }
            }
        }
        out.impact = impact;
        if v.widened || v.exprs.len() > MAX_CANDIDATES {
            for e in &v.exprs {
                visit_leaves(e, &mut |p| {
                    out.impact.insert(p);
                });
            }
            out.widened = true;
            out.exprs.clear();
        }
        out
    }
}

/// `prefix` is a (not necessarily strict) projection prefix of `place`.
pub(crate) fn is_prefix<'tcx>(prefix: &Place<'tcx>, place: &Place<'tcx>) -> bool {
    prefix.local == place.local
        && prefix.projection.len() <= place.projection.len()
        && prefix
            .projection
            .iter()
            .zip(place.projection.iter())
            .all(|(a, b)| a == b)
}

impl<'a, 'tcx> MutationDataflow<'a, 'tcx> {
    fn empty(&self) -> MutationDomain<'tcx> {
        MutationDomain {
            tcx: self.tcx,
            arg_count: self.arg_count,
            is_bottom: false,
            derivation: Default::default(),
            store: Default::default(),
            rebound: Default::default(),
            flags: Default::default(),
        }
    }

    fn read(&self, state: &MutationDomain<'tcx>, place: &Place<'tcx>) -> ValueSet<'tcx> {
        MutationDomain::read_direct_in(
            self.tcx,
            self.arg_count,
            &state.store,
            &state.derivation,
            &state.rebound,
            place,
            0,
        )
        .unwrap_or_else(|| ValueSet::unknown(Default::default()))
    }

    /// Write `value` for `place` into the store, invalidating keys that the
    /// write makes stale (child keys are dropped, parent values become
    /// dependent on the new value).
    fn write_concrete(
        &self,
        state: &mut MutationDomain<'tcx>,
        place: Place<'tcx>,
        value: ValueSet<'tcx>,
    ) {
        if place.projection.is_empty() {
            state.store.retain(|k, _| k.local != place.local);
            state.store.insert(place, value);
            return;
        }
        let mut remove = Vec::new();
        let mut stale = Vec::new();
        for (k, v) in &state.store {
            if k.local != place.local {
                continue;
            }
            if is_prefix(k, &place) && k.projection.len() < place.projection.len() {
                let suffix = &place.projection[k.projection.len()..];
                if !suffix.iter().any(|e| matches!(e, PlaceElem::Deref)) {
                    let mut deps = v.deps();
                    deps.extend(value.deps());
                    stale.push((*k, ValueSet::unknown(deps)));
                }
            } else if is_prefix(&place, k) && place.projection.len() < k.projection.len() {
                remove.push(*k);
            }
        }
        for k in remove {
            state.store.remove(&k);
        }
        for (k, v) in stale {
            state.store.insert(k, v);
        }
        state.store.insert(place, value);
    }

    /// Copy the field facts of `src` onto `dst` for a whole-place
    /// `Use(Copy/Move(src))`. Aggregate literals are built in a temp and then
    /// moved to the real destination; without this the destination would look
    /// like one unknown whole value and the field facts would be lost.
    ///
    /// Returns false when the normal scalar value path should be used (no
    /// source, a whole-place source value, or no field facts to copy).
    fn copy_field_facts(
        &self,
        state: &mut MutationDomain<'tcx>,
        dst: &Place<'tcx>,
        rvalue: &Rvalue<'tcx>,
    ) -> bool {
        let src = match rvalue {
            Rvalue::Use(Operand::Copy(p) | Operand::Move(p), _) => *p,
            _ => return false,
        };
        if state.store.contains_key(&src) {
            return false;
        }
        // A pointer value is copied as a pointer: its pointee facts (`(*p)`)
        // are not aggregate fields of the pointer local. Only non-pointer
        // (struct/tuple) values are decomposed here; pointer copies stay on
        // the normal eval/derivation path.
        if is_ptr_like_ty(self.tcx, src.ty(&self.body.local_decls, self.tcx).ty) {
            return false;
        }
        // Strictly longer same-local keys with a non-deref suffix = the
        // source's aggregate field facts.
        let fields: Vec<(Place<'tcx>, ValueSet<'tcx>)> = state
            .store
            .iter()
            .filter(|(k, _)| {
                is_prefix(&src, k)
                    && src.projection.len() < k.projection.len()
                    && !k.projection[src.projection.len()..]
                        .iter()
                        .any(|e| matches!(e, PlaceElem::Deref))
            })
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        if fields.is_empty() {
            return false;
        }
        let roots: Vec<Place<'tcx>> = if matches!(dst.projection.first(), Some(PlaceElem::Deref)) {
            match resolve_place(
                self.tcx,
                &state.derivation,
                &state.rebound,
                self.arg_count,
                dst,
            ) {
                ResolveOutcome::Places(ps) => {
                    if ps.is_empty() {
                        // Empty derivation = escape marker (a call to an
                        // out-of-table pointer-returning callee). The
                        // structural copy consumed the assignment, but the
                        // destination root is unknown: record the gap.
                        state.flags.unresolved_place = true;
                        return true;
                    }
                    ps.into_iter().collect()
                }
                _ => return false,
            }
        } else {
            vec![*dst]
        };
        // The whole destination is overwritten: drop its previous whole value
        // and any stale field facts below it.
        for root in &roots {
            state
                .store
                .retain(|k, _| !(k.local == root.local && is_prefix(root, k)));
        }
        for root in roots {
            for (k, v) in &fields {
                let suffix = &k.projection[src.projection.len()..];
                match append_projection(self.tcx, &root, suffix) {
                    Some(p) => self.write_concrete(state, p, v.clone()),
                    None => state.flags.unresolved_place = true,
                }
            }
        }
        true
    }

    /// 写入目标解析：deref 开头的 LHS → 签名 place，可观察才记录。
    fn record_write(
        &self,
        state: &mut MutationDomain<'tcx>,
        dst: &Place<'tcx>,
        value: ValueSet<'tcx>,
    ) {
        // spec 的 unsupported-projection 规则：投影出现 {Deref, Field, Downcast,
        // Index 族} 以外的元素（如 OpaqueCast）时无法安全解析，标记后放弃。
        let supported = dst.projection.iter().all(|e| {
            matches!(
                e,
                PlaceElem::Deref | PlaceElem::Field(..) | PlaceElem::Downcast(..)
            ) || super::summary::is_index_elem(&e)
        });
        if !supported {
            state.flags.unresolved_place = true;
            return;
        }
        match resolve_place(
            self.tcx,
            &state.derivation,
            &state.rebound,
            self.arg_count,
            dst,
        ) {
            ResolveOutcome::Places(ps) => {
                if ps.is_empty() {
                    // 空派生集合只来自 Call transfer 的逃逸指针 marker（表外
                    // 返回指针的 callee）：写穿它解析不到签名 place → 已知缺口。
                    state.flags.unresolved_place = true;
                    return;
                }
                for p in ps {
                    self.write_concrete(state, p, value.clone());
                }
            }
            // 透过未派生指针的写入（目标与签名无关，如纯局部堆内存）：静默
            // （缺派生的 Unknown 不是解析失败）。
            _ => {}
        }
    }

    /// 派生传播（spec §"派生传播"）。None = 不支持的 rvalue（kill 即可）。
    fn derive_from_rvalue(
        &self,
        state: &MutationDomain<'tcx>,
        rvalue: &Rvalue<'tcx>,
    ) -> Option<FxHashSet<Place<'tcx>>> {
        let body = self.body;
        match rvalue {
            Rvalue::Ref(_, _, src) | Rvalue::RawPtr(_, src) | Rvalue::CopyForDeref(src) => {
                match resolve_place(
                    self.tcx,
                    &state.derivation,
                    &state.rebound,
                    self.arg_count,
                    src,
                ) {
                    ResolveOutcome::Places(s) => Some(s),
                    ResolveOutcome::ContainerOf(d) => Some(d),
                    ResolveOutcome::Unknown => None,
                }
            }
            Rvalue::Use(op, ..) | Rvalue::Cast(_, op, _) => {
                let src = op.place()?;
                let ty = src.ty(&body.local_decls, self.tcx).ty;
                // C1：指针包裹链（Box/Unique/NonNull）也按指针派生 —— Box 解引用
                // 降级为 `load (box.0: Unique<T>)` + `BoxDerefTransmute` cast。
                if !is_ptr_like_ty(self.tcx, ty) {
                    return None;
                }
                // 指针包裹字段 load 规范化：加载出的指针与其包裹者指向同一内存，
                // 剥掉尾部包裹字段 hop（`(*_1).0` → `(*_1)`）再解析，使
                // `++ [Deref]` 落到包裹者 pointee（盒内容），而非 `*b.0`。
                let src = strip_ptr_wrapper_hops(self.tcx, body, src);
                match resolve_place(
                    self.tcx,
                    &state.derivation,
                    &state.rebound,
                    self.arg_count,
                    &src,
                ) {
                    // 从签名 place load 出的指针：pointee = *Q
                    ResolveOutcome::Places(s) => {
                        let mut out = FxHashSet::default();
                        for q in s {
                            out.insert(append_projection(self.tcx, &q, &[PlaceElem::Deref])?);
                        }
                        Some(out)
                    }
                    // 容器字段 load（如从 RefMut move 出 &mut）：继承容器派生
                    ResolveOutcome::ContainerOf(d) => Some(d),
                    ResolveOutcome::Unknown => None,
                }
            }
            _ => None,
        }
    }

    /// callee 的返回类型是否为指针型（Ref/RawPtr/Box/指针包裹链）——
    /// I2 逃逸标记的 gate：只有返回指针的表外 callee 才种 marker。
    fn callee_returns_ptr(&self, callee: DefId, callee_args: GenericArgsRef<'tcx>) -> bool {
        let sig = self
            .tcx
            .fn_sig(callee)
            .instantiate(self.tcx, callee_args)
            .skip_norm_wip();
        is_ptr_like_ty(self.tcx, sig.output().skip_binder())
    }

    fn eval_rvalue(
        &self,
        state: &mut MutationDomain<'tcx>,
        rvalue: &Rvalue<'tcx>,
    ) -> ValueSet<'tcx> {
        match rvalue {
            Rvalue::Use(op, _) => self.eval_operand(state, op),
            Rvalue::CopyForDeref(p) => self.read(state, p),
            Rvalue::Ref(_, borrow, p) => {
                let kind = match borrow {
                    BorrowKind::Mut { .. } => AddrKind::Mut,
                    BorrowKind::Shared | BorrowKind::Fake(_) => AddrKind::Shared,
                };
                self.addr_of_value(state, p, kind)
            }
            Rvalue::RawPtr(kind, p) => {
                let kind = match kind {
                    RawPtrKind::Mut => AddrKind::RawMut,
                    RawPtrKind::Const | RawPtrKind::FakeForPtrMetadata => AddrKind::RawConst,
                };
                self.addr_of_value(state, p, kind)
            }
            Rvalue::BinaryOp(op, ops) => {
                let (a, b) = &**ops;
                self.eval_binary(state, op, a, b)
            }
            Rvalue::UnaryOp(UnOp::Neg, op) => {
                let v = self.eval_operand(state, op);
                eval_binary_values(NumericBinOp::Sub, &ValueSet::from_const(0), &v)
            }
            Rvalue::UnaryOp(_, op) => {
                let deps = self.eval_operand(state, op).deps();
                state.flags.unsupported_rvalue = true;
                ValueSet::unknown(deps)
            }
            Rvalue::Cast(cast_kind, op, cast_ty)
                if matches!(cast_kind, rustc_middle::mir::CastKind::Transmute) =>
            {
                let op_ty = match op {
                    Operand::Copy(p) | Operand::Move(p) => {
                        Some(p.ty(&self.body.local_decls, self.tcx).ty)
                    }
                    Operand::Constant(c) => Some(c.ty()),
                    Operand::RuntimeChecks(_) => None,
                };
                // Pointer-wrapper -> pointer transmutes preserve the address
                // (`Unique<T>`/`NonNull<T>` -> `*const T` inside `as_ptr`).
                // Other transmutes can reinterpret arbitrary representations.
                if op_ty.is_some_and(|t| is_ptr_like_ty(self.tcx, t))
                    && is_ptr_like_ty(self.tcx, *cast_ty)
                {
                    self.eval_operand(state, op)
                } else {
                    let deps = self.eval_operand(state, op).deps();
                    state.flags.unsupported_rvalue = true;
                    ValueSet::unknown(deps)
                }
            }
            Rvalue::Cast(_, op, _) => self.eval_operand(state, op),
            _ => {
                let deps = self.rvalue_deps(state, rvalue);
                state.flags.unsupported_rvalue = true;
                ValueSet::unknown(deps)
            }
        }
    }

    /// Value of a borrow expression. Reborrow chains pass through temps
    /// (`_3 = &mut (*_1).0; _2 = &mut *_3; _0 = &mut *_2`); resolve the
    /// borrowed place through the derivation map so the fact names the
    /// signature place instead of dying as `Depend([])`.
    fn addr_of_value(
        &self,
        state: &MutationDomain<'tcx>,
        place: &Place<'tcx>,
        kind: AddrKind,
    ) -> ValueSet<'tcx> {
        // A thin `AddrOf` captures only the data address. For unsized pointees
        // (`&[T]`, `&str`, trait objects) the value also carries metadata
        // (length/vtable); emitting `&*p` would silently drop the length
        // dependency. Use the source reference's dependency set instead.
        let place_ty = place.ty(&self.body.local_decls, self.tcx).ty;
        if matches!(
            place_ty.kind(),
            TyKind::Slice(_) | TyKind::Str | TyKind::Dynamic(..)
        ) {
            let base = Place {
                local: place.local,
                projection: self.tcx.mk_place_elems(&[]),
            };
            return ValueSet::unknown(self.read(state, &base).deps());
        }
        match resolve_place(
            self.tcx,
            &state.derivation,
            &state.rebound,
            self.arg_count,
            place,
        ) {
            ResolveOutcome::Places(ps) if !ps.is_empty() => {
                let mut out = ValueSet::default();
                for p in ps {
                    out.join(&ValueSet::from_expr(CNumExpr::AddrOf { place: p, kind }));
                }
                out
            }
            // Unknown/container/escape: keep the raw borrow place, but carry
            // the borrowed expression's data dependencies so an unresolved
            // pointee does not collapse to `Depend([])`.
            _ => {
                let mut out = ValueSet::from_expr(CNumExpr::AddrOf {
                    place: *place,
                    kind,
                });
                // Only for deref-sourced borrows (`&(*tmp)`): reborrowing a
                // value through an unresolved pointer is where the pointee's
                // input dependencies would otherwise be lost. A plain
                // `&temp` (e.g. an iterator's `&mut range`) must not leak its
                // container inputs into unrelated invalidated keys.
                if matches!(place.projection.first(), Some(PlaceElem::Deref)) {
                    let deps = self.read(state, place).deps();
                    if !deps.is_empty() {
                        out.join(&ValueSet::unknown(deps));
                    }
                }
                out
            }
        }
    }

    fn eval_operand(&self, state: &MutationDomain<'tcx>, op: &Operand<'tcx>) -> ValueSet<'tcx> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.read(state, p),
            Operand::Constant(c) => match c.const_.try_to_scalar_int() {
                Some(int) => ValueSet::from_const(int.to_bits(int.size())),
                None => ValueSet::unknown(Default::default()),
            },
            _ => ValueSet::unknown(Default::default()),
        }
    }

    fn eval_binary(
        &self,
        state: &mut MutationDomain<'tcx>,
        op: &BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
    ) -> ValueSet<'tcx> {
        let av = self.eval_operand(state, a);
        let bv = self.eval_operand(state, b);
        match Self::numeric_bin_op(*op) {
            Some(nop) => eval_binary_values(nop, &av, &bv),
            None => {
                state.flags.unsupported_rvalue = true;
                let mut deps = av.deps();
                deps.extend(bv.deps());
                ValueSet::unknown(deps)
            }
        }
    }

    fn numeric_bin_op(op: BinOp) -> Option<NumericBinOp> {
        Some(match op {
            BinOp::Add | BinOp::AddUnchecked | BinOp::AddWithOverflow => NumericBinOp::Add,
            BinOp::Sub | BinOp::SubUnchecked | BinOp::SubWithOverflow => NumericBinOp::Sub,
            BinOp::Mul | BinOp::MulUnchecked | BinOp::MulWithOverflow => NumericBinOp::Mul,
            BinOp::Div => NumericBinOp::Div,
            BinOp::Rem => NumericBinOp::Rem,
            BinOp::BitXor => NumericBinOp::BitXor,
            BinOp::BitAnd => NumericBinOp::BitAnd,
            BinOp::BitOr => NumericBinOp::BitOr,
            BinOp::Shl | BinOp::ShlUnchecked => NumericBinOp::Shl,
            BinOp::Shr | BinOp::ShrUnchecked => NumericBinOp::Shr,
            _ => return None,
        })
    }

    /// Union of the value dependencies of every place operand of `rvalue`.
    fn rvalue_deps(
        &self,
        state: &MutationDomain<'tcx>,
        rvalue: &Rvalue<'tcx>,
    ) -> FxHashSet<Place<'tcx>> {
        let mut deps = FxHashSet::default();
        match rvalue {
            Rvalue::Use(op, _)
            | Rvalue::Repeat(op, _)
            | Rvalue::UnaryOp(_, op)
            | Rvalue::Cast(_, op, _)
            | Rvalue::WrapUnsafeBinder(op, _) => {
                deps.extend(self.eval_operand(state, op).deps());
            }
            Rvalue::BinaryOp(_, ops) => {
                deps.extend(self.eval_operand(state, &ops.0).deps());
                deps.extend(self.eval_operand(state, &ops.1).deps());
            }
            Rvalue::Aggregate(_, ops) => {
                for op in ops {
                    deps.extend(self.eval_operand(state, op).deps());
                }
            }
            Rvalue::Ref(_, _, p)
            | Rvalue::RawPtr(_, p)
            | Rvalue::Discriminant(p)
            | Rvalue::CopyForDeref(p)
            | Rvalue::Reborrow(_, _, p) => {
                deps.extend(self.read(state, p).deps());
            }
            _ => {}
        }
        deps
    }

    fn operand_ty(&self, op: &Operand<'tcx>) -> Ty<'tcx> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => p.ty(&self.body.local_decls, self.tcx).ty,
            Operand::Constant(c) => c.ty(),
            _ => self.tcx.types.unit,
        }
    }

    fn aggregate_supported(&self, kind: &AggregateKind<'tcx>) -> bool {
        match kind {
            AggregateKind::Tuple => true,
            AggregateKind::Adt(def_id, ..) => !self.tcx.adt_def(*def_id).is_union(),
            _ => false,
        }
    }

    fn field_place(&self, base: Place<'tcx>, index: usize, ty: Ty<'tcx>) -> Place<'tcx> {
        let mut elems: Vec<PlaceElem<'tcx>> = base.projection.to_vec();
        elems.push(PlaceElem::Field(FieldIdx::from_usize(index), ty));
        Place {
            local: base.local,
            projection: self.tcx.mk_place_elems(&elems),
        }
    }

    /// Aggregate literals decompose into per-field facts (`_0.0`, `(*_1).0`).
    fn decompose_aggregate<'b>(
        &self,
        state: &mut MutationDomain<'tcx>,
        dst: &Place<'tcx>,
        kind: &AggregateKind<'tcx>,
        ops: impl Iterator<Item = &'b Operand<'tcx>>,
    ) where
        'tcx: 'b,
    {
        let (downcast, variant, args) = match kind {
            AggregateKind::Tuple => (None, None, None),
            AggregateKind::Adt(def_id, variant, args, ..) => {
                let adt = self.tcx.adt_def(*def_id);
                let v = adt.variant(*variant);
                (adt.is_enum().then_some(*variant), Some(v), Some(*args))
            }
            _ => return,
        };
        let mut elems: Vec<PlaceElem<'tcx>> = dst.projection.to_vec();
        if let Some(v) = downcast {
            elems.push(PlaceElem::Downcast(None, v));
        }
        for (i, op) in ops.enumerate() {
            let ty = match variant {
                Some(v) => crate::helpers::mir_utils::field_ty(
                    self.tcx,
                    v.fields
                        .get(FieldIdx::from_usize(i))
                        .expect("aggregate field"),
                    args.expect("adt args"),
                ),
                None => self.operand_ty(op),
            };
            let mut field_elems = elems.clone();
            field_elems.push(PlaceElem::Field(FieldIdx::from_usize(i), ty));
            let field = Place {
                local: dst.local,
                projection: self.tcx.mk_place_elems(&field_elems),
            };
            let value = self.eval_operand(state, op);
            self.write_concrete(state, field, value);
        }
        if dst.projection.is_empty() {
            state.derivation.remove(&dst.local);
            if (1..=self.arg_count).contains(&dst.local.as_usize()) {
                state.rebound.insert(dst.local);
            }
        }
    }

    /// Invalidate stored values that live behind a deref: the callee may have
    /// written them through an untracked pointer.
    fn invalidate_deref_keys(
        &self,
        state: &mut MutationDomain<'tcx>,
        extra: &FxHashSet<Place<'tcx>>,
    ) {
        let keys: Vec<Place<'tcx>> = state
            .store
            .keys()
            .copied()
            .filter(|p| p.projection.iter().any(|e| matches!(e, PlaceElem::Deref)))
            .collect();
        for k in keys {
            let old = state.store.get(&k).map(|v| v.deps()).unwrap_or_default();
            let mut deps = old;
            deps.extend(extra.iter().copied());
            state.store.insert(k, ValueSet::unknown(deps));
        }
    }

    /// Substitute a callee-frame value relation into the caller frame.
    fn subst_value(
        &self,
        v: &ValueSet<'tcx>,
        actual_values: &[Option<ValueSet<'tcx>>],
        actual_places: &[Option<Place<'tcx>>],
        actual_targets: &[Option<FxHashSet<Place<'tcx>>>],
    ) -> ValueSet<'tcx> {
        let mut out = ValueSet::default();
        for e in &v.exprs {
            match self.subst_expr(e, actual_values, actual_places, actual_targets) {
                Some(s) => {
                    out.join(&s);
                }
                None => {
                    let mut impact = FxHashSet::default();
                    visit_leaves(e, &mut |p| {
                        if p.local.as_usize() > actual_values.len() {
                            impact.insert(p);
                        }
                    });
                    out.join(&ValueSet::unknown(impact));
                }
            }
        }
        for p in &v.impact {
            out.impact.extend(Self::subst_depend_place(
                self.tcx,
                p,
                actual_values,
                actual_targets,
            ));
        }
        if v.widened {
            // A widened fact carries no precise expression, but the leaves of
            // any expression it still holds remain dependencies.
            for e in &v.exprs {
                visit_leaves(e, &mut |p| {
                    out.impact.extend(Self::subst_depend_place(
                        self.tcx,
                        &p,
                        actual_values,
                        actual_targets,
                    ));
                });
            }
            out.widened = true;
            out.exprs.clear();
        }
        out
    }

    fn subst_expr(
        &self,
        e: &CNumExpr<'tcx>,
        actual_values: &[Option<ValueSet<'tcx>>],
        actual_places: &[Option<Place<'tcx>>],
        actual_targets: &[Option<FxHashSet<Place<'tcx>>>],
    ) -> Option<ValueSet<'tcx>> {
        use CNumExpr::*;
        match e {
            Place(p) => {
                let k = p.local.as_usize();
                if k == 0 {
                    return Some(ValueSet::from_expr(Depend(Vec::new())));
                }
                if k > actual_values.len() {
                    return Some(ValueSet::from_place(*p));
                }
                let Some(v) = &actual_values[k - 1] else {
                    // Constant argument: nothing to map the parameter to.
                    return Some(ValueSet::from_expr(Depend(Vec::new())));
                };
                let mut out = ValueSet::default();
                for c in v.candidates() {
                    match &c {
                        Place(q) => match append_projection(self.tcx, q, &p.projection) {
                            Some(projected) => {
                                out.join(&ValueSet::from_place(projected));
                            }
                            None => {
                                out.join(&ValueSet::from_expr(Depend(Vec::new())));
                            }
                        },
                        AddrOf { place: q, kind } => {
                            if p.projection.is_empty() {
                                out.join(&ValueSet::from_expr(AddrOf {
                                    place: *q,
                                    kind: *kind,
                                }));
                            } else if matches!(p.projection.first(), Some(PlaceElem::Deref)) {
                                // Dereferencing the address reads the referent.
                                match append_projection(self.tcx, q, &p.projection[1..]) {
                                    Some(projected) => {
                                        out.join(&ValueSet::from_place(projected));
                                    }
                                    None => {
                                        out.join(&ValueSet::from_expr(Depend(Vec::new())));
                                    }
                                }
                            } else {
                                let mut ps = Vec::new();
                                visit_leaves(&c, &mut |l| ps.push(l));
                                out.join(&ValueSet::from_expr(Depend(canonical_depend(ps))));
                            }
                        }
                        other => {
                            if p.projection.is_empty() {
                                out.join(&ValueSet::from_expr(other.clone()));
                            } else {
                                let mut ps = Vec::new();
                                visit_leaves(&c, &mut |l| ps.push(l));
                                out.join(&ValueSet::from_expr(Depend(canonical_depend(ps))));
                            }
                        }
                    }
                }
                Some(out)
            }
            AddrOf { place: p, kind } => {
                let k = p.local.as_usize();
                if k > actual_places.len() {
                    return Some(ValueSet::from_expr(e.clone()));
                }
                if k == 0 {
                    return Some(ValueSet::from_expr(Depend(Vec::new())));
                }
                let mut targets: Vec<rustc_middle::mir::Place<'tcx>> = Vec::new();
                if matches!(p.projection.first(), Some(PlaceElem::Deref)) {
                    let Some(Some(ts)) = actual_targets.get(k - 1) else {
                        return Some(ValueSet::from_expr(Depend(Vec::new())));
                    };
                    for t in ts {
                        match append_projection(self.tcx, t, &p.projection[1..]) {
                            Some(q) => targets.push(q),
                            None => return Some(ValueSet::from_expr(Depend(Vec::new()))),
                        }
                    }
                } else {
                    let Some(Some(a)) = actual_places.get(k - 1) else {
                        return Some(ValueSet::from_expr(Depend(Vec::new())));
                    };
                    match append_projection(self.tcx, a, &p.projection) {
                        Some(q) => targets.push(q),
                        None => return Some(ValueSet::from_expr(Depend(Vec::new()))),
                    }
                }
                if targets.is_empty() {
                    return Some(ValueSet::from_expr(Depend(Vec::new())));
                }
                let mut out = ValueSet::default();
                for t in targets {
                    out.join(&ValueSet::from_expr(AddrOf {
                        place: t,
                        kind: *kind,
                    }));
                }
                Some(out)
            }
            Const(_) | SizeOf(_) | AlignOf(_) => Some(ValueSet::from_expr(e.clone())),
            Len(inner) => {
                let v = self.subst_expr(inner, actual_values, actual_places, actual_targets)?;
                if !v.is_precise() {
                    return Some(ValueSet::from_expr(Depend(canonical_depend(v.deps()))));
                }
                let mut out = ValueSet::default();
                for c in v.candidates() {
                    out.join(&ValueSet::from_expr(Len(Box::new(c))));
                }
                Some(out)
            }
            Binary { op, lhs, rhs } => {
                let l = self.subst_expr(lhs, actual_values, actual_places, actual_targets)?;
                let r = self.subst_expr(rhs, actual_values, actual_places, actual_targets)?;
                Some(eval_binary_values(*op, &l, &r))
            }
            Depend(ps) => {
                let mut all = FxHashSet::default();
                for p in ps {
                    all.extend(Self::subst_depend_place(
                        self.tcx,
                        p,
                        actual_values,
                        actual_targets,
                    ));
                }
                Some(ValueSet::from_expr(Depend(canonical_depend(all))))
            }
            // Contract-only opaque marker: mutation never constructs it.
            InternalLocal => Some(ValueSet::unknown(Default::default())),
        }
    }

    fn subst_depend_place(
        tcx: TyCtxt<'tcx>,
        p: &Place<'tcx>,
        actual_values: &[Option<ValueSet<'tcx>>],
        actual_targets: &[Option<FxHashSet<Place<'tcx>>>],
    ) -> FxHashSet<Place<'tcx>> {
        let k = p.local.as_usize();
        if k == 0 {
            return FxHashSet::default();
        }
        if k > actual_values.len() {
            return FxHashSet::from_iter([*p]);
        }
        if matches!(p.projection.first(), Some(PlaceElem::Deref)) {
            let mut out = FxHashSet::default();
            if let Some(Some(ts)) = actual_targets.get(k - 1) {
                for t in ts {
                    if let Some(q) = append_projection(tcx, t, &p.projection[1..]) {
                        out.insert(q);
                    }
                }
            }
            out
        } else {
            actual_values[k - 1]
                .as_ref()
                .map(|v| v.deps())
                .unwrap_or_default()
        }
    }
}

/// Checked arithmetic lowers to a `*WithOverflow` `BinOp` whose destination
/// is the `(T, bool)` tuple.
fn is_overflow_bin_op(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow
    )
}

fn eval_binary_values<'tcx>(
    op: NumericBinOp,
    a: &ValueSet<'tcx>,
    b: &ValueSet<'tcx>,
) -> ValueSet<'tcx> {
    let mut out = ValueSet::default();
    let mut overflow = a.widened || b.widened;
    'outer: for ea in a.candidates() {
        for eb in b.candidates() {
            let Some(e) = mk_binary(op, &ea, &eb) else {
                overflow = true;
                break 'outer;
            };
            if out.exprs.len() >= MAX_CANDIDATES || expr_depth(&e) > MAX_EXPR_DEPTH {
                overflow = true;
                break 'outer;
            }
            out.exprs.insert(e);
        }
    }
    if overflow || out.exprs.is_empty() {
        let mut deps = a.deps();
        deps.extend(b.deps());
        return ValueSet::unknown(deps);
    }
    out
}

/// Build a binary value expression, folding constants (wrapping) and
/// arithmetic identities. `None` = not representable (Depend operand).
fn mk_binary<'tcx>(
    op: NumericBinOp,
    lhs: &CNumExpr<'tcx>,
    rhs: &CNumExpr<'tcx>,
) -> Option<CNumExpr<'tcx>> {
    use CNumExpr::*;
    use NumericBinOp as Op;
    if let (Const(a), Const(b)) = (lhs, rhs) {
        let folded = match op {
            Op::Add => Some(a.wrapping_add(*b)),
            Op::Sub => Some(a.wrapping_sub(*b)),
            Op::Mul => Some(a.wrapping_mul(*b)),
            // Division by zero is not folded (UB in the source).
            Op::Div => (*b != 0).then(|| a / *b),
            Op::Rem => (*b != 0).then(|| a % *b),
            Op::BitAnd => Some(*a & *b),
            Op::BitOr => Some(*a | *b),
            Op::BitXor => Some(*a ^ *b),
            Op::Shl => Some(a.wrapping_shl(*b as u32)),
            Op::Shr => Some(a.wrapping_shr(*b as u32)),
            Op::Min => Some((*a).min(*b)),
            Op::Max => Some((*a).max(*b)),
        };
        if let Some(v) = folded {
            return Some(Const(v));
        }
    }
    match (op, lhs, rhs) {
        (Op::Add, x, Const(0)) | (Op::Add, Const(0), x) => return Some((*x).clone()),
        (Op::Sub, x, Const(0)) => return Some((*x).clone()),
        (Op::Mul, x, Const(1)) | (Op::Mul, Const(1), x) => return Some((*x).clone()),
        (Op::Div, x, Const(1)) => return Some((*x).clone()),
        (Op::Mul, _, Const(0))
        | (Op::Mul, Const(0), _)
        | (Op::BitAnd, _, Const(0))
        | (Op::BitAnd, Const(0), _) => return Some(Const(0)),
        (Op::BitOr, x, Const(0))
        | (Op::BitOr, Const(0), x)
        | (Op::BitXor, x, Const(0))
        | (Op::BitXor, Const(0), x) => return Some((*x).clone()),
        _ => {}
    }
    if matches!(lhs, Depend(_)) || matches!(rhs, Depend(_)) {
        return None;
    }
    Some(Binary {
        op,
        lhs: Box::new(lhs.clone()),
        rhs: Box::new(rhs.clone()),
    })
}

/// Keep only signature-rooted leaves; imprecise facts widen to a Depend over
/// the remaining parameter places.
fn sanitize<'tcx>(v: ValueSet<'tcx>, arg_count: usize) -> ValueSet<'tcx> {
    let mut out = ValueSet::default();
    let mut impact = FxHashSet::default();
    for p in &v.impact {
        if p.local.as_usize() >= 1 && p.local.as_usize() <= arg_count {
            impact.insert(*p);
        }
    }
    for e in &v.exprs {
        let mut ok = true;
        visit_leaves(e, &mut |p| {
            let i = p.local.as_usize();
            if i < 1 || i > arg_count {
                ok = false;
            }
        });
        if ok && expr_depth(e) <= MAX_EXPR_DEPTH {
            out.exprs.insert(e.clone());
        } else {
            visit_leaves(e, &mut |p| {
                let i = p.local.as_usize();
                if i >= 1 && i <= arg_count {
                    impact.insert(p);
                }
            });
            out.widened = true;
        }
    }
    out.impact = impact;
    if out.exprs.is_empty() {
        out.widened = true;
    }
    out
}

/// Type of a possibly-synthesized place.
///
/// Analysis-internal places are not always valid MIR places: the mutation
/// analysis deliberately treats pointer wrappers (`NonNull`, `Unique`, ...)
/// as pointers and appends `Deref` to them, while rustc's `Place::ty` only
/// understands builtin derefs (`&`, `*const`, `Box`) and ICEs on anything
/// else. Walk the projection defensively instead: a wrapper deref is peeled
/// through the wrapper's single data field, and an unpeelable projection
/// yields `None` rather than aborting the compiler.
fn place_ty_checked<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    place: &Place<'tcx>,
) -> Option<Ty<'tcx>> {
    let mut ty = body.local_decls[place.local].ty;
    for elem in place.projection.iter() {
        match elem {
            PlaceElem::Deref => ty = super::summary::peel_ptr_or_wrapper(tcx, ty)?,
            PlaceElem::Field(_, field_ty) => ty = field_ty,
            PlaceElem::Index(_) | PlaceElem::ConstantIndex { .. } | PlaceElem::Subslice { .. } => {
                ty = ty.builtin_index()?
            }
            PlaceElem::Downcast(..) | PlaceElem::PhantomDeref => {}
            PlaceElem::OpaqueCast(cast_ty) | PlaceElem::UnwrapUnsafeBinder(cast_ty) => ty = cast_ty,
        }
    }
    Some(ty)
}

/// 指针包裹的字段 load 规范化：`P = Q.f` 中若 `Q` 本身是指针（Box 或单字段
/// 包裹链），则 `P` 与 `Q` 指向同一内存。剥掉尾部这类字段 hop 后再走常规
/// load 解析（`(*_1).0` 解析 `(*_1)` 再 `++ [Deref]` → `*(*_1)` 盒内容），
/// 避免生成 `*b.0` 这类畸形 place。仅当父 place 类型是指针时剥离，普通结构体
/// 的字段（如 `self.boxed`）不受影响。
fn strip_ptr_wrapper_hops<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    mut place: Place<'tcx>,
) -> Place<'tcx> {
    while let Some(PlaceElem::Field(..)) = place.projection.last() {
        let parent = Place {
            local: place.local,
            projection: tcx.mk_place_elems(&place.projection[..place.projection.len() - 1]),
        };
        if !is_ptr_wrapper_ty(tcx, parent.ty(&body.local_decls, tcx).ty) {
            break;
        }
        place = parent;
    }
    place
}

/// Forward 提取：store/derivation 单调增长，取所有 block 出口状态；
/// 返回块的出口状态再 join 一次，得到返回值的事实。
pub(crate) fn run_body_dataflow<'tcx>(
    query: &MutationQuery<'tcx>,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> MutationSummary<'tcx> {
    let tcx = query.tcx;
    let body = tcx.optimized_mir(def_id);
    let arg_count = body.arg_count;
    let analysis = MutationDataflow {
        tcx,
        generic_args,
        typing_env,
        arg_count,
        body,
        query,
    };
    // `iterate_to_fixpoint` consumes the analysis, so build the join seed
    // (and remember `arg_count`) before handing it over.
    let empty = analysis.empty();
    let mut cursor = analysis
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);
    let mut observable: FxHashSet<Place<'tcx>> = FxHashSet::default();
    let mut return_states: Vec<MutationDomain<'tcx>> = Vec::new();
    let mut flags = Incompleteness::default();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        cursor.seek_to_block_end(bb);
        let state = cursor.get();
        flags.or_assign(&state.flags);
        for k in state.store.keys() {
            if is_observable(k, arg_count) {
                observable.insert(*k);
            }
        }
        if matches!(data.terminator().kind, TerminatorKind::Return) {
            return_states.push(state.clone());
        }
    }
    // Join the actual return states. Do NOT seed with the empty (entry)
    // domain: a one-sided key read on the entry side would contribute the
    // parameter's initial value even when every path wrote the place.
    let mut states = return_states.iter();
    let mut joined = match states.next() {
        Some(first) => first.clone(),
        None => empty,
    };
    for s in states {
        joined.join(s);
    }

    let mut out = MutationSummary::default();
    out.flags = flags;
    for w in observable {
        let v = if joined.store.keys().any(|k| k.local == w.local) {
            MutationDomain::read_direct_in(
                tcx,
                arg_count,
                &joined.store,
                &joined.derivation,
                &joined.rebound,
                &w,
                0,
            )
            .unwrap_or_else(|| ValueSet::unknown(Default::default()))
        } else {
            ValueSet::unknown(Default::default())
        };
        out.values.insert(w, sanitize(v, arg_count));
    }
    for (p, v) in &joined.store {
        if p.local.as_usize() == 0 && !body.local_decls[Local::ZERO].ty.is_unit() {
            out.values.insert(*p, sanitize(v.clone(), arg_count));
        }
    }
    // Load-bearing for Task 5: a summary with any widened value is imprecise
    // and must say so (callers OR these flags in).
    if out.values.values().any(|v| v.widened) {
        out.flags.widened = true;
    }
    // Auto-derive return pointees at extraction. A ret value that is an
    // address (`AddrOf`) or a pointer value (`Place`) tells callers which
    // signature places `*ret` may reach. Only precise candidates (`exprs`,
    // not the materialized `Depend`) carry that information, and only
    // signature-rooted targets are meaningful outside this body.
    for (p, v) in &out.values {
        if p.local.as_usize() != 0 {
            continue;
        }
        for e in &v.exprs {
            match e {
                CNumExpr::AddrOf { place, .. } => {
                    out.ret_derives.insert(*place);
                }
                CNumExpr::Place(q) => {
                    let Some(ty) = place_ty_checked(tcx, body, q) else {
                        continue;
                    };
                    if is_ptr_like_ty(tcx, ty) {
                        if let Some(pointee) = append_projection(tcx, q, &[PlaceElem::Deref]) {
                            out.ret_derives.insert(pointee);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    // Call-chain/table derivation for `_0`: a call site substitutes the
    // callee's `ret_derives` into `derivation[Local::ZERO]` (e.g. a wrapper
    // returning `RefMut` from `borrow_mut`). Extraction has no precise ret
    // value candidate to derive `*ret` from in that case, so the derivation is
    // the only source of the pointee relation.
    if let Some(derives) = joined.derivation.get(&Local::ZERO) {
        out.ret_derives.extend(derives.iter().copied());
    }
    out.ret_derives
        .retain(|p| (1..=arg_count).contains(&p.local.as_usize()));
    out
}
