//! Forward, flow-sensitive reference bindings. A slot P is keyed by *P:
//! absent entries for input references thus mean the identity mapping.
use rustc_abi::FieldIdx;
use rustc_middle::{
    mir::{
        self, AggregateKind, BasicBlock, Body, CallReturnPlaces, Location, Operand, Place,
        PlaceElem, RETURN_PLACE, Rvalue, Statement, StatementKind, Terminator, TerminatorKind,
    },
    ty::Ty,
};
use rustc_mir_dataflow::{Analysis, Forward, JoinSemiLattice, fmt::DebugWithContext};
use std::rc::Rc;

use super::{
    AccessPath,
    Projection::{self, *},
    Targets, WriteGaps, WriteSummary,
    summary::{PathSet, RefMap},
    types::{Frame, References},
};
use crate::compat::{FxHashMap, Spanned};

// A resolved instance without MIR still has a signature summary. Only
// unresolved calls and discovery cutoffs lack a summary altogether.
type Calls = FxHashMap<BasicBlock, Result<Rc<WriteSummary>, WriteGaps>>;
// Relative paths to reference slots in a value, paired with their pointees.
type Bindings = FxHashMap<Vec<Projection>, Targets>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Domain {
    reachable: bool,
    args: usize,
    refs: RefMap,
    may_write: PathSet,
    gaps: WriteGaps,
    // Prepared from pre-call bindings. Consumed on the success edge only;
    // this scratch value is never joined into a successor's entry state.
    pending: Option<Bindings>,
}

impl Domain {
    fn read(&self, key: &AccessPath) -> Targets {
        self.refs.get(key).cloned().unwrap_or_else(|| {
            if key.is_input(self.args) {
                Targets::one(key.clone())
            } else {
                Targets::default()
            }
        })
    }

    fn resolve(&mut self, path: &AccessPath) -> Targets {
        let mut current = Targets::one(AccessPath::new(path.local));
        for &step in &path.projection {
            let mut next = Targets {
                unknown: current.unknown,
                ..Default::default()
            };
            for p in &current.known {
                let Some(key) = p.append(&[step], &mut self.gaps) else {
                    next.unknown = true;
                    continue;
                };
                if step == Deref {
                    next.merge(&self.read(&key), &mut self.gaps);
                } else {
                    next.known.insert(key);
                }
            }
            current = next;
        }
        current
    }

    fn record(&mut self, dst: &Targets) {
        if dst.unknown || dst.known.is_empty() {
            self.gaps.unresolved_ref = true;
        }
        self.may_write
            .extend(dst.known.iter().filter(|p| p.external(self.args)).cloned());
    }

    fn assign(&mut self, dst: &Targets, values: Bindings) {
        self.record(dst);
        let unique = !dst.unknown && dst.known.len() == 1;
        for p in &dst.known {
            // Replacing a whole array kills its previous elements. An index in
            // the assigned value's layout does not make the store ambiguous.
            let strong = unique && !p.projection.contains(&IndexAny);
            for (suffix, value) in &values {
                let Some(slot) = p.append(suffix, &mut self.gaps) else {
                    continue;
                };
                let Some(key) = slot.append(&[Deref], &mut self.gaps) else {
                    continue;
                };
                if strong {
                    self.refs.insert(key, value.clone());
                } else {
                    let mut merged = self.read(&key);
                    merged.merge(value, &mut self.gaps);
                    self.refs.insert(key, merged);
                }
            }
        }
    }
}

impl JoinSemiLattice for Domain {
    fn join(&mut self, other: &Self) -> bool {
        if !other.reachable {
            return false;
        }
        if !self.reachable {
            self.reachable = true;
            self.refs.clone_from(&other.refs);
            self.may_write.clone_from(&other.may_write);
            self.gaps = other.gaps;
            return true;
        }
        let before = self.gaps;
        self.gaps.merge(other.gaps);
        let n = self.may_write.len();
        self.may_write.extend(other.may_write.iter().cloned());
        let mut changed = n != self.may_write.len();
        // A key absent on either side may still denote the entry referent.
        for (key, v) in &mut self.refs {
            let rhs = other.read(key);
            if *v != rhs {
                let old = v.clone();
                v.merge(&rhs, &mut self.gaps);
                changed |= *v != old;
            }
        }
        for (key, v) in &other.refs {
            if !self.refs.contains_key(key) {
                let mut merged = self.read(key);
                merged.merge(v, &mut self.gaps);
                self.refs.insert(key.clone(), merged);
                changed = true;
            }
        }
        changed || self.gaps != before
    }
}

struct Flow<'a, 'tcx> {
    f: Frame<'tcx>,
    calls: &'a Calls,
}

impl<'tcx> Flow<'_, 'tcx> {
    fn place(&self, s: &mut Domain, p: Place<'tcx>, suffix: &[Projection]) -> Targets {
        // Runtime MIR separates dereferences through projection temporaries.
        if matches!(p.projection.first(), Some(PlaceElem::Deref))
            && !self.f.ty(self.f.body.local_decls[p.local].ty).is_ref()
        {
            s.gaps.raw_pointer = true;
            return Targets::unknown();
        }
        let Some(mut path) = AccessPath::from_place(p, &mut s.gaps) else {
            return Targets::unknown();
        };
        path.projection.extend_from_slice(suffix);
        s.resolve(&path)
    }

    fn copy_refs(&self, s: &mut Domain, src: Place<'tcx>) -> Bindings {
        let mut out = Bindings::default();
        for slot in self.f.slots(self.f.place_ty(src), &mut s.gaps) {
            let mut tail = slot.clone();
            tail.push(Deref);
            out.insert(slot, self.place(s, src, &tail));
        }
        out
    }

    fn value(&self, s: &mut Domain, rv: &Rvalue<'tcx>, ty: Ty<'tcx>) -> Bindings {
        let mut values = Bindings::default();
        match rv {
            Rvalue::Ref(_, _, src) => {
                values.insert(vec![], self.place(s, *src, &[]));
            }
            Rvalue::Use(Operand::Copy(src) | Operand::Move(src), ..)
            | Rvalue::Reborrow(_, _, src)
            | Rvalue::CopyForDeref(src) => return self.copy_refs(s, *src),
            Rvalue::Cast(_, op, _) if ty.is_ref() => {
                if let Some(src) = op.place()
                    && self.f.place_ty(src).is_ref()
                {
                    return self.copy_refs(s, src);
                }
                values.insert(vec![], Targets::unknown());
            }
            Rvalue::Aggregate(kind, ops) => {
                // Also clear slots of inactive variants on a whole-value store.
                for slot in self.f.slots(ty, &mut s.gaps) {
                    values.insert(slot, Targets::default());
                }
                for (i, op) in ops.iter().enumerate() {
                    let mut prefix = vec![];
                    match &**kind {
                        AggregateKind::Adt(id, v, _, _, _) if self.f.tcx.adt_def(*id).is_enum() => {
                            prefix.push(Downcast(*v));
                            prefix.push(Field(FieldIdx::from_usize(i)));
                        }
                        AggregateKind::Array(_) => prefix.push(IndexAny),
                        _ => prefix.push(Field(FieldIdx::from_usize(i))),
                    }
                    if let Some(src) = op.place() {
                        for (tail, refs) in self.copy_refs(s, src) {
                            let mut key = prefix.clone();
                            key.extend(tail);
                            values.entry(key).or_default().merge(&refs, &mut s.gaps);
                        }
                    }
                }
            }
            _ => {
                for slot in self.f.slots(ty, &mut s.gaps) {
                    values.insert(slot, Targets::unknown());
                }
            }
        }
        values
    }

    fn bind(&self, s: &mut Domain, args: &[Spanned<Operand<'tcx>>], path: &AccessPath) -> Targets {
        let actual = path
            .local
            .as_usize()
            .checked_sub(1)
            .and_then(|i| args.get(i))
            .and_then(|a| a.node.place());
        match actual {
            Some(src) => self.place(s, src, &path.projection),
            None => Targets::unknown(),
        }
    }

    // Crossing a call can destroy a reference binding. Keep the write, but
    // prevent the missing binding from reappearing via the identity fallback.
    fn invalidate(&self, s: &mut Domain, dst: &AccessPath, known_write: bool) {
        let Some(ty) = self.f.path_ty(dst) else {
            s.gaps.unresolved_ref = true;
            return;
        };
        for mut suffix in self.f.slots(ty, &mut s.gaps) {
            suffix.push(Deref);
            if let Some(key) = dst.append(&suffix, &mut s.gaps) {
                s.refs.insert(key, Targets::unknown());
                s.gaps.cross_call_rebinding |= known_write;
            }
        }
    }

    fn call(
        &self,
        s: &mut Domain,
        args: &[Spanned<Operand<'tcx>>],
        call: Result<&WriteSummary, WriteGaps>,
        destination: Place<'tcx>,
    ) {
        let callee = match call {
            Ok(summary) => summary,
            Err(gaps) => {
                s.gaps.merge(gaps);
                // Only an unresolved site invalidates all exposed slots. A
                // forwarded gap in a resolved summary cannot widen its writes.
                let mut exposed = PathSet::new();
                for arg in args {
                    if let Some(p) = arg.node.place() {
                        let ty = self.f.place_ty(p);
                        for suffix in References::MutableTargets.collect(
                            self.f.tcx,
                            self.f.env,
                            ty,
                            &mut s.gaps,
                        ) {
                            exposed.extend(self.place(s, p, &suffix).known);
                        }
                    }
                }
                for dst in exposed {
                    self.invalidate(s, &dst, false);
                }
                let slots = self.f.slots(self.f.place_ty(destination), &mut s.gaps);
                s.pending = Some(
                    slots
                        .into_iter()
                        .map(|slot| (slot, Targets::unknown()))
                        .collect(),
                );
                return;
            }
        };
        s.gaps.merge(callee.gaps);
        let mut writes = PathSet::new();
        for w in callee.writes() {
            let actual = self.bind(s, args, w);
            s.record(&actual);
            writes.extend(actual.known);
        }
        let mut ret = Bindings::default();
        for slot in self.f.slots(self.f.place_ty(destination), &mut s.gaps) {
            let key = AccessPath {
                local: RETURN_PLACE,
                projection: slot.clone(),
            };
            let mut targets = Targets::default();
            if let Some(refs) = callee.ret_refs.get(&key) {
                targets.unknown = refs.unknown;
                for origin in &refs.known {
                    let actual = self.bind(s, args, origin);
                    targets.merge(&actual, &mut s.gaps);
                }
            } else if callee.is_partial() {
                targets.unknown = true;
            }
            ret.insert(slot, targets);
        }
        s.pending = Some(ret);
        for dst in writes {
            self.invalidate(s, &dst, true);
        }
    }
}

impl<'tcx> DebugWithContext<Flow<'_, 'tcx>> for Domain {}

impl<'tcx> Analysis<'tcx> for Flow<'_, 'tcx> {
    type Domain = Domain;
    const NAME: &'static str = "WriteAnalysis";
    type Direction = Forward;

    fn bottom_value(&self, body: &Body<'tcx>) -> Domain {
        Domain {
            args: body.arg_count,
            ..Default::default()
        }
    }

    fn initialize_start_block(&self, _: &Body<'tcx>, s: &mut Domain) {
        s.reachable = true;
    }

    fn apply_primary_statement_effect(&self, s: &mut Domain, stmt: &Statement<'tcx>, _: Location) {
        match &stmt.kind {
            StatementKind::Assign(a) => {
                let (dst, rv) = &**a;
                let targets = self.place(s, *dst, &[]);
                let values = self.value(s, rv, self.f.place_ty(*dst));
                s.assign(&targets, values);
            }
            StatementKind::SetDiscriminant { place, .. } => {
                let targets = self.place(s, **place, &[]);
                s.record(&targets);
            }
            StatementKind::StorageDead(local) => {
                s.refs.retain(|key, _| key.local != *local);
            }
            StatementKind::Intrinsic(_) => s.gaps.unknown_callee = true,
            _ => {}
        }
    }

    fn apply_primary_terminator_effect<'mir>(
        &self,
        s: &mut Domain,
        t: &'mir Terminator<'tcx>,
        loc: Location,
    ) {
        match &t.kind {
            TerminatorKind::Call {
                args, destination, ..
            } => {
                let call = self.calls[&loc.block].as_deref().map_err(|&gaps| gaps);
                self.call(s, args, call, *destination);
            }
            TerminatorKind::Drop { place, .. }
                if self.f.place_ty(*place).needs_drop(self.f.tcx, self.f.env) =>
            {
                s.gaps.unknown_callee = true
            }
            TerminatorKind::InlineAsm { .. } | TerminatorKind::TailCall { .. } => {
                s.gaps.unknown_callee = true
            }
            _ => {}
        }
    }

    fn apply_call_return_effect(
        &self,
        s: &mut Domain,
        bb: BasicBlock,
        _: CallReturnPlaces<'_, 'tcx>,
    ) {
        if let TerminatorKind::Call { destination, .. } = &self.f.body[bb].terminator().kind {
            let dst = self.place(s, *destination, &[]);
            let values = s.pending.take().unwrap_or_default();
            s.assign(&dst, values);
        }
    }
}

pub(super) fn run<'tcx>(f: Frame<'tcx>, calls: &Calls) -> WriteSummary {
    let mut cursor = Flow { f, calls }
        .iterate_to_fixpoint(f.tcx, f.body, None)
        .into_results_cursor(f.body);
    let mut out = WriteSummary::default();
    for (bb, block) in mir::traversal::reverse_postorder(f.body) {
        cursor.seek_to_block_end(bb);
        let s = cursor.get();
        out.may_write.extend(s.may_write.iter().cloned());
        out.gaps.merge(s.gaps);
        if !matches!(block.terminator().kind, TerminatorKind::Return) {
            continue;
        }
        for (key, targets) in &s.refs {
            if key.local != RETURN_PLACE {
                continue;
            }
            let mut slot = key.clone();
            slot.projection.pop();
            if slot.projection.contains(&Deref) {
                continue;
            }
            let mut exported = targets.clone();
            exported.known.retain(|p| p.external(s.args));
            exported.unknown |= exported.known.len() != targets.known.len();
            out.gaps.unresolved_ref |= exported.unknown;
            out.ret_refs
                .entry(slot)
                .or_default()
                .merge(&exported, &mut out.gaps);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_middle::mir::Local;

    fn path(local: usize, steps: &[Projection]) -> AccessPath {
        AccessPath {
            local: Local::from_usize(local),
            projection: steps.to_vec(),
        }
    }

    fn entry() -> Domain {
        Domain {
            args: 2,
            reachable: true,
            ..Default::default()
        }
    }

    #[test]
    fn join_distinguishes_input_identity_from_unreachable_and_unknown() {
        let key = path(1, &[Deref, Deref]);
        let q = path(2, &[Deref]);
        let mut changed = entry();
        changed.refs.insert(key.clone(), Targets::one(q.clone()));
        let mut bottom = Domain {
            args: 2,
            ..Default::default()
        };
        assert!(bottom.join(&changed));
        assert_eq!(bottom.read(&key), Targets::one(q.clone()));

        let mut left = entry();
        left.join(&changed);
        let mut right = changed.clone();
        right.join(&entry());
        assert_eq!(left, right);
        assert_eq!(
            left.read(&key).known,
            PathSet::from([key.clone(), q.clone()])
        );
        assert!(!left.join(&changed));

        let mut lost = entry();
        lost.refs.insert(key.clone(), Targets::unknown());
        lost.join(&changed);
        assert!(lost.read(&key).unknown);
        assert_eq!(lost.read(&key).known, PathSet::from([q]));
    }

    #[test]
    fn weak_update_retains_other_elements_and_nested_fields() {
        let mut state = entry();
        let element = path(1, &[Deref, IndexAny]);
        let key = path(1, &[Deref, IndexAny, Deref]);
        let q = path(2, &[Deref]);
        state.assign(
            &Targets::one(element),
            Bindings::from_iter([(vec![], Targets::one(q.clone()))]),
        );
        assert_eq!(state.resolve(&key).known, PathSet::from([key.clone(), q]));
        let x = Field(FieldIdx::ZERO);
        let y = Field(FieldIdx::from_usize(1));
        assert_eq!(
            path(1, &[Deref, x, IndexAny, Deref, y]).fields().fields,
            vec![FieldIdx::ZERO, FieldIdx::from_usize(1)]
        );
    }

    #[test]
    fn gap_join_is_idempotent_and_bounded_targets_are_order_independent() {
        let mut a = WriteSummary::default();
        assert!(!a.is_partial());
        let b = WriteGaps {
            indirect_call: true,
            ..Default::default()
        };
        assert!(a.gaps.merge(b));
        assert!(!a.gaps.merge(b));
        assert!(a.is_partial());

        let mut forward = Targets::default();
        let mut reverse = Targets::default();
        for i in 1..=20 {
            forward.merge(&Targets::one(path(i, &[Deref])), &mut a.gaps);
            reverse.merge(&Targets::one(path(21 - i, &[Deref])), &mut a.gaps);
        }
        assert_eq!(forward, reverse);
        assert!(forward.unknown && a.gaps.truncated && a.gaps.indirect_call);
    }
}
