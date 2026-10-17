# Mutation Relations Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Extend `analysis/mutation` with function-exit value relations (`self.a = other.b`, `ret = arg0`, `ret -> self.value`) using the shared `CNumExpr`, plus `AddrOf`/`Depend` expression variants and ret mutation output.

**Architecture:** One combined forward dataflow in the existing mutation module. The domain carries the existing pointer derivation map plus a flow-sensitive `store: Place -> ValueSet` (precise expression candidates + data-dependency set + sticky widening). Observable writes are derived from store keys at block ends; call summaries are replayed into caller stores. `ret_derives` stays the deref-target set used for write-target resolution.

**Tech Stack:** Rust nightly, rustc internals (`rustc_middle`, `rustc_mir_dataflow`), existing `rapx` test harness (`cargo test --test tests`).

**Spec:** `docs/superpowers/specs/2026-10-18-mutation-relations-design.md`

**Worktree:** `/home/wizeaz/RAP/.worktree/mutation-relations` (branch `mutation-relations`, spec HEAD `14d61d1f`). All commands below run from this worktree.

## Global Constraints

- Work only in the `mutation-relations` worktree; never touch the shared main checkout.
- `CNumExpr` is shared with `api_contracts`: adding variants must not change contract behavior. Contract analysis never constructs `AddrOf` or `Depend`.
- Place convention: `Local(0)` = return, `Local(n+1)` = n-th parameter.
- Caps: `MAX_PROJ_LEN = 8`, `MAX_EXPR_DEPTH = 8`, `MAX_CANDIDATES = 4`.
- Widening is sticky: once a `ValueSet` is `widened`, precise candidates are never restored.
- Value expressions are captured at read time; expression leaves in a summary must be signature-rooted (`1..=arg_count`). RHS places mean entry values.
- Output must be deterministic: sort rendered facts; `Depend` places are hash-deduped and stably sorted.
- Run tests from `rapx/`: `cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx && cargo test --test tests <filter>`.
- Commit after every task with the attribution line from the session instructions.

---

## File Structure

| File | Responsibility |
|---|---|
| `rapx/src/verify/contract/types.rs` | `NumericBinOp` gains `Shl`/`Shr`. |
| `rapx/src/analysis/api_contracts/contract.rs` | `CNumExpr` gains `AddrOf`/`Depend`; `AddrKind`; expression rendering. |
| `rapx/src/analysis/api_contracts/dataflow.rs` | Existing `CNumExpr` match sites recurse through new variants. |
| `rapx/src/analysis/mutation/summary.rs` | `ValueSet`, merged `MutationSummary`, `read_direct`, projection/dependency helpers, table template instantiation. |
| `rapx/src/analysis/mutation/dataflow.rs` | Domain (`store`, `rebound`), join, transfer, call replay, extraction. |
| `rapx/src/analysis/mutation/table.rs` | `PlaceTemplate.ret`, `ValueTemplate`, table value rows. |
| `rapx/src/analysis/mutation/query.rs` | Depth-cap summary construction. |
| `rapx/src/analysis/mutation/mod.rs` | Text/JSON rendering, absorption, sorting. |
| `rapx/src/analysis/testgen/context_builder/mutation.rs` | `summary.writes` -> `summary.writes()`. |
| `rapx/tests/analyze/mutation_simple/src/lib.rs` | Fixture APIs for relations/ret/Depend. |
| `rapx/tests/suites/analyze.rs` | Mutation test assertions. |
| `rapx/tests/analyze/mutation_simple/api_mutations.json` | Tracked JSON artifact, regenerated. |

---

### Task 1: Expression language foundation

**Files:**
- Modify: `rapx/src/verify/contract/types.rs:104-115`
- Modify: `rapx/src/analysis/api_contracts/contract.rs:20-32,405-424`
- Modify: `rapx/src/analysis/api_contracts/dataflow.rs:104-159,182-233,521-540,543-564,645-655`
- Test: `rapx/tests/suites/analyze.rs` (existing contract tests)

**Interfaces:**
- Produces:
  - `pub(crate) enum AddrKind { Shared, Mut, RawConst, RawMut }`
  - `CNumExpr::AddrOf { place: Place<'tcx>, kind: AddrKind }`
  - `CNumExpr::Depend(Vec<Place<'tcx>>)`
  - `NumericBinOp::{Shl, Shr}`
- Later tasks rely on these exact variant names.

- [ ] **Step 1: Add Shl/Shr**

In `verify/contract/types.rs`, extend the enum:

```rust
pub(crate) enum NumericBinOp {
    Add, Sub, Mul, Div, Rem, Min, Max, BitAnd, BitOr, BitXor, Shl, Shr,
}
```

- [ ] **Step 2: Extend CNumExpr**

In `api_contracts/contract.rs`:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum AddrKind { Shared, Mut, RawConst, RawMut }

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CNumExpr<'tcx> {
    Place(Place<'tcx>),
    Const(u128),
    SizeOf(Ty<'tcx>),
    AlignOf(Ty<'tcx>),
    Len(Box<CNumExpr<'tcx>>),
    Binary { op: NumericBinOp, lhs: Box<CNumExpr<'tcx>>, rhs: Box<CNumExpr<'tcx>> },
    AddrOf { place: Place<'tcx>, kind: AddrKind },
    Depend(Vec<Place<'tcx>>),
}
```

- [ ] **Step 3: Render the new variants**

In `api_contracts/contract.rs::render_expr` add:

```rust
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
```

`render_place` in this file is `pub(crate)` and already accepts `(tcx, body, place, param_names)`.

- [ ] **Step 4: Update every match site in api_contracts/dataflow.rs**

Factor the existing `CNumExpr::Place(p)` substitution body into a helper, then reuse it:

```rust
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
            Some((PlaceElem::Deref, rest)) => (src.projection, rest),
            None => (src.projection, &[]),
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
```

In `subst_expr_local`, keep the `Replacement::Const` special case (projection must be
empty), otherwise call the helper:

```rust
CNumExpr::Place(p) => match replacement {
    Replacement::Const(n) if p.local == target => {
        if !p.projection.is_empty() { return None; }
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
        // A Depend dependency that cannot be substituted is dropped (the
        // expression remains a sound dependency set).
        if let Some(q) = subst_place_local(tcx, p, target, replacement) {
            out.push(q);
        }
    }
    CNumExpr::Depend(out)
},
```

For `instantiate_expr_args`, add the analogous helper:

```rust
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
                src.projection.iter().chain(p.projection.iter()).copied().collect();
            Some(Place { local: src.local, projection: tcx.mk_place_elems(&elems) })
        }
        _ => return None,
    }
}
```

`instantiate_expr_args` keeps its `Const` special case and uses `instantiate_place` for
`Place`/`AddrOf`; for `Depend(places)` it instantiates each place and drops the ones that
cannot be substituted.

For `inst_expr` (line ~521), `expr_mentions_local` (~543), `expr_overlaps_place` (~556),
`visit_expr_places` (~645): add recursive cases:

```rust
CNumExpr::AddrOf { place, .. } => visit_place_or_predicate(place),
CNumExpr::Depend(places) => for p in places { visit_place_or_predicate(p); },
```

`inst_expr` instantiates the type/place with `instantiate_and_normalize_erasing_regions`;
for `Depend` map each place through the same call.

- [ ] **Step 5: Compile and run contract tests**

Run:

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests contract_ 2>&1 | tail -20
```

Expected: all existing contract tests pass (12/12). No test asserts the new variants yet;
this task is a pure type extension.

- [ ] **Step 6: Commit**

```bash
git add rapx/src/verify/contract/types.rs rapx/src/analysis/api_contracts/contract.rs rapx/src/analysis/api_contracts/dataflow.rs
git commit -m "feat(contract): add AddrOf/Depend expressions and shift ops

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 2: Value store, summary merge, and JSON values (intraprocedural + calls)

This is the core task. Text output stays unchanged so the existing 36 mutation tests keep
passing; values are exposed through the JSON dump. Ret-only APIs stay excluded from the
report in this task (old inclusion rule), so `mutation_by_value_param_not_reported` still
passes.

**Files:**
- Modify: `rapx/src/analysis/mutation/summary.rs`
- Modify: `rapx/src/analysis/mutation/dataflow.rs`
- Modify: `rapx/src/analysis/mutation/table.rs` (synthesize values from `writes`; no templates yet)
- Modify: `rapx/src/analysis/mutation/query.rs`
- Modify: `rapx/src/analysis/mutation/mod.rs` (JSON only)
- Modify: `rapx/src/analysis/testgen/context_builder/mutation.rs:86`
- Test: `rapx/tests/analyze/mutation_simple/src/lib.rs`
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Consumes: `CNumExpr::{AddrOf, Depend}`, `NumericBinOp::{Shl, Shr}` (Task 1).
- Produces:
  - `ValueSet { exprs, impact, widened }` with `join`, `deps`, `candidates`, `is_precise`,
    `from_place`, `from_expr`, `unknown`.
  - `MutationSummary { values: FxHashMap<Place, ValueSet>, ret_derives, flags }`;
    `writes()` and `ret_values()`.
  - `MutationDomain { tcx, arg_count, derivation, store, rebound, flags }`.
  - `read_direct_in(tcx, arg_count, store, derivation, rebound, place, depth)`.

- [ ] **Step 1: Write the failing tests**

Add fixture functions to `rapx/tests/analyze/mutation_simple/src/lib.rs`:

```rust
pub struct Pair { pub x: i32, pub y: i32 }

impl S {
    /// Relations: field-to-field assignment.
    pub fn set_from(&mut self, src: &Pair) {
        self.a = src.x;
    }

    /// Relations: read-modify-write.
    pub fn inc(&mut self, k: i32) {
        self.a = self.a + k;
    }

    /// Relations: shift is supported.
    pub fn shl(&mut self, k: i32) {
        self.a = self.a << k;
    }

    /// Relations: multi-path candidate union.
    pub fn choose(&mut self, c: bool, src: &Pair) {
        if c { self.a = src.x } else { self.a = src.y }
    }

    /// Non-SSA: parameter rebinding must resolve to the new pointee.
    pub fn rebind_param(&mut self, mut p: &mut i32, q: &mut i32) {
        p = q;
        *p = 1;
    }

    /// ret facts: aggregate construction.
    pub fn make_pair(&self) -> Pair {
        Pair { x: self.a, y: 0 }
    }

    /// ret + write in one API (Task 2 JSON coverage; ret-only APIs are still
    /// skipped by the old inclusion rule until Task 3).
    pub fn set_and_return(&mut self, v: i32) -> i32 {
        self.a = v;
        v
    }
}

/// Whole-ret fact.
pub fn identity(x: u32) -> u32 { x }
```

Add tests to `rapx/tests/suites/analyze.rs`:

```rust
#[test]
fn mutation_relation_values_in_json() {
    let _ = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    let json = std::fs::read_to_string(
        project_path("analyze/mutation_simple").join("api_mutations.json"),
    ).expect("read api_mutations.json fail");
    assert_contain(&json, "\"value\": \"v\"");
    assert_contain(&json, "\"returns\"");
}

#[test]
fn mutation_rebind_param_targets_new_pointee() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::rebind_param");
    assert_contain(block, "mutates: *q");
    assert_not_contain(block, "mutates: *p");
}
```

`mutation_relation_values_in_json` initially fails because `JsonMutation` has no `value`
field. `mutation_rebind_param_targets_new_pointee` initially fails because
`resolve_place` uses the parameter fast path.

Also update `mutation_whole_write_absorbs_field_write`: aggregate literals are now
decomposed into field facts, so `(*p).x = 1; *p = Inner { x: 0 }` ends as
`mutates: *p.x = 0` (no separate whole-place fact). Replace the body with:

```rust
#[test]
fn mutation_aggregate_write_is_field_sensitive() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "whole_and_field");
    assert_contain(block, "mutates: *p.x = 0");
}
```

- [ ] **Step 2: Run tests to verify they fail**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests mutation_relation_values_in_json 2>&1 | tail -20
cargo test --test tests mutation_rebind_param_targets_new_pointee 2>&1 | tail -20
```

Expected: both FAIL (missing `"value"`, `mutates: *p` present).

- [ ] **Step 3: Add ValueSet and the merged summary**

In `summary.rs` add:

```rust
use crate::analysis::api_contracts::contract::{AddrKind, CNumExpr};

pub(crate) const MAX_CANDIDATES: usize = 4;
pub(crate) const MAX_EXPR_DEPTH: usize = 8;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ValueSet<'tcx> {
    pub exprs: FxHashSet<CNumExpr<'tcx>>,
    pub impact: FxHashSet<Place<'tcx>>,
    pub widened: bool,
}

impl<'tcx> ValueSet<'tcx> {
    pub(crate) fn from_expr(e: CNumExpr<'tcx>) -> Self {
        if expr_depth(&e) > MAX_EXPR_DEPTH {
            let mut impact = FxHashSet::default();
            visit_leaves(&e, &mut |p| { impact.insert(p); });
            return Self { exprs: FxHashSet::default(), impact, widened: true };
        }
        Self { exprs: FxHashSet::from_iter([e]), impact: Default::default(), widened: false }
    }

    pub(crate) fn from_place(p: Place<'tcx>) -> Self { Self::from_expr(CNumExpr::Place(p)) }
    pub(crate) fn from_const(n: u128) -> Self { Self::from_expr(CNumExpr::Const(n)) }

    pub(crate) fn unknown(impact: FxHashSet<Place<'tcx>>) -> Self {
        Self { exprs: FxHashSet::default(), impact, widened: true }
    }

    pub(crate) fn is_precise(&self) -> bool {
        !self.widened && !self.exprs.is_empty() && self.impact.is_empty()
    }

    pub(crate) fn deps(&self) -> FxHashSet<Place<'tcx>> {
        let mut out = self.impact.clone();
        for e in &self.exprs { visit_leaves(e, &mut |p| { out.insert(p); }); }
        out
    }

    pub(crate) fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        if !self.widened && (other.widened || other.exprs.len() > MAX_CANDIDATES) {
            let dropped: Vec<_> = self.exprs.drain().collect();
            for e in dropped {
                visit_leaves(&e, &mut |p| { changed |= self.impact.insert(p); });
            }
            self.widened = true;
            changed = true;
        }
        if self.widened {
            for e in &other.exprs { visit_leaves(e, &mut |p| { changed |= self.impact.insert(p); }); }
        } else {
            for e in &other.exprs {
                if !self.exprs.contains(e) { self.exprs.insert(e.clone()); changed = true; }
            }
            if self.exprs.len() > MAX_CANDIDATES
                || self.exprs.iter().any(|e| expr_depth(e) > MAX_EXPR_DEPTH)
            {
                let dropped: Vec<_> = self.exprs.drain().collect();
                for e in dropped {
                    visit_leaves(&e, &mut |p| { changed |= self.impact.insert(p); });
                }
                self.widened = true;
                changed = true;
            }
        }
        for p in &other.impact { changed |= self.impact.insert(*p); }
        changed
    }

    pub(crate) fn candidates(&self) -> Vec<CNumExpr<'tcx>> {
        let mut out: Vec<_> = self.exprs.iter().cloned().collect();
        if self.widened || self.exprs.is_empty() {
            out.push(CNumExpr::Depend(canonical_depend(&self.impact)));
        }
        out
    }
}

pub(crate) fn canonical_depend<'tcx>(
    places: impl IntoIterator<Item = Place<'tcx>>,
) -> Vec<Place<'tcx>> {
    let set: FxHashSet<Place<'tcx>> = places.into_iter().collect();
    let mut out: Vec<_> = set.into_iter().collect();
    out.sort_by_cached_key(|p| (p.local.as_usize(), format!("{:?}", p.projection)));
    out
}

pub(crate) fn expr_depth(e: &CNumExpr<'_>) -> usize {
    match e {
        CNumExpr::Place(_) | CNumExpr::Const(_) | CNumExpr::SizeOf(_)
        | CNumExpr::AlignOf(_) | CNumExpr::Depend(_) | CNumExpr::AddrOf { .. } => 1,
        CNumExpr::Len(x) => 1 + expr_depth(x),
        CNumExpr::Binary { lhs, rhs, .. } => 1 + expr_depth(lhs).max(expr_depth(rhs)),
    }
}

pub(crate) fn visit_leaves<'tcx>(e: &CNumExpr<'tcx>, f: &mut dyn FnMut(Place<'tcx>)) {
    match e {
        CNumExpr::Place(p) => f(*p),
        CNumExpr::AddrOf { place, .. } => f(*place),
        CNumExpr::Depend(ps) => ps.iter().for_each(|p| f(*p)),
        CNumExpr::Len(x) => visit_leaves(x, f),
        CNumExpr::Binary { lhs, rhs, .. } => { visit_leaves(lhs, f); visit_leaves(rhs, f); }
        CNumExpr::Const(_) | CNumExpr::SizeOf(_) | CNumExpr::AlignOf(_) => {}
    }
}
```

Replace `MutationSummary` with:

```rust
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct MutationSummary<'tcx> {
    pub values: FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
    pub ret_derives: FxHashSet<Place<'tcx>>,
    pub flags: Incompleteness,
}

impl<'tcx> MutationSummary<'tcx> {
    pub(crate) fn writes(&self) -> impl Iterator<Item = &Place<'tcx>> {
        self.values.keys().filter(|p| p.local.as_usize() >= 1)
    }
    pub(crate) fn ret_values(&self) -> impl Iterator<Item = (&Place<'tcx>, &ValueSet<'tcx>)> {
        self.values.iter().filter(|(p, _)| p.local.as_usize() == 0)
    }
}
```

Add `widened: bool` to `Incompleteness`, include it in `or_assign`, and keep serde derive.

Update `instantiate_templates` (Task 2 version, no explicit templates yet):

```rust
for t in &entry.writes {
    match instantiate_template(tcx, callee, callee_args, t) {
        Some(p) => { out.values.insert(p, ValueSet::unknown(FxHashSet::from_iter([p]))); }
        None => out.flags.unresolved_place = true,
    }
}
```

Keep the `ret_derives` loop unchanged.

- [ ] **Step 4: Add the domain, join, and non-SSA resolution**

In `dataflow.rs`:

```rust
#[derive(Clone)]
pub(crate) struct MutationDomain<'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    pub(crate) arg_count: usize,
    pub(crate) derivation: FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    pub(crate) store: FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
    pub(crate) rebound: FxHashSet<Local>,
    pub(crate) flags: Incompleteness,
}

impl PartialEq for MutationDomain<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.derivation == other.derivation
            && self.store == other.store
            && self.rebound == other.rebound
            && self.flags == other.flags
    }
}
impl Eq for MutationDomain<'_> {}
```

In `MutationDataflow`, add:

```rust
fn empty(&self) -> MutationDomain<'tcx> {
    MutationDomain {
        tcx: self.tcx,
        arg_count: self.arg_count,
        derivation: Default::default(),
        store: Default::default(),
        rebound: Default::default(),
        flags: Default::default(),
    }
}
```

`bottom_value` returns `self.empty()`.

`JoinSemiLattice::join`: keep the existing derivation logic; join `store` **before**
mutating derivation/rebound (the missing-side read must see the pre-join arrays):

```rust
let keys: FxHashSet<Place<'tcx>> = self.store.keys().chain(other.store.keys()).copied().collect();
let mut new_store = FxHashMap::default();
for k in keys {
    let read_self = MutationDomain::read_direct_in(
        self.tcx, self.arg_count, &self.store, &self.derivation, &self.rebound, &k, 0,
    );
    let read_other = MutationDomain::read_direct_in(
        other.tcx, other.arg_count, &other.store, &other.derivation, &other.rebound, &k, 0,
    );
    let mut v = match (self.store.get(&k), other.store.get(&k)) {
        (Some(a), Some(b)) => { let mut v = a.clone(); v.join(b); v }
        (Some(a), None) => { let mut v = a.clone(); if let Some(m) = read_other { v.join(&m); } v }
        (None, Some(b)) => { let mut v = b.clone(); if let Some(m) = read_self { v.join(&m); } v }
        (None, None) => continue,
    };
    new_store.insert(k, v);
}
if new_store != self.store { changed = true; self.store = new_store; }
```

Then join `rebound` (union) and `flags` (OR), and the existing derivation union.

`initialize_start_block`:

```rust
for k in 1..=self.arg_count {
    let local = Local::from_usize(k);
    let ty = self.body.local_decls[local].ty;
    if super::summary::is_ptr_like_ty(self.tcx, ty) {
        let pointee = Place { local, projection: self.tcx.mk_place_elems(&[
            rustc_middle::mir::PlaceElem::Deref,
        ]) };
        state.derivation.insert(local, FxHashSet::from_iter([pointee]));
    }
}
```

Non-SSA in the Assign branch:

```rust
if dst.projection.is_empty() {
    state.derivation.remove(&dst.local);
    let idx = dst.local.as_usize();
    let is_param = idx >= 1 && idx <= self.arg_count;
    if let Some(d) = self.derive_from_rvalue(state, rvalue) {
        state.derivation.insert(dst.local, d);
    } else if is_param {
        state.derivation.insert(dst.local, FxHashSet::default());
    }
    if is_param {
        state.rebound.insert(dst.local);
    }
}
```

`StorageDead` clears `store`/`derivation`/`rebound` only when `local.as_usize() > arg_count`.

Update `resolve_place` in `summary.rs`: it needs the `rebound` set. Change the signature to:

```rust
pub(crate) fn resolve_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    derivation: &FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    rebound: &FxHashSet<Local>,
    arg_count: usize,
    place: &Place<'tcx>,
) -> ResolveOutcome<'tcx>
```

Logic:

```rust
let idx = place.local.as_usize();
let rebound_param = idx >= 1 && idx <= arg_count && rebound.contains(&place.local);
if idx <= arg_count && !rebound_param {
    return match append_projection(tcx, &Place::from(place.local), &place.projection) {
        Some(p) => ResolveOutcome::Places(FxHashSet::from_iter([p])),
        None => ResolveOutcome::Unknown,
    };
}
let starts_deref = matches!(place.projection.first(), Some(PlaceElem::Deref));
if let Some(d) = derivation.get(&place.local) {
    if starts_deref {
        let mut out = FxHashSet::default();
        for q in d {
            match append_projection(tcx, q, &place.projection[1..]) {
                Some(p) => { out.insert(p); }
                None => return ResolveOutcome::Unknown,
            }
        }
        return ResolveOutcome::Places(out);
    }
    return ResolveOutcome::ContainerOf(d.clone());
}
ResolveOutcome::Unknown
```

`_0` (`idx == 0`) is never `rebound_param` and keeps identity.

Update all call sites (`record_write`, `derive_from_rvalue`, Call actuals, ret_derives) to pass
`&state.rebound`.

- [ ] **Step 5: Implement read/write/eval**

Add to `MutationDomain`:

```rust
pub(crate) fn read_direct_in(
    tcx: TyCtxt<'tcx>,
    arg_count: usize,
    store: &FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
    derivation: &FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    rebound: &FxHashSet<Local>,
    place: &Place<'tcx>,
    depth: usize,
) -> Option<ValueSet<'tcx>> {
    if let Some(v) = store.get(place) { return Some(v.clone()); }
    if depth >= MAX_EXPR_DEPTH { return Some(ValueSet::unknown(Default::default())); }
    let local = place.local;
    // longest same-local prefix key + longer-key detection
    let mut best: Option<(&Place<'tcx>, &ValueSet<'tcx>)> = None;
    let mut longer_deps = FxHashSet::default();
    for (k, v) in store {
        if k.local != local { continue; }
        if is_prefix(k, place) {
            if best.map_or(true, |(bk, _)| bk.projection.len() < k.projection.len()) {
                best = Some((k, v));
            }
        } else if is_prefix(place, k) {
            longer_deps.insert(*place);
            longer_deps.extend(v.deps());
        }
    }
    if let Some((k, v)) = best {
        let suffix = &place.projection[k.projection.len()..];
        return Some(project_value(tcx, arg_count, store, derivation, rebound, v, suffix, place, depth));
    }
    if !longer_deps.is_empty() {
        return Some(ValueSet::unknown(longer_deps));
    }
    let idx = local.as_usize();
    if idx == 0 { return None; }
    if idx <= arg_count {
        let has_deref = place.projection.first().is_some_and(|e| matches!(e, PlaceElem::Deref));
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
                        tcx, arg_count, store, derivation, rebound, &target, depth + 1,
                    ) {
                        Some(v) => { out.join(&v); }
                        None => { out.join(&ValueSet::unknown(FxHashSet::from_iter([target]))); }
                    },
                    None => { out.join(&ValueSet::unknown(FxHashSet::from_iter([*q]))); }
                }
            }
            return Some(out);
        }
        return Some(ValueSet::from_place(*place));
    }
    None
}
```

Add `project_value`:

```rust
fn project_value<'tcx>(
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
                Some(projected) => match MutationDomain::read_direct_in(
                    tcx, arg_count, store, derivation, rebound, &projected, depth + 1,
                ) {
                    Some(pv) => { out.join(&pv); }
                    None => { impact.insert(projected); out.widened = true; }
                },
                None => { impact.insert(*q); impact.insert(*original); out.widened = true; }
            },
            CNumExpr::AddrOf { place, kind } => match suffix.split_first() {
                Some((PlaceElem::Deref, rest)) => match append_projection(tcx, place, rest) {
                    Some(target) => match MutationDomain::read_direct_in(
                        tcx, arg_count, store, derivation, rebound, &target, depth + 1,
                    ) {
                        Some(pv) => { out.join(&pv); }
                        None => { impact.insert(target); out.widened = true; }
                    },
                    None => { impact.insert(*place); out.widened = true; }
                },
                None => { out.exprs.insert(e.clone()); }
                Some(_) => { impact.insert(*original); out.widened = true; }
            },
            _ if suffix.is_empty() => { out.exprs.insert(e.clone()); }
            _ => { visit_leaves(e, &mut |p| { impact.insert(p); }); impact.insert(*original); out.widened = true; }
        }
    }
    out.impact = impact;
    if v.widened || v.exprs.len() > MAX_CANDIDATES {
        for e in &v.exprs {
            visit_leaves(e, &mut |p| { out.impact.insert(p); });
        }
        out.widened = true;
        out.exprs.clear();
    }
    out
}
```

Add `is_prefix`:

```rust
pub(crate) fn is_prefix<'tcx>(prefix: &Place<'tcx>, place: &Place<'tcx>) -> bool {
    prefix.local == place.local
        && prefix.projection.len() <= place.projection.len()
        && prefix.projection.iter().zip(place.projection.iter()).all(|(a, b)| a == b)
}
```

Add to `MutationDataflow`:

```rust
fn read(&self, state: &MutationDomain<'tcx>, place: &Place<'tcx>) -> ValueSet<'tcx> {
    MutationDomain::read_direct_in(
        self.tcx, self.arg_count, &state.store, &state.derivation, &state.rebound, place, 0,
    ).unwrap_or_else(|| ValueSet::unknown(Default::default()))
}
```

`write_concrete`:

```rust
fn write_concrete(&self, state: &mut MutationDomain<'tcx>, place: Place<'tcx>, value: ValueSet<'tcx>) {
    if place.projection.is_empty() {
        state.store.retain(|k, _| k.local != place.local);
        state.store.insert(place, value);
        return;
    }
    let mut remove = Vec::new();
    let mut stale = Vec::new();
    for (k, v) in &state.store {
        if k.local != place.local { continue; }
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
    for k in remove { state.store.remove(&k); }
    for (k, v) in stale { state.store.insert(k, v); }
    state.store.insert(place, value);
}
```

`record_write` becomes:

```rust
fn record_write(&self, state: &mut MutationDomain<'tcx>, dst: &Place<'tcx>, value: ValueSet<'tcx>) {
    // keep the existing supported-projection guard
    match super::summary::resolve_place(
        self.tcx, &state.derivation, &state.rebound, self.arg_count, dst,
    ) {
        super::summary::ResolveOutcome::Places(ps) => {
            if ps.is_empty() {
                state.flags.unresolved_place = true;
                return;
            }
            for p in ps { self.write_concrete(state, p, value.clone()); }
        }
        _ => {}
    }
}
```

`eval_rvalue(state, rvalue)` implementing the spec table. This toolchain's `Rvalue` has
`Use(Operand, WithRetag)`, `RawPtr(RawPtrKind, Place)`, and no `NullaryOp` (size/align are
const-folded into `Operand::Constant`), so the match is:

```rust
fn eval_rvalue(
    &self,
    state: &mut MutationDomain<'tcx>,
    rvalue: &Rvalue<'tcx>,
) -> ValueSet<'tcx> {
    use rustc_middle::mir::{BinOp, BorrowKind, RawPtrKind, UnOp};
    match rvalue {
        Rvalue::Use(op, _) => self.eval_operand(state, op),
        Rvalue::CopyForDeref(p) => self.read(state, p),
        Rvalue::Ref(_, borrow, p) => {
            let kind = match borrow {
                BorrowKind::Mut { .. } => AddrKind::Mut,
                BorrowKind::Shared | BorrowKind::Fake(_) => AddrKind::Shared,
            };
            ValueSet::from_expr(CNumExpr::AddrOf { place: *p, kind })
        }
        Rvalue::RawPtr(kind, p) => {
            let kind = match kind {
                RawPtrKind::Mut => AddrKind::RawMut,
                RawPtrKind::Const | RawPtrKind::FakeForPtrMetadata => AddrKind::RawConst,
            };
            ValueSet::from_expr(CNumExpr::AddrOf { place: *p, kind })
        }
        Rvalue::BinaryOp(op, ops) => {
            let (a, b) = &**ops;
            self.eval_binary(state, op, a, b)
        }
        Rvalue::UnaryOp(UnOp::Neg, op) => {
            let v = self.eval_operand(state, op);
            self.eval_binary_values(state, NumericBinOp::Sub, &ValueSet::from_const(0), &v)
        }
        Rvalue::UnaryOp(_, op) => {
            let deps = self.eval_operand(state, op).deps();
            state.flags.unsupported_rvalue = true;
            ValueSet::unknown(deps)
        }
        Rvalue::Cast(cast_kind, op, _)
            if matches!(cast_kind, rustc_middle::mir::CastKind::Transmute) =>
        {
            let deps = self.eval_operand(state, op).deps();
            state.flags.unsupported_rvalue = true;
            ValueSet::unknown(deps)
        }
        Rvalue::Cast(_, op, _) => self.eval_operand(state, op),
        Rvalue::Len(p) => self.eval_len(state, p),
        _ => {
            let deps = self.rvalue_deps(state, rvalue);
            state.flags.unsupported_rvalue = true;
            ValueSet::unknown(deps)
        }
    }
}
```

BinOp mapping:

```rust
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
```

`eval_binary` maps the op; unsupported ops (Eq/Ne/Lt/Le/Gt/Ge/Cmp/Offset) set
`unsupported_rvalue` and return `ValueSet::unknown(union deps)`. `eval_binary_values`
takes two `ValueSet`s, builds the cartesian product with `mk_binary`, caps at
`MAX_CANDIDATES`/`MAX_EXPR_DEPTH`, and collapses to `ValueSet::unknown(deps)` on overflow.
`mk_binary` folds constants (wrapping; division by zero is not folded) and identities
(`Add(x,0)`, `Sub(x,0)`, `Mul(x,1)`, `Div(x,1)`, `Mul(0,_)`/`BitAnd(0,_)` -> `Const(0)`,
`BitOr(x,0)`/`BitXor(x,0)` -> `x`).

`eval_len`: `let v = self.read(state, p);` if `v` is one precise `Place(q)` or `Const`, wrap
in `Len`; otherwise `ValueSet::unknown(v.deps())`.

`SizeOf`/`AlignOf`: this toolchain const-folds them into `Operand::Constant`, so no rvalue
arm is needed. If a future toolchain reintroduces `NullaryOp`, handle it in `apply_assign`
where the destination type is available.

`rvalue_deps`: union of `self.read(state, p).deps()` for every place operand (`Use`,
`BinaryOp`, `Cast`, `Len`, `Aggregate`, pointer operands).

`eval_operand`:

```rust
fn eval_operand(&self, state: &MutationDomain<'tcx>, op: &Operand<'tcx>) -> ValueSet<'tcx> {
    match op {
        Operand::Copy(p) | Operand::Move(p) => self.read(state, p),
        Operand::Constant(c) => match c.const_.try_to_scalar_int() {
            Some(int) => ValueSet::from_const(int.to_bits(int.size())),
            None => ValueSet::unknown(Default::default()),
        },
    }
}
```

`apply_primary_statement_effect` becomes:

```rust
StatementKind::Assign(assign) => {
    let (dst, rvalue) = &**assign;
    let starts_deref = matches!(dst.projection.first(), Some(PlaceElem::Deref));
    match rvalue {
        Rvalue::Aggregate(kind, ops) if self.aggregate_supported(kind) => {
            self.decompose_aggregate(state, dst, kind, ops.iter());
        }
        Rvalue::CheckedBinaryOp(op, ops) => {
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
            let v = self.eval_rvalue(state, rvalue);
            if starts_deref {
                self.record_write(state, dst, v);
            } else {
                self.write_concrete(state, *dst, v);
                // Only a whole-local write changes what the local denotes.
                // A partial write (`_3.0 = ...`) leaves the local's pointer
                // derivation alone (store invalidation handles the value).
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
```

```rust
fn operand_ty(&self, op: &Operand<'tcx>) -> Ty<'tcx> {
    match op {
        Operand::Copy(p) | Operand::Move(p) => p.ty(&self.body.local_decls, self.tcx).ty,
        Operand::Constant(c) => c.ty(),
    }
}

fn aggregate_supported(&self, kind: &AggregateKind<'tcx>) -> bool {
    match kind {
        AggregateKind::Tuple => true,
        AggregateKind::Adt(def_id, ..) => !self.tcx.adt_def(*def_id).is_union(),
        _ => false,
    }
}

fn decompose_aggregate<'a>(
    &self,
    state: &mut MutationDomain<'tcx>,
    dst: &Place<'tcx>,
    kind: &AggregateKind<'tcx>,
    ops: impl Iterator<Item = &'a Operand<'tcx>>,
) {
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
                v.fields.get(FieldIdx::from_usize(i)).expect("aggregate field"),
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
```

Unsupported aggregates (arrays/closures/unions) fall into the `_` arm of `apply_assign`:
`eval_rvalue` returns `ValueSet::unknown(rvalue_deps)` and `write_concrete` writes the whole
`dst`; set `unsupported_rvalue` in `rvalue_deps`' caller (the catch-all arm does this).

- [ ] **Step 6: Call transfer**

In `apply_primary_terminator_effect`:

1. Before resolving the callee, compute:
```rust
let actual_values: Vec<Option<ValueSet<'tcx>>> = args.iter()
    .map(|a| a.node.place().map(|p| self.read(state, &p)))
    .collect();
let actual_places: Vec<Option<Place<'tcx>>> = args.iter()
    .map(|a| a.node.place())
    .collect();
let arg_deps: FxHashSet<Place<'tcx>> = actual_values.iter().flatten().flat_map(|v| v.deps()).collect();
```

2. Keep the existing indirect-call handling; additionally:
```rust
let mut func_deps = arg_deps.clone();
if let Operand::Copy(p) | Operand::Move(p) = func {
    func_deps.extend(self.read(state, p).deps());
}
self.invalidate_deref_keys(state, &func_deps);
self.write_concrete(state, *destination, ValueSet::unknown(func_deps));
```

3. After `query_mutations`, replay `summary.values`:
```rust
for (w, v) in &summary.values {
    let k = w.local.as_usize();
    if k == 0 {
        let value = self.subst_value(v, &actual_values, &actual_places);
        self.write_concrete(state, *destination, value);
        continue;
    }
    if k > actuals.len() { continue; }
    if !matches!(w.projection.first(), Some(PlaceElem::Deref)) { continue; }
    let Some(targets) = &actuals[k - 1] else { continue; };
    if targets.is_empty() {
        state.flags.unresolved_place = true;
        continue;
    }
    let value = self.subst_value(v, &actual_values, &actual_places);
    for a in targets {
        if let Some(p) = super::summary::append_projection(self.tcx, a, &w.projection[1..]) {
            self.write_concrete(state, p, value.clone());
        } else {
            state.flags.unresolved_place = true;
        }
    }
}
```

4. If `summary.flags.unknown_callee` and the return type is non-unit, write
   `ValueSet::unknown(arg_deps)` to destination (intrinsic/no-MIR path).

5. Keep the existing ret_derives substitution block (pass `&state.rebound` to `resolve_place`).

6. Add `invalidate_deref_keys(state, extra_deps)`:
```rust
fn invalidate_deref_keys(&self, state: &mut MutationDomain<'tcx>, extra: &FxHashSet<Place<'tcx>>) {
    let keys: Vec<Place<'tcx>> = state.store.keys().copied()
        .filter(|p| p.projection.iter().any(|e| matches!(e, PlaceElem::Deref)))
        .collect();
    for k in keys {
        let old = state.store.get(&k).map(|v| v.deps()).unwrap_or_default();
        let mut deps = old;
        deps.extend(extra.iter().copied());
        state.store.insert(k, ValueSet::unknown(deps));
    }
}
```
Call it only when:
```rust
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
```

`subst_value`:
```rust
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
            Some(s) => { out.join(&s); }
            None => {
                let mut impact = FxHashSet::default();
                visit_leaves(e, &mut |p| {
                    if p.local.as_usize() > actual_values.len() { impact.insert(p); }
                });
                out.join(&ValueSet::unknown(impact));
            }
        }
    }
    for p in &v.impact {
        out.impact.extend(self.subst_depend_place(p, actual_values, actual_targets));
    }
    if v.widened {
        out.widened = true;
        out.exprs.clear();
    }
    out
}
```

`subst_expr` rules:
- `Place(p)`: `k = p.local`. `k == 0` -> `Depend([])`; `k > actual_values.len()` -> keep the
  place; otherwise take `actual_values[k-1]`, iterate its candidates:
  - `Place(q)` -> `append_projection(q, p.projection)` (cap); failure -> Depend.
  - `AddrOf { place: q, kind }`:
    - `p.projection` empty -> keep `AddrOf { q, kind }`;
    - `p.projection` starts with `Deref(rest)` -> `Place(append_projection(q, rest))`
      (dereferencing the address reads the referent);
    - otherwise -> `Depend(candidate leaves)`.
  - Any other candidate with `p.projection` empty -> keep the candidate.
  - Otherwise -> `Depend(candidate leaves)`.
- `AddrOf { place: p, kind }`: map through the actual **places/targets**:
  - `k = p.local`; if `k > actual_places.len()` keep the expression.
  - `p.projection` starts with `Deref`: for each target in `actual_targets[k-1]`,
    append `p.projection[1..]` and wrap in `AddrOf { kind }`.
  - Otherwise: for the actual place `A = actual_places[k-1]?`, append `p.projection` and wrap.
  - No actual place / empty target set -> `Depend([])`.
- `Const/SizeOf/AlignOf`: clone.
- `Len(inner)`: substitute inner; wrap each precise candidate in `Len`; non-precise -> Depend.
- `Binary { op, lhs, rhs }`: substitute both, cartesian product through `mk_binary`; cap;
  overflow -> `Depend(union deps)`.
- `Depend(ps)`: `Depend` is never stored in `ValueSet.exprs`; handle defensively by
  substituting each place through `subst_depend_place`.

`subst_depend_place(p, actual_values, actual_targets)`:
- `p.local == 0` -> empty.
- `p.local > actual_values.len()` -> keep `p`.
- `p` starts with `Deref(rest)`: use `actual_targets[k-1]`, append `rest`, return those
  caller places (this maps `Pointee(0)` to `*a`, not the pointer variable `a`).
- otherwise: `actual_values[k-1].as_ref().map(|v| v.deps()).unwrap_or_default()`.

- [ ] **Step 7: Extraction**

Rewrite `run_body_dataflow`:

```rust
let analysis = MutationDataflow {
    tcx,
    generic_args,
    typing_env,
    arg_count: body.arg_count,
    body,
    query,
};
let mut cursor = analysis.iterate_to_fixpoint(tcx, body, None).into_results_cursor(body);
let mut observable: FxHashSet<Place<'tcx>> = FxHashSet::default();
let mut return_states: Vec<MutationDomain<'tcx>> = Vec::new();
let mut flags = Incompleteness::default();
for (bb, data) in body.basic_blocks.iter_enumerated() {
    cursor.seek_to_block_end(bb);
    let state = cursor.get();
    flags.or_assign(&state.flags);
    for k in state.store.keys() {
        if is_observable(k, analysis.arg_count) { observable.insert(*k); }
    }
    if matches!(data.terminator().kind, TerminatorKind::Return) {
        return_states.push(state.clone());
    }
}
let mut joined = analysis.empty();
for s in &return_states { joined.join(s); }

let mut out = MutationSummary::default();
out.flags = flags;
for w in observable {
    let v = if joined.store.keys().any(|k| k.local == w.local) {
        MutationDomain::read_direct_in(
            tcx, analysis.arg_count, &joined.store, &joined.derivation, &joined.rebound, &w, 0,
        ).unwrap_or_else(|| ValueSet::unknown(Default::default()))
    } else {
        ValueSet::unknown(Default::default())
    };
    out.values.insert(w, sanitize(v, analysis.arg_count));
}
for (p, v) in &joined.store {
    if p.local.as_usize() == 0 {
        if !body.local_decls[Local::ZERO].ty.is_unit() {
            out.values.insert(*p, sanitize(v.clone(), analysis.arg_count));
        }
    }
}
out
```

`sanitize`:
```rust
fn sanitize<'tcx>(v: ValueSet<'tcx>, arg_count: usize) -> ValueSet<'tcx> {
    let mut out = ValueSet::default();
    let mut impact = FxHashSet::default();
    for p in &v.impact {
        if p.local.as_usize() >= 1 && p.local.as_usize() <= arg_count { impact.insert(*p); }
    }
    for e in &v.exprs {
        let mut ok = true;
        visit_leaves(e, &mut |p| {
            let i = p.local.as_usize();
            if i < 1 || i > arg_count { ok = false; }
        });
        if ok && expr_depth(e) <= MAX_EXPR_DEPTH {
            out.exprs.insert(e.clone());
        } else {
            visit_leaves(e, &mut |p| {
                let i = p.local.as_usize();
                if i >= 1 && i <= arg_count { impact.insert(p); }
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
```

`read_direct_in` returns `Option<ValueSet>`; `None` means the place is a temp with no
tracked value, and the caller substitutes `ValueSet::unknown(impact)`.

- [ ] **Step 8: Adapt query, table, context builder**

- `query.rs`: depth-cap summary uses `MutationSummary::default()` with the recursion flag
  (the struct now has `values`; no other change). Table path unchanged.
- `table.rs`: no structural change in this task. `instantiate_templates` synthesizes
  `Depend([target])` for each write.
- `context_builder/mutation.rs:86`: replace `for write in &summary.writes {` with
  `for write in summary.writes() {`; `write` is now `&Place`.

- [ ] **Step 9: JSON values (text unchanged)**

In `mod.rs`:
- `absorbed_writes(&summary)` iterates `summary.values.iter().filter(local >= 1)` instead of
  `summary.writes`; keep the same absorption logic.
- Add `fn render_value(&self, api, vs: &ValueSet) -> String`:
```rust
fn render_value(&self, api: DefId, vs: &ValueSet<'tcx>) -> String {
    let mut parts: Vec<String> = vs.candidates().iter()
        .map(|e| self.render_expr(api, e))
        .collect();
    parts.sort();
    parts.dedup();
    parts.join(" | ")
}
```
- Add `fn render_expr(&self, api, e: &CNumExpr) -> String` using the mutation `render_place`
  for `Place`/`AddrOf`/`Depend`, `Binary` with `op` rendered via a local `bin_op_str`, and the
  `contract.rs::render_expr` style for `Const/SizeOf/AlignOf/Len`.
- `JsonMutation` gains `value: String`; fill from `summary.values.get(p)`.
- `JsonApi` gains `returns: Vec<JsonReturn>`:
```rust
#[derive(Serialize)]
struct JsonReturn { place: String, fields: Vec<JsonField>, value: String }
```
Fill from `summary.ret_values()` sorted by `place`; `fields` = `field_chain(*api, p)`.
- Keep `run()` inclusion unchanged for this task:
```rust
let has_writes = summary.writes().next().is_some();
if !has_writes && summary.flags == Incompleteness::default() { continue; }
```

- [ ] **Step 10: Run the mutation tests**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests mutation_ 2>&1 | tail -30
```

Expected: all existing mutation tests pass, plus the two new tests. If a test fails because
of `Depend` rendering or a value mismatch, inspect the report output:
`cargo test --test tests mutation_direct_field_write -- --nocapture`.

- [ ] **Step 11: Regenerate the JSON artifact**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx/tests/analyze/mutation_simple
cargo rapx analyze mutation --dump api_mutations.json
```

or simply run `cargo test --test tests mutation_dump_json_creates_file` once and commit the
updated `api_mutations.json`.

- [ ] **Step 12: Commit**

```bash
git add rapx/src/analysis/mutation rapx/src/analysis/testgen/context_builder/mutation.rs \
        rapx/tests/analyze/mutation_simple/src/lib.rs \
        rapx/tests/analyze/mutation_simple/api_mutations.json \
        rapx/tests/suites/analyze.rs
git commit -m "feat(mutation): compute value relations through a forward store

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 3: Text output, ret_derives auto-derivation, report inclusion

**Files:**
- Modify: `rapx/src/analysis/mutation/mod.rs`
- Modify: `rapx/src/analysis/mutation/dataflow.rs` (auto ret_derives at extraction)
- Modify: `rapx/tests/suites/analyze.rs`
- Modify: `rapx/tests/analyze/mutation_simple/api_mutations.json`

**Interfaces:**
- Consumes: `MutationSummary.values`, `ValueSet::candidates`.
- Produces: text `mutates: <place> = <value>`; `returns:` value lines; `returns: ret -> P`
  pointee lines; JSON `returns[].kind` and `pointees`.

- [ ] **Step 1: Write the failing tests**

Update/add in `analyze.rs`:

```rust
#[test]
fn mutation_relation_text() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::set_from");
    assert_contain(block, "mutates: self.a = src.x");
    let block = mutation_block(&output, "S::inc");
    assert_contain(block, "mutates: self.a = self.a + k");
    let block = mutation_block(&output, "S::shl");
    assert_contain(block, "mutates: self.a = self.a << k");
    let block = mutation_block(&output, "S::choose");
    assert_contain(block, "mutates: self.a = src.x | src.y");
    let block = mutation_block(&output, "S::maybe_write");
    // render_value sorts rendered candidates, so the constant precedes the place.
    assert_contain(block, "mutates: self.a = 1 | self.a");
}

#[test]
fn mutation_ret_values_and_pointees() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "identity");
    assert_contain(block, "returns: ret = x");
    let block = mutation_block(&output, "S::make_pair");
    assert_contain(block, "returns: ret.x = self.a");
    assert_contain(block, "returns: ret.y = 0");
}

#[test]
fn mutation_field_ptr_addr_of() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::field_ptr");
    assert_contain(block, "returns: ret = &mut self.a");
    assert_not_contain(block, "ret -> self.a");
}
```

Add fixture APIs:

```rust
impl S {
    /// Precise address-of ret value; pointee is implied by AddrOf.
    pub fn field_ptr(&mut self) -> &mut i32 {
        &mut self.a
    }

    /// One path writes, the other leaves the entry value: identity candidate.
    pub fn maybe_write(&mut self, c: bool) {
        if c {
            self.a = 1;
        }
    }
}
```

Delete the old `mutation_by_value_param_not_reported` and
`mutation_constructor_ret_writes_not_reported` tests; their invariants are replaced by the
two tests below (ret-only APIs are now reported). Update the other affected tests:

```rust
#[test]
fn mutation_by_value_param_now_reports_ret() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::by_value_param");
    assert_contain(block, "returns:");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_constructor_reports_ret_fields() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::new");
    assert_contain(block, "returns: ret.a = 0");
    assert_contain(block, "returns: ret.b = 0");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_type_level_chain_text() {
    // expected line now includes the value
    assert_contain(block, "mutates: self.a = 1  (S::a)");
}
```

`mutation_write_via_accessor_flagged` changes because auto-derived ret_derives now resolve it:

```rust
#[test]
fn mutation_write_via_accessor_resolved() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::write_via_accessor");
    assert_contain(block, "mutates: self.b = 1");
}
```

Requirement: `by_value_param` returning `x` after `x.a = 1` gives a `Depend` ret (whole
local has only field keys). The assertion only requires a `returns:` line.

- [ ] **Step 2: Run to verify failures**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests mutation_relation_text 2>&1 | tail -20
```

Expected: FAIL (`mutates: self.a` without `= src.x`).

- [ ] **Step 3: Auto-derive ret_derives at extraction**

At the end of `run_body_dataflow`, after collecting `out.values`:

```rust
for (p, v) in out.values.clone() {
    if p.local.as_usize() != 0 { continue; }
    for e in &v.exprs {
        match e {
            CNumExpr::AddrOf { place, .. } => { out.ret_derives.insert(*place); }
            CNumExpr::Place(q) => {
                let ty = q.ty(&body.local_decls, tcx).ty;
                if super::summary::is_ptr_like_ty(tcx, ty) {
                    if let Some(pointee) = super::summary::append_projection(
                        tcx, q, &[PlaceElem::Deref],
                    ) {
                        out.ret_derives.insert(pointee);
                    }
                }
            }
            _ => {}
        }
    }
}
```

Filter each entry to signature-rooted places (`1..=arg_count`).

- [ ] **Step 4: Switch report inclusion**

In `MutationAnalyzer::run`, replace the skip condition:

```rust
if summary.values.is_empty() && summary.flags == Incompleteness::default() {
    continue;
}
```

This makes every public API with a non-unit return appear (user-approved).

- [ ] **Step 5: Text rendering**

- `write_line` -> `mutation_line`:
```rust
fn mutation_line(&self, api: DefId, place: &Place<'tcx>, value: &ValueSet<'tcx>) -> String {
    let place_text = self.render_place(api, place);
    let chain = self.field_chain(api, place);
    let suffix = if chain.is_empty() { String::new() } else {
        format!("  ({})", chain.iter().map(|(t, f, _)| format!("{t}::{f}")).collect::<Vec<_>>().join(" -> "))
    };
    format!("mutates: {place_text} = {}{suffix}", self.render_value(api, value))
}
```
- `emit_text`: after `mutates` lines, emit returns:
```rust
let mut rets = absorbed_facts(summary.ret_values());
rets.sort_by_key(|(p, _)| self.render_place(*api, p));
let implied: FxHashSet<Place> = rets.iter()
    .flat_map(|(_, v)| v.candidates().into_iter())
    .filter_map(|e| match e { CNumExpr::AddrOf { place, .. } => Some(place), _ => None })
    .collect();
for (p, v) in &rets {
    out.push_str(&format!("  returns: {} = {}\n",
        self.render_place(*api, p), self.render_value(*api, v)));
}
// pointee lines not implied by AddrOf candidates
let mut pointees: Vec<Place> = summary.ret_derives.iter()
    .filter(|p| !implied.contains(p)).copied().collect();
pointees.sort_by_key(|p| self.render_place(*api, p));
for p in pointees {
    let chain = self.field_chain(*api, &p);
    let suffix = if chain.is_empty() { String::new() } else {
        format!("  ({})", chain.iter().map(|(t, f, _)| format!("{t}::{f}"))
            .collect::<Vec<_>>().join(" -> "))
    };
    out.push_str(&format!("  returns: ret -> {}{suffix}\n", self.render_place(*api, &p)));
}
```
Note: the pointee line's right side is the place rendering; append the field-chain suffix
for consistency (`self.value  (Cell::value)`).
- Replace `absorbed_writes` with a generic helper and apply it to both parameter and ret
  facts:

```rust
fn absorbed_facts<'a>(
    facts: impl Iterator<Item = (&'a Place<'tcx>, &'a ValueSet<'tcx>)>,
) -> Vec<(&'a Place<'tcx>, &'a ValueSet<'tcx>)> {
    let all: Vec<_> = facts.collect();
    all.iter().copied().filter(|(p, _)| {
        !all.iter().any(|(q, qv)| {
            q.local == p.local
                && q.projection.len() < p.projection.len()
                && q.projection.iter().zip(p.projection.iter()).all(|(a, b)| a == b)
                && qv.is_precise()
        })
    }).collect()
}
```

Apply `absorbed_facts(summary.values.iter().filter(local >= 1))` for `mutates` and
`absorbed_facts(summary.ret_values())` for `returns` (both text and JSON). A parent fact that
is `Depend`/widened does not absorb precise children.

- [ ] **Step 6: JSON additions**

- `JsonMutation.value` already added in Task 2.
- `JsonReturn`:
```rust
#[derive(Serialize)]
struct JsonReturn {
    kind: &'static str,             // "value" | "pointee"
    place: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    fields: Vec<JsonField>,
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pointees: Option<Vec<JsonPointee>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    points_to: Option<String>,
}
#[derive(Serialize)]
struct JsonPointee { place: String, fields: Vec<JsonField> }
```
- Value entries include `pointees` for every AddrOf candidate in that fact.
- Pointee entries only for `ret_derives` not implied by any value fact's AddrOf.

- [ ] **Step 7: Update `mutation_json_fields` and regenerate the artifact**

Add assertions:
```rust
assert_contain(&json, "\"value\": \"1\"");
assert_contain(&json, "\"returns\"");
```

Regenerate `api_mutations.json` by running the dump test once.

- [ ] **Step 8: Run mutation tests**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests mutation_ 2>&1 | tail -40
```

Expected: all mutation tests pass, including the updated inclusion/ret/pointee tests.

- [ ] **Step 9: Commit**

```bash
git add rapx/src/analysis/mutation rapx/tests/suites/analyze.rs \
        rapx/tests/analyze/mutation_simple/src/lib.rs \
        rapx/tests/analyze/mutation_simple/api_mutations.json
git commit -m "feat(mutation): report value relations and return pointees

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 4: Table value templates

Task 2 already implements `subst_depend_place` (Deref projections map through
`actual_targets`; non-Deref dependencies use the actual value's deps). This task only adds
table templates and exercises that path.

**Files:**
- Modify: `rapx/src/analysis/mutation/table.rs`
- Modify: `rapx/src/analysis/mutation/summary.rs` (`instantiate_templates`)
- Modify: `rapx/tests/suites/analyze.rs` (table value assertions)
- Modify: `rapx/tests/analyze/mutation_simple/api_mutations.json`

**Interfaces:**
- Produces:
  - `PlaceTemplate { base, ret, deref, value_chain }` (`ret=true` -> `Local(0)`)
  - `ValueTemplate::{Arg, Pointee, WrappedValue, AddrOfWrappedValue, Depend}`
  - `TableEntry.values: Vec<(PlaceTemplate, ValueTemplate)>`

- [ ] **Step 1: Write failing tests**

```rust
#[test]
fn mutation_table_value_relations() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    assert_contain(mutation_block(&output, "S::cell_set"), "mutates: self.cell = 1");
    assert_contain(mutation_block(&output, "S::refcell_write"), "mutates: self.refcell = 1");
    assert_contain(mutation_block(&output, "S::cell_as_ptr_write"), "mutates: self.cell = 1");
    assert_contain(mutation_block(&output, "atomic_store_api"), "mutates: *a = 1");
    assert_contain(mutation_block(&output, "atomic_swap_api"), "mutates: *a = Depend([*a])");
}
```

- [ ] **Step 2: Run to verify failures**

```bash
cargo test --test tests mutation_table_value_relations 2>&1 | tail -20
```

Expected: FAIL; current table facts render `= Depend([...])` for every write.

- [ ] **Step 3: Extend PlaceTemplate and TableEntry**

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PlaceTemplate {
    pub base: usize,
    pub ret: bool,
    pub deref: bool,
    pub value_chain: bool,
}

const fn t(base: usize, deref: bool, value_chain: bool) -> PlaceTemplate {
    PlaceTemplate { base, ret: false, deref, value_chain }
}
const fn tr(deref: bool, value_chain: bool) -> PlaceTemplate {
    PlaceTemplate { base: 0, ret: true, deref, value_chain }
}

#[derive(Clone, Debug)]
pub(crate) enum ValueTemplate {
    Arg(usize),
    Pointee(usize),
    WrappedValue(usize),
    AddrOfWrappedValue(usize),
    Depend(Vec<PlaceTemplate>),
}

#[derive(Clone, Debug, Default)]
pub(crate) struct TableEntry {
    pub writes: Vec<PlaceTemplate>,
    pub ret_derives: Vec<PlaceTemplate>,
    pub values: Vec<(PlaceTemplate, ValueTemplate)>,
}
```

`entry` remains two-arg for existing rows; add `fn entry_v(writes, ret_derives, values)`.

- [ ] **Step 4: Instantiate value templates**

In `summary.rs`, factor the projection-building part of `instantiate_template` into:

```rust
fn template_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    local: Local,
    mut ty: Ty<'tcx>,
    deref: bool,
    value_chain: bool,
) -> Option<Place<'tcx>>
```

`instantiate_template` chooses `local`/starting `ty` from `t.ret` (return type) or `t.base`
(input type), then calls `template_place`.

Add:

```rust
fn instantiate_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    callee_args: GenericArgsRef<'tcx>,
    v: &ValueTemplate,
) -> Option<ValueSet<'tcx>> {
    let sig = tcx.fn_sig(callee).instantiate(tcx, callee_args).skip_norm_wip();
    // `skip_norm_wip` is `crate::compat::SkipNormWip`, as used by
    // `instantiate_template` in this file.
    match v {
        ValueTemplate::Arg(k) => Some(ValueSet::from_place(Place {
            local: Local::from_usize(k + 1),
            projection: tcx.mk_place_elems(&[]),
        })),
        ValueTemplate::Pointee(k) => Some(ValueSet::from_place(Place {
            local: Local::from_usize(k + 1),
            projection: tcx.mk_place_elems(&[PlaceElem::Deref]),
        })),
        ValueTemplate::WrappedValue(k) => {
            let mut ty = *sig.inputs().skip_binder().get(*k)?;
            ty = peel_ptr(ty)?;
            let mut elems = vec![PlaceElem::Deref];
            while let Some((adt_did, _)) = adt_from_ty(ty) {
                if !is_transparent_wrapper(tcx, adt_did) { break; }
                let (idx, fty) = transparent_value_field(tcx, ty)?;
                elems.push(PlaceElem::Field(idx, fty));
                ty = fty;
            }
            Some(ValueSet::from_place(Place { local: Local::from_usize(k + 1), projection: tcx.mk_place_elems(&elems) }))
        }
        ValueTemplate::AddrOfWrappedValue(k) => {
            let mut ty = peel_ptr(*sig.inputs().skip_binder().get(*k)?)?;
            let mut elems = vec![PlaceElem::Deref];
            while let Some((adt_did, _)) = adt_from_ty(ty) {
                if !is_transparent_wrapper(tcx, adt_did) { break; }
                let (idx, fty) = transparent_value_field(tcx, ty)?;
                elems.push(PlaceElem::Field(idx, fty));
                ty = fty;
            }
            let place = Place {
                local: Local::from_usize(k + 1),
                projection: tcx.mk_place_elems(&elems),
            };
            Some(ValueSet::from_expr(CNumExpr::AddrOf {
                place,
                kind: addr_kind(tcx, sig.output().skip_binder()),
            }))
        }
        ValueTemplate::Depend(ts) => {
            let mut places = Vec::new();
            for t in ts {
                let p = instantiate_template(tcx, callee, callee_args, t)?;
                places.extend(std::iter::once(p));
            }
            Some(ValueSet::unknown(FxHashSet::from_iter(places)))
        }
    }
}
```

`AddrKind` from the callee return type:
```rust
fn addr_kind(tcx: TyCtxt<'_>, out: Ty<'_>) -> AddrKind {
    match out.kind() {
        TyKind::RawPtr(_, rustc_middle::ty::Mutability::Mut) => AddrKind::RawMut,
        TyKind::RawPtr(_, _) => AddrKind::RawConst,
        TyKind::Ref(_, _, rustc_middle::ty::Mutability::Mut) => AddrKind::Mut,
        _ => AddrKind::Shared,
    }
}
```

`instantiate_templates`:
- For each `writes` template, compute target `p`; look up an explicit `(pt, vt)` with
  `pt == t`; value = explicit or `ValueSet::unknown(FxHashSet::from_iter([p]))`.
- For each `(pt, vt)` with `pt.ret`, instantiate the ret place and insert its value.
- Keep `ret_derives` instantiation.

- [ ] **Step 5: Add table rows**

Extend `entry_v` and update rows:

| Row | `values` |
|---|---|
| `core::cell::set` | `(*arg0).value = Arg(1)` |
| `core::cell::replace` | same + `ret = WrappedValue(0)` |
| `alloc::cell::replace` (cleaned path as in existing table) | same |
| `core::cell::swap` | `(*arg0).value = WrappedValue(1)`, `(*arg1).value = WrappedValue(0)` |
| `core::ptr::write` / `write_volatile` | `*arg0 = Arg(1)` |
| `core::ptr::swap` / `mem::swap` | `*arg0 = Pointee(1)`, `*arg1 = Pointee(0)` |
| `core::mem::replace` | `*arg0 = Arg(1)`, `ret = Pointee(0)` |
| `core::ptr::copy` / `copy_nonoverlapping` | `*arg1 = Depend([Pointee(0), Pointee(1)])` |
| atomic `store` | `*arg0 = Arg(1)` |
| atomic `swap` / `fetch_*` | `*arg0 = Depend([Pointee(0)])` |
| `core::cell::as_ptr`, `core::cell::get` (UnsafeCell branch), `core::cell::get_mut` | `ret = AddrOfWrappedValue(0)` |
| `alloc::rc::make_mut`, `alloc::sync::make_mut`, `get_mut` | `ret = Depend([Pointee(0)])`（引用指向 Rc 堆内容，地址不是 `&(*arg0)`；`get_mut` 还返回 `Option`） |
| `core::cell::borrow` / `borrow_mut` | `ret = Depend([Pointee(0)])`（guard 结构体） |
| slice/vec index accessors（`get_mut` 等） | `ret = Depend([Pointee(0)])`（返回 `Option`，且索引未知） |
| trait fallback（Index/Deref） | `ret = Depend([Pointee(0)])`（索引未知，仅知道指向容器） |

For `Cell::replace`/`RefCell::replace`, the write target is `W_VALUE0` (value chain); use the
same `PlaceTemplate` with `value_chain: true`.

- [ ] **Step 6: Verify `Depend` substitution**

`subst_depend_place` is implemented in Task 2 (Step 6). Confirm the table path exercises it:

- `Cell::set` uses `Arg(1)` -> an actual constant contributes no place (value is `1`).
- `atomic_swap_api` uses `Depend([Pointee(0)])` -> maps to the caller's `*a`.
- Any `Depend` template with an `Arg(k)` whose actual is a parameter contributes that
  parameter's place.

No code change is expected here; adjust only if `mutation_table_value_relations` fails.

- [ ] **Step 7: Run table tests and the mutation suite**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests mutation_ 2>&1 | tail -40
```

Expected: all pass; the new table assertions pass.

- [ ] **Step 8: Regenerate the JSON artifact and commit**

```bash
cargo test --test tests mutation_dump_json_creates_file
git add rapx/src/analysis/mutation/table.rs rapx/src/analysis/mutation/summary.rs \
        rapx/tests/suites/analyze.rs rapx/tests/analyze/mutation_simple/api_mutations.json
git commit -m "feat(mutation): add value relations for std table entries

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 5: Depend/widening, unknown callees, and edge-case coverage

**Files:**
- Modify: `rapx/tests/analyze/mutation_simple/src/lib.rs`
- Modify: `rapx/tests/suites/analyze.rs`
- Modify: `rapx/src/analysis/mutation/{dataflow,mod}.rs` only if a test exposes a gap
- Regenerate `api_mutations.json`

**Interfaces:**
- Consumes everything from Tasks 1-4.

- [ ] **Step 1: Add fixtures**

```rust
/// Unsupported unary op -> Depend.
pub fn not_api(p: &mut u32, q: &u32) {
    *p = !*q;
}

/// Loop-carried expression -> widened -> Depend.
pub fn loop_accum(p: &mut u32, k: u32) {
    for _ in 0..k {
        *p = *p + 1;
    }
}

extern "C" { fn opaque(x: u32) -> u32; }

/// Unknown callee return -> Depend with argument deps.
pub unsafe fn unknown_ret(p: &mut u32, q: u32) {
    *p = opaque(q);
}

/// Indirect call destination -> Depend and flag.
pub fn indirect_ret(p: &mut u32, f: fn(u32) -> u32, q: u32) {
    *p = f(q);
}

/// Raw pointer address-of ret value.
pub fn raw_field_ptr(&mut self) -> *mut i32 {
    &mut self.a
}
```

- [ ] **Step 2: Add assertions**

```rust
#[test]
fn mutation_depend_and_widening() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);

    let block = mutation_block(&output, "not_api");
    assert_contain(block, "mutates: *p = Depend([*q])");
    assert_contain(block, "unsupported_rvalue: true");

    let block = mutation_block(&output, "loop_accum");
    assert_contain(block, "mutates: *p = Depend([*p])");
    assert_contain(block, "widened: true");

    let block = mutation_block(&output, "unknown_ret");
    assert_contain(block, "mutates: *p = Depend([q])");
    assert_contain(block, "unknown_callee: true");

    // The indirect callee's destination depends on the function pointer and
    // the actual argument only (data dependencies, not control dependencies).
    let block = mutation_block(&output, "indirect_ret");
    assert_contain(block, "mutates: *p = Depend([f, q])");
    assert_contain(block, "indirect_call: true");

    let block = mutation_block(&output, "S::raw_field_ptr");
    assert_contain(block, "returns: ret = &raw mut self.a");
}
```

- [ ] **Step 3: Run and fix gaps**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests mutation_depend_and_widening 2>&1 | tail -40
```

Expected: PASS after implementing:
- `Rvalue::UnaryOp` non-Neg -> `ValueSet::unknown(deps)` + `unsupported_rvalue`.
- Binary operand cartesian overflow -> `widened` with all deps.
- Unknown callee: destination `ValueSet::unknown(arg_deps)`.
- Indirect call: destination + invalidation.
- `raw_field_ptr`: MIR uses `RValue::RawPtr` in the return value; `AddrOf(RawMut)` renders
  `&raw mut self.a`.

If `loop_accum` does not widen (rustc may fold or the loop body is optimized), loosen the
assertion to `mutates: *p` plus `widened: true` or choose a different widening fixture
(e.g., conditional reborrow chain of length 5). Document the actual output in the test.

- [ ] **Step 4: Run the full mutation suite**

```bash
cargo test --test tests mutation_ 2>&1 | tail -40
```

Expected: all mutation tests pass.

- [ ] **Step 5: Commit**

```bash
git add rapx/tests/analyze/mutation_simple/src/lib.rs rapx/tests/suites/analyze.rs \
        rapx/tests/analyze/mutation_simple/api_mutations.json \
        rapx/src/analysis/mutation
git commit -m "test(mutation): cover Depend widening and unknown callees

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 6: Full-suite verification and artifact finalization

**Files:**
- Modify: `rapx/tests/analyze/mutation_simple/api_mutations.json` (final regeneration)

- [ ] **Step 1: Run the mutation suite**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests mutation_ 2>&1 | tail -40
```

Expected: 0 failures.

- [ ] **Step 2: Run the full suite**

```bash
cargo test --test tests 2>&1 | tail -40
```

Expected: the same 8 pre-existing failures as the base commit (`adg_*` ×3, `dangling_min`,
`extract`, `lifesonar_*` ×3) and no new failures. To verify parity, run the same command at
the base commit in a scratch worktree if any failure looks new.

- [ ] **Step 3: Regenerate and verify the artifact is deterministic**

```bash
cd /home/wizeaz/RAP/.worktree/mutation-relations/rapx
cargo test --test tests mutation_dump_json_creates_file
git diff --stat rapx/tests/analyze/mutation_simple/api_mutations.json
cp rapx/tests/analyze/mutation_simple/api_mutations.json /tmp/api_mutations.first.json
cargo test --test tests mutation_dump_json_creates_file
diff /tmp/api_mutations.first.json rapx/tests/analyze/mutation_simple/api_mutations.json
```

Expected: no diff (deterministic output).

- [ ] **Step 4: Final commit**

```bash
git add rapx/tests/analyze/mutation_simple/api_mutations.json
git commit -m "test(mutation): finalize relation report artifacts

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

## Self-Review Checklist

Before handing off, the controller should verify:

- [ ] Spec §表达式类型: Task 1 covers `AddrOf`, `Depend`, `Shl`/`Shr`, and all contract match sites.
- [ ] Spec §ValueSet/Summary: Task 2 covers merge, join, widening, `writes()`/`ret_values()`.
- [ ] Spec §Domain/non-SSA: Task 2 covers `rebound`, entry seeding, `StorageDead`.
- [ ] Spec §读/写/rvalue/Call/提取: Tasks 2-5 cover each rule; `Depend` substitution uses
      actual value deps (Task 4, Step 6).
- [ ] Spec §手工表: Task 4 covers `ValueTemplate` and rows.
- [ ] Spec §输出: Task 3 covers text/JSON, AddrOf pointee suppression, `returns`, absorption.
- [ ] Spec §测试: Tasks 2-5 cover forward/arithmetic/shift/branch/rebind/ret/AddrOf/table/Depend.
- [ ] No placeholders; every task has concrete code and a verification command.
