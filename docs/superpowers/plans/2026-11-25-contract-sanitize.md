# Safety Contract Sanitize Rules Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add extensible transfer-time and final type-invariant sanitization for reference-derived and `NonNull`-derived safety contracts.

**Architecture:** Add a dedicated `api_contracts::sanitize` module that evaluates one `ApiContract` against structured source facts and returns `Option<SanitizeReason>`. MIR dataflow only constructs facts at assignment/call-return transfer points and calls a shared filter before substitution/penetration; `run_body_dataflow` invokes the same rule layer once more before internalization and signature filtering.

**Tech Stack:** Rust 2024, rustc private MIR APIs, `rustc_mir_dataflow`, existing RAPx `api_contracts` and integration-test harness.

**Spec:** `docs/superpowers/specs/2026-11-25-contract-sanitize-design.md`

## Global Constraints

- Sanitize only when the contract is guaranteed for every defined Rust execution; otherwise keep the contract unchanged.
- Scope is limited to reference sources and `core::ptr::NonNull` sources; no constants, `ValidNum`, container APIs, ZST rules, write postconditions, or path-sensitive rules.
- `Align` uses `align_of`, never `size_of`.
- Instantiate MIR-side referent/source types with the current query `generic_args` and `typing_env` before comparing with contract types or querying layout.
- Do not use `helpers::mir_utils::layout_of_ty` for sanitize layout decisions; it constructs its own env and maps unknown params to `(0, 0)`.
- Sanitization must not set, clear, or otherwise modify `Incompleteness` flags.
- Do not change text/JSON report schema and do not add a rule registry, trait-object framework, or configuration switch.
- JSON leaf contracts bypass sanitize; local MIR bodies sanitize contracts that propagate from them.
- Integration-test assertions must check concrete contracts/flags, not merely API presence.
- Use the existing `run_with_args` harness for fixture runs; it touches the fixture source so cargo does not reuse a stale pre-sanitize analysis result.

## Review Focus

1. Nested monomorphization can compare a `u8` contract type against a raw `T` MIR local type; expect Task 1's `ref_nested_generic` test to catch under-sanitization.
2. Field-reference MIR often uses a temporary (`_2 = copy (_1.0); _0 = &raw const (*_2)`); expect Task 1's field test to catch surface-syntax-only matching.
3. Packed field *addresses* must not inherit the field type's alignment; expect Task 1's `packed_field_addr` negative test to keep `Align`.
4. Empty slices make `Init(p, E, 1)` unproved; expect Task 2's `slice_ref_one` negative test to keep the range contract.
5. Local user-defined `NonNull` must not gain std type invariants; expect Task 3's `local_nonnull` test to keep `NonNull`.
6. Newer toolchains may wrap `NonNull`'s pointer field in a pattern type; expect Task 3's `bar_vec` test to prove the prefix walker peels it.

---

### Task 1: Reference transfer rules and final reference fallback

**Files:**
- Create: `rapx/src/analysis/api_contracts/sanitize.rs`
- Modify: `rapx/src/analysis/api_contracts/mod.rs:4-6`
- Modify: `rapx/src/analysis/api_contracts/dataflow.rs:463-485,942-992,1405-1473`
- Modify: `rapx/tests/analyze/contract_simple/src/lib.rs`
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Produces:
  ```rust
  pub(crate) struct SanitizeCx<'tcx> {
      pub tcx: TyCtxt<'tcx>,
      pub body: &'tcx Body<'tcx>,
      pub generic_args: GenericArgsRef<'tcx>,
      pub typing_env: TypingEnv<'tcx>,
  }

  pub(crate) enum SanitizeFact<'tcx> {
      Reference { destination: Local, source: Place<'tcx> },
  }

  pub(crate) enum SanitizeReason {
      ReferenceNonNull,
      ReferenceAlign,
      ReferenceRange,
  }

  pub(crate) fn sanitize_destination(
      cx: &SanitizeCx<'tcx>,
      set: &mut FxHashSet<ApiContract<'tcx>>,
      fact: &SanitizeFact<'tcx>,
  );

  pub(crate) fn sanitize_final(
      cx: &SanitizeCx<'tcx>,
      set: &mut FxHashSet<ApiContract<'tcx>>,
  );

  pub(crate) fn reference_deref_source(
      cx: &SanitizeCx<'tcx>,
      place: &Place<'tcx>,
  ) -> Option<Place<'tcx>>;
  ```
- Consumes: existing `ApiContract`, `ApiContractKind`, `CNumExpr`, `ContractDomain`, `projections_supported`, `def_id` type helpers, and `catch_panic`.

- [ ] **Step 1: Add failing reference-sanitize fixtures**

Add to `rapx/tests/analyze/contract_simple/src/lib.rs`:

```rust
pub unsafe fn ref_cast_slice<'a>(r: &'a u8) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(r as *const u8, 1) }
}

pub unsafe fn ref_mut_cast_slice<'a>(r: &'a mut u8) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(r as *mut u8 as *const u8, 1) }
}

pub unsafe fn ref_raw_slice<'a>(r: &'a u8) -> &'a [u8] {
    let p = &raw const *r;
    unsafe { core::slice::from_raw_parts(p, 1) }
}

pub struct HoldsRef<'a> {
    pub f: &'a u8,
}

pub unsafe fn ref_field_slice<'a>(s: &'a HoldsRef<'a>) -> &'a [u8] {
    let p = &raw const *s.f;
    unsafe { core::slice::from_raw_parts(p, 1) }
}

pub unsafe fn ref_cast_len_two<'a>(r: &'a u8) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(r as *const u8, 2) }
}

#[repr(align(64))]
pub struct AlignedZst;

pub unsafe fn ref_align_mismatch<'a>(r: &'a u8) -> &'a [AlignedZst] {
    unsafe { core::slice::from_raw_parts(r as *const u8 as *const AlignedZst, 1) }
}

#[repr(packed)]
pub struct PackedU64 {
    pub f: u64,
}

pub unsafe fn packed_field_addr<'a>(s: &'a PackedU64) -> &'a [u64] {
    let p = &raw const (*s).f;
    unsafe { core::slice::from_raw_parts(p, 1) }
}

fn ref_read_generic<T>(r: &T) -> T {
    unsafe { core::ptr::read(r as *const T) }
}

pub fn ref_nested_generic(r: &u8) -> u8 {
    ref_read_generic(r)
}
```

- [ ] **Step 2: Add failing integration tests**

Add tests near the existing contract tests in `rapx/tests/suites/analyze.rs`:

```rust
#[test]
fn contract_sanitize_reference_cast() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    for api in ["ref_cast_slice", "ref_mut_cast_slice"] {
        let block = contract_block(&output, api);
        assert_contain(block, "ValidNum");
        assert_not_contain(block, "NonNull(r)");
        assert_not_contain(block, "Align(r, u8)");
        assert_not_contain(block, "Init(r, u8, 1)");
    }
}

#[test]
fn contract_sanitize_reference_raw_and_field() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    for api in ["ref_raw_slice", "ref_field_slice"] {
        let block = contract_block(&output, api);
        assert_contain(block, "ValidNum");
        assert_not_contain(block, "NonNull(");
        assert_not_contain(block, "Align(");
        assert_not_contain(block, "Init(");
    }
}

#[test]
fn contract_sanitize_reference_keeps_unproved() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);

    let block = contract_block(&output, "ref_cast_len_two");
    assert_not_contain(block, "NonNull(r)");
    assert_not_contain(block, "Align(r, u8)");
    assert_contain(block, "Init(r, u8, 2)");

    let block = contract_block(&output, "ref_align_mismatch");
    assert_not_contain(block, "NonNull(r)");
    assert_contain(block, "Align(r, AlignedZst)");

    let block = contract_block(&output, "packed_field_addr");
    assert_contain(block, "NonNull(");
    assert_contain(block, "Align(");
}

#[test]
fn contract_sanitize_nested_generic() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: ref_cast_slice:");
    assert_not_contain(&output, "API: ref_nested_generic:");
}
```

- [ ] **Step 3: Run tests to verify failure**

Run:

```bash
cargo test -p rapx --test tests contract_sanitize_reference -- --nocapture
cargo test -p rapx --test tests contract_sanitize_nested_generic -- --nocapture
```

Expected: FAIL because `NonNull`, `Align`, and single-element `Init` contracts are still reported for reference-derived pointers.

- [ ] **Step 4: Implement the sanitize module and reference rules**

Create `sanitize.rs` with the interfaces above. Implement:

- `SanitizeCx::inst_ty` / `inst_place` using `instantiate_and_normalize_erasing_regions(self.generic_args, self.typing_env, ...)`.
- `sanitize_destination`: drain the set, call `sanitize_contract`, keep contracts with `None`.
- `sanitize_contract` for `SanitizeFact::Reference`:
  - only match pointer expressions exactly equal to `CNumExpr::Place(Place::from(destination))`;
  - `NonNull` always returns `ReferenceNonNull`;
  - `Align(ptr, U)` returns `ReferenceAlign` when instantiated `U == T`, or when both layouts are known in `cx.typing_env` and `align_of(T) >= align_of(U)`;
  - `Init`/`Allocated`/`InBound` return `ReferenceRange` only when instantiated `ty == T` and `len == CNumExpr::Const(1)`; skip unsized slice referents here.
- `reference_deref_source`: split off a final `PlaceElem::Deref`; return the prefix place only when its type is `&T`/`&mut T`, prefix projections contain only `Deref`/`Field`, and no projection follows the final deref.
- `sanitize_final_contract`: when the pointer expression is a reference-typed `Place`, apply the same non-null/alignment/range predicates to that place.
- Layout lookup must call `tcx.layout_of(PseudoCanonicalInput { typing_env: cx.typing_env, value: ty })` behind `catch_panic`; unknown layout returns `None`.

Register the module in `api_contracts/mod.rs`.

- [ ] **Step 5: Wire transfer-time and final sanitize into dataflow**

In `ContractDataflow`:

- Add a small `sanitize_cx()` helper returning `SanitizeCx`.
- In `statement_effect`, before computing `replacement`, sanitize:
  - `Rvalue::Cast(_, Operand::Copy/Move(p), cast_ty)` when `cast_ty.is_raw_ptr()` and `p.ty(...).ty` is a reference: `Reference { destination: dst.local, source: *p }`.
  - `Rvalue::RawPtr(_, p)` when `reference_deref_source(p)` returns a prefix: `Reference { destination: dst.local, source: prefix }`.
- In `run_body_dataflow`, call `sanitize_final(&cx, &mut domain.set)` before out-of-signature internalization and `has_signature_place`.

Do not change flags in either path.

- [ ] **Step 6: Run tests to verify pass**

Run:

```bash
cargo test -p rapx --test tests contract_sanitize_reference -- --nocapture
cargo test -p rapx --test tests contract_sanitize_nested_generic -- --nocapture
```

Expected: PASS.

- [ ] **Step 7: Commit**

```bash
git add docs/superpowers/specs/2026-11-25-contract-sanitize-design.md \
        docs/superpowers/plans/2026-11-25-contract-sanitize.md \
        rapx/src/analysis/api_contracts/sanitize.rs \
        rapx/src/analysis/api_contracts/mod.rs \
        rapx/src/analysis/api_contracts/dataflow.rs \
        rapx/tests/analyze/contract_simple/src/lib.rs \
        rapx/tests/suites/analyze.rs
git commit -m "feat(contract): sanitize reference-derived contracts"
```

---

### Task 2: Array/slice element-range rules

**Files:**
- Modify: `rapx/src/analysis/api_contracts/sanitize.rs`
- Modify: `rapx/src/analysis/api_contracts/dataflow.rs:463-485`
- Modify: `rapx/tests/analyze/contract_simple/src/lib.rs`
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Consumes: Task 1's `SanitizeCx`, `SanitizeFact::Reference`, `sanitize_destination`, `sanitize_final`.
- Produces: no new public interface; `SanitizeReason::ReferenceRange` also covers proven array/slice element ranges.

- [ ] **Step 1: Add failing array/slice fixtures**

Add to `contract_simple/src/lib.rs`:

```rust
pub unsafe fn array_ref_slice<'a>(a: &'a [u8; 3]) -> &'a [u8] {
    let p = a as *const [u8; 3] as *const u8;
    unsafe { core::slice::from_raw_parts(p, 2) }
}

pub unsafe fn array_ref_too_long<'a>(a: &'a [u8; 3]) -> &'a [u8] {
    let p = a as *const [u8; 3] as *const u8;
    unsafe { core::slice::from_raw_parts(p, 4) }
}

pub unsafe fn slice_ref_exact<'a>(s: &'a [u8]) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(s.as_ptr(), s.len()) }
}

pub unsafe fn slice_ref_too_long<'a>(s: &'a [u8]) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(s.as_ptr(), s.len() + 1) }
}

pub unsafe fn slice_ref_one<'a>(s: &'a [u8]) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(s.as_ptr(), 1) }
}
```

- [ ] **Step 2: Add failing integration tests**

```rust
#[test]
fn contract_sanitize_array_reference() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);

    let block = contract_block(&output, "array_ref_slice");
    assert_contain(block, "ValidNum");
    assert_not_contain(block, "NonNull(a)");
    assert_not_contain(block, "Align(a, u8)");
    assert_not_contain(block, "Init(a, u8, 2)");

    let block = contract_block(&output, "array_ref_too_long");
    assert_not_contain(block, "NonNull(a)");
    assert_not_contain(block, "Align(a, u8)");
    assert_contain(block, "Init(a, u8, 4)");
}

#[test]
fn contract_sanitize_slice_reference() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);

    let block = contract_block(&output, "slice_ref_exact");
    assert_contain(block, "ValidNum");
    assert_not_contain(block, "NonNull(");
    assert_not_contain(block, "Align(");
    assert_not_contain(block, "Init(");

    for api in ["slice_ref_too_long", "slice_ref_one"] {
        let block = contract_block(&output, api);
        assert_not_contain(block, "NonNull(");
        assert_not_contain(block, "Align(");
        assert_contain(block, "Init(");
    }
}
```

- [ ] **Step 3: Run tests to verify failure**

Run:

```bash
cargo test -p rapx --test tests contract_sanitize_array_reference -- --nocapture
cargo test -p rapx --test tests contract_sanitize_slice_reference -- --nocapture
```

Expected: FAIL because element range contracts are still reported.

- [ ] **Step 4: Implement array/slice element facts**

Extend `sanitize.rs`:

- Add an internal element source derived from an instantiated reference referent:
  - `TyKind::Array(elem, len)` with `eval_array_len`/`try_to_target_usize` → element type plus constant upper bound.
  - `TyKind::Slice(elem)` → element type plus `CNumExpr::Len(CNumExpr::Place(instantiated_source_place))`.
- For `Align(p, E)`, return `ReferenceAlign` when `E` equals the array/slice element type.
- For `Init`/`Allocated`/`InBound(p, E, len)`:
  - array: require `len == Const(n)` and `n <= N`;
  - slice: require structural equality with `Len(source_place)` after instantiating the source place.
- Keep `len == Const(1)` unproved for slice sources.
- Reuse the same predicates from `sanitize_final_contract` when the final pointer expression is the reference place itself.

- [ ] **Step 5: Sanitize slice pointer getters at call return**

In `ContractDataflow::apply_call_return_effect`, before `try_penetration`:

- Resolve the callee once.
- If it equals `def_id::slice_as_ptr()` or `def_id::slice_as_mut_ptr()`, `destination.projection.is_empty()`, and the first argument is a place whose type is a reference, call `sanitize_destination` with `Reference { destination: destination.local, source: receiver_place }`.
- Continue into the existing penetration/kill path afterward.

- [ ] **Step 6: Run tests to verify pass**

Run:

```bash
cargo test -p rapx --test tests contract_sanitize_array_reference -- --nocapture
cargo test -p rapx --test tests contract_sanitize_slice_reference -- --nocapture
```

Expected: PASS.

- [ ] **Step 7: Commit**

```bash
git add rapx/src/analysis/api_contracts/sanitize.rs \
        rapx/src/analysis/api_contracts/dataflow.rs \
        rapx/tests/analyze/contract_simple/src/lib.rs \
        rapx/tests/suites/analyze.rs
git commit -m "feat(contract): sanitize array and slice reference ranges"
```

---

### Task 3: `NonNull` getter and final type invariant

**Files:**
- Modify: `rapx/src/analysis/api_contracts/sanitize.rs`
- Modify: `rapx/src/analysis/api_contracts/dataflow.rs:463-485,1405-1473`
- Modify: `rapx/tests/analyze/contract_simple/src/lib.rs`
- Modify: `rapx/tests/analyze/contract_simple/api_contracts.json`
- Test: `rapx/tests/suites/analyze.rs:826-850`

**Interfaces:**
- Consumes: Task 1's sanitize driver and Task 2's call-return integration point.
- Produces:
  ```rust
  pub(crate) enum SanitizeFact<'tcx> {
      Reference { destination: Local, source: Place<'tcx> },
      NonNullGetter { destination: Local },
  }

  pub(crate) enum SanitizeReason {
      ReferenceNonNull,
      ReferenceAlign,
      ReferenceRange,
      NonNullGetter,
      NonNullTypeInvariant,
  }
  ```

- [ ] **Step 1: Change existing expectations and add the local-name negative fixture**

Add to `contract_simple/src/lib.rs`:

```rust
pub struct NonNull<T> {
    ptr: *const T,
}

impl<T> NonNull<T> {
    pub fn as_ptr(&self) -> *const T {
        self.ptr
    }
}

pub unsafe fn local_nonnull<'a>(n: &'a NonNull<u8>) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(n.as_ptr(), 1) }
}
```

Update `contract_call_penetration_nonnull` to assert:

```rust
assert_not_contain(block, "NonNull(ptr)");
assert_contain(block, "Align(ptr, i32)");
assert_contain(block, "Init(ptr, i32, 3)");
assert_contain(block, "unresolved_local: true");
assert_not_contain(block, "unsupported_assign: true");
```

Update `contract_call_penetration_vec` to assert:

```rust
assert_not_contain(block, "NonNull(*(v).buf.inner.ptr.pointer)");
assert_contain(block, "Align(*(v).buf.inner.ptr.pointer, i32)");
assert_contain(block, "Init(*(v).buf.inner.ptr.pointer, i32, *(v).len)");
assert_contain(block, "ValidNum(size_of(i32) Mul *(v).len Le 9223372036854775807)");
```

Add:

```rust
#[test]
fn contract_sanitize_local_nonnull_name_kept() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "local_nonnull");
    assert_contain(block, "NonNull(");
}
```

- [ ] **Step 2: Run tests to verify failure**

Run:

```bash
cargo test -p rapx --test tests contract_call_penetration_nonnull -- --nocapture
cargo test -p rapx --test tests contract_call_penetration_vec -- --nocapture
cargo test -p rapx --test tests contract_sanitize_local_nonnull_name_kept -- --nocapture
```

Expected: the first two FAIL because `NonNull` contracts are still reported; the local-name test passes already and must remain passing.

- [ ] **Step 3: Implement `NonNull` transfer and final invariant**

Extend `sanitize.rs`:

- Add `SanitizeFact::NonNullGetter` and `SanitizeReason::{NonNullGetter, NonNullTypeInvariant}`.
- `sanitize_contract` removes only `NonNull(Place(destination))` for `NonNullGetter`.
- `sanitize_final_contract` removes `NonNull(Place(place))` when:
  1. `place` type is std `core::ptr::NonNull<_>`; or
  2. `place` type peels to a raw pointer and some projection prefix has std `NonNull` type, with only `Field` projections after that prefix.
- Recognize std `NonNull` by `def_id::nonnull_types().contains(&adt_did) && is_std_crate_def_id(tcx, adt_did)`; reject local-crate same-name ADTs.
- Peel `TyKind::Pat(inner, _)` when checking the final raw-pointer type.

In `apply_call_return_effect`, before penetration, call `sanitize_destination` with `NonNullGetter` when the resolved callee equals `def_id::nonnull_as_ptr()` and `destination.projection.is_empty()`.

- [ ] **Step 4: Run tests to verify pass**

Run:

```bash
cargo test -p rapx --test tests contract_call_penetration_nonnull -- --nocapture
cargo test -p rapx --test tests contract_call_penetration_vec -- --nocapture
cargo test -p rapx --test tests contract_sanitize_local_nonnull_name_kept -- --nocapture
```

Expected: PASS.

- [ ] **Step 5: Regenerate and inspect committed JSON**

Run:

```bash
cargo test -p rapx --test tests contract_dump_json -- --nocapture
git diff -- rapx/tests/analyze/contract_simple/api_contracts.json
```

Expected diff: `bar_nonnull` loses both `NonNull(ptr)` entries; `bar_vec` loses both `NonNull(*(v).buf.inner.ptr.pointer)` entries; unrelated APIs keep their contracts and flags.

- [ ] **Step 6: Commit**

```bash
git add rapx/src/analysis/api_contracts/sanitize.rs \
        rapx/src/analysis/api_contracts/dataflow.rs \
        rapx/tests/analyze/contract_simple/src/lib.rs \
        rapx/tests/analyze/contract_simple/api_contracts.json \
        rapx/tests/suites/analyze.rs
git commit -m "feat(contract): sanitize NonNull-derived contracts"
```

---

### Task 4: Full contract regression

**Files:**
- Modify only if verification exposes a defect in Tasks 1-3.

**Interfaces:**
- Consumes: all previous tasks.

- [ ] **Step 1: Run the full contract test group**

```bash
cargo test -p rapx --test tests contract_ -- --nocapture
```

Expected: PASS, including existing recursion, nested-env, mutation-transfer, JSON dump, and mono tests.

- [ ] **Step 2: Run library tests that cover api_contracts helpers**

```bash
cargo test -p rapx --lib api_contracts -- --nocapture
```

Expected: PASS.

- [ ] **Step 3: Check the final diff**

```bash
git diff --check
git status --short
```

Expected: no whitespace errors; no new unintended files beyond the planned source, fixture, test, design, plan, and JSON changes. Pre-existing unrelated working-tree changes remain untouched.

- [ ] **Step 4: Commit any verification fixes**

If Step 1-3 required changes, commit them separately:

```bash
git add <changed-files>
git commit -m "fix(contract): address sanitize regression coverage"
```
