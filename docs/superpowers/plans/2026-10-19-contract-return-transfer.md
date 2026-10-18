# Contract 跨函数返回值关系转移 Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** 用 mutation analysis 的返回值终值关系把 call destination 上的 contract 转移到调用实参；无法精确表达时降级为 `InternalLocal` 并输出标注为 partial 的 contract。

**Architecture:** `ContractQuery` 持有一个 memoized `MutationQuery`，backward dataflow 在 call 边界用 `MutationSummary` 的 `_0` 事实替换 destination place；多候选按 And 语义展开。所有写覆盖/不可归约 place 替换成 unit variant `CNumExpr::InternalLocal`，contract 只要还剩签名 place 就保留并标记 partial。

**Tech Stack:** Rust（`rust-toolchain.toml` 指定的 nightly）、`rustc_middle`、`rustc_mir_dataflow`。

**Spec:** `docs/superpowers/specs/2026-10-19-contract-return-transfer-design.md`

## Global Constraints

- 只有 `ValueSet::is_precise()`（`!widened && !exprs.is_empty() && impact.is_empty()`）的 ret 关系可转移；`Depend`/widened/任一候选无法实例化 → 该值身份降级为 `InternalLocal`。
- contract 集合是 And；多候选展开为多条 contract，不对 `CNumExpr` 做数组化。
- 同一值身份（`dst ++ 完整 projection`）在一次代入中只能选一个候选；不同值身份做笛卡尔积，`MAX_TRANSFER_COMBOS = 64`，候选按 `format!("{expr:?}")` 排序。
- 候选表达式单独实例化：先 `inst_expr(callee_args, ..)`，再 `instantiate_expr_args(..)`；**不得**对整条 caller contract 调用 `instantiate_args`。
- ret fact 的投影匹配忽略 `Field` 的 Ty（只比 index；`Downcast` 只比 variant）。
- `CNumExpr::InternalLocal` 是无 payload 的 unit variant，opaque（不参与代入/overlap/签名 place 计数），渲染为 `?`。
- contract 保留条件：至少一个签名 place（`local ∈ 0..=arg_count`，含 `Local(0)`）。全是 `InternalLocal`/常量的 contract 丢弃。
- 输出字符串：文本在 contract 行末尾追加 `  (partial)`；JSON `JsonContract` 增加 `"partial": bool`；flags 增加 `unknown_return`、`partial_contract`。
- 测试命令：`cd rapx && cargo test --test tests <name_substring>`。测试 harness 不检查子进程退出码且会 touch fixture 源码；若期望文本不存在，必须查看完整 output，不能把“无输出”当通过。
- 不新增依赖。

## Review Focus

1. **`Depend` 被当成 may 值集合**：`Depend([a,b])` 只表示数据依赖，代入会产生不成立的 contract。必须降级为 `InternalLocal`，不能 `P(a) ∧ P(b)` 或 `P(a) ∨ P(b)`。→ Task 4 `contract_ret_transfer_imprecise_degrades`。
2. **对整条 contract 做实参实例化**：会把 caller 的其他 local（索引碰巧落在 callee 参数范围）误替换成实参。→ Task 2 `contract_ret_transfer_keeps_caller_locals`。
3. **跨泛型实例的 Field Ty 不一致**：mutation fact 里的投影 Ty 是 callee 的泛型参数，contract 侧是 caller 的，按 `Place` 相等比较会漏。→ Task 3 `contract_ret_transfer_generic_field`。
4. **嵌套泛型递归里用 callee 自身 typing env 查 mutation**：会 normalize ICE。→ Task 2 `contract_nested_generic_env`。
5. **全 `InternalLocal` 的 contract 泄露到输出**：`NonNull(?)` 这类没有签名 place 的 contract 必须丢弃。→ Task 1 `contract_internalized_partial_write_keeps_len` 与 Task 4 的 `assert_not_contain("NonNull(?")`。

---

### Task 1: `InternalLocal` 与 partial contract 输出

**Files:**
- Modify: `rapx/src/analysis/api_contracts/contract.rs`
- Modify: `rapx/src/analysis/api_contracts/dataflow.rs`
- Modify: `rapx/src/analysis/api_contracts/mod.rs`
- Modify: `rapx/src/analysis/mutation/summary.rs`
- Modify: `rapx/src/analysis/mutation/mod.rs`
- Modify: `rapx/src/analysis/mutation/dataflow.rs`（仅补 exhaustive match）
- Test: `rapx/tests/analyze/contract_simple/src/lib.rs`
- Test: `rapx/tests/suites/analyze.rs`
- Artifact: `rapx/tests/analyze/contract_simple/api_contracts.json`

**Interfaces:**
- Produces: `CNumExpr::InternalLocal`；`Incompleteness { unknown_return: bool, partial_contract: bool }`；
  `pub(crate) fn expr_contains_internal_local(e: &CNumExpr<'_>) -> bool`；
  `pub(crate) fn expr_has_signature_place(e: &CNumExpr<'_>, arg_count: usize) -> bool`；
  `fn internalize_overlapping<'tcx>(e: &CNumExpr<'tcx>, dst: &Place<'tcx>) -> (CNumExpr<'tcx>, bool)`；
  `fn internalize_out_of_signature<'tcx>(e: &CNumExpr<'tcx>, arg_count: usize) -> (CNumExpr<'tcx>, bool)`。

- [ ] **Step 1: 加 fixture**

在 `contract_simple/src/lib.rs` 末尾追加：

```rust
/// Partial write: contracts on the overwritten field degrade to `?`; the
/// independent len operand survives as a partial contract.
pub unsafe fn internalized_after_field_write(p: *mut Pair, len: usize) {
    unsafe {
        (*p).a = 0;
        core::slice::from_raw_parts(&raw const (*p).a, len);
    }
}

/// Unsupported rvalue: the place holding the result cannot be reduced; it
/// degrades to `?` while the len operand survives.
pub unsafe fn internalized_after_int_arith(q: *const u8, len: usize) {
    let p = (q as usize + 1) as *const u8;
    unsafe {
        core::slice::from_raw_parts(p, len);
    }
}
```

- [ ] **Step 2: 写失败测试**

在 `tests/suites/analyze.rs` 的 contract 测试区追加：

```rust
#[test]
fn contract_internalized_partial_write_keeps_len() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "internalized_after_field_write");
    assert_contain(block, "Init(?, u8, len)");
    assert_contain(block, "(partial)");
    assert_contain(block, "partial_contract: true");
    assert_contain(block, "unsupported_assign: true");
    assert_not_contain(block, "NonNull(?");
}

#[test]
fn contract_internalized_unsupported_rvalue_keeps_len() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "internalized_after_int_arith");
    assert_contain(block, "Init(?, u8, len)");
    assert_contain(block, "(partial)");
    assert_contain(block, "partial_contract: true");
    assert_contain(block, "unsupported_assign: true");
}

#[test]
fn contract_dump_json_partial_marker() {
    let _ = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/contract_simple").join("api_contracts.json"))
            .expect("read api_contracts.json fail");
    assert_contain(&json, "\"partial\": true");
    assert_contain(&json, "\"partial_contract\": true");
}
```

- [ ] **Step 3: 运行确认失败**

Run: `cd rapx && cargo test --test tests contract_internalized`
Expected: FAIL，输出缺少 `Init(?, u8, len)` / `(partial)`。

- [ ] **Step 4: `contract.rs` 增加 variant、flags 与遍历工具**

- `CNumExpr` 增加 `InternalLocal`（unit）。
- `Incompleteness` 增加 `unknown_return: bool`、`partial_contract: bool`（`Default` 为 false）。
- `render_expr`：`CNumExpr::InternalLocal => "?"`。
- 新增递归函数：
  - `expr_contains_internal_local`：`Place/AddrOf/Const/SizeOf/AlignOf/Depend` → false；`InternalLocal` → true；`Len/Binary` 递归。
  - `expr_has_signature_place(e, arg_count)`：`Place(p)`/`AddrOf{place:p,..}` 且 `p.local.as_usize() <= arg_count` → true；`InternalLocal/Const/SizeOf/AlignOf/Depend` → false；`Len/Binary` 递归。

- [ ] **Step 5: `dataflow.rs` 降级规则**

- 新增 `internalize_overlapping(e, dst)`：自顶向下；
  - `Place(p)` 且 `p.local == dst.local && projections_compatible(p.projection, dst.projection)` → `(InternalLocal, true)`；
  - `AddrOf{place:p,..}` 同样判定 → `(InternalLocal, true)`；
  - `Len(inner)` / `Binary{lhs,rhs}` 递归，保留运算结构；
  - 其他（含 `InternalLocal`）原样返回 `false`。
- `kill_overwritten`：对每条 contract 用 `kind.map_exprs_tys` 做上述替换；若发生替换：
  - 仍满足 `expr_has_signature_place` 的操作数 → 保留并置 `state.flags.partial_contract = true`；
  - 否则丢弃；
  - 有任何替换 → `state.flags.unsupported_assign = true`。
- `statement_effect` 的 unsupported rvalue 分支改为调用 `self.kill_overwritten(state, &Place::from(dst_local))`，删除原来的 `expr_mentions_local` retain 逻辑。
- `run_body_dataflow` 提取阶段：对 `domain.set` 中每条 contract 先做 `internalize_out_of_signature`（`Place`/`AddrOf` 的 `local > arg_count` → `InternalLocal`），再按 `expr_has_signature_place` 保留/丢弃；保留且含 `InternalLocal` → `flags.partial_contract = true`，丢弃 → `flags.unresolved_local = true`。删除旧的 `has_place/out_of_signature` 遍历。
- `ContractDomain::join` 与 `terminator_effect` 的 flags 传播补上两个新字段。

- [ ] **Step 6: `mod.rs` 输出 partial**

- `render_api_contracts` 返回 `(String, Option<String>, Vec<String>, bool)`，bool 由 `expr_contains_internal_local` 遍历 kind 得到。
- `emit_text`：contract 行末尾追加 `  (partial)`（origin 之后）。
- `JsonContract` 增加 `partial: bool` 字段并赋值。
- 合并键仍是 `(text, origin)`（同文本必然同 partial 状态）。

- [ ] **Step 7: 补全 mutation 模块的 exhaustive match**

Run: `cd rapx && cargo check`
对报错的 `match CNumExpr` 补：
- `summary.rs::expr_depth` → `InternalLocal => 1`；
- `summary.rs::visit_leaves` → `InternalLocal => {}`；
- `mutation/mod.rs::render_expr` → `InternalLocal => "?"`（mutation 不会构造，防御性）；
- `mutation/dataflow.rs` 中 `use CNumExpr::*` 的 match → `InternalLocal => unreachable!("contract-only variant")` 或等价的 opaque 分支。

- [ ] **Step 8: 运行测试并提交**

Run: `cd rapx && cargo test --test tests contract_internalized`
Run: `cd rapx && cargo test --test tests contract_dump_json_partial_marker`
Expected: PASS。

```bash
git add rapx/src/analysis rapx/tests/analyze/contract_simple/src/lib.rs \
  rapx/tests/analyze/contract_simple/api_contracts.json rapx/tests/suites/analyze.rs
git commit -m "feat(contract): degrade invalidated places to InternalLocal"
```

---

### Task 2: Mutation 查询环境透传 + 精确 ret 转移（exact `_0`）

**Files:**
- Modify: `rapx/src/analysis/mutation/query.rs`
- Modify: `rapx/src/analysis/mutation/dataflow.rs`
- Modify: `rapx/src/analysis/api_contracts/query.rs`
- Modify: `rapx/src/analysis/api_contracts/dataflow.rs`
- Test: `rapx/tests/analyze/contract_simple/src/lib.rs`
- Test: `rapx/tests/analyze/contract_nested_env/src/lib.rs`
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Consumes: Task 1 的 `InternalLocal` 与 flags。
- Produces:
  - `MutationQuery::query_mutations_in(&self, def_id: DefId, generic_args: GenericArgsRef<'tcx>, typing_env: TypingEnv<'tcx>) -> Rc<MutationSummary<'tcx>>`；
  - `mutation::dataflow::run_body_dataflow(query, def_id, generic_args, typing_env)`；
  - `ContractQuery::mutation(&self) -> &MutationQuery<'tcx>`；
  - `fn ret_value_for<'tcx>(tcx: TyCtxt<'tcx>, summary: &MutationSummary<'tcx>, proj: &[PlaceElem<'tcx>]) -> Option<ValueSet<'tcx>>`（本任务只支持 `proj.is_empty()` 的精确键）；
  - `fn transfer_contract(&self, c: &ApiContract<'tcx>, dst: Local, summary: &MutationSummary<'tcx>, operands: &[Option<CNumExpr<'tcx>>], callee_args: GenericArgsRef<'tcx>) -> Option<Vec<ApiContract<'tcx>>>`（None = 本 contract 无法转移）。

- [ ] **Step 1: 加 fixture**

`contract_simple/src/lib.rs` 追加：

```rust
pub fn pick_ptr(a: *mut u8, b: *mut u8, c: bool) -> *mut u8 {
    if c { a } else { b }
}

pub unsafe fn use_pick(a: *mut u8, b: *mut u8, c: bool) {
    let q = pick_ptr(a, b, c);
    unsafe { core::ptr::write(q, 0) };
}

/// Permuted operands make a whole-contract `instantiate_args` observably
/// wrong: caller `len` is Local(2) and collides with callee arg 2.
pub unsafe fn use_pick_len<'a>(
    a: *mut u8,
    len: usize,
    b: *mut u8,
    c: bool,
) -> &'a [u8] {
    let q = pick_ptr(b, a, c);
    unsafe { core::slice::from_raw_parts(q, len) }
}
```

`contract_nested_env/src/lib.rs` 改为：

```rust
fn return_ptr_after<I>(_it: I, p: *mut u8) -> *mut u8 {
    p
}

pub unsafe fn consume_and_write<T: IntoIterator<Item = bool>>(
    t: T,
    t2: T,
    p: *mut u8,
) {
    t.into_iter().for_each(|_b| {});
    let q = return_ptr_after(t2.into_iter(), p);
    unsafe { core::ptr::write(q, 0) };
}
```

- [ ] **Step 2: 写失败测试并更新旧断言**

在 `tests/suites/analyze.rs`：

```rust
#[test]
fn contract_ret_transfer_multi_candidate() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_pick");
    assert_contain(block, "NonNull(a)");
    assert_contain(block, "NonNull(b)");
    assert_contain(block, "Align(a, u8)");
    assert_contain(block, "Align(b, u8)");
}

#[test]
fn contract_ret_transfer_keeps_caller_locals() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_pick_len");
    assert_contain(block, "Init(b, u8, len)");
    assert_contain(block, "Init(a, u8, len)");
    assert_not_contain(block, "Init(b, u8, a)");
}
```

更新 `contract_call_destination_overwrite`：

```rust
#[test]
fn contract_call_destination_overwrite() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: overwrite_param:");
    let block = contract_block(&output, "overwrite_param");
    assert_contain(block, "Align(p, u8)");
    assert_contain(block, "NonNull(p)");
    assert_not_contain(block, "unsupported_assign: true");
}
```

更新 `contract_dump_json_flags`：把全局 `"unsupported_assign": true` 断言换成 per-API 检查：

```rust
let block = json_api_block(&json, "overwrite_param");
assert_contain(block, "\"partial\": false");
assert_not_contain(block, "\"unsupported_assign\": true");
assert_contain(&json, "\"recursion\": true");
```

把 `contract_dump_json` 中脆弱的全局 origin 计数改为 per-API：

```rust
assert_contain(&json, "ValidPtr(data, T, len)");
let block = json_api_block(&json, "make_slice_via_helper");
assert_eq!(block.matches("ValidPtr(data, T, len)").count(), 1);
```

`contract_nested_generic_env` 保持断言 `Align(p, u8)`、`NonNull(p)`、无 `error:`（fixture 已改为经 `return_ptr_after` 转移）。

- [ ] **Step 3: 运行确认失败**

Run: `cd rapx && cargo test --test tests contract_ret_transfer`
Expected: FAIL（`use_pick` / `use_pick_len` 无 contract）。
Run: `cd rapx && cargo test --test tests contract_nested_generic_env`
Expected: 当前实现可能 ICE 或缺少 `NonNull(p)`。

- [ ] **Step 4: MutationQuery 环境透传**

- `mutation/dataflow.rs::run_body_dataflow` 增加 `typing_env: TypingEnv<'tcx>` 参数，删除函数体内的 `TypingEnv::post_analysis`。
- `mutation/query.rs`：
  - 新增 `pub(crate) fn query_mutations_in(&self, def_id, generic_args, typing_env)`，函数体为现有 `query_mutations` 的逻辑；Kleene 循环调用 `run_body_dataflow(self, def_id, generic_args, typing_env)`。
  - `query_mutations` 改为 `self.query_mutations_in(def_id, generic_args, TypingEnv::post_analysis(self.tcx, def_id))`。

- [ ] **Step 5: ContractQuery 持有 MutationQuery**

- `ContractQuery` 增加 `mutation: MutationQuery<'tcx>`，`new` 中 `MutationQuery::new(tcx)`。
- 新增 `pub(crate) fn mutation(&self) -> &MutationQuery<'tcx>`（或把字段设为 `pub(crate)`）。
- `ContractDataflow` 通过 `self.query.mutation()` 访问；不改变 `run_body_dataflow` 的现有参数。

- [ ] **Step 6: 实现 exact ret 转移**

在 `dataflow.rs`：

- `ret_value_for(summary, proj)`：本任务仅当 `proj.is_empty()` 时，找到 `summary.values` 中 `local == Local::ZERO` 且投影为空的那条；`is_precise()` → `Some(v.clone())`，否则 `None`。若同时存在字段事实而整体缺失 → `None`。
- `try_penetration` 的流程改为：
  1. 解析 Call；`resolve_callee` 失败 → `false`。
  2. destination 有投影 → `false`（交给 kill/降级）。
  3. state 中没有 contract 提到 `destination.local` → `true`（跳过查询）。
  4. `ret_expr_table` 命中 → 现有单表达式穿透。
  5. 否则 `self.query.mutation().query_mutations_in(callee, callee_args, self.typing_env)`，逐个转移受影响的 contract：
     - 收集 contract 中所有 `dst` 根 place；本任务若有任何 `!projection.is_empty()` → 返回 `None`（整体 no-transfer）。
     - `ret_value_for(.., &[])` → `None` → no-transfer。
     - 候选集合 = `exprs`，按 `format!("{e:?}")` 排序；对每个候选：`self.inst_expr(callee_args, cand)` 后 `instantiate_expr_args(&cand, operands)`；任一候选失败 → no-transfer（候选集必须穷尽且可表达）。
     - 每个候选做一次同时代入（替换 contract 中所有 `Place(dst)`），产出一条 contract；候选数上限 `MAX_TRANSFER_COMBOS`。
     - 生成全部新 contract 后返回。
     - 若任一条受影响 contract 返回 `None`：**不要修改 state**，`try_penetration` 返回 `false`，由 `kill_overwritten` 做 Task 1 的降级。
     - 全部成功：用新 contract 集合替换受影响条目，`ret_expr_table` 未命中的 mutation 路径返回 `true`。
- provenance 不改。

- [ ] **Step 7: 运行测试并提交**

Run: `cd rapx && cargo test --test tests contract_`
Expected: PASS（含 `contract_nested_generic_env`、`contract_call_destination_overwrite`、两个新测试）。

```bash
git add rapx/src/analysis rapx/tests/analyze rapx/tests/suites/analyze.rs
git commit -m "feat(contract): transfer call results through mutation ret relations"
```

---

### Task 3: 前缀/投影组合与 AddrOf/Binary/字段敏感候选

**Files:**
- Modify: `rapx/src/analysis/api_contracts/dataflow.rs`
- Test: `rapx/tests/analyze/contract_simple/src/lib.rs`
- Test: `rapx/tests/suites/analyze.rs`
- Artifact: `rapx/tests/analyze/contract_simple/api_contracts.json`

**Interfaces:**
- Extends: `ret_value_for(tcx, summary, proj)` 支持前缀与投影后缀（签名不变）；
- Produces: `fn project_expr<'tcx>(tcx: TyCtxt<'tcx>, candidate: &CNumExpr<'tcx>, suffix: &[PlaceElem<'tcx>]) -> Option<CNumExpr<'tcx>>`；
- `transfer_contract` 支持非空投影身份与全部候选形态。

- [ ] **Step 1: 加 fixture**

`contract_simple/src/lib.rs` 追加：

```rust
pub struct Node {
    pub val: u8,
    pub ptr: *mut u8,
}

pub fn node_val_ref(n: &mut Node) -> &mut u8 {
    &mut n.val
}

pub unsafe fn use_node_val_ref(n: &mut Node) {
    let r = node_val_ref(n);
    unsafe { core::ptr::write(r, 0) };
}

pub fn node_ptr(n: &mut Node) -> *mut u8 {
    n.ptr
}

pub unsafe fn use_node_ptr(n: &mut Node) {
    let p = node_ptr(n);
    unsafe { core::ptr::write(p, 0) };
}

pub fn id_pair(s: Pair) -> Pair {
    s
}

pub unsafe fn use_id_pair(s: Pair) {
    let q = id_pair(s);
    unsafe { core::ptr::write(core::ptr::addr_of_mut!(q.a), 0u8) };
}

pub fn inc_len(n: usize) -> usize {
    n + 1
}

pub unsafe fn use_inc<'a>(p: *const u8, n: usize) -> &'a [u8] {
    let m = inc_len(n);
    unsafe { core::slice::from_raw_parts(p, m) }
}

pub struct Wrap<T> {
    pub p: *const T,
}

pub fn wrap_pair<T>(p: *const T) -> Wrap<T> {
    Wrap { p }
}

pub unsafe fn use_wrap<'a, T>(p: *const T, len: usize) -> &'a [T] {
    let w = wrap_pair(p);
    unsafe { core::slice::from_raw_parts(w.p, len) }
}
```

- [ ] **Step 2: 写失败测试**

```rust
#[test]
fn contract_ret_transfer_addr_of() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_node_val_ref");
    assert_contain(block, "NonNull(&mut *(n).val)");
}

#[test]
fn contract_ret_transfer_field_value() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_node_ptr");
    assert_contain(block, "NonNull(*(n).ptr)");
}

#[test]
fn contract_ret_transfer_prefix_projection() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_id_pair");
    assert_contain(block, "NonNull(s.a)");
    assert_contain(block, "Align(s.a, u8)");
}

#[test]
fn contract_ret_transfer_binary_candidate() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_inc");
    assert_contain(block, "Init(p, u8, n Add 1)");
}

#[test]
fn contract_ret_transfer_generic_field() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_wrap");
    assert_contain(block, "Init(p, T, len)");
    assert_contain(block, "NonNull(p)");
}
```

- [ ] **Step 3: 运行确认失败**

Run: `cd rapx && cargo test --test tests contract_ret_transfer_`
Expected: 新增用例 FAIL（字段/AddrOf/前缀/Binary 尚不支持）。

- [ ] **Step 4: 扩展 `ret_value_for` 与 `project_expr`**

- `project_expr(tcx, candidate, suffix)`：
  - `suffix.is_empty()` → `Some(candidate.clone())`；
  - `Place(q)` → `Place(q.projection ++ suffix)`，长度超 `MAX_PROJ_LEN` → `None`；
  - `AddrOf{place:q,..}` 且 `suffix[0] == Deref` → `Place(q.projection ++ suffix[1..])`；
  - 其他 → `None`。
- `ret_value_for(summary, proj)`：
  1. 遍历 `summary.values` 中 `local == 0` 的事实；投影比较用 `proj_prefix_len(fact, query)`（`Deref`/`Field` index/`Downcast` variant，忽略 Ty）。
  2. 精确等长命中优先，返回该 `ValueSet`（须 precise）。
  3. 否则取最长严格前缀 `P`，对每个候选执行 `project_expr(candidate, query \ P)`；任一候选失败或 `ValueSet` 非 precise → `None`。
  4. 只有更长键/无事实 → `None`。

- [ ] **Step 5: 扩展代入**

- 删除 Task 2 中“投影非空即 no-transfer”的限制；按完整 place 收集值身份，`ret_value_for` 直接返回该身份的值。
- `Place(dst ++ proj)` 出现处：替换为查到的候选值（任意形态）。
- `AddrOf{place: dst ++ proj}` 出现处：
  - 候选 `Place(q)` 且 `proj` 以 `Deref` 开头 → `AddrOf{place: q.projection ++ proj}`；
  - 其余 → 该身份降级为 `InternalLocal`（本任务先返回 no-transfer，Task 4 改为降级）。
- 候选实例化用 `instantiate_expr_args`；`AddrOf`/`Binary`/`Len`/`SizeOf`/`AlignOf` 均由该函数递归处理。

- [ ] **Step 6: 运行测试**

`contract_dump_json` 已在 Task 2 改为 per-API origin 断言，无计数更新。

Run: `cd rapx && cargo test --test tests contract_`
Expected: PASS。

- [ ] **Step 7: 提交**

```bash
git add rapx/src/analysis rapx/tests/analyze rapx/tests/suites/analyze.rs
git commit -m "feat(contract): support projected and address-valued ret relations"
```

---

### Task 4: 不精确 ret 关系降级 + 最终回归

**Files:**
- Modify: `rapx/src/analysis/api_contracts/dataflow.rs`
- Test: `rapx/tests/analyze/contract_simple/src/lib.rs`
- Test: `rapx/tests/suites/analyze.rs`
- Artifact: `rapx/tests/analyze/contract_simple/api_contracts.json`

**Interfaces:**
- Consumes: Task 1 的 `InternalLocal`/flags，Task 2–3 的 `ret_value_for`/`transfer_contract`。
- Produces: 转移失败时的降级路径（`unknown_return` + partial contract）。

- [ ] **Step 1: 加 fixture**

```rust
pub fn offset_len_ptr(q: *const u8) -> *const u8 {
    q.wrapping_add(1)
}

pub unsafe fn use_offset_ptr<'a>(q: *const u8, len: usize) -> &'a [u8] {
    let p = offset_len_ptr(q);
    unsafe { core::slice::from_raw_parts(p, len) }
}
```

- [ ] **Step 2: 写失败测试**

```rust
#[test]
fn contract_ret_transfer_imprecise_degrades() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_offset_ptr");
    assert_contain(block, "Init(?, u8, len)");
    assert_contain(block, "(partial)");
    assert_contain(block, "unknown_return: true");
    assert_contain(block, "partial_contract: true");
    assert_not_contain(block, "NonNull(?");
}

#[test]
fn contract_dump_json_unknown_return() {
    let _ = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/contract_simple").join("api_contracts.json"))
            .expect("read api_contracts.json fail");
    let block = json_api_block(&json, "use_offset_ptr");
    assert_contain(block, "\"unknown_return\": true");
    assert_contain(block, "\"partial\": true");
}
```

- [ ] **Step 3: 运行确认失败**

Run: `cd rapx && cargo test --test tests contract_ret_transfer_imprecise_degrades`
Expected: FAIL（当前 fallback 是 kill 降级，没有 `unknown_return`）。

- [ ] **Step 4: 实现失败降级**

在 `try_penetration` 的 mutation 分支：

- `ret_value_for` 返回 `None`/非 precise，或任一候选实例化失败，或组合数超限：
  - 该值身份的选择记为 `InternalLocal`；
  - 置 `state.flags.unknown_return = true`；
  - 继续用该选择生成 contract（不要 fallback 到 kill）。
- 生成后：若 contract 仍有签名 place → 保留并置 `partial_contract = true`；否则丢弃。
- mutation 分支此时只要成功解析到 callee 就返回 `true`（不再返回 `false` 触发 kill）。
- `ret_expr_table` 快路径失败仍走原 kill 降级。

- [ ] **Step 5: 回归**

Run: `cd rapx && cargo test --test tests contract_`
Run: `cd rapx && cargo test --test tests mutation_`
Expected: 全部 PASS。

- [ ] **Step 6: 提交**

```bash
git add rapx/src/analysis rapx/tests/analyze rapx/tests/suites/analyze.rs
git commit -m "feat(contract): degrade imprecise ret transfers to partial contracts"
```
