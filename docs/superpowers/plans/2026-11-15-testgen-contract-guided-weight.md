# Testgen Contract-Guided Weight Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** 根据 safety contract depends 与 field-sensitive mutation 的命中数，为每个 testgen `CallAction` 施加收益递减的乘性权重。

**Architecture:** 在 `testgen/contract_score.rs` 集中实现 depends 去重、候选参数归一化、命中计数和权重公式。候选评分与既有 `record_call_mutation` 共用 place 归一化；script 模式输出确定性计分日志，集成测试不依赖随机 API 选择。

**Tech Stack:** Rust、rustc_private MIR `Place`/`PlaceElem`、RAPx testgen script harness、Cargo 测试。

**Spec:** `docs/superpowers/specs/2026-11-15-testgen-contract-guided-weight-design.md`

## Global Constraints

- testgen 只能通过 `ApiContract::depends()` 访问依赖，不得直接读取 `ApiContract.depends` 字段。
- 本阶段不读取或利用 `ApiContract.kind`。
- 保留 `global_penalty * arg_score`、top-k、`WeightedIndex`、`[0,1000]` 截断和 `TESTGEN_DISABLE_WEIGHT` 的现有语义。
- mutation 不引入时间戳或距离衰减；读取和无关调用不得清除记录。
- 不修改与本功能无关的现有工作树改动；不自动提交，提交需用户另行明确要求。

## Review Focus

- 同一 `Place` 出现在多条 contract 中：应只计一次，由 `need_whole` 集成断言覆盖。
- 依赖位于第二参数或需要虚拟 borrow：不得错用第一参数或临时引用，由 `need_second_a` 两个方向及共享 resolver 测试覆盖。
- 整体返回记录与子字段写入同时存在：同一 depends 不得重复计数，由 `make → set_a → need_a` 的 `matches=1` 覆盖。
- 兄弟字段或无 mutation：倍率必须为 1，由路径单元测试及 `need_a(_)` 集成断言覆盖。
- 中间插入只读 API：最近 mutation 必须保留，由 `test_testgen_mutation_info_reads_preserve_records` 覆盖。

---

### Task 1: Contract Depends Matching and Deterministic Observability

**Files:**
- Modify: `rapx/src/analysis/api_contracts/contract.rs:207-240`
- Modify: `rapx/src/analysis/testgen/context_builder/mutation.rs:36-173`
- Create: `rapx/src/analysis/testgen/contract_score.rs`
- Modify: `rapx/src/analysis/testgen/mod.rs:1-8`
- Modify: `rapx/src/analysis/testgen/script.rs:26-103`
- Create: `rapx/tests/testgen/contract-score/Cargo.toml`
- Create: `rapx/tests/testgen/contract-score/src/lib.rs`
- Modify: `rapx/tests/testgen/mutation-info/src/lib.rs:1-20`
- Modify: `rapx/tests/tests.rs:491-536`

**Interfaces:**
- Produces: `ApiContract::depends(&self) -> impl Iterator<Item = Place<'tcx>> + '_`，返回 `self.depends.iter().copied()`。
- Produces: `MutationInfo::overlaps(&self, path: &[FieldIdx]) -> bool`。
- Produces: `ContextBuilder::resolve_mutation_target(&self, target: Var, projection: &[PlaceElem<'tcx>], pending_borrows: usize) -> Option<(Var, FieldPath)>`。
- Produces: `ContractArg { pub var: Var, pub pending_borrows: usize }`。
- Produces: `contract_match_count(builder: &ContextBuilder<'tcx, 'a>, contracts: &ApiContracts<'tcx>, args: &[ContractArg]) -> usize`。
- Consumes: 既有 `ContextBuilder::mutation_of`、`lender_of`、`record_call_mutation` 和 `ApiContractsAnalyzer::query_contracts`。

- [ ] **Step 1: 添加失败的路径与集成测试**

在 `contract_score.rs` 先添加 `paths_overlap(depends: &[FieldIdx], mutated: &[FieldIdx]) -> bool` 的临时 `false` 实现及以下单元测试，保证测试可编译且按断言失败：
- `[]` 与 `[0]` 双向均命中。
- `[0]` 与 `[0,1]` 双向均命中。
- `[0]` 与 `[1]` 不命中。

新建 `contract-score` fixture，包含 `S { a: u8, b: u8 }`、`make`、`set_a` 以及使用 `core::ptr::read` 产生 depends 的 `need_a(&S)`、`need_both(&S)`、`need_whole(&S)`、`need_second_a(&S, &S)`；其中 `need_second_a` 只读取第二参数的 `a`。

在 `tests.rs` 添加：
- `test_testgen_contract_score_matches`：运行 `let v0 = make(); set_a(v0); need_a(v0); need_both(v0); need_whole(v0); need_a(_)`，依次断言日志中的 `matches=0/0/1/2/1/0`。
- `test_testgen_contract_score_argument_identity`：运行 `let v0 = make(); need_second_a(v0, _); need_second_a(_, v0)`，断言两个 entry 分别为 `matches=0` 和 `matches=1`。
- `test_testgen_mutation_info_reads_preserve_records`：在既有 fixture 增加 `read_a(&S)`，运行 `let v0 = make(); set_a(v0); read_a(v0)`，断言最终 `v1` 仍有 `[a] => set_a@arg1`。

- [ ] **Step 2: 运行测试并确认失败**

Run（工作目录 `rapx/`）:

```bash
cargo test --lib analysis::testgen::contract_score -- --nocapture
cargo test --test tests test_testgen_contract_score -- --nocapture
cargo test --test tests test_testgen_mutation_info_reads_preserve_records -- --nocapture
```

Expected: 路径测试因临时 `false` 实现而断言失败；集成测试因缺少 `[contract-score]` 日志而失败。只读保留测试用于锁定既有行为，可以立即通过。若测试未实际执行，先修复测试发现/编译问题，不把编译失败当作预期红灯。

- [ ] **Step 3: 实现共享归一化和 depends 命中计数**

在 `ApiContract` 上新增 `depends()` 迭代器。将 `record_call_mutation` 当前的 target/lender/FieldPath 投影循环提取为 `resolve_mutation_target`：

- `Deref` 先消费一个 pending borrow，否则调用 `lender_of`；无 lender 时保留当前 target。
- `Field` 追加索引，其他投影按现有逻辑停止路径构造。
- 结束时若仍有 pending borrow，返回 `None`；否则返回 target 和路径。
- `record_call_mutation` 以 `pending_borrows=0` 调用该接口，保持原有记录和 debug comment 不变。

在 `contract_score.rs` 实现：
- `paths_overlap` 为 `depends.starts_with(mutated) || mutated.starts_with(depends)`。
- `MutationInfo::overlaps` 检查任一记录路径是否满足该关系。
- `contract_match_count` 先通过 `contract.depends()` 收集到 `FxHashSet<Place>` 去重，再跳过 `Local(0)` 和越界参数。
- 每个 `ContractArg.pending_borrows` 在生产候选中等于 `provider.transforms` 里 `TransformKind::Ref` 的数量；dummy input 或无 mutation 记录不计命中。
- 每条去重后的 depends 只判断一次是否命中，不读取 contract kind。

- [ ] **Step 4: 在 script 模式输出确定性命中日志**

在 script runner 中创建一个 `ApiContractsAnalyzer`，并在执行每个 entry 前收集与 LtGen 相同的 `ContractArg`：绑定变量被自动借用时 `pending_borrows=1`，否则为 0；dummy input 为 0。物化 call 前计算命中数并输出：

```text
[contract-score] <原始 entry>: matches=<n>
```

script 仍通过原 `add_call_stmt` 路径更新 mutation，不在评分时修改状态。

- [ ] **Step 5: 运行 Task 1 验证**

Run（工作目录 `rapx/`）:

```bash
cargo test --lib analysis::testgen::contract_score -- --nocapture
cargo test --test tests test_testgen_contract_score -- --nocapture
cargo test --test tests test_testgen_mutation_info -- --nocapture
```

Expected: 所有路径测试、两个 contract-score 测试和三个 mutation-info 测试 PASS；集成输出包含各 entry 的预期命中数。

### Task 2: Logarithmic Weight Integration

**Files:**
- Modify: `rapx/src/analysis/testgen/contract_score.rs`
- Modify: `rapx/src/analysis/testgen/ltgen/select.rs:330-405`
- Modify: `rapx/src/analysis/testgen/script.rs`
- Modify: `rapx/tests/tests.rs`

**Interfaces:**
- Consumes: Task 1 的 `ContractArg`、`contract_match_count` 和确定性日志。
- Produces: `contract_weight_multiplier(match_count: usize) -> f32`，公式为 `1.0 + (1.0 + match_count as f32).log2()`。
- Produces: `apply_contract_weight(base_weight: f32, match_count: usize) -> f32`，乘后截断到 `[0.0,1000.0]`。

- [ ] **Step 1: 添加失败的权重单元测试和集成断言**

先为两个权重接口添加可编译的临时实现（multiplier 恒为 1，apply 仅保留原截断），再在 `contract_score.rs` 测试：
- `n=0` 倍率为 `1.0`，`n=1` 为 `2.0`，`n=2` 约为 `2.5849624`。
- `n=1→2` 的倍率增量小于 `n=0→1`，`n=2→3` 的增量继续减小。
- `apply_contract_weight(3.0,0)=3.0`、`apply_contract_weight(3.0,1)=6.0`，大权重仍截断到 `1000.0`。

将 script 日志预期扩展为 `matches=<n>, multiplier=<m>`；`need_a(_)`、`need_a(v0)`、`need_both(v0)` 分别断言 `1.000000`、`2.000000`、`2.584963`。

- [ ] **Step 2: 运行测试并确认失败**

Run（工作目录 `rapx/`）:

```bash
cargo test --lib analysis::testgen::contract_score -- --nocapture
cargo test --test tests test_testgen_contract_score -- --nocapture
```

Expected: 新单元测试因临时倍率实现而断言失败；集成测试因日志缺少 multiplier 而失败，不将编译失败视为有效红灯。

- [ ] **Step 3: 接入每个 CallAction 的权重计算**

实现两个权重接口。在 `eligable_actions_with_weights` 的 action 闭包内：

- 保留 `uniform_dist` 提前返回 1.0 和现有 `arg_score`。
- 将 `action.providers` 转为 `ContractArg`，调用 `contract_match_count`。
- 令 `base_weight = global_penalty * arg_score`，最终调用 `apply_contract_weight(base_weight, match_count)`。
- 更新旧注释和 `rap_trace!`，输出 base weight、match count、multiplier 和最终 weight；top-k 之前完成加权，不改变后续选择代码。

- [ ] **Step 4: 运行 Task 2 验证**

Run（工作目录 `rapx/`）:

```bash
cargo test --lib analysis::testgen::contract_score -- --nocapture
cargo test --test tests test_testgen_contract_score -- --nocapture
cargo test --test tests test_testgen_mutation_info -- --nocapture
```

Expected: 所有测试 PASS，倍率输出与公式一致，既有 mutation 记录输出不变。

- [ ] **Step 5: 最终回归与约束检查**

Run（工作目录仓库根目录）:

```bash
cargo fmt --all -- --check
cargo test --manifest-path rapx/Cargo.toml --lib
rg '\.depends\s*[^\(]' rapx/src/analysis/testgen
```

Expected: 格式和 lib 测试通过；`rg` 无输出，证明 testgen 未绕过 `depends()`。若格式检查或全量 lib 测试暴露工作树中已有的无关失败，记录原始错误并单独说明，不修改无关代码。
