# 基于 MIR 数据流的 API Contract 推断（重构 api_contracts）

日期：2026-10-11
分支：contract-fuzz
状态：已批准（设计讨论于 2026-10-11 完成）

## 背景与目标

现有 `rapx/src/analysis/api_contracts.rs` 是 **callee 视角** 的分析：从每个 public API 出发在
callgraph 上 DFS，收集可达的 std/core/alloc callee 及其 JSON 标注的 `requires` contracts，并附带
一条 call path 证据。这种形态无法直接回答下游（fuzzing）真正关心的问题：

> 调用这个 API 时，它的参数需要满足哪些前提条件？

本次重构将分析改为 **API 签名视角**：在 MIR 上做过程间 backward 数据流分析，把被调用方
（callee）的 contracts 逐层实例化、归约到调用方（caller）的参数上，最终为每个 API 产出一组以
其自身参数（`Arg(n)` / `Return`）表达的 contracts，并保留每条 contract 的来源链
（provenance）。

## 核心 API

```rust
fn query_contracts(
    &self,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> Rc<ApiContracts>
```

- 对给定 API（`def_id` + 泛型实参 `generic_args`）做数据流分析，返回其 contracts。
- **记忆化**：缓存 key 为 `(DefId, GenericArgsRef<'tcx>)`（按实例缓存）。分析在该实例下做，
  callsite 替换时 callee substs 中提到的 caller 类型参数可直接用 `generic_args` 实例化为
  具体类型，结果中的 `Ty` 均为单态。入口（public API 枚举）传 identity substs。
- 缓存结构：`RefCell<HashMap<(DefId, GenericArgsRef<'tcx>), Rc<ApiContracts>>>` +
  in-progress 标记（见"递归处理"）。

## 数据类型（`contract.rs`）

不复用 verify 模块的 `Property`，独立定义一套同构的 contract 类型，通过
`ApiContract::from(&Property)` 转换。

```rust
enum ApiContract {
    NonNull   { /* args: CExpr / Ty, 形状照抄对应 Property 的 args */ provenance: Provenance, .. },
    Allocated { .. },
    InBound   { .. },
    Init      { .. },
    Align     { .. },
    ValidNum  { .. },   // 含简化的数值谓词表达式
}
```

首版只支持以上 **6 种** kind；`From<&Property>` 遇到其他 kind **静默丢弃**（不置标志）。

### CExpr 与 CPlace

```rust
enum CExpr {
    Place(CPlace),             // 分析中为 MIR Local base；query 返回前 rebase 到 Arg(n)/Return
    Const(ConstValue<'tcx>),   // 常量实参原样保留，e.g. Allocated(ptr, 8)
}
```

- `CPlace`：base（分析阶段为 MIR `Local`；对外为 `Arg(usize)` / `Return`）+ Field/Downcast
  投影；`ForEach`（`iter()` 语义）以元素标志位保留，仿照 `AtomProperty.for_each`。
- `Ty` 参数（如 `Align(ptr, T)` 的 `T`）以 `Ty<'tcx>` 存在，不属于 `CExpr`。
- **常量实参不丢弃**：如 call 点实参是常量（`ptr::write(p, 0)`、`Allocated(ptr, 8)` 的
  `8`），以 `CExpr::Const` 存入 contract，供下游使用。

### 集合语义

`ApiContracts { contracts: BTreeSet<ApiContract>, flags: Incompleteness }`，所有 contract 之间
是 **And** 关系（平铺集合，无 Or/嵌套）。

### Provenance

每条 contract 附带 `Provenance = Vec<ProvenanceStep>`：

- step = （调用者 `DefId`, callsite `Location`)，叶子处为来源 std callee 的 `DefId`；
- 保留 compound origin 的字符串信息（`ContractOrigin` 的 name/args/meaning），用于输出时
  像 verify 报告一样按 origin 去重显示；
- 实例化时 caller 把自己的 call edge prepend 进 provenance，最终天然形成 call path。

### Incompleteness 标志

`Recursion`（经由环上迭代/深度截断得到）、`IndirectCall`（存在解析不出 callee 的间接调用）、
`UnresolvedLocal`（place 无法归约到参数）、`UnsupportedAssign`（遇到不支持的 rvalue 代入）。

## 过程内数据流分析（`dataflow.rs`）

基于 `rustc_mir_dataflow` 框架实现 `Analysis` trait：

- **方向**：`Backward`（从 return 往函数入口）。
- **Domain**：`ContractSet`（`ApiContract` 集合），实现 `JoinSemiLattice`，
  **meet = union**（保守的 may 分析）；实现 `PartialEq` 供固定点判定。
- **Terminator effect（Call）**：
  1. 从 func operand 解析 `(callee_def_id, callee_substs)`；解析不出（函数指针/闭包/dyn）
     → 跳过 + `IndirectCall`；
  2. `query_contracts(callee_def_id, instantiated_substs)`；
  3. 对返回的每个 contract：
     a. 用 callsite substs 实例化其中的 `Ty`（`EarlyBinder::instantiate`）；
     b. 将 callee 的 `Arg(i)` 替换为 call 点实际 operand：place → `CExpr::Place`，
        常量 → `CExpr::Const`；
     c. prepend 当前 call edge 到 provenance；
  4. 并入 OUT（`OUT[s] = IN[s] ∪ 实例化结果`）。
- **Statement effect（Assign）**：仅对以下 rvalue 做 WP 风格代入 `IN = OUT[dst := src]`：
  - `Use(Copy/Move(place))`；
  - `Ref` / reborrow（`&p` / `&mut *p` 形态）。
  其余 rvalue：丢弃所有提到 `dst` 的 contract + `UnsupportedAssign`。
  这样赋值链（`let q = p; foo(q)`）在固定点迭代中自然逐层穿透，无需 SSA 假设，多次赋值
  语义正确。
- 其他 statement/terminator：恒等。
- **终止性保障**：loop 中代入可能使投影链震荡（`_3=_4; _4=_3`）。对单条 contract 的代入
  深度设上限 **8 层**，超限丢弃 + `UnresolvedLocal`。
- **结果提取**：固定点后取 `IN[START_BLOCK]`，把 `Local(1..=arg_count)` rebase 到
  `Arg(n)`。存活规则：**一条 contract 至少有一个 place 参数能 rebase 到 `Arg(n)`/`Return`
  才保留**；纯常量或全部 rebase 失败的 contract 对 API 签名无约束（静态求值超出范围），
  丢弃 + `UnresolvedLocal`。

## 过程间查询、递归与终止性（`query.rs`）

```
query_contracts(def_id, generic_args):
    1. 缓存命中（含 in-progress 的当前逼近值）→ 直接返回
    2. std/core/alloc 且有 JSON 标注 → query_json_contracts → From 转换 → 缓存返回
    3. MIR 可用（含无 JSON 标注的 std 函数）→ 走下方迭代
    4. 都无（extern 等）→ 空集，缓存返回

    // 迭代逼近（Kleene 迭代，处理递归）
    缓存插入初值 ∅，标记 in-progress
    loop {
        new = analyze_body(...)   // 内部递归查询读到的是当前逼近值
        if new == 当前逼近值 or 本次未读到任何 in-progress 项 { break }
        缓存[key] = new           // 作为下一轮逼近
    }
    消除 in-progress 标记，返回 new
```

- **正确性依据**：transfer/meet 均单调增长（union），从 ∅ 出发迭代收敛到最小不动点。
- **实现要点**：`analyze_body` 期间读到任何 in-progress 缓存项（即真处于环上）时置
  "在环上"标志，作为是否继续迭代的判据之一；非递归函数一轮结束，零额外开销。
- **终止性**：单函数内 contract 宇宙有限（代入深度上限 8 保证）+ 集合只增不减 ⇒ 升链
  必终止。
- **单态化发散兜底**：`f<T>` 调 `f<Vec<T>>` 这类环上 key 永不重复，环检测命不中。加
  **查询深度上限 32 层**，超限返回空集 + `Recursion` 标志。
- 结果保留 `Recursion` 信息性标志（说明经由环上迭代得到，不代表欠近似）。
- **std 策略**：JSON 标注优先；无标注但 MIR 可用 → 继续对其 MIR 做数据流分析（保持
  现有实现的覆盖面）。

## 模块结构

`rapx/src/analysis/api_contracts/`（替换现有单文件）：

| 文件 | 职责 |
|---|---|
| `contract.rs` | `ApiContract` / `ApiContracts` / `CExpr` / `CPlace` / `Provenance` 类型 + `From<&Property>` 转换 |
| `dataflow.rs` | `rustc_mir_dataflow` 的 `Analysis` 实现（backward） |
| `query.rs` | memoized `query_contracts`，环检测与迭代逼近 |
| `mod.rs` | `ApiContractsAnalyzer`：入口、public API 枚举（沿用 glob 过滤）、报告渲染与 JSON dump |

## 入口与输出（`mod.rs`）

- `run()`：枚举 public API → `query_contracts(api, identity_substs)`。
- 报告改为 **API 视角**：每个 API 列出其签名 contract 列表，每条附 provenance 链
  （渲染为 call path）。文本与 JSON（`--dump`）输出形态相应改变；compound origin 相同的
  contract 在显示层去重（沿用 `dedup_compound_props` 思路）。
- 不再构建/持有 `CallGraph`（数据流分析按需自行展开 callee），删除对 `CallGraphAnalyzer`
  的依赖。
- 快照测试 `tests/analyze/contract_simple/api_contracts.json` 相应更新。

## 明确排除（YAGNI）

- 算术表达式代入（`_4 = _1 - 1` → contract 目标变表达式）
- Or / Hazard / ensures / type-invariant 语义
- 常量 contract 的静态求值（如 `NonNull(null)` 直接判假）
- SCC 级显式不动点求解（由 Kleene 迭代 + 深度上限覆盖）
- 其余 PropertyKind（Size、NoPadding、NonOverlap、ValidString、Owning、Alias 等）的支持

## 测试

- 更新 `rapx/tests/analyze/contract_simple/` 快照，断言 API 视角的 contract + provenance。
- 新增用例（伴随 `tests/suites/analyze.rs`）覆盖：
  - 直接参数透传（`foo(p) { ptr::write(p, 0) }`）
  - Copy/reborrow 链归约（`let q = p; ptr::write(q, 0)`）
  - 常量实参保留（`slice::from_raw_parts(p, 8)` → len 为 `Const(8)`）
  - 不可归约的临时变量 → 丢弃 + 标志
  - 递归函数（直接递归与 `f<T>` → `f<Vec<T>>` 发散链的深度截断）
  - 泛型 API（contracts 中 `Ty` 经 generic_args 实例化）
