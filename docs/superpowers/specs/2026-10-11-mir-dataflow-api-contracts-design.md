# 基于 MIR 数据流的 API Contract 推断（重构 api_contracts）

日期：2026-10-11
分支：contract-fuzz
状态：已批准（设计讨论于 2026-10-11 完成；同日修订：place 复用 `mir::Place`、ForEach 丢弃、args 内联进 kind variant）

## 背景与目标

现有 `rapx/src/analysis/api_contracts.rs` 是 **callee 视角** 的分析：从每个 public API 出发在
callgraph 上 DFS，收集可达的 std/core/alloc callee 及其 JSON 标注的 `requires` contracts，并附带
一条 call path 证据。这种形态无法直接回答下游（fuzzing）真正关心的问题：

> 调用这个 API 时，它的参数需要满足哪些前提条件？

本次重构将分析改为 **API 签名视角**：在 MIR 上做过程间 backward 数据流分析，把被调用方
（callee）的 contracts 逐层实例化、归约到调用方（caller）的参数上，最终为每个 API 产出一组以
其自身参数表达的 contracts，并保留每条 contract 的来源链（provenance）。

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
`contracts_from_property(&Property)` 转换。

**Place 表示直接复用 `rustc_middle::mir::Place<'tcx>`**，采用 MIR 自带的 Local 编号约定：
`Local(0)` = 返回值，`Local(n+1)` = 第 n 个参数。签名视角因此不需要独立的 `Arg`/`Return`
基元，"提取时 rebase"这一步消失——入口处的 contract 天然就是签名视角，只需按 local 编号
过滤。

**每种 kind 的参数形状内联在 enum variant 里**（类型层面固定 arity，转换时形状不符即丢弃）：

```rust
/// 数值/值表达式。place 参数与数值表达式统一成一棵树，WP 代入只需一套递归遍历。
enum CNumExpr<'tcx> {
    Place(Place<'tcx>),        // mir::Place；投影只允许 Deref/Field/Downcast
    Const(u128),               // 常量实参原样保留，e.g. Allocated(ptr, 8) 的 8
    SizeOf(Ty<'tcx>),
    AlignOf(Ty<'tcx>),
    Len(Box<CNumExpr<'tcx>>),
    Binary { op: NumericBinOp, lhs: Box<CNumExpr<'tcx>>, rhs: Box<CNumExpr<'tcx>> },
}

struct CNumericPredicate<'tcx> { lhs: CNumExpr<'tcx>, op: RelOp, rhs: CNumExpr<'tcx> }

/// 首版支持的 6 种 safety property；参数形状照抄 JSON 标注库的实际条目。
enum ApiContractKind<'tcx> {
    NonNull  { ptr: CNumExpr<'tcx> },
    Allocated { ptr: CNumExpr<'tcx>, ty: Ty<'tcx>, len: CNumExpr<'tcx> },
    InBound  { ptr: CNumExpr<'tcx>, ty: Ty<'tcx>, len: CNumExpr<'tcx> },
    Init     { ptr: CNumExpr<'tcx>, ty: Ty<'tcx>, len: CNumExpr<'tcx> },
    Align    { ptr: CNumExpr<'tcx>, ty: Ty<'tcx> },
    /// ValidNum(size_of(T)*len <= MAX) 为纯谓词（target=None）；
    /// ValidNum(place, [lo, hi]) 为 目标+区间（target=Some）。
    ValidNum { target: Option<CNumExpr<'tcx>>, predicates: Vec<CNumericPredicate<'tcx>> },
}

/// compound 展开的显示元数据（自有类型，以便 derive Eq/Hash）。
struct COrigin { name: String, args: Vec<String>, meaning: Option<String> }

/// 来源链：source 是叶子（通常是 std 函数）；path[i] = (调用者 DefId, callsite Location)，
/// 从被查询的根 API 一直到 source 的直接调用者。
struct Provenance { source: DefId, path: Vec<(DefId, Location)> }

struct ApiContract<'tcx> {
    kind: ApiContractKind<'tcx>,
    origin: Option<COrigin>,
    provenance: Provenance,
}
```

`ApiContractKind` 配统一的遍历/映射方法，数据流的代入与实例化都走这一个入口：

```rust
impl<'tcx> ApiContractKind<'tcx> {
    fn for_each_expr(&self, f: &mut dyn FnMut(&CNumExpr<'tcx>));
    /// fe 返回 None = 丢弃整个 contract；ft 用于 Ty 实例化（或恒等）。
    fn map_exprs_tys(
        &self,
        fe: &mut dyn FnMut(&CNumExpr<'tcx>) -> Option<CNumExpr<'tcx>>,
        ft: &mut dyn FnMut(Ty<'tcx>) -> Ty<'tcx>,
    ) -> Option<ApiContractKind<'tcx>>;
}
```

首版只支持以上 **6 种** kind；`contracts_from_property` 遇到其他 kind **静默丢弃**。

### 转换规则（`Property` → `ApiContract`）

- `And` 和 `Or` 都拍平递归，收集各分支中所有可表示的原子，形成可能相关条件的过近似候选集合；不支持的分支只跳过自身，不影响兄弟分支；
- **arity 校验**：`Atom` 的 `args` 必须严格匹配对应 variant 的形状
  （如 `Allocated = [Expr(ptr), Ty(t), Expr(len)]`；`ValidNum = [Predicates(_)]` 或
  `[Expr(target), Predicates(_)]`），不符 → 静默丢弃；
- `ContractPlace` → `mir::Place`：base `Arg(n)→Local(n+1)`、`Return→Local(0)`、
  `Local(n)→Local(n)`；投影 `Field{index, ty: Some(ty)}→PlaceElem::Field`，
  `Downcast→PlaceElem::Downcast`；`Field` 的 `ty: None`（MIR 的 Field 投影必须有 Ty）
  → 丢弃该 contract；**`ForEach`（`iter()` 元素量化）→ 静默丢弃整个 contract**
  （`AtomProperty.for_each.is_some()` 同理）。已知影响：仅
  `core::{array,slice}::ascii::as_ascii_unchecked` 的 `ValidNum(self.iter(), [0,127])`。
- `mir::Place` 实现 `TypeFoldable`，callee→caller 实例化时投影里嵌入的 `Ty`（Field 投影
  的字段类型）随 `instantiate_and_normalize_erasing_regions` 一并折叠。

### 集合语义与标志

`ApiContracts { contracts: Vec<ApiContract>, flags: Incompleteness }` 是平铺的**候选集合**，不保留
`And`/`Or` 结构，供 API 摘要与 testgen 匹配使用；不能将其中所有条件都解释为调用者必须同时满足的
前置条件。验证器中的布尔语义不受此候选提取规则影响。

`Incompleteness`：`recursion`（经由环上迭代/深度截断得到）、`indirect_call`（存在解析不出
callee 的间接调用）、`unresolved_local`（place 归约不到参数/常量不可表示）、
`unsupported_assign`（遇到不支持的 rvalue 代入）。flags 沿调用链向上传播。

### 常量实参

call 点实参是常量时不丢弃：`Operand::Constant` 的标量读为 `CNumExpr::Const(u128)` 存入
contract（如 `slice::from_raw_parts(p, 8)` → len 位置为 `Const(8)`），供下游（fuzzer）
使用。非标量常量 → 丢弃该 contract + `unresolved_local`。

## 过程内数据流分析（`dataflow.rs`）

基于 `rustc_mir_dataflow` 框架实现 `Analysis` trait：

- **方向**：`Backward`（从 return 往函数入口）。
- **Domain**：`ContractDomain { set: FxHashSet<ApiContract>, flags: Incompleteness }`，实现
  `JoinSemiLattice`，**meet = union**（保守的 may 分析）；实现 `PartialEq` 供固定点判定。
- **Terminator effect（Call）**：
  1. 从 func operand 解析 `(callee_def_id, callee_substs)`；解析不出（函数指针/闭包/dyn）
     → 跳过 + `indirect_call`；
  2. `query_contracts(callee_def_id, instantiated_substs)`；
  3. 对返回的每个 contract：
     a. 用 callsite substs 实例化其中的 `Ty`（含 place 投影内的 Ty 与 `SizeOf`/`AlignOf`
        内的 Ty；`mir::Place` 走 `TypeFoldable`）；
     b. **单遍同时替换**：把 local 为 `1..=arg_count` 的 place 一次性替换为对应 call 点
        operand 的 expr（place → 投影前拼接入；常量 → `Const`）。必须单遍完成——逐参数
        顺序替换会把刚写入的 caller local 误当作下一个 callee 参数再次替换（捕获 bug）。
        local 为 0（callee 返回值）→ 该 contract 不是 caller 的前提条件，丢弃；
     c. prepend 当前 call edge 到 provenance；
  4. 并入 OUT（`OUT[s] = IN[s] ∪ 实例化结果`），flags 向上传播。
- **Statement effect（Assign）**：仅对以下 rvalue 做 WP 风格代入 `IN = OUT[dst := src]`
  （`dst` 投影为空才处理）：
  - `Use(Copy/Move(place))`；
  - `Use(Constant(标量))` → 代入为 `Const`（覆盖 `_3 = const 8` 形态）；
  - `Ref` / `RawPtr` / `CopyForDeref`（reborrow 形态）。
  其余 rvalue：删除所有提到 `dst` local 的 contract + `unsupported_assign`。
  赋值链（`let q = p; foo(q)`）在固定点迭代中自然逐层穿透，无需 SSA 假设，多次赋值
  语义正确。
- 其他 statement/terminator：恒等。
- **投影白名单**：operand/代入来源 place 的投影只接受 Deref/Field/Downcast，出现
  Index/ConstantIndex/Subslice 等 → 丢弃相关 contract + `unresolved_local`。
- **终止性保障**：loop 中代入可能使投影链震荡（`_3=_4; _4=_3`）。代入/实例化后投影链
  长度上限 **8**（作为代入深度上限的近似），超限丢弃 + `unresolved_local`。locals 有限 +
  投影长度有限 ⇒ contract 宇宙有限 ⇒ union 单调递增必终止。
- **结果提取**：固定点后取 `IN[START_BLOCK]`。存活规则：contract 中**所有** place 的
  local 编号 `<= arg_count`（`Local(0)`=返回值、`Local(1..=arg_count)`=参数，即全部落在
  签名范围内）**且至少含一个 place**，才保留；否则丢弃 + `unresolved_local`（纯常量
  contract 对 API 签名无约束——静态求值超出范围）。

## 过程间查询、递归与终止性（`query.rs`）

```
query_contracts(def_id, generic_args):
    1. 缓存命中（含 in-progress 的当前逼近值）→ 直接返回
    2. std/core/alloc 且有 JSON 标注 → query_json_contracts → 转换 → 缓存返回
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
- **终止性**：单函数内 contract 宇宙有限（投影长度上限 8 保证）+ 集合只增不减 ⇒ 升链
  必终止。**收敛判定忽略 provenance**（按 kind+args+flags 比较语义内容）：递归环上
  provenance 每轮 prepend 一跳会无限增长，若参与 `changed` 全等比较则循环不终止。
  provenance 是元数据，不属于语义内容。
- **单态化发散兜底**：`f<T>` 调 `f<Vec<T>>` 这类环上 key 永不重复，环检测命不中。加
  **查询深度上限 32 层**，超限返回空集 + `recursion` 标志。
- 结果保留 `recursion` 信息性标志（说明经由环上迭代得到，不代表欠近似）。
- **std 策略**：JSON 标注优先；无标注但 MIR 可用 → 继续对其 MIR 做数据流分析（保持
  现有实现的覆盖面）。

## 模块结构

`rapx/src/analysis/api_contracts/`（替换现有单文件）：

| 文件 | 职责 |
|---|---|
| `contract.rs` | `ApiContract` / `ApiContractKind` / `CNumExpr` / `CNumericPredicate` / `Provenance` 类型 + `contracts_from_property` 转换 + `map_exprs_tys`/`for_each_expr` |
| `dataflow.rs` | `rustc_mir_dataflow` 的 `Analysis` 实现（backward） |
| `query.rs` | memoized `query_contracts`，环检测与迭代逼近 |
| `mod.rs` | `ApiContractsAnalyzer`：入口、public API 枚举（沿用 glob 过滤）、报告渲染与 JSON dump |

## 入口与输出（`mod.rs`）

- `run()`：枚举 public API → `query_contracts(api, identity_substs)`。
- 报告改为 **API 视角**：每个 API 列出其签名 contract 列表，每条附 provenance 链
  （渲染为 call path）。渲染时 `Local(1)`→第一个参数名、`Local(0)`→`ret`。文本与 JSON
  （`--dump`）输出形态相应改变；compound origin 相同的 contract 在显示层去重（沿用
  `dedup_compound_props` 思路）。
- 不再构建/持有 `CallGraph`（数据流分析按需自行展开 callee），删除对 `CallGraphAnalyzer`
  的依赖。
- 快照测试 `tests/analyze/contract_simple/api_contracts.json` 相应更新。

## 明确排除（YAGNI）

- 算术表达式代入（`_4 = _1 - 1` → contract 目标变表达式）
- Or / Hazard / ensures / type-invariant 语义
- ForEach（`iter()` 元素量化）——静默丢弃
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
