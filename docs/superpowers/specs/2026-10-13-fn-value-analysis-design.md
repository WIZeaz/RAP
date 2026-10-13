# Function Value Analysis（fn_value_analysis）设计

日期：2026-10-13
分支：contract-fuzz
状态：已批准（2026-10-13 初版 retval 设计讨论完成；同日应要求扩展为 Function
Value Analysis：summary 覆盖 ret 与透过参数写入的 caller 可见内存）

## 背景与目标

为每个函数推断**所有 caller 可见值的符号表达式**：返回值（ret）与透过引用/指针
参数写入的内存（arg writes）。表达式以**参数入口值**和常量表达。

> - `f(x) { x + 1 }` → `ret = x + 1`
> - `f(a: &mut S) { a.f = 1 }` → `a.f = 1`（即 `(*a).0` 的终值）
> - `inc(p: &mut u32) { *p = *p + 1 }` → `*p = *p + 1`（RHS 为入口值）

报告语义：每条 fact 的 **LHS = 函数返回时该位置的终值**；RHS 中出现的参数符
号（`x`、`*p`、`a.0` …）一律指**入口值**。

目标精度：

- **field-sensitive**：返回 struct/tuple 逐字段（`ret.0`、`ret.1`）；透过参数的
  字段写同样逐字段（`a.f = 1` 而非 `*a = unknown`）；
- **跨过程**：call 处把 callee 的返回表达式内联实例化到 destination，并把
  callee 的参数写效应**回放**到 caller 的 store；
- **表达式复用 contract analysis 的基本数据结构**（`CNumExpr`），操作数含加
  减乘除（`NumericBinOp` 已含 Add/Sub/Mul/Div/Rem/BitAnd/BitOr/BitXor）、常
  量、参数 place。

产出供下游（fuzzing、contract 推断）消费：例如 `ret` 或 `*arg` 作为长度/指针
时约束其取值来源。

非目标（已知限制，见文末）：

- 循环归纳变量求值（`for { s += 1 }; return s` 只能给 `unknown`）；
- 区间/路径条件（多条 return 路径只做 may 集合并集，不记录路径条件）；
- 数组元素（`Index` 投影不在表达式白名单内）；
- by-value 参数的重新赋值不报告（对 caller 不可见）。

## 总体结构

新模块 `rapx/src/analysis/fn_value_analysis/`，骨架对齐 `api_contracts`：

```
fn_value_analysis/
├── mod.rs       // FnValueAnalyzer：Analysis trait 实现、文本/JSON 报告
├── summary.rs   // FnValueSummary / PlaceExprs 数据类型 + 渲染
├── dataflow.rs  // 过程内前向符号执行
└── query.rs     // 跨过程记忆化查询（Kleene 迭代处理递归）
```

配套改动：

- `analysis/mod.rs`：`pub mod fn_value_analysis;`
- `cli/analyze.rs`：`AnalysisKind` 新增 `FnValue { glob, dump }` 变体
  （`analyze fnvalue [--glob PAT] [--dump PATH]`，dump 默认 `./fn_values.json`）；
- `lib.rs`：注册 `FnValueAnalyzer`；
- `api_contracts/contract.rs`：`Incompleteness` 增加 `widened: bool` 字段；
- `api_contracts/dataflow.rs`：`join` 补 `widened` 的 OR；`operand_to_cexpr`、
  `projections_supported`、`MAX_PROJ_LEN` 提升为 `pub(crate)` 供复用。

## 表达式：复用 `CNumExpr`

直接复用 `api_contracts::contract::CNumExpr`（`pub(crate)`，crate 内可见）：

```rust
enum CNumExpr<'tcx> {
    Place(Place<'tcx>),        // Local(0)=ret, Local(n+1)=第 n 个参数；投影=Deref/Field/Downcast
    Const(u128),
    SizeOf(Ty<'tcx>),
    AlignOf(Ty<'tcx>),
    Len(Box<CNumExpr<'tcx>>),
    Binary { op: NumericBinOp, lhs, rhs },
}
```

**不给 `CNumExpr` 加 `Unknown` 变体**（它是共享类型）：unknown 只存在于
`PlaceExprs` 层面（见下）。

### 轻量化简

构造 `Binary` 时做一层化简（减少表达式深度无谓增长，不改变语义）：

- 双 `Const`：折叠（u128 wrapping 算术；Div/Rem 除数 0 不折叠，保留原树）；
- `Add(x,0)`/`Add(0,x)`、`Sub(x,0)`、`Mul(x,1)`/`Mul(1,x)`、`Div(x,1)` → `x`；
- `Mul(0,_)`/`Mul(_,0)`、`BitAnd(0,_)`/`BitAnd(_,0)` → `Const(0)`；
- `BitOr(x,0)`/`BitOr(0,x)`、`BitXor(x,0)`/`BitXor(0,x)` → `x`。

### 表达式深度上限

`depth(Place|Const|SizeOf|AlignOf) = 1`，`depth(Len|Binary) = 1 + max(子)`。
构造结果深度超过 `MAX_EXPR_DEPTH = 8` 时，该候选丢弃、所在 `PlaceExprs` 置
`unknown` 并置 `flags.widened`。深度上限 + 候选数上限（见下）使每个函数体
内表达式全域有限（place 集、常量集、类型集均有限），保证终止。

## 核心数据类型（summary.rs）

```rust
/// 一个 place 的取值：候选表达式集合（may 语义）+ unknown 标志。
/// exprs 为空且 unknown=false 表示 ⊥（尚无信息，bottom）。
/// unknown=true 是 sticky 的：候选仍可列出，但渲染时附加 unknown 标记。
pub(crate) struct PlaceExprs<'tcx> {
    pub exprs: FxHashSet<CNumExpr<'tcx>>,
    pub unknown: bool,
}

/// 函数可见值 summary：ret facts 与 arg-write facts 的统一集合。
/// fact 的 place 约定（提取规则保证）：
/// - 返回：local == 0（_0 整体或字段投影，如 _0.1）；
/// - 参数写：local ∈ 1..=arg_count 且投影含 Deref（如 (*_1)、(*_1).0）。
pub(crate) struct FnValueSummary<'tcx> {
    pub facts: Vec<(Place<'tcx>, PlaceExprs<'tcx>)>,
    pub flags: Incompleteness,   // 复用 api_contracts（新增 widened 字段后）
}
```

`Incompleteness` 各字段在本分析语境的语义：

| 字段 | 含义 |
|---|---|
| `recursion` | 递归环上读到 in-progress 近似 / 超过 `MAX_QUERY_DEPTH` |
| `indirect_call` | 间接调用（fn 指针等），destination 置 unknown |
| `unresolved_local` | 候选含签名外 local 被丢弃 / 常量无法取 scalar / callee 无 MIR |
| `unsupported_assign` | 不支持的 rvalue、call 处保守 deref kill、透过未知别名的解引用写等 |
| `widened`（新增） | 候选数/表达式深度超上限塌缩（典型：循环携带值） |

## 过程内分析：前向符号执行（dataflow.rs）

`rustc_mir_dataflow` 前向分析，`Direction = Forward`，domain：

```rust
pub(crate) struct FnValueDomain<'tcx> {
    /// store：place（可含投影）→ 取值。key 缺失的含义见“读”规则。
    pub store: FxHashMap<Place<'tcx>, PlaceExprs<'tcx>>,
    pub flags: Incompleteness,
}
```

入口初值：参数 `Local(1..=arg_count)` → `{ Place(自身) }`（identity），其余为空。

### join（JoinSemiLattice）

逐 key 合并：`unknown` 取 OR（sticky）；`exprs` 取并集，**超过
`MAX_CANDIDATES = 4` 时置 `unknown=true`、`flags.widened=true`**（集合并继续
做并——表达式全域有限，不影响终止性；unknown 吸收后续一切精度损失）。
flags 逐位 OR。bottom = 空 store。

### 关键语义：expr 叶子的时间性

expr 树叶子中的 `Place(p)` 一律表示"**构造该表达式那一刻** p 的值"。因为读操作
在构造时就做了代入，写操作只需按下面的规则维护 store 的新鲜性，不存在"旧
expr 被新写串改"的问题——这是整个 transfer 正确性的核心不变式。

由此推出 arg-write 事实的解读：提取时 `(*_1)` 叶子若仍是 identity 形态，说明
从函数入口到构造点之间 `*_1` 从未被写（否则读会命中跟踪值），故它恰等于
**入口值**——报告语义因此成立且 sound。

### 读（operand/place 求值 → `PlaceExprs`）

`read(p)`：

1. **精确命中**：store 含 key `p` → 返回其值。
2. **前缀推导**：否则找与 `p` 同 local 的**最长前缀** key `k`（`k.projection`
   是 `p.projection` 的前缀）：若其 `unknown` → unknown；否则逐候选推导——
   候选为 `Place(q)` 时得 `Place(q ++ p[k.len..])`（投影链长超
   `MAX_PROJ_LEN` → 该候选 unknown）；候选非 Place（Const/Binary 等）无法取
   子字段 → 该候选 unknown。
3. **同 local 仅有更长的 key**（读整体但只跟踪过字段，如 Aggregate 后读整个
   `_2`）→ unknown（有部分信息但整体不可表达）。
4. **完全未跟踪** → identity `{ Place(p) }`：
   - `p.local ≤ arg_count`：签名视图符号（参数入口值、或 `*arg` 这类解引用
     符号），正确；
   - `p.local > arg_count`：临时符号，最终提取时按生存规则丢弃（见下）。

**透过解引用读**：`read(*base)` 且 `base` 已跟踪为 `{Place(q), …}` 时，先把
目标解析为 `read(q)`（递归，深度限 8）；`base` unknown 或未跟踪则按规则 4
得 identity `Place(*base)`。

### 写（`Assign(dst, rvalue)`）

先按"rvalue 求值"得 `E: PlaceExprs`，再 `write(dst, E)`：

- **整体写**（`dst` 无投影）：删除 local == dst.local 的所有其他 key（子字段
  读时可从新值前缀推导，见读规则 2），插入 `dst → E`。
- **部分写**（`dst` 有投影，如 `_2.1 = e`）：
  - 同 local 且为 `dst` **前缀**的 key `k`（如 `_2` 整体）：设剩余投影
    `suffix = dst.projection[k.len..]`——
    - `suffix` **不含 Deref**（写在同一块聚合内存内，如 `_2.1 = e` 使 `_2`
      整体过时）→ `k` 置 unknown（sticky，不删除——删除会导致读 `_2.0`
      落到 identity 产生**错误候选**）；
    - `suffix` **含 Deref**（写穿过 `k` 的值进入其指向的内存，如
      `(*_1).0 = 1`）→ `k` 自身的值（指针/引用）**不变，`k` 保持不动**；
  - 同 local 且**扩展** `dst` 的 key（如 `_2.1.x`）→ 删除（被新值涵盖）；
  - 插入 `dst → E`。
- **透过解引用写**（`dst` 投影含 Deref，如 `(*_2).0 = e`）：先对 base 前缀
  `_2` 求值——候选为 `Place(q)` 时把写目标解析为 `q.0` 递归 `write`（精确：
  `let p = &mut x.f; *p = 5` 可正确更新 `x.f`；`f(p: &mut T){ let q = p; *q = 1 }`
  解析回 `*_1`）；base unknown/非 Place 时保守地把 store 中**所有含 Deref
  的 key** 置 unknown 并置 `flags.unsupported_assign`（不能产生错误候选，
  只能丢精度）。

### rvalue 求值

| Rvalue | 结果 |
|---|---|
| `Use(op)` / `CopyForDeref(p)` | `read` operand；常量取 `try_to_scalar_int` → `Const`，失败 → unknown + `unresolved_local` |
| `Ref(_, _, p)` / `RawPtr(_, p)` | `{ Place(p) }`（别名语义，与 contract analysis 一致） |
| `BinaryOp(op, a, b)` | `op` ∈ {Add,Sub,Mul,Div,Rem,BitAnd,BitOr,BitXor}（含 *Unchecked/*WithOverflow 变体归并）→ 候选**笛卡尔积**两两 `mk_binary`（化简+深度 cap），总数超 `MAX_CANDIDATES` → unknown + `widened`；其余 op（比较、Shl/Shr、Offset 等）→ unknown + `unsupported_assign` |
| `CheckedBinaryOp(op, a, b)` | 写两个 key：`dst.0 → Binary(op,…)`（同上），`dst.1` 不建 key |
| `UnaryOp(Neg, x)` | 合成 `Sub(Const 0, x)`；`Not` → unknown |
| `Cast` | 数值/指针转换：透传 operand 值；`Transmute` → unknown |
| `Aggregate`（Tuple/Adt） | 逐操作数写字段 key `dst.i`（enum 带 `Downcast` 投影）；**数组/闭包等 → dst 整体 unknown + `unsupported_assign`** |
| `Len(p)` | `{ Len(Place(p)) }` |
| `NullOp::SizeOf/AlignOf` | `{ SizeOf(ty) }` / `{ AlignOf(ty) }`（ty 经当前泛型实例化） |
| `Discriminant` / 其他 | unknown + `unsupported_assign` |

`StorageDead(l)`：删除 local == l 的所有 key（新生命周期重新跟踪）。
`Deinit` / `SetDiscriminant`：按"部分写"规则把目标置 unknown。

### Call terminator

1. `func` 解析为 `FnDef(callee, args)`（含 `rapx_ge_99` 的 `skip_binder`）；否
   则 `indirect_call=true`，destination 置 unknown，跳到第 3 步（保守 kill
   仍然执行，回放无 facts 可放）。
2. 以 caller 泛型实例化 callee_args，经 `FnValueQuery::query_summary(callee,
   callee_args)` 取 callee summary；flags 向上冒泡。
3. **保守别名 kill**：store 中所有含 Deref 的 key 置 unknown（callee 可能透
   过指针实参写了未跟踪的内存），置 `unsupported_assign`。
4. **回放 callee facts**（kill 之后执行，回放目标恢复精度），对每条
   `(factPlace, exprs)`（先以 callee_args 实例化 expr 内类型，`inst_expr`，
   约 15 行薄封装，从 contract analysis 同款逻辑复制）：
   - **ret fact**（factPlace.local == 0）：值经 `subst_actuals` 实参替换后，
     写入 destination 与 retProj 复合的 place（`dest=_5`、retProj=`_0.1` →
     写 `_5.1`，走标准 `write` 规则）；
   - **arg-write fact**（factPlace.local == i ≥ 1，投影含 Deref）：先替换
     **place 本身**——第 i 个实参须为 `Place(q)`（否则丢弃该 fact +
     `unresolved_local`），目标为 `q ++ factPlace.projection`（投影链 cap
     `MAX_PROJ_LEN`）；值经 `subst_actuals` 替换后，对目标走标准 `write`
     规则。由此跨过程参数写自然传播：`f(p){ g(p) }`、`g` 写 `*p` ⇒ f 的
     summary 带上同一 fact。

**实参替换 `subst_actuals`**（本模块自己实现，不能复用 contract analysis 的
`instantiate_expr_args`——后者只支持 Place/Const 替换）：

- 对 callee expr 中每个叶子 `Place(p)`（`i = p.local`）：`i == 0` 不应出现
  （提取时已保证，防御性丢弃）；`i ≤ actuals.len()` → 用第 `i-1` 个实参的
  `PlaceExprs` 替换；`i > actuals.len()` → 原样保留（已是 caller local）。
- 实参为多候选时做**笛卡尔积**（cap `MAX_CANDIDATES`，溢出 → unknown +
  `widened`）；实参 `unknown` → 结果 unknown。
- 叶子带投影：实参候选为 `Place(q)` → 链投影（cap `MAX_PROJ_LEN`）；为
  `Const` 且投影空 → `Const`；为算术树且投影空 → 整树替换；否则该候选丢弃。

### 其他 terminator

`SwitchInt`/`Assert`/`Goto` 等无效果（路径不敏感，条件不记录）。`InlineAsm`
→ 所有 output place 置 unknown + `unsupported_assign`。`Drop` 无效果（限制见
文末）。

### 提取 summary

fixpoint 后用 results cursor 逐个 seek 到 `Return` terminator 所在 block 的末
尾，从 store 收集两类 key，跨 block 并集（按 place 去重，exprs 取并）：

- **ret facts**：local == 0 的 key（`_0` 整体或 `_0` 的投影）；
- **arg-write facts**：local ∈ 1..=arg_count、投影**含 Deref** 的 key（即透过
  参数写入的 caller 可见内存）。by-value 参数自身的重赋值（无 Deref 的 key）
  对 caller 不可见，**不提取**。

然后应用**生存规则**：候选 expr 中每个叶子的 local 必须 ∈ 1..=arg_count
（签名视图：只有参数入口值可出现在报告里），出现 local == 0 或 >
arg_count 的叶子 → 丢弃该候选并置 `unresolved_local`；arg-write fact 的候
选若恰为 `Place(factPlace)`（原地 identity，无信息）→ 丢弃该候选。候选清
空且非 unknown 的 fact 删除。返回类型为 unit 且无 arg-write facts 的函数产
出空 summary（analyzer 层跳过报告）。

## 跨过程查询（query.rs）

复刻 `ContractQuery` 结构（cache + in_progress + hit_in_progress + depth）：

```rust
pub(crate) struct FnValueQuery<'tcx> { … }

pub(crate) fn query_summary(
    &self,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> Rc<FnValueSummary<'tcx>>
```

- 缓存 key `(DefId, GenericArgsRef)`，按实例缓存；入口传 identity args。
- **无 MIR**（extern 等）→ 返回 `facts = [(_0, unknown)]`、
  `flags.unresolved_local = true` 的 summary（call 处自然传播为 destination
  unknown；callee 可能存在的参数写由 call 处的保守 deref kill 覆盖）。
- **递归**：初始插入空 summary（无 facts）；环上读到 in-progress 条目时返回当
  前近似并置 `hit_in_progress`；外层 Kleene 迭代至语义不动点（比较 facts 的
  集合语义 + flags，按 Debug 串排序去重，同 contract analysis 的
  `semantically_same`）；命中过环的结果置 `flags.recursion`。
  例：`f(x) = if c { f(x-1)+1 } else { 0 }` 的候选逐轮 `{0}→{0,1}→{0,1,2}…`，
  到 `MAX_CANDIDATES` 塌缩 unknown——终止且结果 sound。
- `MAX_QUERY_DEPTH = 32`（复用 contract analysis 的常量）：超限返回
  `facts=[(_0, unknown)]` + `recursion=true`。
- 无 JSON 叶子来源（std 无返回值/写效应标注）：std 函数有 MIR 就分析，没有
  按"无 MIR"处理。

## Analyzer 与报告（mod.rs）

`FnValueAnalyzer<'tcx>` 实现 `Analysis::run`：

- 枚举 public API（`DefKind::Fn|AssocFn` + `is_def_id_public` + glob 过滤，
  按 def_path_str 排序，逻辑与 `ApiContractsAnalyzer::public_apis` 相同）；
- 跳过无 facts 且 flags 全 false 的 API；
- 文本报告（无 `--dump` 时输出到 stdout）：fact 排序——ret facts（local 0）
  在前，arg-write facts 按 local 序号在后；同 place 多候选用 ` | ` 连接；
  `unknown` 置位的 fact 追加 `unknown (widened)` 标记：

```
Function Value Report:
API: make_pair:
  ret.0 = x
  ret.1 = Add(y, 1)
API: choose:
  ret = x | y
API: set_field:
  a.0 = 1
API: inc:
  *p = Add(*p, 1)
API: accum:
  incomplete: Incompleteness { widened: true, .. }
  ret = 0 | 1 | unknown (widened)
```

  渲染：本模块自带 `render_place` / `render_expr`（约 40 行，不复用
  contract.rs 的渲染——首投影 Deref 省略规则不能影响 contract 输出）。参数
  名经 `helpers::name::parse_signature`。**Deref 省略规则**：参数 place 的首
  个投影为 Deref 且其后还有投影时，省略该 Deref（`(*a).0` → `a.0`，贴合源
  码语法）；Deref 为首投影且无后续投影时保留（`(*p)` → `*p`）。

- JSON（`--dump`）：结构对齐 contract 报告：

```json
{ "apis": [ { "api": "…", "flags": {…},
  "facts": [ { "place": "ret.0", "exprs": ["x"], "unknown": false },
             { "place": "a.0",  "exprs": ["1"], "unknown": false } ] } ] }
```

## CLI

`cli/analyze.rs` 的 `AnalysisKind` 新增：

```rust
/// infer caller-visible value expressions (return value and writes through
/// reference/pointer parameters) for each public API
#[clap(name = "fnvalue")]
FnValue {
    /// glob pattern to filter API function names (e.g. "my_crate::*")
    #[arg(long)]
    glob: Option<String>,
    /// dump the report as JSON. default PATH = `./fn_values.json`.
    #[arg(long, default_missing_value = "./fn_values.json", value_name = "PATH")]
    dump: Option<PathBuf>,
},
```

`lib.rs` 增加对应 match 分支构造 `FnValueAnalyzer::new(tcx, glob, dump)`。

## 测试

新 fixture `rapx/tests/analyze/fn_value_simple/`（Cargo 项目，布局对齐
`contract_simple`），`src/lib.rs` 覆盖：

1. 标量算术：`f(x) { x + 1 }` → `ret = Add(x, 1)`；
2. 常量返回：`f() { 42 }` → `ret = 42`；
3. 多路径：`if c { x } else { y }` → `ret = x | y`（两候选）；
4. 聚合返回：`-> (u32, u32)` → `ret.0 = …`、`ret.1 = …`；
5. 引用透传：`f(p: *mut u8) -> *mut u8 { p }` → `ret = p`；
6. 跨过程内联：`fn w(x) { helper(x) }`、`helper(x) { x * 2 }` → `ret = Mul(x, 2)`；
7. **参数写**：`f(a: &mut S) { a.f = 1 }` → `a.f = 1`；
8. **参数读改写**：`inc(p: &mut u32) { *p = *p + 1 }` → `*p = Add(*p, 1)`；
9. **参数写跨过程传播**：`f(p) { g(p) }`、`g(p) { *p = 1 }` → f 报告 `*p = 1`；
10. **写字段后指针不变**：`f(a: &mut S) -> &mut S { a.f = 1; a }` →
    `ret = a` 且 `a.f = 1`（部分写的 Deref 规则：base 指针值不被误杀）；
10. 递归：`f(x) = if x==0 {0} else {f(x-1)+1}` → unknown + `recursion`/`widened`；
11. 循环累加器 → unknown + `widened`；
12. 不支持的 op（`<<`）→ unknown + `unsupported_assign`；
13. 泛型 identity：`fn id<T>(x: T) -> T { x }` → `ret = x`。

`tests/suites/analyze.rs` 新增：`fn_value_simple`（文本断言，复用
`contract_block` 同款 block 提取 helper）、`fn_value_glob_filter`、
`fn_value_dump_json`（断言 JSON 落盘且 stdout 无报告）。命令常量
`CMD_ANALYZE_FNVALUE{,_GLOB,_DUMP}` 对齐现有命名。

## 已知限制（non-goals）

- **循环携带值**（累加器、归纳变量）必然塌缩 unknown——候选表达式域的固有
  局限；如需 `ret = n` 级别精度须引入区间分析/归纳变量识别，后续扩展。
- **路径不敏感**：不记录分支条件，多路径候选为 may 并集。
- **数组元素**：`Index` 投影不支持，数组 Aggregate 与索引读写 → unknown。
- **堆内容**：`ret`/参数指向的缓冲区内容不建模；`Ref` 只记别名（`Place(p)`）。
- **Call 处未跟踪的副作用**：callee summary 未覆盖的内存（如 callee 经全局
  状态、raw pointer 别名写的内存）由保守 deref kill 兜底——漏报不谎报；
  `Drop` 的 drop-glue 写忽略。
- by-value 参数的重新赋值不提取（caller 不可见）；如需调试信息可后续加
  `--include-internal` 开关。
- 指针写目标解析仅在 base 已跟踪为具体 Place 时精确，否则保守 kill。

## 工作量估计

新模块约 800–1000 行（dataflow 约 450、query 约 130、summary/mod 约 300），
外加约 40 行配套改动与测试 fixture。
