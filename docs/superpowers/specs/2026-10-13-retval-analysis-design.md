# Return Value Analysis（retval_analysis）设计

日期：2026-10-13
分支：contract-fuzz
状态：已批准（设计讨论于 2026-10-13 完成）

## 背景与目标

为每个函数推断**返回值是什么**：一个以其参数和常量表达的符号表达式。

> 对 `f(x) { x + 1 }`，建立关系 `ret = x + 1`。

目标精度：

- **field-sensitive**：返回 struct/tuple 时逐字段给出表达式（`ret.0 = x`、`ret.1 = Add(y, 1)`）；
- **跨过程**：call 处将被调函数的返回表达式内联实例化到调用点（实参代入形参）；
- **表达式复用 contract analysis 的基本数据结构**（`CNumExpr`），操作数含加减乘除
  （`NumericBinOp` 已含 Add/Sub/Mul/Div/Rem/BitAnd/BitOr/BitXor）、常量、参数 place。

产出供下游（fuzzing、contract 推断）消费：例如 `ret` 作为长度/指针时约束其取值来源。

非目标（已知限制，见文末）：

- 循环归纳变量求值（`for { s += 1 }; return s` 只能给 `unknown`）；
- 区间/路径条件（多条 return 路径只做 may 集合并集，不记录路径条件）；
- 数组元素（`Index` 投影不在表达式白名单内）。

## 总体结构

新模块 `rapx/src/analysis/retval_analysis/`，骨架对齐 `api_contracts`：

```
retval_analysis/
├── mod.rs       // RetvalAnalyzer：Analysis trait 实现、文本/JSON 报告
├── summary.rs   // RetvalSummary / PlaceExprs 数据类型 + 渲染
├── dataflow.rs  // 过程内前向符号执行
└── query.rs     // 跨过程记忆化查询（Kleene 迭代处理递归）
```

配套改动：

- `analysis/mod.rs`：`pub mod retval_analysis;`
- `cli/analyze.rs`：`AnalysisKind` 新增 `Retval { glob, dump }` 变体
  （`analyze retval [--glob PAT] [--dump PATH]`，dump 默认 `./retvals.json`）；
- `lib.rs`：注册 `RetvalAnalyzer`；
- `api_contracts/contract.rs`：`Incompleteness` 增加 `widened: bool` 字段；
  `render_place` 提升为 `pub(crate)`；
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

/// 函数返回值 summary：按返回 place 的投影逐条记录。
/// fact 的 place 约定 local == 0（_0 整体或 _0 的字段投影，如 _0.1）。
pub(crate) struct RetvalSummary<'tcx> {
    pub facts: Vec<(Place<'tcx>, PlaceExprs<'tcx>)>,
    pub flags: Incompleteness,   // 复用 api_contracts（新增 widened 字段后）
}
```

`Incompleteness` 各字段在 retval 语境的语义：

| 字段 | 含义 |
|---|---|
| `recursion` | 递归环上读到 in-progress 近似 / 超过 `MAX_QUERY_DEPTH` |
| `indirect_call` | 间接调用（fn 指针等），destination 置 unknown |
| `unresolved_local` | 候选含签名外 local 被丢弃 / 常量无法取 scalar / callee 无 MIR |
| `unsupported_assign` | 不支持的 rvalue、透过未知别名的解引用写等 |
| `widened`（新增） | 候选数/表达式深度超上限塌缩（典型：循环携带值） |

## 过程内分析：前向符号执行（dataflow.rs）

`rustc_mir_dataflow` 前向分析，`Direction = Forward`，domain：

```rust
pub(crate) struct RetvalDomain<'tcx> {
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

- **整体写**（`dst` 无投影）：删除 local == dst.local 的所有其他 key（被子字
  段读时可从新值前缀推导，见读规则 2），插入 `dst → E`。
- **部分写**（`dst` 有投影，如 `_2.1 = e`）：
  - 同 local 且为 `dst` **前缀**的 key（如 `_2` 整体）→ 置 unknown（整体值已
    过时；sticky，不删除——删除会导致读 `_2.0` 落到 identity 产生**错误候选**）；
  - 同 local 且**扩展** `dst` 的 key（如 `_2.1.x`）→ 删除（被新值涵盖）；
  - 插入 `dst → E`。
- **透过解引用写**（`dst` 投影含 Deref，如 `(*_2).0 = e`）：先对 base 前缀
  `_2` 求值——候选为 `Place(q)` 时把写目标解析为 `q.0` 递归 `write`（精确：
  `let p = &mut x.f; *p = 5` 可正确更新 `x.f`）；base unknown/非 Place 时保
  守地把 store 中**所有含 Deref 的 key** 置 unknown 并置
  `flags.unsupported_assign`（不能产生错误候选，只能丢精度）。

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
   则 `indirect_call=true`，destination 置 unknown，返回。
2. 以 caller 泛型实例化 callee_args，经 `RetvalQuery::query_summary(callee,
   callee_args)` 取 callee summary；flags 向上冒泡。
3. callee 每条 fact `(retProj, exprs)`：先以 callee_args 实例化 expr 内的类型
   （`inst_expr`，约 15 行薄封装，从 contract analysis 同款逻辑复制），再做
   **实参替换**（见下），写入 destination 与 retProj 复合的 place
   （`dest=_5`、retProj=`_0.1` → 写 `_5.1`，走标准 `write` 规则）。
4. **保守别名规则**：任何 Call 后，store 中所有含 Deref 的 key 置 unknown
   （callee 可能透过指针实参写内存），置 `unsupported_assign`。

**实参替换 `subst_actuals`**（retval 自己实现，不能复用 contract analysis 的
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

fixpoint 后用 results cursor 逐个 seek 到 `Return` terminator 所在 block 的
末尾，收集 local == 0 的所有 key，跨 block 并集（去重）。然后应用**生存规则**
（与 contract analysis 一致）：候选 expr 中任何叶子 `p.local > arg_count`
（签名外 local）或 `p.local == 0`（自引用）→ 丢弃该候选并置
`unresolved_local`。候选清空且非 unknown 的 fact 删除。返回类型为 unit 的函
数不产生 summary（analyzer 层直接跳过）。

## 跨过程查询（query.rs）

复刻 `ContractQuery` 结构（cache + in_progress + hit_in_progress + depth）：

```rust
pub(crate) struct RetvalQuery<'tcx> { … }

pub(crate) fn query_summary(
    &self,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> Rc<RetvalSummary<'tcx>>
```

- 缓存 key `(DefId, GenericArgsRef)`，按实例缓存；入口传 identity args。
- **无 MIR**（extern 等）→ 返回 `facts = [(_0, unknown)]`、
  `flags.unresolved_local = true` 的 summary（call 处自然传播为 destination
  unknown）。
- **递归**：初始插入空 summary（无 facts）；环上读到 in-progress 条目时返回当
  前近似并置 `hit_in_progress`；外层 Kleene 迭代至语义不动点（比较 facts 的
  集合语义 + flags，按 Debug 串排序去重，同 contract analysis 的
  `semantically_same`）；命中过环的结果置 `flags.recursion`。
  例：`f(x) = if c { f(x-1)+1 } else { 0 }` 的候选逐轮 `{0}→{0,1}→{0,1,2}…`，
  到 `MAX_CANDIDATES` 塌缩 unknown——终止且结果 sound。
- `MAX_QUERY_DEPTH = 32`（复用 contract analysis 的常量）：超限返回
  `facts=[(_0, unknown)]` + `recursion=true`。
- 无 JSON 叶子来源（std 无返回值标注）：std 函数有 MIR 就分析，没有按"无
  MIR"处理。

## Analyzer 与报告（mod.rs）

`RetvalAnalyzer<'tcx>` 实现 `Analysis::run`：

- 枚举 public API（`DefKind::Fn|AssocFn` + `is_def_id_public` + glob 过滤，
  按 def_path_str 排序，逻辑与 `ApiContractsAnalyzer::public_apis` 相同）；
- 跳过返回类型为 unit 的 API；跳过无 facts 且 flags 全 false 的 API；
- 文本报告（无 `--dump` 时输出到 stdout）：

```
Return Value Report:
API: make_pair:
  ret.0 = x
  ret.1 = Add(y, 1)
API: choose:
  ret = x | y
API: accum:
  incomplete: Incompleteness { widened: true, .. }
  ret = 0 | 1 | unknown (widened)
```

  渲染复用 `render_expr` / `render_place`（后者需提升为 `pub(crate)`），参数
  名经 `helpers::name::parse_signature`；多候选用 ` | ` 连接；`unknown` 候选
  追加 `unknown (widened)` 标记。

- JSON（`--dump`）：结构对齐 contract 报告：

```json
{ "apis": [ { "api": "…", "flags": {…},
  "returns": [ { "place": "ret.0", "exprs": ["x"], "unknown": false } ] } ] }
```

## CLI

`cli/analyze.rs` 的 `AnalysisKind` 新增：

```rust
/// infer return-value expressions for each public API
Retval {
    /// glob pattern to filter API function names (e.g. "my_crate::*")
    #[arg(long)]
    glob: Option<String>,
    /// dump the report as JSON. default PATH = `./retvals.json`.
    #[arg(long, default_missing_value = "./retvals.json", value_name = "PATH")]
    dump: Option<PathBuf>,
},
```

`lib.rs` 增加对应 match 分支构造 `RetvalAnalyzer::new(tcx, glob, dump)`。

## 测试

新 fixture `rapx/tests/analyze/retval_simple/`（Cargo 项目，布局对齐
`contract_simple`），`src/lib.rs` 覆盖：

1. 标量算术：`f(x) { x + 1 }` → `ret = Add(x, 1)`；
2. 常量返回：`f() { 42 }` → `ret = 42`；
3. 多路径：`if c { x } else { y }` → `ret = x | y`（两候选）；
4. 聚合返回：`-> (u32, u32)` → `ret.0 = …`、`ret.1 = …`；
5. 引用/解引用：`f(p: *mut u8) -> *mut u8 { p }` → `ret = p`；
6. 跨过程内联：`fn w(x) { helper(x) }`、`helper(x) { x * 2 }` → `ret = Mul(x, 2)`；
7. 递归：`f(x) = if x==0 {0} else {f(x-1)+1}` → unknown + `recursion`/`widened`；
8. 循环累加器 → unknown + `widened`；
9. 不支持的 op（`<<`）→ unknown + `unsupported_assign`；
10. 泛型 identity：`fn id<T>(x: T) -> T { x }` → `ret = x`。

`tests/suites/analyze.rs` 新增：`retval_simple`（文本断言，复用
`contract_block` 同款 block 提取 helper）、`retval_glob_filter`、
`retval_dump_json`（断言 JSON 落盘且 stdout 无报告）。命令常量
`CMD_ANALYZE_RETVAL{,_GLOB,_DUMP}` 对齐现有命名。

## 已知限制（non-goals）

- **循环携带值**（累加器、归纳变量）必然塌缩 unknown——候选表达式域的固有
  局限；如需 `ret = n` 级别精度须引入区间分析/归纳变量识别，后续扩展。
- **路径不敏感**：不记录分支条件，多路径候选为 may 并集。
- **数组元素**：`Index` 投影不支持，数组 Aggregate 与索引读写 → unknown。
- **堆内容**：`ret` 指向的缓冲区内容不建模；`Ref` 只记别名（`Place(p)`）。
- **Call 的副作用粗粒度**：任何 call 使所有含 Deref 的 store key 失效（未建
  模 callee 的写效应集）；`Drop` 的 drop-glue 写忽略。
- 指针写目标解析仅在 base 已跟踪为具体 Place 时精确，否则保守 kill。

## 工作量估计

新模块约 700–900 行（dataflow 约 400、query 约 130、summary/mod 约 250），
外加约 40 行配套改动与测试 fixture。
