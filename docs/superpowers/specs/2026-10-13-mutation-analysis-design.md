# Field-Sensitive Mutation 分析（analysis/mutation）

日期：2026-10-13
分支：contract-fuzz
状态：已批准（设计讨论于 2026-10-11 ~ 2026-10-13 完成）

## 背景与目标

为 crate 中每个 public API 做 **field-sensitive 的 mutation 静态分析**：求出该 API 可能修改其
**输入参数的哪些 field**。下游是 fuzzing（contract-fuzz 分支：fuzzer 生成调用序列时据此构造
输入与调用后断言），同时作为独立分析产出文本/JSON 报告与 typed 结构化结果。

目标形态：

```rust
struct S { a: Cell<i32>, b: i32 }
impl S { fn foo(&self) { self.a.set(1); } }
// ⇒ foo -> { arg0.a }，并可进一步映射到类型层级 Self::a（S 的 field 0）
```

与 api_contracts 重构版（见 `2026-10-11-mir-dataflow-api-contracts-design.md`）的关系：
**架构同构但方向相反**——contracts 是 backward 求前提条件，本分析是 **forward** 求写入效果。
两者复用同一套签名视角 place 约定与 memoized query 骨架，数据类型互不依赖。

## 核心 API

```rust
fn query_mutations(
    &self,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> Rc<MutationSummary>
```

- 缓存 key `(DefId, GenericArgsRef<'tcx>)`（按实例缓存），结果中单态；入口传 identity substs。
- `RefCell<HashMap<...>>` + in-progress 标记，Kleene 迭代处理递归（同 contracts 的 query.rs 骨架）。

## 数据类型（`summary.rs`）

**Place 直接复用 `rustc_middle::mir::Place<'tcx>`**，约定 `Local(0)`=返回值、
`Local(n+1)`=第 n 个参数（同 contracts）。

```rust
/// 单个函数的 mutation 分析结果（memoize 与过程间传递的单位）
struct MutationSummary<'tcx> {
    /// 可能被写入的、以参数 local 为根的 place 集合。
    /// 例：Place(_1, [Deref, Field(0)]) = (*_1).0 → 渲染为 arg0.a
    writes: FxHashSet<Place<'tcx>>,
    flags: Incompleteness,
}

/// 覆盖度标注，非错误：writes 始终成立（may 分析的 sound 欠近似），flags 只说明存在已知缺口。
/// 不用 Result：flags 与 writes 需要 union 传播/Join（半格代数），Err 短路与该代数冲突。
struct Incompleteness {
    recursion: bool,         // 环上迭代/深度截断
    indirect_call: bool,     // 解析不出 callee 的间接调用
    unknown_callee: bool,    // 无 MIR 且未收录于手工表
    unresolved_place: bool,  // 写入/派生解析不到签名 place
    unsupported_rvalue: bool,
}
```

`is_complete()` 辅助方法：`flags.is_empty()` 时为 true，供 fuzzer 分级信任。

**过程内 domain**（forward dataflow state）：

```rust
struct MutationDomain<'tcx> {
    /// local → 它作为指针所指向的签名 place 集合（pointee 语义）。
    /// 只有指针值派生需要追踪：local 本身永不 alias 签名内存（move/copy 产生独立位置）。
    derivation: FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    writes: FxHashSet<Place<'tcx>>,   // 单调累积，只增不减
    flags: Incompleteness,
}
```

## 过程内数据流分析（`dataflow.rs`）

基于 `rustc_mir_dataflow` 框架，**方向 Forward**；`JoinSemiLattice` meet = 逐分量 union。

**入口播种**：ref/rawptr/`Box` 类型的参数 `Local(k)`：`derivation[k] = { Place(k, [Deref]) }`。

**投影规则**（解析任何 place 时统一适用）：

- 白名单 `Deref`/`Field`/`Downcast` 原样保留；
- **Index 族（`Index`/`ConstantIndex`/`Subslice`）→ 在该处截断投影链**，取前缀为结果
  （`self.buf[i] = x` ⇒ 报告 `arg0.buf`；容器 field 作为原子单位，其堆内容写入视为该 field 被修改）；
- 其他投影 → 解析失败（`unresolved_place`）；
- 代入/解析后投影链长度上限 **8**，超限丢弃 + `unresolved_place`（终止性保障）。

**Statement `Assign(P, rvalue)`**：

| 情形 | 动作 |
|---|---|
| `P` 投影以 **Deref 开头**（透过指针写） | 查 `derivation[P.local]`，对每个 pointee `Q` 记录 write `Q ++ P.proj[1..]`（截断规则适用）。结果根 local 不在参数范围或无 Deref → 不可观察，丢弃 |
| 其余（纯 local 写，含 `_0` 与 by-value 参数直写） | 不记录（报告仅参数 mutation）；更新派生表：kill `derivation[P.local]` 后按下表传播 |

**派生传播**（rvalue → `derivation[P.local]`）：

| rvalue | 规则 |
|---|---|
| `Ref` / `RawPtr` / `CopyForDeref`（`&S`） | 源 place 解析：`S` 已是签名根 → `{S}`；`S` 以 Deref 开头且根 local 有派生 → `derivation[root] ++ S.proj[1..]`；`S` 根 local 有派生但无 Deref（**容器规则**，如 `&mut refmut_guard`）→ 继承其派生；均否 → ∅ |
| `Use(Copy/Move S)` / `Cast`，操作数为 ref/ptr 类型 | `S` 解析到签名 place `Q` → `{Q ++ [Deref]}`（从签名 place 里 load 出的指针，指向 `*Q`）；`S` 根 local 有派生且投影非空（从容器 load 字段）→ 继承该派生 |
| 其他（常量、算术、Aggregate 等） | 不传播（∅） |

`StorageDead(local)`：kill 对应派生项。其他 statement/terminator：恒等。

**Terminator `Call`**：

1. `func` 解析出 `(callee, substs)`；解析不出（fn ptr/闭包/dyn）→ `indirect_call`，恒等；
2. `summary = query_mutations(callee, substs)`；
3. **写入代入**：对 `summary.writes` 中每个 `W`：根 local 为 `k≥1` 且投影以 Deref 开头 →
   将实际参数 k 的 operand place 解析为 caller 签名 place 集合 `A`（解析规则同上），
   记录 `a ++ W.proj[1..]`（**单遍完成**，避免逐参数顺序代入的捕获 bug）；`W` 根为 `_0`
   或无 Deref → callee 局部写，丢弃；
4. **返回派生**：仅当 callee 命中**手工表**且条目带 `ret_derives` 模板时，
   `derivation[destination.local] = ∪ resolve(模板)`；其余 call 的 destination 派生为空
   （v1 不做通用 ret 推导，见"明确排除"）；
5. `flags ∪= summary.flags`。

**提取**：`writes` 单调不减，取**所有 basic block 出口状态**的 writes 并集（覆盖 return 与
unwind 路径）作为 summary。

**终止性**：locals 有限 × 投影链上限 8 ⇒ place 宇宙有限；两分量均单调递增 ⇒ 升链必终止。

## 过程间查询、递归与 std 策略（`query.rs`）

```
query_mutations(def_id, generic_args):
    1. 缓存命中（含 in-progress 逼近值）→ 返回
    2. 命中手工表（def path 匹配）→ 模板用 generic_args 实例化 → 缓存返回
    3. MIR 可用 → 缓存插初值 ∅ + in-progress，Kleene 迭代 analyze_body 至不动点
       （读到 in-progress 项置环标志；非递归函数一轮结束）
    4. 都无（extern/intrinsic 未收录）→ 空集 + unknown_callee，缓存返回
```

- **表优先于 MIR**：收录函数行为确定（std 内部实现随版本变化，且底部常为 intrinsic）。
- **单态化发散兜底**：查询深度上限 **32**，超限直接返回空 writes 集 + `recursion` flag
  （欠近似方向，与 fuzzing 用途一致）。
- **std MIR 可用性**：rapx 已对全部受驱动编译加 `-Zalways-encode-mir`（`lib.rs`
  `RAPX_DEFAULT_ARGS`），本地 crate 与所有源码依赖 MIR 完整；rustup 预编译 std 只编码
  泛型/`#[inline]`/const fn 的 MIR，但本分析的关键 std 面（`Cell`/`RefCell`/`ptr::*`/
  `mem::*`/容器方法）几乎全是泛型 → 可用；剩余缺口由手工表与 `unknown_callee` flag 覆盖。

## 手工表（`table.rs`）

按 def path 字符串匹配（泛型参数不影响匹配），模板为"从 arg k 出发的投影序列"：

```rust
struct TableEntry {
    writes: &'static [PlaceTemplate],       // 如 [Deref] = *arg0；[Deref, Field(0)] = (*arg0).0
    ret_derives: &'static [PlaceTemplate],  // 仅内部可变性/索引访问器需要
}
```

初版收录（可增量补充）：

| 类别 | 条目 |
|---|---|
| 内部可变性写 | `Cell::{set, replace}` → w`{(*arg0).0}`；`Cell::swap`、`RefCell::swap` → w`{(*arg0).0, (*arg1).0}`；`RefCell::replace` → w`{(*arg0).0}` |
| 内部可变性访问器 | `UnsafeCell::get` → r`{*arg0}`；`Cell::as_ptr` → r`{(*arg0).0}`；`Cell::get_mut`、`RefCell::get_mut` → r`{*arg0}`；`RefCell::{borrow, borrow_mut}` → r`{(*arg0).0}`；`Ref::{deref, map}`、`RefMut::{deref, deref_mut, map}` → r`{*arg0}`；`Rc/Arc::{make_mut, get_mut}` → r`{*arg0}` |
| 裸写/交换原语 | `ptr::{write, write_volatile}` → w`{*arg0}`；`ptr::swap`、`mem::swap` → w`{*arg0, *arg1}`；`ptr::{copy, copy_nonoverlapping}` → w`{*arg1}`；`mem::replace` → w`{*arg0}` |
| 索引访问器（配合截断近似） | `IndexMut::index_mut`、`Index::index`、`[T]::{get_mut, get_unchecked_mut}`、`Vec::get_unchecked_mut` → r`{*arg0}` |
| 原子操作 | `Atomic*::{store, swap}` 及对应 `core::intrinsics::atomic_*` → w`{*arg0}` |

## 可观察性过滤与输出渲染（`mod.rs`）

**过滤**（提取时）：write place 保留 ⟺ 根 local ∈ `1..=arg_count` **且**投影含 ≥1 个 `Deref`
（透过指针的写入才 caller 可观察）。显示层去重：若 `*_1` 与 `(*_1).0` 同时存在，整体写吸收
字段写。

**两级渲染**：

| 层级 | 形式 | 实现 |
|---|---|---|
| 参数视角 | `arg0.a`、`self.a`、`*arg0`（整体写） | 根 local → 参数名（receiver 为 `self`）；Field → ADT field name / tuple 序号；Deref → `*` 前缀 |
| 类型视角 | `S::a` / `Self::a` | 从根 local 类型走 field 链：剥 Ref/RawPtr/Box → ADT field → 记录 `(AdtDefId, FieldIdx)` 序列；链遇 std 内部透明包裹（`UnsafeCell`）即止。复用 alias 模块的 `adt_from_ty` 自由函数；链式 walker 为本模块新写（`resolve_any_field_origin` 只支持特定形状，不通用） |

**JSON**（`--dump`，默认 `./api_mutations.json`）：

```json
{ "api": "my_crate::S::foo",
  "mutations": [ { "place": "arg0.a",
                   "fields": [{"ty": "my_crate::S", "field": "a", "index": 0}] } ],
  "flags": ["unknown_callee"] }
```

**CLI**：`AnalysisKind::Mutation { --glob, --dump }`，镜像现有 `Contract` 变体。

## 模块结构

`rapx/src/analysis/mutation/`：

| 文件 | 职责 |
|---|---|
| `mod.rs` | `MutationAnalyzer`（`Analysis` trait）、public API 枚举（glob 过滤）、报告渲染 + JSON dump |
| `summary.rs` | `MutationSummary` / `Incompleteness` / place 工具（解析、代入、截断、投影帽、可观察性过滤） |
| `dataflow.rs` | `rustc_mir_dataflow` forward `Analysis` 实现 |
| `query.rs` | memoized `query_mutations`、Kleene 迭代、深度帽 |
| `table.rs` | std 内部可变性/写入原语/索引访问器表 |

## 明确排除（YAGNI）

- **通用 ret-derivation 推导**（含"destination 派生自所有 ref/ptr 实参"的本地启发式）：
  内部可变性只覆盖表内 std 典型类型；表外模式（用户自定义 wrapper 返回内部指针等）漏报 + flag
- 返回值相关的一切输出（`_0` 构造写入、ret-arg alias 报告）
- store 进堆再 load 出来的二级指针 provenance（points-to 级别）
- Aggregate 派生传播（多字段容器）；`Or`/路径敏感（union join 的 may 分析）
- SCC 级显式不动点求解（Kleene 迭代 + 深度帽覆盖）

## 测试

快照测试 `rapx/tests/analyze/mutation_simple/`（伴随 `tests/suites/analyze.rs`）：

| 用例 | 预期 |
|---|---|
| `fn foo(&mut self) { self.a = 1 }` | `{arg0.a}` |
| `fn foo(&self) { self.a.set(1) }`（a: Cell） | `{arg0.a}`（表） |
| `*self.a.borrow_mut() = 1`（a: RefCell） | `{arg0.a}`（表 ret_derives 链） |
| `let q = &mut self.a; *q = 1` | `{arg0.a}`（reborrow 链） |
| `helper(&mut self.a)`，helper 写 `*arg0` | `{arg0.a}`（callee summary 代入） |
| `self.buf[i] = x`（buf: 数组/slice） | `{arg0.buf}`（截断） |
| `self.buf[i] = x`（buf: Vec，经表 index_mut） | `{arg0.buf}` |
| `self.buf[i][j] = x` | `{arg0.buf}`（外层截断） |
| `fn new() -> Self` 构造写 `_0` | 不报告 |
| `fn f(mut x: S) { x.a = 1 }`（by-value） | 不报告 |
| 直接递归 / `f<T>→f<Vec<T>>` 发散链 | 深度截断，空集 + `recursion` |
| 无 MIR 且未收录 callee | 空 + `unknown_callee` |
| 函数指针/dyn 调用 | `indirect_call` |
