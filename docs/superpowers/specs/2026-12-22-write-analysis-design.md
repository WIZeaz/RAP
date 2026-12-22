# WriteAnalysis 首版设计

2026-12-22 · `contract-fuzz` · 实现前设计

WriteAnalysis 在 Rust MIR 上计算一个函数实例可能通过输入引用写入的外部内存位置。它供 API 依赖分析和 Testgen 查询，独立于 `analysis/mutation`，不依赖其数据流、摘要或标准库模型。

## 结果的含义

| 已确定的选择 | 首版行为 |
|---|---|
| 可见性 | 只报告输入引用可达的外部写入，包括按值参数中携带的引用所指向的内存。排除局部对象、按值取得所有权的对象自身、全局变量及返回槽。 |
| 写入粒度 | 父路径与子路径同时保留。分别写过所有子字段也不推导出整体写入。 |
| 内部可变性 | 暂不建模 `Cell`、`RefCell`、`UnsafeCell`、原子类型和锁等标准库内部可变性操作。 |
| 引用重绑定 | 支持过程内重绑定。跨过程传递写集合和返回引用来源，不传递写入引用槽的新绑定。 |
| 覆盖缺口 | 保留已发现的写和缺口原因。未知调用不凭 `&mut` 签名补写。 |
| 查询粒度 | 按需查询函数实例，缓存键包含 `DefId` 和 `GenericArgsRef`。 |
| 路径表示 | 摘要保留完整的抽象 `AccessPath`。按需导出多级字段链，所有下标统一为 `IndexAny`。 |

写集合表示可达 MIR 上的候选写入，无顺序、次数或必写含义。写后恢复原值仍算写。空集合表示没有发现符合范围的写，既不能证明函数纯净，也不能排除未建模的效果。

## 模块与查询接口

建议新增 `rapx/src/analysis/write/`。由 `mod.rs` 暴露查询，`path.rs` 负责路径与可见性，`dataflow.rs` 负责单函数前向分析，`summary.rs` 定义摘要和缺口，`query.rs` 管理实例、缓存和递归，`models.rs` 仅维护首版需要的容器操作。

以下类型展示接口约定。MIR `_0` 为返回槽，`_1` 为第一个参数。

```rust
struct AccessPath {
    local: Local,
    projection: Vec<Projection>,
}

enum Projection {
    Deref,
    Field(FieldIdx),
    Downcast(VariantIdx),
    IndexAny,
}

type PathSet = FxHashSet<AccessPath>;
type QueryKey<'tcx> = (DefId, GenericArgsRef<'tcx>);

struct WriteSummary {
    writes: PathSet,
    ret_refs: FxHashMap<AccessPath, Targets>,
    gaps: WriteGaps,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct WriteGaps {
    unknown_callee: bool,
    indirect_call: bool,
    raw_pointer: bool,
    interior_mutability: bool,
    unresolved_ref: bool,
    cross_call_rebinding: bool,
    truncated: bool,
}

impl WriteSummary {
    fn is_partial(&self) -> bool {
        self.gaps != WriteGaps::default()
    }
}

struct Targets {
    known: PathSet,
    unknown: bool,
}
```

- `query_writes(def_id, generic_args)` 返回可复用的实例摘要。批量模式对所有目标 API 使用同一查询服务。
- `writes()` 提供完整路径。调用点代入、重叠判断和整体替换判断均使用此视图。
- `written_fields()` 按需提取根参数和有序的 `FieldIdx` 链。此视图会丢掉解引用层级、下标及枚举变体。空字段链不能单独证明发生了整体替换。
- `ret_refs` 用返回槽中存放引用的位置作键。例如直接返回引用使用 `_0`，返回 `Option<&mut T>` 时可以使用 `(_0 as Some).0`。值记录该引用指向的输入路径。
- `gaps` 的各字段默认均为 `false`。发现缺口时将对应字段置为 `true`。分支汇合和跨过程传播共用 `WriteGaps::merge`，逐字段执行 `|=`，返回是否有字段发生变化。`is_partial()` 由这些标记推导。

## 过程内前向分析

使用 `rustc_mir_dataflow` 做流敏感、路径不敏感的前向分析。区分不可达的底状态和可达的入口空映射。可达状态包含稀疏 `RefMap`、累积写集合和 `WriteGaps`。普通数值及表达式无需入表。

### 引用来源与 Identity Mapping

对已解析的引用槽 `P`，用其默认目标 `*P` 作 `RefMap` 的键，值为 `Targets`。例如 `r = &mut x` 建立 `RefMap[*r] = {x}`。解析 `*r` 时目标已经包含本次解引用的效果，不再给 `x` 追加一次 `Deref`。

1. 有显式映射时读取该映射，包括显式的未知状态。
2. 未命中且该槽仍携带函数入口的输入引用时，默认目标是 `{*P}`。参数内嵌的引用字段按需解析，入口无需递归展开 ADT。
3. 临时引用、失效槽或来源未知的引用不能自动恢复为入口值。覆盖含引用的聚合体时，清理其下的旧映射，无法重建的槽或前缀显式标为未知。指向局部对象的已知引用仍可跟踪，在输出时过滤。

从左到右解析路径，遇到 `Deref` 查询当前每个候选位置的目标，遇到字段或变体追加投影。一次解引用只查一次表，避免把已经解析的旧目标再按当前绑定重写。

例如 `p: &mut &mut S` 是 `_1`，`q: &mut S` 是 `_2`，`x` 是字段 0。

| 操作 | 状态变化 |
|---|---|
| 入口 | `RefMap` 为空。通过 `_1` 找到的槽是 `(*_1)`。 |
| `*p = q` | 写入 `(*_1)`，设置 `RefMap[**_1] = {(*_2)}`。 |
| `(**p).x = 1` | 第一次解引用得到 `(*_1)`，第二次查表得到 `(*_2)`，写入 `(*_2).0`。 |

若只在一条分支上执行 `*p = q`，汇合后 `RefMap[**_1]` 应为 `{(**_1), (*_2)}`。Join 要先按各自分支的默认规则读取两侧，再合并已知目标并对 `unknown` 取逻辑或。不可达分支不贡献默认值。

### 赋值和写集合

1. 在赋值前的状态中同时解析左值和右值引用来源。处理借用、再借用、引用的 Copy/Move、`CopyForDeref`、引用间的数组到切片转换，以及聚合体中引用字段的构造与复制。
2. 对解析后的目标判断是否经过入口参数中的 Rust 引用。函数内部对按值参数重新借用，例如 `let r = &mut owned`，不会使其自身变成外部目标。按值传入的 `Wrapper { slot: &mut S }` 则可以通过 `slot` 修改外部对象。
3. 将可见的左值原路径加入写集合。即使右值是聚合体，也保留整体赋值这一事实。后续覆盖或 `StorageDead` 只影响引用状态，不撤销写记录。
4. 对唯一且确定的引用槽强更新。多个候选、带 `IndexAny` 或可能指代多个实际位置的槽弱更新。覆盖父对象时同步处理内部引用槽，避免沿用旧绑定。

写集合取所有可达写入点的并集，包括无正常返回的路径。返回引用来源仅合并正常 `Return` 状态。两个集合分别提取。

## 过程间分析

按需发现根查询可达的实例。实例化调用点泛型实参后解析具体实现，函数内一次求整个 CFG 的不动点。按调用图强连通分量自底向上处理，递归分量内当摘要增长时重排依赖它的调用者，稳定后再发布缓存。

同一 `QueryKey` 的缓存复用限定在兼容的 `TypingEnv` 中。含根调用者类型参数的投影在其有效环境里归一化。实现可按环境分区缓存，避免不同环境串用结果。路径长度、候选数量和持续产生新实例的递归需要有限上界，超过时保留已知事实并标记缺口。具体数值留给基准测试确定。

### 调用点代入

1. 从调用前状态读取实参。将 callee 路径的形参根替换为实参 Place，逐段解析剩余投影。若实参为 `&mut s.inner`，callee 写 `(*_1).0`，则得到调用者的 `s.inner.0`。代入后重新检查外部可见性。
2. 合并 callee 写入和缺口。返回引用目标只在正常返回边绑定到 destination。若 destination 自身位于外部内存，单独记录正常返回时对该位置的写入。
3. 若 callee 可能覆盖调用者的引用槽，保留槽写入，标记跨过程重绑定缺口，并让受影响的绑定失效。首版不导出 `ref_updates`。不能用缺省映射恢复旧来源，也不能从实参顺序猜测新来源。
4. 对无法解析的调用保留独立已知写，标记原因，未知的返回引用及可能受影响的引用槽进入未知状态。仅传入 `&mut` 不产生已知写。若另有分支提供已知来源，继续保留该候选。

例如 `redirect(w, q)` 在内部执行 `w.slot = q`。调用者随后执行 `w.slot.y = 5` 时，首版能报告 `w.slot` 被写，并标记跨过程重绑定。它无法仅从槽写入推导出 `q.y`，也不能把后一次写归到旧的 `w.slot.y`。相同赋值直接写在调用者中时，过程内映射可以得到 `q.y`。

### 数组、切片与 Vec

- `Index` 和 `ConstantIndex` 统一成 `IndexAny`，后续字段继续保留。`Subslice` 和范围索引保留同一容器视图，忽略范围，不额外增加元素层级。
- 对标准库 `Vec` 的整数 `IndexMut` 返回元素来源，对 `DerefMut` 和 `as_mut_slice` 返回原容器视图。切片 `get_mut(usize)` 的元素来源落在 `Some.0`。仅取得引用不计写入。
- `self.vec[i].x = 1` 的完整路径保留 `vec[*].x`，字段视图为 `vec.x`。按值取得所有权的 `Vec<S>` 上相同的元素写不会仅因产生了临时引用而被报告。
- 只对已确认的标准库实现应用这些规则。用户自定义的同名方法按普通调用处理。普通容器借用与标准库内部可变性分开处理。

## 首版验收用例

下表用参数名和字段名简写路径。测试应同时检查完整投影和缺口，不能仅比较展示字符串。

| 输入场景 | 预期结果 |
|---|---|
| 按值 `s: S` 后借用 `&mut s` 写 `x`，对照 `s: &mut S` 写 `x` | 前者无外部写，后者有 `s.x` |
| 按值 `w: Wrapper`，写 `w.count` 和 `w.slot.x`，其中 `slot: &mut S` | 只报告 `w.slot.x`，完整路径在 `slot` 之后解引用 |
| `*s = value` 后写 `s.x` | 同时保留 `*s` 和 `s.x` |
| 两个分支分别写 `s.x` 和 `s.y` | 两个字段，无父写 |
| `if c { w.slot = q }` 后写 `w.slot.x` | 槽写、原目标的 `x`、`q.x` 均保留 |
| `set(get(&mut s.inner))`，其中 `get` 返回 `x` 的引用 | 只写 `s.inner.x`，`get` 自身无写 |
| 只借用 `&mut v[i]`，对照写 `v[i].x` | 前者无写，后者保留 `[*].x` |
| 已知写后调用函数指针、FFI 或 `Cell::set` | 已知写保留，各自记录缺口 |
| 跨函数 `redirect` 后再次解引用 | 保留槽写和重绑定缺口，旧绑定失效 |
| 泛型函数的两种具体实现分别写不同字段 | 两个实例的摘要互不污染 |
| 相互递归的两个函数分别直接写不同字段 | 两个摘要均达到传递不动点，查询顺序不影响结果 |
