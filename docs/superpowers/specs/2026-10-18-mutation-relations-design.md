# Field-Sensitive Mutation 分析的改变关系（Mutation Relations）

日期：2026-10-18
分支：mutation-relations（基于 contract-fuzz @ 2d91a94a）
状态：设计已确认

## 背景与目标

现有 `analysis/mutation` 只回答“哪些参数 place 可能被写”（`writes`），不回答“写成了什么”。
本设计在原模块内增加**函数退出终值关系**，并补上 ret 的 mutation 输出：

- 对每个被写的参数 place，给出函数返回时的终值表达式，例如
  `self.a = other.b`、`*p = *p + 1`、`self.a = *q | 7`。
- 对返回值，输出 `ret = expr`、`ret.a = expr`，以及返回指针的 pointee 关系
  `ret -> self.value`。
- 无法给出精确表达式时，输出 `Depend([place, ...])`，表示“值无法精确表达，
  但受这些入口 place 的数据依赖影响”。

表达式复用 contract analysis 的 `CNumExpr`，并扩展两个变体：`Depend` 与
`AddrOf`。表达式候选采用 may 集合语义（多路径/多写收敛为候选并集）。

既有的 `fn_value_analysis` 设计（2026-10-13）语义与本设计重合且未实现，**删除**，
由本设计取代。

## 决策摘要

| 决策 | 结论 |
|---|---|
| 关系语义 | 函数退出时的终值；RHS 中的 place 一律指入口值 |
| 表达式类型 | 共享 `CNumExpr` + `Depend(Vec<Place>)` + `AddrOf { place, kind }` |
| 表达式层位置 | mutation 模块内部，与 derivation/store 同一个 fixpoint |
| `writes` / `write_values` | summary 合并为 `values`；domain 不再单独维护 `writes`，写集合由 store 键推导 |
| ret | `values` 中 local==0 的键；单独输出为 `returns:` 段 |
| `ret_derives` | 保留（`*ret` 的 Deref 目标集），输出在 `returns` 段 |
| 影响集 | 仅数据依赖，不含控制依赖 |
| 非 SSA | 流敏感 kill+重新播种；新增 `rebound` 修复参数重赋值的目标解析 |
| Shl/Shr | 本次一并支持 |
| JSON 表达式 | 渲染为字符串 |
| 报告范围 | 所有 public API 都输出 ret 终值 |

## 表达式类型（`api_contracts/contract.rs`）

```rust
pub(crate) enum CNumExpr<'tcx> {
    Place(Place<'tcx>),
    Const(u128),
    SizeOf(Ty<'tcx>),
    AlignOf(Ty<'tcx>),
    Len(Box<CNumExpr<'tcx>>),
    Binary { op: NumericBinOp, lhs: Box<CNumExpr<'tcx>>, rhs: Box<CNumExpr<'tcx>> },
    /// 取地址：`&place` / `&mut place` / `&raw const|mut place`。
    AddrOf { place: Place<'tcx>, kind: AddrKind },
    /// 无法给出精确值表达式；列表是该值的数据依赖入口 place。
    /// 规范化：先用 FxHashSet 去重，再按 (local, 投影 Debug 串) 稳定排序；
    /// 空列表 = 完全未知。
    /// `Depend` 只在输出物化时由 `ValueSet.impact` 构造，不参与 dataflow
    /// 热路径。
    Depend(Vec<Place<'tcx>>),
}

pub(crate) enum AddrKind { Shared, Mut, RawConst, RawMut }
```

- `Place` 表示“place 处的值”；`AddrOf` 表示“place 的地址”。两者不可混用。
- `NumericBinOp` 增加 `Shl`、`Shr`（`verify/contract/types.rs`）。
- `Depend`/`AddrOf` 只由 mutation 模块构造；contract 分析永不产生。
- 所有现有 `match CNumExpr` 点补全，递归进入 `AddrOf.place` 与 `Depend` 的 places：
  `contract.rs::render_expr`、`dataflow.rs::{subst_expr_local, instantiate_expr_args,
  inst_expr, expr_mentions_local, expr_overlaps_place, visit_expr_places}`。
- `Depend` 仅允许出现在候选集合顶层；任何算术/投影运算遇到 `Depend` 操作数时
  直接归并为 `Depend(依赖并集)`，不构造嵌套 `Binary(Depend, ..)`。

## 值集合与 Summary（`mutation/summary.rs`）

```rust
pub(crate) struct ValueSet<'tcx> {
    /// 精确候选（may 集合），不含 Depend。
    pub exprs: FxHashSet<CNumExpr<'tcx>>,
    /// 数据依赖 place。
    pub impact: FxHashSet<Place<'tcx>>,
    /// sticky：候选数/表达式深度超限后丢弃精确候选，只保留 Depend。
    pub widened: bool,
}

pub(crate) struct MutationSummary<'tcx> {
    /// place -> 函数退出终值。键即“被写/被构造的 place”：
    /// - local ∈ 1..=arg_count 且投影含 Deref → 参数写（原 writes）
    /// - local == 0 → 返回值（ret 整体或 ret 字段）
    pub values: FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
    /// 返回值**解引用**（`*ret`：指针 deref 或类型的 `Deref` impl）可能
    /// 到达的签名 place。不是“返回值本身保存的地址”。
    pub ret_derives: FxHashSet<Place<'tcx>>,
    pub flags: Incompleteness,
}
```

`MutationSummary` 提供：

```rust
fn writes(&self) -> impl Iterator<Item = &Place<'tcx>>;      // local >= 1
fn ret_values(&self) -> impl Iterator<Item = (&Place<'tcx>, &ValueSet<'tcx>)>; // local == 0
```

`Incompleteness` 增加 `widened: bool`（参与 `or_assign` 与 JSON 序列化）。

### `ret_derives` 的语义

`ret_derives` 是**解引用目标集**，不是“返回值本身的地址”：

- 返回 `&mut T` / `*mut T` 时，`ret` 的值就是地址，`*ret` 是它指向的内存；
- 返回 guard（`Ref`/`RefMut`）时，`ret` 的值是结构体，`*ret` 是它的
  `Deref` impl 目标（如 `(*self).value`）；
- 返回普通结构体（无 Deref impl）时，`ret_derives` 为空。

call 处的写目标解析只对 Deref-leading place 使用该集合（`*ret`、`(*ret).field`），
因此“guard 的 ret 不是指针”不会造成错误归因；但输出 `ret -> P` 必须按
“`*ret` 可能为 P” 理解，而不是“ret 保存了指向 P 的地址”。

当前实现中 `ret_derives` 仅由手工表填充（内部可变性访问器、Rc/Arc、索引
访问器、Index/Deref trait fallback）。本设计新增：从 ret 值中的精确
`Place(q)`（指针型）与 `AddrOf(q)` 候选自动推导 `*ret` 目标。

### ValueSet 规则

- 底部 = 键缺失。合法存储值至少有一个候选或 `widened`。
- `ValueSet::unknown(deps)` = `{ exprs: {}, impact: deps, widened: true }`。
- `join`：`exprs` 并集、`impact` 并集、`widened` OR。
  - 若任一输入 `widened`：结果丢弃 `exprs`（sticky）。
  - 若 `exprs` 数量超过 `MAX_CANDIDATES = 4` 或任一表达式深度超过
    `MAX_EXPR_DEPTH = 8`：丢弃 `exprs`，把被丢弃候选的叶子 place 并入 `impact`，
    置 `widened = true`。
  - 一旦 `widened`，后续不再恢复精确候选（单调、防振荡）。
- 输出候选：`exprs`；若 `widened`、`exprs` 为空，或 `impact` 非空，再追加
  `CNumExpr::Depend(impact 哈希去重 + 稳定排序)`（精确候选与依赖集并存时两者都输出，
  保证依赖信息不被丢弃）。
- `is_precise()`（输出层吸收判定）= `!widened && !exprs.is_empty() && impact.is_empty()`。

### 叶子与依赖

```rust
fn leaves(expr: &CNumExpr) -> Vec<Place>;  // Place / AddrOf / Len / Binary 递归
fn deps(vs: &ValueSet) -> FxHashSet<Place>; // leaves(exprs) ∪ impact
```

`Const`、`SizeOf`、`AlignOf` 无 place 叶子。

## Domain 与非 SSA（`mutation/dataflow.rs`）

```rust
pub(crate) struct MutationDomain<'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,                // join 时构造 place，比较时忽略
    pub(crate) arg_count: usize,                 // 常量上下文，比较时忽略
    pub(crate) derivation: FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    pub(crate) store: FxHashMap<Place<'tcx>, ValueSet<'tcx>>,
    pub(crate) rebound: FxHashSet<Local>,        // 参数被重赋值（单调）
    pub(crate) is_bottom: bool,                  // lattice bottom 单位元标记
    pub(crate) flags: Incompleteness,
}
```

`is_bottom` 只用于 lattice bottom：数据流框架会把 `bottom_value` 并入每个 block，
若把 bottom 当作普通状态，每个汇合点都会注入参数的入口 identity。bottom 仅作为
join 单位元（`join(bottom, S) = S`）；入口 block 的状态显式置为非 bottom，它不参与
值/依赖累积，也不进入 summary。

### 写集合的来源

domain 不再维护独立的 `writes` 累加器。可观察写集合在提取时由各 block 末尾
`store` 键的并集推导（过滤签名根 + 含 Deref）：

- `store` 是流敏感的：同一 block 内 `self.a = 1; *self = other;` 会让子键
  `(*_1).a` 被父写覆盖。输出层本来就会用父事实吸收子事实；若父值不精确，
  其 `Depend` 已覆盖整个结构体范围，不会丢失调用方需要的信息。
- 原 `writes` 的“所有路径并集（含 unwind）”语义由“遍历所有 block 末尾”保持，
  而不是只看 Return 状态。
- `StorageDead` 只清理临时 local 的 store 键（见下），不会误删签名内存的值。

### 入口播种

`initialize_start_block`：对每个 `k ∈ 1..=arg_count`，若参数类型是指针型
（`is_ptr_like_ty`，含 Box/Unique/NonNull 包装链），设置
`derivation[k] = { Place(Local(k), [Deref]) }`。这是 spec 原有但代码遗漏的步骤，
用于条件重赋值时 join 出正确 may 别名。

### 重赋值（非 SSA）

MIR 不是 SSA，local（含参数 `_1`）可被多次赋值。处理分三层：

1. **普通 local / 临时变量**：整 local 写时先删除该 local 的所有 store/derivation
   条目，再插入新值。store 流敏感，最后一次写生效；分支汇合处 join。
2. **表达式捕获时替换**：读取立即用当前 store 值替换；表达式捕获后不再重新解析。
   因此 RHS 中的 place 叶子只允许签名根（参数、`*参数`），一律解释为**入口值**。
   临时 local 叶子在提取时丢弃。
3. **参数重赋值目标解析**：`resolve_place` 对 `local ∈ 1..=arg_count` 且
   `rebound` 含该 local 时，不再走“签名根 identity”，而是走 derivation 表
   （等价于原有 case 2/3）。整 local 赋值到参数时：
   - kill 旧 derivation；
   - `derive_from_rvalue` 成功 → 播种新集合；
   - 失败且参数类型指针型 → 播种空集合 marker（逃逸），后续写穿时置
     `unresolved_place`。
   - `rebound.insert(local)`；`_0` 不参与。
   `resolve_place` 对 `_0` 恒走签名根 identity。
4. `StorageDead(local)`：仅当 `local > arg_count`（临时 local）时清除其 store 键
   与 derivation；签名根 local 的键（如 `(*_1).a`，local 仍为 1）代表 caller
   内存，生命周期标记不影响；`rebound` 永不清除。

示例：

```rust
fn rebind(mut p: &mut u32, q: &mut u32) { p = q; *p = 1; }
// _1 = _2: derivation[_1] = {(*_2)}, rebound += _1
// (*_1) = 1: 解析为 (*_2) → mutates: *q = 1
```

条件重赋值 `if c { p = q }` 在 join 处得到 `{(*_1), (*_2)}`，写解析为两者（may）。

### Join

- `derivation`：逐 local 并集；空集合 marker 的语义保持现有 I2 规则。
- `rebound`：并集。
- `flags`：逐位 OR。
- `store`：对键并集逐键 join。单侧键必须用另一侧状态求值，不能简单取存在侧：

  ```
  对只在 A 侧存在的键 K：
    缺失侧的值 = read_direct(B.store, K)
  再与 A 侧值 join。
  ```

  `read_direct`：
  1. 同 local 最长前缀键存在 → 按后缀投影推导候选；
     - `Place(q)` → `Place(q ++ suffix)`（投影帽）；
     - `AddrOf{place:p}`、`Len`、`Binary` 且后缀为空 → 原样；
     - 其他带后缀 → `Depend(deps ∪ {K})`。
  2. 同 local 仅有更长键（整体不可表达）→ `Depend(这些键的 deps ∪ {K})`。
  3. 无同 local 键且 `K.local ∈ 1..=arg_count` → `{ Place(K) }`（入口值）。
  4. 否则（`local == 0` 或临时 local）→ 底部（取存在侧）。

  该规则保证“某分支没写但另一分支写了”时得到 `value | 入口值` 的正确 may 终值，
  同时避免父写 kill 子键后错误补 identity。

## 过程内 transfer

### 读（`read(state, place) -> Option<ValueSet>`）

1. store 精确命中 → 该值。
2. 无精确键时按同 local 最长前缀键投影（规则同 `read_direct`）。
3. 同 local 仅有更长键 → `Depend(这些键的 deps ∪ {place})`（有部分信息但整体不可表达）。
   例外：更长键的后缀含 `Deref` 时跳过（它描述指针的 pointee，不约束指针本身的值）。
4. 投影**不含 Deref** 且 `local ∈ 1..=arg_count` → identity `{ Place(place) }`。
5. 投影**含首个 Deref**：设 `base = place[..i]`、`rest = place[i+1..]`，
   `bv = read(base)`，对每个候选：
   - `Place(q)`（指针值）：其 pointee 内存是 `q ++ [Deref]`；
     目标 = `q ++ [Deref] ++ rest`，用 `read_direct` 读取。
   - `AddrOf { place: p }`：pointee 内存是 `p`；目标 = `p ++ rest`，用
     `read_direct` 读取。
   - `Depend(d)` → `Depend(d)`。
   - 其他（Const/Binary/Len…）→ `Depend(deps ∪ {base})`。
   - 递归深度上限 8；超限 → `Depend(deps)` + `widened`。
6. 临时 local 且无任何信息 → 底部（防御性）。

`read_direct` 不拆 Deref（避免 `(*_1)` 自递归），只做精确/前缀/签名根 identity。

### 写（store 更新）

`Assign(dst, rv)`：

```
value = eval(rv)
if dst.projection 以 Deref 开头:
    record_write(dst, value)      // 解析目标后逐 place 写 store
else:
    write_concrete(dst, value)    // local/字段写（含 _0、by-value 参数、临时 local）
    更新 derivation（kill + 重新播种）
    更新 rebound（dst.local 为参数时）
```

`write_concrete(place, value)`：

- `place.projection.is_empty()`：删除该 local 的所有 store 键，插入 `place -> value`。
- 否则对同 local 的既有键 K：
  - K 是 `place` 的严格前缀：
    - 后缀含 Deref → K 的指针/容器值不变，保留；
    - 后缀不含 Deref → K 的聚合值过时，置
      `ValueSet::unknown(deps(K) ∪ deps(value))`。
  - `place` 是 K 的严格前缀 → 删除 K（被新值涵盖）。
- 插入 `place -> value`。

`record_write(dst, value)`（保留现有投影白名单与三态解析）：

- `resolve_place` → `Places(ps)`：
  - `ps` 空 → `unresolved_place`（逃逸 marker）；
  - 每个 P：`write_concrete(P, value)`。
- `ContainerOf` / `Unknown`：维持现有行为（静默/保守）。

### rvalue 求值（`eval(rv) -> ValueSet`）

| rvalue | 结果 |
|---|---|
| `Use(op)` | `read(operand place)`；常量走 Const |
| `CopyForDeref(p)` | `read(p)` |
| `Ref(_, kind, p)` | place 先经 `resolve_place`（穿透 reborrow 临时变量）解析；每个签名 place 生成 `AddrOf`，失败时保留原 place，并携带被借用表达式的数据依赖（输出 `Depend` 候补）。pointee 为 unsized（slice/str/dyn）时不生成瘦 `AddrOf`，改用源引用的依赖集（`Depend`），因为胖指针还包含长度/vtable 元数据 |
| `RawPtr(RawPtrKind, p)` | 同上；kind 由 `Mut` -> RawMut、`Const`/`FakeForPtrMetadata` -> RawConst 映射 |
| `Cast(_, op, _)` | 数值/指针转换：透传 operand 值；其他 → `Depend(deps)` |
| `BinaryOp(op, a, b)` | Add/Sub/Mul/Div/Rem/BitAnd/BitOr/BitXor/Shl/Shr（`*Unchecked` 归并；`*WithOverflow` 写 `dst.0` 为结果、`dst.1` 为 `Depend(deps)`）→ 候选笛卡尔积 + 化简；比较/Offset → `Depend(deps)` + `unsupported_rvalue` |
| `UnaryOp::Neg(x)` | `Sub(Const(0), x)`；`Not` → `Depend(deps)` |
| `Len(p)` | 本工具链无 `Rvalue::Len`（`UnOp::PtrMetadata` 走不支持分支 → `Depend` + flag）；保留该规则供未来工具链 |
| `NullOp::SizeOf/AlignOf` | `SizeOf(ty)` / `AlignOf(ty)`（当前泛型实例化） |
| `Aggregate(Tuple/Adt)` | 逐操作数写 `dst.i`（enum 带 Downcast）；数组/闭包 → `Depend(deps)` + `unsupported_rvalue` |
| `Discriminant` / 其他 | `Depend(deps)` + `unsupported_rvalue` |

轻量化简（不改变语义）：双常量折叠（wrapping；除零不折叠）、
`Add(x,0)`/`Sub(x,0)`/`Mul(x,1)`/`Div(x,1)` → x、`Mul(0,_)`/`BitAnd(0,_)` →
`Const(0)`、`BitOr/BitXor(x,0)` → x。

运算遇到 `Depend` 操作数：结果 `Depend(双方 deps 并集)`。
候选数超 `MAX_CANDIDATES` 或深度超 `MAX_EXPR_DEPTH` → `widened`，`impact = deps`。

## Call terminator

设 callee summary 为 `S`，call 前快照实参 `read` 值 `actual_values[i]`（现有 pointee 目标
解析 `actuals[i]` 保留，用于写目标映射）。

1. `flags ∪= S.flags`。
2. **回放 values（取代原 `writes` 单遍代入）**：对 `S.values` 中每个 `(W, V)`：
   - `W.local == 0`：`value = subst(V)`；目标为
     `append_projection(destination, &W.projection)`（字段敏感的返回事实不能整体
     覆盖 destination），失败 → `unresolved_place`。
   - 否则：按现有单遍规则把 `W` 映射到 caller 目标 place 集合
     （`actuals[W.local-1]` 每项 `++ W.projection[1..]`）；`value = subst(V)`；
     对每个目标 `write_concrete`。目标为空/未知 → `unresolved_place`。
3. **`subst(V)`（实参替换）**：
   - `Place(p)`：取 `k = p.local`。`k ∈ 1..=args.len()` 时，对第 k 个实参的每个
     值候选：
     - `Place(q)` → `Place(q ++ p.projection)`（投影帽）；
     - `AddrOf{place:q}` → 投影为空时保留，否则 `Depend(deps)`；
     - `Const(n)` → 投影为空时 `Const(n)`，否则 `Depend`；
     - `Depend(d)` → `Depend(d)`；
     - `Binary/Len/...` → 投影为空时原样，否则 `Depend(deps)`。
     `k > args.len()`（caller local）→ 原样保留。
   - `AddrOf{place: p, kind}`：按写目标同样的解析取实参 place（不用值候选）。
     若 `p.projection` 以 Deref 开头，则对实参 place 做 `resolve_place` 得到签名
     place，构造 `AddrOf(签名 place, kind)`；否则 `AddrOf(实参 place ++ p.projection)`。
     无法解析 → `Depend(deps)`。
   - `Const/SizeOf/AlignOf/Len/Binary`：递归替换；Binary 做候选笛卡尔积（cap）。
   - `Depend(places)`：逐个按 place 替换，合并为 `Depend`。
   - 替换结果超 cap → `widened`。
4. **ret_derives**：代入 `S.ret_derives`（表模板 + callee 提取阶段的自动推导结果），
   每个模板 place 按实参替换并解析，加入 `derivation[destination.local]`。
   callee 的自动推导在提取阶段完成（见“提取”第 5 步），call 处不重复推导。
5. **保守失效**：若 `S.flags` 含 `unknown_callee | indirect_call | unresolved_place`
   **且**本次调用至少有一个指针型实参（间接调用不要求），则对 caller store 中所有
   投影含 Deref 的键置
   `ValueSet::unknown(deps(旧值) ∪ 实参 deps)`。表命中 callee 的 flags 恒空，
   不触发。该规则只改写 store 中的值，不新增事实键。
6. 间接调用：destination 置 `Depend(func operand deps ∪ 实参 deps)`（结果取决于选中
   哪个函数以及实参）；执行第 5 步；`indirect_call` flag。

## 提取（`run_body_dataflow`）

1. iteration 收敛后：
   - `observable_writes` = 所有 block 末尾 store 键的并集，过滤
     `local ∈ 1..=arg_count` 且投影含 Deref（覆盖 unwind 路径；call 效果已体现在
     后继 block 的状态中）。
   - `return_joined` = 所有 `TerminatorKind::Return` block 末尾状态的 join。
   - `defined_locals` = `return_joined.store` 中所有键的 local 集合。
2. 参数写事实：对 `observable_writes` 中每个 W：
   - 若 `W.local ∈ defined_locals`：`values[W] = sanitize(read_direct(return_joined, W))`
     （精确键/前缀推导/更长键/签名根 identity）。
   - 否则（只在非返回路径上写过）：`values[W] = ValueSet::unknown([])`。
3. ret 事实：`return_joined.store` 中 `local == 0` 的键：
   - 跳过 unit 返回类型；
   - 对每个 `(P, V)`，`values[P] = sanitize(V)`；
   - 整体 local 的 move/copy（如 `_0 = move x`）若源仅有字段事实，按字段复制到
     目标（`copy_field_facts`）；这是对聚合临时变量 lowering 的精确化，读规则 3
     仅在源无字段事实时回退为 `Depend`。该路径同样适用于 deref destination
     （如 `(*p) = move x`）；解析到空 `Places`（逃逸 marker）时置
     `unresolved_place`。
4. **生存规则** `sanitize(V)`：
   - 精确候选的 `leaves` 必须全部是签名根（`local ∈ 1..=arg_count`）；
     否则丢弃该候选，并把其后缀根 place 并入 `impact`；
   - `impact` 仅保留签名根 place；
   - 若丢弃过候选：`widened = true`；
   - 若最终 `exprs` 为空且 `impact` 为空且原值非空：置
     `ValueSet::unknown([])`（保证每个事实至少有一个候选）。
5. `ret_derives`：
   - 表/调用链传入的集合（summary 组装时由 query 层带入）；
   - 并入 `joined.derivation[Local::ZERO]`（call transfer 代入到返回值的 pointee），
     这是 guard wrapper 的 `returns: ret -> ...` 来源；
   - 对本函数 ret 事实中的精确候选 `Place(q)`（指针型）加入 `pointee(q)`；
     `AddrOf{place:q}` 加入 `q`；
   - 投影帽 `MAX_PROJ_LEN` 同样适用。

## 手工表（`mutation/table.rs`）

`PlaceTemplate` 增加 `ret` 字段（`ret=true` 时根为 `Local(0)`，忽略 `base`）：

```rust
pub(crate) struct PlaceTemplate { pub base: usize, pub ret: bool, pub deref: bool, pub value_chain: bool }

pub(crate) enum ValueTemplate {
    Arg(usize),              // Local(base+1) 的入口值
    Pointee(usize),          // *arg_base
    WrappedValue(usize),     // pointee 沿透明包装 value 链
    AddrOfWrappedValue(usize), // AddrOf(pointee + value 链)
    Depend(Vec<PlaceTemplate>),
}

pub(crate) struct TableEntry {
    pub writes: Vec<PlaceTemplate>,
    pub ret_derives: Vec<PlaceTemplate>,
    pub values: Vec<(PlaceTemplate, ValueTemplate)>,  // 新增
}
```

实例化：每个 `ValueTemplate` 转为 `ValueSet`。每个 `writes` 模板若没有显式 value，
产出 `Depend({target} ∪ 该条目模板涉及的参数 place)`。

首批新增关系（其余行保持“写集合不变、关系退化为 Depend”）：

| 条目 | 终值关系 |
|---|---|
| `Cell::{set, replace}` / `RefCell::replace` | `(*arg0).value = Arg(1)`；`replace` 的 `ret = WrappedValue(0)` |
| `Cell::swap` / `RefCell::swap` | `(*arg0).value = WrappedValue(1)`、`(*arg1).value = WrappedValue(0)` |
| `ptr::{write, write_volatile}` | `*arg0 = Arg(1)` |
| `ptr::swap` / `mem::swap` | `*arg0 = Pointee(1)`、`*arg1 = Pointee(0)` |
| `mem::replace` | `*arg0 = Arg(1)`、`ret = Pointee(0)` |
| `ptr::{copy, copy_nonoverlapping}` | `*arg1 = Depend([*arg0, *arg1])` |
| `slice::{from_raw_parts, from_raw_parts_mut}`（含 `slice::raw::*` 归一化键） | r`{(*arg0)}`；`ret = Depend([arg0, arg1])`（地址与长度） |
| 原子 `store` | `*arg0 = Arg(1)` |
| 原子 `swap/fetch_*`（含并发不确定性） | `*arg0 = Depend([*arg0, Arg(1)])` |
| `Cell::as_ptr`、`UnsafeCell::get`、`Cell/RefCell::get_mut` | `ret = AddrOfWrappedValue(0)` |
| `Rc/Arc::{make_mut, get_mut}` | `ret = Depend([Pointee(0)])`（返回引用指向 Rc 堆内容，地址不是 `&(*arg0)`） |
| `RefCell::{borrow, borrow_mut}`、索引/Deref trait fallback | `ret = Depend([*arg0])` |

`ret_derives` 行保持不变（guard/pointee 语义不变）。

## 输出（`mutation/mod.rs`）

### 文本

```
Mutation Report:
API: my::S::set_from:
  mutates: self.a = other.b  (S::a)
API: my::S::new:
  returns: ret.a = arg0  (S::a)
  returns: ret.b = 0     (S::b)
API: my::S::field_ptr:          // fn field_ptr(&mut self) -> &mut u32
  returns: ret = &mut self.a  (S::a)
API: my::borrow_mut:            // fn borrow_mut(&self) -> RefMut<'_, i32>
  returns: ret = Depend([self])
  returns: ret -> self.value  (Cell::value)
API: my::inc:
  mutates: *p = *p + 1
```

- `mutates:` 只输出参数写（`local >= 1`）；`returns:` 输出 ret 值事实。
- **AddrOf 隐含 pointee**：若某个 ret 值候选是 `AddrOf(p)`，则 p 就是 pointee，
  不再重复输出 `ret -> p`。只有 pointee 无法由任何值候选的 `AddrOf` 表达时
  （guard 结构体、`Depend` 值、Index 截断等）才输出 `ret -> p`。
  `ret -> P` 的含义是“`*ret`（指针 deref 或 `Deref` impl）可能到达 P”，
  对 guard 来说不是“结构体自身指向 P”。
  `ret_derives` 内部始终保留——call 处的写目标解析需要 place 集合，不能只靠
  表达式字符串反推。
- 值行同样输出 fact place 的类型链后缀；若 fact place 是整体 `ret` 且自身链为空、
  值候选恰有一个不同的 `AddrOf` 目标，则用该目标的链
  （如 `ret = &mut self.a  (S::a)`）；多个不同 `AddrOf` 目标时不补后缀。
- 多个候选用 ` | ` 连接。
- 表达式渲染复用 mutation 自己的 `render_place`（参数名、透明包装折叠、指针包裹折叠）。
- 运算符渲染：`+ - * / % & | ^ << >>`；嵌套 `Binary` 操作数保守加括号
  （如 `(a + 1) * 2`、`0 - (a + b)`），避免歧义。
- `AddrOf`：`&place` / `&mut place` / `&raw const place` / `&raw mut place`。
- `Depend`：`Depend([p1, p2])`；空列表渲染为 `Depend([])`。

### 吸收

- 参数写与 ret 事实分别应用“父 place 吸收严格子 place”。
- 仅当父事实 `is_precise()` 时吸收；父事实为 `Depend`/`widened` 时保留子事实
  （避免丢失字段级精度）。

### 排序

- API 按 `def_path_str`（现有行为）。
- `mutates` 按渲染 place 排序，再按 value 字符串。
- `returns` 值事实按 place 渲染排序；未被 AddrOf 隐含的 pointee 事实按
  `points_to` 渲染排序。

### JSON

```json
{
  "apis": [
    {
      "api": "my::S::field_ptr",
      "flags": {"recursion": false, "indirect_call": false, "unknown_callee": false,
                "unresolved_place": false, "unsupported_rvalue": false, "widened": false},
      "mutations": [
        {"place": "self.a", "fields": [{"ty": "my::S", "field": "a", "index": 0}],
         "value": "other.b"}
      ],
      "returns": [
        {"kind": "value", "place": "ret", "fields": [],
         "value": "&mut self.a",
         "pointees": [{"place": "self.a",
                       "fields": [{"ty": "my::S", "field": "a", "index": 0}]}]}
      ]
    }
  ]
}
```

- `mutations[].value` 与 `returns[].value` 均为渲染字符串。
- `returns[].kind` 为 `"value"`（ret 终值）或 `"pointee"`（`ret_derives`）。
- 值候选为 `AddrOf(p)` 时，`kind:"value"` 条目附带 `pointees` 数组（每个元素含
  `place` 与 `fields`），不再另发重复的 `kind:"pointee"` 条目；guard 等无法表达
  地址的值才单独输出 `kind:"pointee"`。
- `flags` 增加 `widened`。

## 递归、终止性与单调性

- place 宇宙：有限 local × 投影链上限 8（Index 截断）→ 有限。
- store 键有限；`ValueSet.exprs` 受深度 8 / 候选 4 限制；超限 sticky `widened`。
- `impact`、`rebound` 均为单调并集；`store` 的键在 transfer 中可被 kill，但 join
  只做并集与单侧补全。
- `join` 单调；单侧键的 `read_direct` 只增加候选。
- Kleene 迭代保持现有实现：递归标记在收敛比较之前施加，比较对称。
- 深度帽 `MAX_QUERY_DEPTH = 32` 的返回值需包含新字段（空 `values` + `recursion`）。

## 对既有机制的影响

- **写集合**：由 store 键并集推导；除参数重赋值的 `rebound` 修复（修正错误目标）外，
  可观察写语义不变（同 block 内被父写覆盖的子键不再单独成事实，但父事实已覆盖其范围）。
- **std 内部可变性**：表优先于 MIR、`ret_derives`、逃逸 marker（I2）、透明包装
  显示折叠、`core::cell::get` 按 self 类型消歧、Index/Deref trait fallback 全部保留。
  新增的只是值维度；未配置 value 的表行退化为 `Depend`，不改变写集合。
- **保守 call 失效**：仅在“callee flags 指示未知写 + 存在指针型实参（或间接调用）”
  时执行，避免 `S::new`/`Rc::new` 这类无指针实参的 allocator 路径污染 caller 精度。
- **表达式叶子**：报告中的 place 一律按入口值解释；临时 local 叶子被丢弃。
- **fn_value_analysis spec**：删除（被本设计取代）。

## 测试

fixture `rapx/tests/analyze/mutation_simple/` + `rapx/tests/suites/analyze.rs`：

| 用例 | 预期 |
|---|---|
| `fn set_from(dst: &mut S, src: &S) { dst.a = src.b }` | `mutates: self.a = other.b` |
| `fn inc(p: &mut u32, k: u32) { *p = *p + k }` | `mutates: *p = *p + k` |
| `fn shl(p: &mut u32, q: &u32) { *p = *q << 2 }` | `mutates: *p = *q << 2` |
| `if c { *p = *q } else { *p = 7 }` | `mutates: *p = *q \| 7` |
| `if c { *p = 1 }`（另一路径不写） | `mutates: *p = *p \| 1` |
| `p = q; *p = 1`（参数重赋值） | `mutates: *q = 1`，无 `*p = 1` |
| `fn field_ptr(&mut self) -> &mut u32 { &mut self.a }` | `returns: ret = &mut self.a`（pointee 由 AddrOf 隐含） |
| `fn field_ptr_raw(&mut self) -> *mut u32 { &mut self.a }` | `returns: ret = &raw mut self.a` |
| `fn id(x: u32) -> u32 { x }` | `returns: ret = arg0` |
| `S::new(a)` | `returns: ret.a = arg0`、`ret.b = 0` |
| `c.set(v)`（Cell） | `mutates: self.value = arg1` |
| `*c.borrow_mut() = 1`（RefCell） | `mutates: self.value = 1`，且 guard 的 `returns: ret -> self.value` |
| 不支持运算 / 循环 / 无 MIR callee | `Depend([...])` + 对应 flag |
| 跨函数传递关系（`caller → set_from`） | 关系代入后仍是 `self.a = other.b` |

同步更新：

- 现有 36 个 mutation 测试（新增 `returns:` 行、value 后缀）。
- `mutation_constructor_ret_writes_not_reported` 反转为断言
  `returns: ret.a = arg0`。
- tracked 产物 `rapx/tests/analyze/mutation_simple/api_mutations.json` 重新生成并提交。
- 测试命令：`cd rapx && cargo test --test tests mutation_`（全量约 6 分钟）。

## 非目标

- 控制依赖：`Depend` 只含数据依赖，不含分支条件。
- 数组/索引元素级表达式：维持容器级截断，元素写以容器的 `Depend` 表示。
- 地址算术（`BinOp::Offset`）、比较运算（`Eq/Ne/Lt/Le/Gt/Ge`）、`UnOp::Not`：
  本次不建模，归为 `Depend` + `unsupported_rvalue`。
- 全局变量、静态内存、线程局部状态。
- 完整 points-to / 堆内容建模；derivation 语义不变。
- 循环归纳变量求值（超限即 `widened`）。

## 模块改动清单

| 文件 | 改动 |
|---|---|
| `analysis/api_contracts/contract.rs` | `CNumExpr` 增加 `AddrOf`/`Depend`；`render_expr` 补分支 |
| `analysis/api_contracts/dataflow.rs` | 6 处 `match CNumExpr` 递归处理新变体 |
| `verify/contract/types.rs` | `NumericBinOp` 增加 `Shl`/`Shr` |
| `analysis/mutation/summary.rs` | `ValueSet`、合并后的 `MutationSummary`、`read`/`read_direct`/`write_concrete`/`join`/`sanitize` |
| `analysis/mutation/dataflow.rs` | domain 扩展、入口播种、`rebound`、rvalue 求值、Call 回放、提取 |
| `analysis/mutation/table.rs` | `PlaceTemplate.ret`、`ValueTemplate`、表行 |
| `analysis/mutation/mod.rs` | `render_expr`、`mutates`/`returns` 渲染、JSON、吸收规则 |
| `analysis/mutation/query.rs` | summary 字段同步、深度帽返回值 |
| `analysis/testgen/context_builder/mutation.rs` | `summary.writes` → `summary.writes()`（仅签名适配） |
| `tests/analyze/mutation_simple/` + `tests/suites/analyze.rs` | fixture、断言、JSON 产物 |
