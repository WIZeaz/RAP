# Contract 跨函数返回值关系转移（含 partial contract 输出）

日期：2026-10-19
分支：contract-fuzz
状态：设计已确认（2026-10-19 讨论通过）

## 背景与目标

contract analysis 做 backward 数据流时，遇到 call 会：

1. 把 callee 的 contracts 用调用点实参实例化后并入当前 state（`terminator_effect`）；
2. 对 call destination 的写入，丢弃 state 中所有提到该 local 的 contract
   （`apply_call_return_effect` → `kill_overwritten`）。

第 2 步目前只有一个例外：`ret_expr_table` 白名单内的三个 std getter
（`NonNull::as_ptr`、`Vec::as_ptr`、`Vec::len`）可以把 destination 替换成
callee 的返回表达式后继续传播（`try_penetration`）。因此像
`p = identity_ptr(p); ptr::write(p, 0)` 这样的代码会丢失 contract。

mutation analysis（`2026-10-18-mutation-relations-design.md`）现在已经提供
函数退出的返回值终值关系：

```
_0      = expr(args)         // 精确候选的 may 集合
_0.field = expr(args)
```

本设计包含两个部分：

1. 把这条关系接入 contract 的 call 边界：contract 中的 call destination
   local 用 mutation 的 ret 关系替换成 callee 入参表达式，再按调用点实参代入；
2. 当某个 place 被写覆盖或无法归约时，不再丢弃整条 contract，而是把它替换成
   `CNumExpr::InternalLocal` 占位；只有 contract 中一个签名 place（arg 或 ret）
   都不剩时才丢弃。带 `InternalLocal` 的 contract（partial contract）会实际
   输出给下游，并显式标记为“不可检查的部分信息”。

mutation 的 `Depend([...])` 是不可转移的未知函数关系，不是 may 值集合；它同样
通过 `InternalLocal` 降级，而不是被当作候选代入。

本设计**不修改 contract 的标量表达式结构**（不引入 `CNumExpr` 数组）：多候选
通过 contract 集合的 And 语义展开表达。

## 决策摘要

| 决策 | 结论 |
|---|---|
| 转移条件 | 仅当 ret 关系精确（`ValueSet::is_precise()`） |
| 多候选语义 | 对每个候选分别成立（And）；逐候选展开为多条 contract |
| `Depend` / widened | 不是 may 值集合；相关 place 降级为 `InternalLocal` |
| 不可转移/不可归约的 place | 替换为 `InternalLocal`，保留 contract 其余部分 |
| 丢弃条件 | contract 中没有任何签名 place（arg 或 ret） |
| partial contract | 实际输出；文本/JSON 显式标记；下游不得当作可检查前置条件 |
| 同一值的多次出现 | 共用同一候选同时代入 |
| 不同 projection | 笛卡尔积，组合上限 64 |
| 表示格式 | 沿用标量 `CNumExpr`，新增 `InternalLocal` 变体 |
| callee contract 中的 `Local(0)` | 维持整条丢弃（不是 caller 前提） |
| projected destination | 不做 ret 转移；按降级规则处理 |
| `ret_expr_table` | 保留为快路径，mutation 兜底 |
| 跨函数写侧（`*arg`） | 本设计不处理 |

## 语义

contract 集合是 **And** 关系（见 contract 设计）。若 call destination 的实际
返回值可能为 `{e1, e2}`，则 contract `P(dst)` 在 caller 入口上等价于
`P(e1) ∧ P(e2)`（每个可能的返回值都必须满足），因此展开成两条 contract 是
精确表达。

`Depend([a, b])` 表示“值无法精确表达，但数据依赖 a、b”，**不是**“值可能是 a
或 b”。它不保证任何谓词在依赖 place 上成立（例如 `ret = a + b` 时
`NonNull(a) ∧ NonNull(b)` 推不出 `NonNull(ret)`），因此不代入任何候选，而是
把受影响的表达式降级为 `InternalLocal`。

### InternalLocal 与 partial contract

```rust
CNumExpr::InternalLocal,
```

- 表示“该值不是 API 签名可表达的（非 arg/ret local，或已被写覆盖/无法归约）”。
- 无 payload：不记录原始 local。溯源信息属于 contract 的 provenance，不应放进
  每个未知表达式；unit variant 也让只差“哪个内部值未知”的 partial contract
  自然去重。
- **opaque**：不参与后续代入、不算 kill 的 overlap、不作为签名 place 计数。
- 带 `InternalLocal` 的 contract 是 partial contract：它仍然表达其余签名 place
  上的结构，但由于存在未知操作数，**不再是 caller 可检查的前置条件**。
- 提取/输出规则：提取时把越界 place（`local > arg_count`）换成
  `InternalLocal`；contract 至少含一个签名 place（`local ∈ 0..=arg_count`）则
  保留并标记 partial；否则丢弃（`unresolved_local`）。
- 部分保留是信息保存，不是关系拆分：`Allocated(?, T, n)` 不能推出仅关于 `n`
  的独立约束；下游必须读取 partial 标记并自行决定是否使用。

一条 contract 中多个 place 的降级互相独立：只替换被覆盖/不可归约的表达式，
其余 place 保持原样。

## 数据流接入（`analysis/api_contracts`）

- `ContractQuery<'tcx>` 增加字段 `mutation: MutationQuery<'tcx>`；由它统一持有
  缓存，`run_body_dataflow` 与 `ContractDataflow` 透传 `&MutationQuery`。
- `ContractDataflow::apply_call_return_effect`：
  1. destination 有投影 → 不做 ret 转移，按统一降级规则把重叠 place 换成
     `InternalLocal`（并置 `unsupported_assign`）。
  2. state 中没有任何 contract 提到 `destination.local` → 跳过 mutation
     查询。
  3. `ret_expr_table` 快路径命中 → 维持现有单表达式穿透；代入失败时走
     统一降级规则。
  4. 否则解析 callee（必须为直接调用）；查询
     `mutation.query_mutations_in(callee, callee_args, self.typing_env)`。
  5. 对每条提到 destination 的 contract 做转移；转移失败的价值位置降级为
     `InternalLocal`，并置 `unknown_return`。
- 间接调用、callee 无 MIR/表项：没有 ret 关系可用，destination 相关 place
  按统一降级规则换成 `InternalLocal`。
- 所有“原先整条丢 contract”的 kill 点（部分写、unsupported rvalue、
  destination 覆盖）统一改为：受影响的表达式 → `InternalLocal`；若 contract
  仍有签名 place 则保留，否则丢弃。

## MutationQuery 的环境透传

contract 递归中的 `callee_args` 在 root caller 语境下是良构的（可能含
`Self := <T as Trait>::Assoc` 这类投影）。现有
`mutation::dataflow::run_body_dataflow` 用 callee 自己的
`TypingEnv::post_analysis(tcx, def_id)` 归一化，会复现 contract 分析曾经遇到的
normalize ICE。

改动：

- 新增 `MutationQuery::query_mutations_in(def_id, generic_args, typing_env)`；
- `mutation::dataflow::run_body_dataflow` 增加 `typing_env` 参数；
- `MutationQuery::query_mutations(def_id, generic_args)` 保留为外部入口，内部
  用 `TypingEnv::post_analysis(tcx, def_id)` 转调（testgen 等现有调用方不变）；
- contract dataflow 始终传自己的 `typing_env`；
- 缓存 key 仍为 `(DefId, GenericArgsRef)`，跨 root 的 env 不敏感复用是既有近似。

## ret 事实查询

给定 contract 中的 place `dst ++ proj`，在 `MutationSummary` 中查
`_0 ++ proj` 的值关系：

1. **投影匹配忽略 Ty**：`PlaceElem::Field(i, ty)` 只比较 `i`（`Deref` /
   `Downcast` 按原语义）。mutation summary 的 MIR place 可能携带 callee 泛型
   参数，而 contract 侧是 caller 语境，直接按 `Place` 相等匹配会漏。
2. **精确键**：存在 `_0 ++ proj` 的事实 → 取该 `ValueSet`。
3. **前缀键**：取 `_0 ++ proj` 的最长前缀事实 `_0 ++ P`（`P` 可为空），
   对候选表达式施加后缀 `S = proj \ P`：
   - `S` 为空 → 候选原样；
   - 候选是 `Place(q)` → `Place(q ++ S)`，受 `MAX_PROJ_LEN` 限制；
   - 候选是 `AddrOf{place: q, ..}` 且 `S` 以 `Deref` 开头 →
     `Place(q ++ S[1..])`；
   - 其他（含 `AddrOf` 后接 Field/Downcast）→ 不可精确表达。

   该投影规则与“代入代数”中的规则相同；实现上共用一个
   `project_expr(candidate, suffix)`，避免两处语义分叉。
4. **只有更长键**（例如只有 `_0.field`、contract 要整个 `_0`）→ 不可精确表达。
5. 取到的 `ValueSet` 必须 `is_precise()`（`!widened && !exprs.is_empty() &&
   impact.is_empty()`）；否则不可转移。

不可精确表达时：该 place 的 occurrence 降级为 `InternalLocal`，置
`unknown_return`；contract 若仍有其他签名 place 则保留为 partial contract。

候选表达式在使用前先经 `ContractDataflow::inst_expr(callee_args, ..)` 实例化
其中嵌入的 `Ty`（与现有 callee contract 实例化一致）；随后复用
`instantiate_args` 把 callee 参数替换成调用点实参。

## 代入代数

对一个 contract，把其中所有以 `dst` 为根的 place 按“值身份”分组：

- 值身份 = `dst` + 完整 projection；不同 projection 是不同值；
- 同一值身份在 contract 中多次出现时，必须选同一个候选（同时代入）；
- 不同值身份之间做候选笛卡尔积，组合数上限 `MAX_TRANSFER_COMBOS = 64`，
  超限则这些值身份降级为 `InternalLocal` + `unknown_return`；
- 候选顺序按 `format!("{expr:?}")` 排序，保证展开结果确定。

单个候选对单个占位的规则：

| 占位形态 | `Place(q)` | `AddrOf{q}` | `Const`/`Binary`/`Len`/`SizeOf`/`AlignOf` |
|---|---|---|---|
| `Place(dst ++ proj)` | `Place(q ++ proj)` | `proj` 以 `Deref` 开头 → `Place(q ++ proj[1..])`；`proj` 空 → `AddrOf{q}`；否则失败 | `proj` 空 → 原样；否则失败 |
| `AddrOf{place: dst ++ proj}` | `proj` 以 `Deref` 开头 → `AddrOf{place: q ++ proj}`；否则失败（值相等只蕴含指针 pointee 的内存同一性） | 失败 | 失败 |
| `Len/Binary` 内嵌的上述占位 | 按行 1 规则递归 | 同左 | 递归 |

- 某个值身份无法代入 → 该身份的所有 occurrence 降级为 `InternalLocal`；
  其他值身份继续。整条 contract 只在没有任何签名 place 时丢弃。
- `CNumExpr::Depend` 不应出现在 contract 中（contract 分析从不构造）；
  防御性遇到时降级为 `InternalLocal`。
- 每个成功组合产出一条新 `ApiContract`，保留原 `origin` 与 `provenance`
  （v1 不追加 call edge，与现有 `ret_expr_table` 穿透一致）。
- **候选表达式单独实例化**：先经 `inst_expr(callee_args, ..)`，再经
  `instantiate_expr_args` 把 callee 参数替换成调用点实参；随后才把实例化后的
  候选代回 caller-frame contract。绝不能对整条 caller contract 调用
  `instantiate_args`——它会把 contract 中其他 caller local（索引碰巧落在
  callee 参数范围内）误当成 callee 参数替换。
- 某个值身份的任一候选实例化失败 → 该值身份整体降级为 `InternalLocal`
  （不能只保留成功的候选，否则候选集不穷尽）。

## flags 与输出

`api_contracts::contract::Incompleteness` 增加：

```rust
pub unknown_return: bool,     // 需要 ret 关系但不可精确表达
pub partial_contract: bool,   // 至少一条 contract 含 InternalLocal
```

- 在 `ContractDomain` 的 join 与调用链 flags 传播中按 OR 合并；
- 在 JSON 中随 flags 自动序列化。

`ApiContract` 输出增加 per-contract 的 partial 标记（由 kind 中是否含
`InternalLocal` 推导）：

- 文本：`contract: Allocated(?, u8, n)  (partial)`；
- JSON：`JsonContract` 增加 `"partial": true/false`；
- 渲染：`InternalLocal` 统一渲染为 `?`。

`unknown_return` 只表示“某处 ret 关系不可精确表达”，与 `unsupported_assign`
（不支持赋值/部分写）区分；`partial_contract` 表示输出中至少有一条不可检查的
contract。

## 不变行为

- callee 自身 contracts 中引用 `Local(0)` 的仍在 `instantiate_args` 中整条
  丢弃：callee 入口处的返回 place 约束不是 caller 的前提条件，也不降级为
  `InternalLocal`。
- `dst.field = call(...)`（projected destination）不做 ret 转移；受影响的
  place 按统一规则降级为 `InternalLocal`。
- 间接调用、无 MIR callee 的 destination 同样降级为 `InternalLocal`。
- contract 的签名 place 定义不变：`Local(0)` 为返回值，`Local(1..=arg_count)`
  为参数。

## 性能

- 仅在“state 中确有 contract 提到 destination local”时才查询 mutation；
- `MutationQuery` 按 `(DefId, args)` memoize，每个 callee 实例最多分析一次；
- `ret_expr_table` 快路径避免为三个常见 getter 跑 mutation dataflow；
- 降级为 `InternalLocal` 不增加查询，只影响输出规模；
- 不新增命令行开关（如有需要后续再加）。

## 测试

fixture `rapx/tests/analyze/contract_simple/` + `rapx/tests/suites/analyze.rs`：

| 用例 | 预期 |
|---|---|
| `overwrite_param`（`p = identity_ptr(p)`） | 反转现有断言：得到 `NonNull(p)` / `Align(p, u8)`，不再只有 flag |
| 分支返回多候选 `if c { a } else { b }` | 转移为 `NonNull(a)` 与 `NonNull(b)` 两条 contract |
| 返回 `&mut self.field` | destination 被替换为 `AddrOf{(*self).field}` |
| 返回结构体（`_0.ptr`、`_0.len` 精确） | 按字段事实分别转移 |
| ret 关系为 `Depend`，contract 还有其它 arg | 受影响位置渲染为 `?`，contract 保留并标记 `(partial)`，flags 含 `unknown_return`、`partial_contract` |
| ret 关系为 `Depend`，contract 只有该 place | 整条丢弃，flags 含 `unknown_return` |
| `Init(ptr, T, len)` 中 len 精确 | 正常转移，len 表达式保留 |
| `Init(ptr, T, len)` 中 len 不精确 | `Init(ptr, T, ?)` partial；若 ptr 也是 `?` 则丢弃 |
| 部分写 / unsupported rvalue 覆盖某 place | 该 place 变 `?`，其余 place 保留为 partial contract |
| 同一 contract 中 destination 多次出现 | 单候选同时代入，不产生交叉组合 |
| callee contract 引用 `Local(0)` | 整条丢弃，不产生 partial |

同步更新：

- `contract_simple/api_contracts.json` 重新生成并提交（新增 `partial` 字段）；
- 测试命令：`cd rapx && cargo test --test tests contract_`（必要时跑全量）。

## 非目标

- 写侧跨函数传递：callee 通过 `*arg` 的写对 contract 的 kill/转移。
- 对 partial contract 做 kind-specific 分解（如 `Init(?, T, n)` 推出
  `NonNull(?)` 之外的独立约束）。
- 让 `Depend` 可转移、路径相关（correlated）候选、路径敏感分析。
- `CNumExpr` 数组化 / `Candidates` 变体。
- callee contract 中 `Local(0)` 的改写。
- mutation analysis 对新 rvalue 的建模扩展。

## 后续修订（2026-10-19）

`ret_expr_table` 的穿透表已移除：三个白名单 getter（`NonNull::as_ptr`、
`Vec::as_ptr`、`Vec::len`）的返回值关系改由 mutation analysis 提供。

前置改动：mutation 将 **pointer-like → pointer-like** 的
`CastKind::Transmute` 视为地址透明（`Unique<T>`/`NonNull<T>` -> `*const T`
的包裹拆解），因此三者的 ret 关系都变成精确值；其他 transmute 仍
`Depend` + `unsupported_rvalue`。

`modeled_getters::is_modeled_getter` 的 query 短路也已删除（2026-10-19）：
当前工具链下这三个 getter 的 MIR 分析不产生 contract 或 flag，短路对输出无影响；
穿透行为统一走 mutation 转移与降级规则。若未来 std 内部实现引入 flag/contract，
需要重新评估是否恢复该建模边界。

## 模块改动清单

| 文件 | 改动 |
|---|---|
| `analysis/api_contracts/contract.rs` | `CNumExpr::InternalLocal`；`Incompleteness` 增加 `unknown_return`、`partial_contract`；`render_expr` 输出 `?` |
| `analysis/api_contracts/query.rs` | 持有 `MutationQuery`；透传 typing env |
| `analysis/api_contracts/dataflow.rs` | `ContractDataflow` 持 `&MutationQuery`；ret 查询与代入代数；kill 点降级为 `InternalLocal`；flags 传播 |
| `analysis/api_contracts/mod.rs` | 文本/JSON 输出 per-contract `partial` |
| `analysis/mutation/query.rs` | 新增 `query_mutations_in`；`query_mutations` 转调 |
| `analysis/mutation/dataflow.rs` | `run_body_dataflow` 增加 `typing_env` 参数 |
| `analysis/mutation/{summary,mod}.rs` | `match CNumExpr` 补 `InternalLocal` 分支（不会构造，opaque） |
| `tests/analyze/contract_simple/` | fixture 用例、`api_contracts.json` |
| `tests/suites/analyze.rs` | 断言更新与新增 |
