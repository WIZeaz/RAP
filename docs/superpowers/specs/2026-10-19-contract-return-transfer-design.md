# Contract 跨函数返回值关系转移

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

本设计把这条关系接入 contract 的 call 边界：contract 中的 call destination
local 用 mutation 的 ret 关系替换成 callee 入参表达式，再按调用点实参代入；
无法精确表达时丢弃该 contract 并标记。

本设计**不修改 contract 的表示格式**：`CNumExpr` 保持标量，多候选通过
contract 集合的 And 语义展开表达。

## 决策摘要

| 决策 | 结论 |
|---|---|
| 转移条件 | 仅当 ret 关系精确（`ValueSet::is_precise()`） |
| 多候选语义 | 对每个候选分别成立（And）；逐候选展开为多条 contract |
| `Depend` / widened | 不是 may 值集合；整条 contract 丢弃 + `unknown_return` |
| 同一值的多次出现 | 共用同一候选同时代入 |
| 不同 projection | 笛卡尔积，组合上限 64 |
| 表示格式 | 不变；不引入 `CNumExpr` 数组 |
| callee contract 中的 `Local(0)` | 维持丢弃（不是 caller 前提） |
| projected destination | 维持 kill + `unsupported_assign` |
| `ret_expr_table` | 保留为快路径，mutation 兜底 |
| 跨函数写侧（`*arg`） | 本设计不处理 |

## 语义

contract 集合是 **And** 关系（见 contract 设计）。若 call destination 的实际
返回值可能为 `{e1, e2}`，则 contract `P(dst)` 在 caller 入口上等价于
`P(e1) ∧ P(e2)`（每个可能的返回值都必须满足），因此展开成两条 contract 是
精确表达，不需要把 `CNumExpr` 变成数组。

`Depend([a, b])` 表示“值无法精确表达，但数据依赖 a、b”，**不是**“值可能是 a
或 b”。它不保证任何谓词在依赖 place 上成立（例如 `ret = a + b` 时
`NonNull(a) ∧ NonNull(b)` 推不出 `NonNull(ret)`），因此：

- 不做任何代入；
- 丢弃整条受影响的 contract；
- 设置 `unknown_return`。

一条 contract 中只要任一表达式无法精确代入，就整条丢弃，不做部分代换。

## 数据流接入（`analysis/api_contracts`）

- `ContractQuery<'tcx>` 增加字段 `mutation: MutationQuery<'tcx>`；由它统一持有
  缓存，`run_body_dataflow` 与 `ContractDataflow` 透传 `&MutationQuery`。
- `ContractDataflow::apply_call_return_effect`：
  1. destination 有投影 → 走现有 kill（部分写，不穿透）。
  2. state 中没有任何 contract 提到 `destination.local` → 跳过 mutation
     查询（现有 kill 对空集是 no-op）。
  3. `ret_expr_table` 快路径命中 → 维持现有单表达式穿透。
  4. 否则解析 callee（必须为直接调用）；查询
     `mutation.query_mutations_in(callee, callee_args, self.typing_env)`。
  5. 对每条提到 destination 的 contract 做转移；失败则丢弃并置
     `state.flags.unknown_return = true`。
- 间接调用、callee 无 MIR/表项：维持 kill。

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
3. **前缀键**：取 `_0 ++ proj` 的最长前缀事实 `_0 ++ P`（`P` 可为空）：
   - 候选是 `Place(q)` → 拼上后缀得到 `Place(q ++ (proj \ P))`，受
     `MAX_PROJ_LEN` 限制；
   - 候选是 `AddrOf{..}` 且后缀为空 → 原样；
   - 其他 → 不可精确表达。
4. **只有更长键**（例如只有 `_0.field`、contract 要整个 `_0`）→ 不可精确表达。
5. 取到的 `ValueSet` 必须 `is_precise()`（`!widened && !exprs.is_empty() &&
   impact.is_empty()`）；否则不可转移。

候选表达式在使用前先经 `ContractDataflow::inst_expr(callee_args, ..)` 实例化
其中嵌入的 `Ty`（与现有 callee contract 实例化一致）；随后复用
`instantiate_args` 把 callee 参数替换成调用点实参。

## 代入代数

对一个 contract，把其中所有以 `dst` 为根的 place 按“值身份”分组：

- 值身份 = `dst` + 完整 projection；不同 projection 是不同值；
- 同一值身份在 contract 中多次出现时，必须选同一个候选（同时代入）；
- 不同值身份之间做候选笛卡尔积，组合数上限 `MAX_TRANSFER_COMBOS = 64`，
  超限则丢弃该 contract + `unknown_return`；
- 候选顺序按 `format!("{expr:?}")` 排序，保证展开结果确定。

单个候选对单个占位的规则：

| 占位形态 | `Place(q)` | `AddrOf{q}` | `Const`/`Binary`/`Len`/`SizeOf`/`AlignOf` |
|---|---|---|---|
| `Place(dst ++ proj)` | `Place(q ++ proj)` | `proj` 以 `Deref` 开头 → `Place(q ++ proj[1..])`；`proj` 空 → `AddrOf{q}`；否则失败 | `proj` 空 → 原样；否则失败 |
| `AddrOf{place: dst ++ proj}` | `AddrOf{place: q ++ proj}` | 失败 | 失败 |
| `Len/Binary` 内嵌的上述占位 | 按行 1 规则递归 | 同左 | 递归 |

- `CNumExpr::Depend` 不应出现在 contract 中（contract 分析从不构造）；防御性
  遇到时整条失败。
- 每个成功组合产出一条新 `ApiContract`，保留原 `origin` 与 `provenance`
  （v1 不追加 call edge，与现有 `ret_expr_table` 穿透一致）。

## flags 与输出

`api_contracts::contract::Incompleteness` 增加：

```rust
pub unknown_return: bool,
```

- 在 `ContractDomain` 的 join 与调用链 flags 传播中按 OR 合并；
- 在 JSON 中随 flags 自动序列化；
- `unknown_return` 只表示“某条 contract 因返回值关系不可精确表达而丢失”，
  与 `unsupported_assign`（不支持赋值/部分写 kill）区分。

## 不变行为

- callee 自身 contracts 中引用 `Local(0)` 的仍在 `instantiate_args` 中丢弃：
  callee 入口处的返回 place 约束不是 caller 的前提条件。
- `dst.field = call(...)`（projected destination）维持整体 kill + flag。
- 间接调用、无 MIR callee 维持 kill。
- contract 的提取生存规则（place 必须落在 `local <= arg_count`）不变。

## 性能

- 仅在“state 中确有 contract 提到 destination local”时才查询 mutation；
- `MutationQuery` 按 `(DefId, args)` memoize，每个 callee 实例最多分析一次；
- `ret_expr_table` 快路径避免为三个常见 getter 跑 mutation dataflow；
- 不新增命令行开关（如有需要后续再加）。

## 测试

fixture `rapx/tests/analyze/contract_simple/` + `rapx/tests/suites/analyze.rs`：

| 用例 | 预期 |
|---|---|
| `overwrite_param`（`p = identity_ptr(p)`） | 反转现有断言：得到 `NonNull(p)` / `Align(p, u8)`，不再只有 flag |
| 分支返回多候选 `if c { a } else { b }` | 转移为 `NonNull(a)` 与 `NonNull(b)` 两条 contract |
| 返回 `&mut self.field` | contract 中的 destination 被替换为 `AddrOf{(*self).field}`，如 `NonNull`/`Align` |
| 返回结构体（`_0.ptr`、`_0.len` 精确） | 按字段事实分别转移 |
| ret 关系为 `Depend` | contract 被丢弃，flags 含 `unknown_return: true` |
| `Init(ptr, T, len)` 中 len 精确 | 正常转移，len 表达式保留 |
| `Init(ptr, T, len)` 中 len 不精确 | 整条丢弃 + `unknown_return` |
| 同一 contract 中 destination 多次出现 | 单候选同时代入，不产生交叉组合 |

同步更新：

- `contract_simple/api_contracts.json` 重新生成并提交；
- 测试命令：`cd rapx && cargo test --test tests contract_`（必要时跑全量）。

## 非目标

- 写侧跨函数传递：callee 通过 `*arg` 的写对 contract 的 kill/转移。
- 让 `Depend` 可转移、路径相关（correlated）候选、路径敏感分析。
- `CNumExpr` 数组化 / `Candidates` 变体。
- callee contract 中 `Local(0)` 的改写。
- mutation analysis 对新 rvalue 的建模扩展。

## 模块改动清单

| 文件 | 改动 |
|---|---|
| `analysis/api_contracts/contract.rs` | `Incompleteness` 增加 `unknown_return` |
| `analysis/api_contracts/query.rs` | 持有 `MutationQuery`；透传 typing env |
| `analysis/api_contracts/dataflow.rs` | `ContractDataflow` 持 `&MutationQuery`；`apply_call_return_effect` 转移逻辑；ret 查询与代入代数；`unknown_return` 传播 |
| `analysis/mutation/query.rs` | 新增 `query_mutations_in`；`query_mutations` 转调 |
| `analysis/mutation/dataflow.rs` | `run_body_dataflow` 增加 `typing_env` 参数 |
| `tests/analyze/contract_simple/` | fixture 用例、`api_contracts.json` |
| `tests/suites/analyze.rs` | 断言更新与新增 |
