# Testgen Safety-Contract-Guided Weight Design

## Intent

让 testgen 优先选择“当前 contract depends 与变量最近 mutation 相关”的 API 调用及参数组合，同时保留现有覆盖惩罚、参数派生分数和随机选择机制。该分数只表示状态变化与 contract 相关，不表示 contract 已满足或即将被违反。

## Goals

- 对每个具体 `CallAction`，使用其 API 的 safety contract depends 和每个 provider 的 field-sensitive mutation 信息计分。
- depends 路径与 mutation 路径任意一方为另一方前缀时，视为命中。
- 每条跨 contract 去重后的 depends 最多贡献一次命中；命中越多权重越高，收益递减。
- 返回值生成和参数写入都视为 mutation。
- mutation 只被后续实际写入更新，不因读取、无关 API 调用或时间流逝失效。

## Non-goals

- 本阶段不根据 `ApiContractKind` 调整权重。
- 不判断 contract 是否满足，不引入 mutation 时间衰减，也不改变 top-k 和随机抽样策略。

## Mutation State

沿用 `ContextBuilder::record_call_mutation` 和 `MutationInfo { map: HashMap<FieldPath, MutSource> }`：

- `v = f(..)` 记录 `v` 整体写入，来源为 `Ret(f)`。
- 参数写入记录为 `Arg(f, arg_no)`，通过引用写入时回溯实际 lender。
- 写父路径时删除该路径及所有后代旧记录；写子路径时保留父路径和其他分支记录。
- 仅在选中的 call 被追加后更新；候选评分和脚本评分均只读状态。

候选评分与 mutation 更新必须共用 MIR place 到 `lender + FieldPath` 的归一化逻辑。候选阶段尚未物化的 `TransformKind::Ref` 以 pending borrow 表示；遇到 `Deref` 时先消费 pending borrow，再回溯已存在的 lender。如果路径结束后仍有未消费的 pending borrow，则 depends 指向中间引用而非 provider 的内存，不参与命中。

## Matching and Score

通过 `ApiContract::depends()` 获取只读迭代器；testgen 不得直接访问 `ApiContract.depends` 字段，也不得假设底层继续使用 `FxHashSet`。

合并某 API 所有 contract 的 depends，并按完整 MIR `Place` 去重。`Local(0)` 返回值依赖和非参数 local 不参与候选参数评分。对每条参数 depends：

1. 按 `Local(n + 1)` 找到第 n 个 provider。
2. 用共享归一化逻辑得到实际变量和 `FieldPath`。
3. 若该变量任一 mutation 路径与 depends 路径互为前缀，则该 depends 命中一次。

令去重后的命中 depends 数为 `n`，现有基础权重为：

```text
baseWeight = globalPenalty × argScore
```

最终权重为：

```text
weight = clamp(baseWeight × (1 + log2(1 + n)), 0, 1000)
```

因此 `n = 0/1/2/3/4` 时倍率约为 `1/2/2.585/3/3.322`。加权后再进入现有 top-k 和 `WeightedIndex`；`TESTGEN_DISABLE_WEIGHT` 仍强制均匀权重。

## Verification

- 正反例及不同参数身份的确定性测试。
- 整体/字段双向覆盖、兄弟字段不覆盖。
- 跨 contract 重复 depends 只计一次，多条 depends 的收益递减。
- 返回值命中、参数写入命中、读取后记录保留、父路径覆盖。
- 候选 provider 的虚拟 borrow 与已物化 call 的 lender 归一化结果一致。
