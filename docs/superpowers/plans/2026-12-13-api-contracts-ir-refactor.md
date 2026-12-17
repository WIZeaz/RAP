# API Contracts 重构计划：符号表达式、语义依赖与可见契约

日期：2026-12-13 · 状态：2026-12-15 P0–P6 全部实施并主审通过，待用户审阅 · 范围：`rapx/src/analysis/api_contracts` 及其直接调用方

## 1. 目标与基线

**目标：一个安全条件只推导一次，推导路径单独保留；对外只发布已归约、可解释的契约集合。** `dependencies` 表示哪些输入或外部状态可能改变契约是否成立，不是表达式中出现过的变量名。

实施基线是 `fix/api-contracts-review` 独立 worktree 中的**当前文件**，不是裸 `HEAD e764ed2c`。上一轮尚未提交，已把模块内 11 处表达式分析递归收为 1 处，5 个 Rust 文件从 3,704 行减至 3,048 行。深投影整条丢失、解构参数重名、嵌套算术混淆、泛型数组对齐误报已有回归。不要从旧提交覆盖这些工作。

本轮的简化目标是删除重复状态和转换协议，不承诺把 3,048 行压成 305 行。验收以结构递归点、重复依赖存储、相同条件的重复转移次数和行为差分为准；不能靠丢弃属性、依赖或路径达标。

### 已确定的决策

| 问题 | 采用的设计 |
|---|---|
| Contract 与 Property | 独立建模。每种具体 Property 都有明确的 Contract 对应关系；`PropertyKind`、`PropertyArg` 不进入分析域。字段直接写在枚举变体中，不抽象 `MemoryRange`、`TypedValue`。 |
| Place 与值 | 区分存储位置、读取和取址；`ptr` 和 `len` 都是值表达式。复用 MIR 的基础类型，不把 `Rvalue` 当递归表达式。 |
| 表达式归属 | `Expr` 暂留在 `api_contracts` 下，供 mutation 复用；不另建顶层 IR crate，不引入表达式池、求解器或新依赖。 |
| 契约身份 | 用 `Contract` 本身作为语义键。取消单条 `ApiContract` 包装，不引入 `Fact`。来源与路径放入成对的 `Evidence`。 |
| 依赖 | 由属性的观察方式、表达式及 `Unknown` 携带的输入推导。对照验证完成后删除每条契约的完整 `depends` 副本。 |
| 对外集合 | `ContractDomain` 是 MIR 分析中的状态，`ApiContracts` 是验证过的不透明结果；沿用 `ContractQuery` 和 `Rc<ApiContracts>`。 |
| 外部内存 | 保留未获证明的外部内存条件，包含静态分配和有依据的固定地址。普通读写本身是 effect，不自动生成安全属性。 |

**分成两次验收**：A 是等价重构；B 是有明确反例和预期的语义修正。不得用 B 的新规则掩盖 A 的回归。当前未提取属性的新增输出、裸 MIR 读写的完整 effect 分析、大规模路径压缩不与 A 捆绑。

## 2. 当前实现与改造范围

| 文件或入口 | 当前职责 | 改造内容 |
|---|---|---|
| `rapx/src/analysis/api_contracts/contract.rs` | `CNumExpr`、`ApiContractKind`、转换、Hash、渲染 | 独立 `Contract`、`Evidence`、`ApiContracts`；保留单一表达式遍历。表达式定义与访问规则可放在同目录 `expr.rs`，不额外分层。 |
| `rapx/src/analysis/api_contracts/dataflow.rs` | `ContractDomain`、`CallInputs`、`transfer_return`、`kill_overwritten`、`run_body_dataflow` | 从按路径转移改为按语义键转移；统一代入、局部降级、签名归约。 |
| `rapx/src/analysis/api_contracts/query.rs` | 叶子注解、递归轮次、缓存 | 保留查询协议和根类型环境；区分语义收敛和证据传播；所有返回路径使用已验证结果。 |
| `rapx/src/analysis/api_contracts/sanitize.rs` | 转移前及入口过滤 | 按结构和类型证明，不靠字符串；过滤一个键时同时移除其证据。 |
| `rapx/src/analysis/api_contracts/mod.rs` | CLI 分析、文本、JSON、统计 | 消费只读集合；语义分组与展示分组分开，保留现有命令和字段。 |
| `rapx/src/analysis/mutation/{summary,dataflow,mod}.rs` | 共用表达式、`ValueSet`、依赖和输出 | 同步迁移 `CNumExpr` / `AddrKind`；保留精确候选与仅知依赖的区分、mutation 的 `Depend(...)` 展示。 |
| `rapx/src/analysis/testgen/{contract_score,ltgen,context_builder/mutation}.rs` | 三处展开 `.contracts.iter().flat_map(...)` | 使用 `ApiContracts::input_places()`；评分保留完整投影，统计和关系按需求取参数号。检查 `driver.rs`、`script.rs`、`ltgen/select.rs` 的查询及导入。 |
| `rapx/src/verify/contract/{types,spec,builder,json}.rs` | 属性词表、构建和 JSON 来源 | 只作为转换入口的参照，不改变 verifier 的布尔语义、宏、判定或标准库标注。 |

## 3. 目标数据模型

以下是设计草图，不是可直接编译的补丁。省略生命周期、部分变体和 trait；不要同时维护两份正式 IR。

```rust
// 位置：局部存储，或者一个符号指针所指向的存储。
enum PlaceBase { Local(Local), Deref(Box<Expr>) }
struct PlaceExpr { base: PlaceBase, projection: Projection }

enum Expr {
    Read(PlaceExpr),
    Const(mir::Const),
    Ref { kind: BorrowKind, place: PlaceExpr },
    RawPtr { kind: RawPtrKind, place: PlaceExpr },
    Cast { kind: CastKind, value: Box<Expr>, ty: Ty },
    Unary(UnOp, Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    SizeOf(Ty), AlignOf(Ty), Len(Box<Expr>),
    Unknown(Dependencies),
}

enum Contract {
    NonNull { ptr: Expr },
    Align { ptr: Expr, ty: Ty },
    Allocated { ptr: Expr, ty: Ty, len: Expr },
    InBound { ptr: Expr, ty: Ty, len: Expr },
    Init { ptr: Expr, ty: Ty, len: Expr },
    ValidNum { target: Option<Expr>, predicates: Vec<Predicate> },
    // 其他属性按第 4 节逐项定义。
}

struct Evidence { origin: Option<Origin>, provenance: Provenance }
type Contracts = FxHashMap<Contract, FxHashSet<Evidence>>;
struct ContractDomain { contracts: Contracts, flags: Incompleteness }
struct ApiContracts { contracts: Contracts, flags: Incompleteness }
```

### 3.1 为什么不直接存 Rvalue

`mir::Place` 适合表示原始 MIR 位置；`mir::Rvalue::BinaryOp` 的子节点是 `Operand`，不能在消除临时变量后直接保存 `(n + 1) * 2`，也没有带依赖的未知值。当前 nightly 的 `Operand` / `Rvalue` 不能直接派生为标准 `Eq + Hash` 语义键。按 rustc GVN 的 `AddressBase`、`Value` 思路表达符号位置和递归值，不依赖其私有实现。

- **原始 MIR**：继续让 rustc 处理 `Place`、`Operand`、`Rvalue`、类型及投影。只在进入符号代入时转换。普通位置能无损映射回 MIR 的，向 mutation/testgen 返回原生 `Place`。
- **位置规范化**：`Deref` 只出现在 `PlaceBase::Deref`，尾部 projection 不再包含 `Deref`。逐个处理 MIR 投影；遇到解引用时，用已构造位置的 `Read` 作为下一层指针。`(*p).f` 和 `*(p.f)` 必须不相等。
- **投影白名单**：精确支持 `Field`、`Downcast` 和规范化的 `Deref`。未支持的动态索引、切片等降级并保留最长可表达前缀和所有索引依赖；不能直接复用 mutation 截断后的父位置作为精确值。已证实的常量偏移在 B 阶段单独处理。
- **常量**：保留 `mir::Const::{Ty, Val, Unevaluated}` 的类型、指针身份、偏移和必要的宽指针元数据。属性中的无类型数学整数不能擅自按 `usize` 截断；若没有语义等价的 MIR 类型，保留独立的数值字面量。MIR 与属性同值常量需经一致的比较规则，尤其是长度 `1` 和数组边界。
- **操作符**：MIR 来源优先用 `BinOp`、`UnOp`、`CastKind`；`Min/Max` 等没有对应项的属性运算保留独立表示。不能把 checked、wrapping、带溢出标志的运算都映成普通加法。无法准确表示时按依赖降级。
- **遍历**：只保留一个递归框架，覆盖 `Len/Binary`、`Cast/Unary`、解引用基值和未知依赖。一次代入只访问原树，不能再次替换刚插入的调用方局部。`Unknown` 中的依赖要可重映射，但不能作为精确候选参与运算。
- **终止性**：保留 `MAX_PROJ_LEN=8`、`MAX_EXPR_DEPTH=8`、`MAX_TRANSFER_COMBOS=64`、`MAX_QUERY_DEPTH=32` 和 mutation 的 `MAX_CANDIDATES=4`。投影计数跨越拆开的 `Deref`，不因重新分层重置；表达式深度覆盖所有递归边，普通 MIR 投影不重复收费。未知依赖只存有限的规范化路径，不能嵌套无限增长的表达式。

参考所用工具链：`rustc_middle/src/mir/syntax.rs:1163`、`:1303`、`:1363`；`rustc_middle/src/mir/consts.rs:212`；`rustc_mir_transform/src/gvn.rs:222`、`:230`。这些行号对应 `nightly-2026-09-15`，迁移时核查目标 nightly 的实际定义。

### 3.2 公开结果与身份

- `Contract` 的结构（含 `Unknown` 的规范化依赖）决定语义身份。不将来源、调用路径、渲染文本或插入顺序写入键；不以 `Debug` 文本实现等价。
- `Evidence` 将 `origin` 与一条 `provenance` 绑定。不能把二者拆成两个集合后求笛卡尔积。保留源函数、调用点和最外层复合来源。同一条件走两条路径只转移一次，两条证据都保留。
- `ContractDomain` 可包含当前函数局部。`ApiContracts` 字段私有，暴露只读的 `contracts()`、按条件读取证据、`flags()`、`dependencies()` 和 `input_places()`。外部调用者不依赖容器类型。保留 `query_contracts(def_id, args) -> Rc<ApiContracts>`。
- `dependencies()` 返回所有可识别的语义输入，包括外部状态；`input_places()` 只提供根为参数 `1..=arg_count` 的去重 MIR 位置。`_0` 可出现在结果表达式中，不是 testgen 可控输入。局部分析快照和外部只读摘要共用同一种映射，不做相互复制的镜像结构。

## 4. 属性映射与兼容策略

`verify/contract/spec.rs` 当前有 31 个 `PropertyKind`，包含 `Unknown`；现有 12 个分析变体对应 11 个具体属性，`NonOverlap` 有两种形状。区分**模型能表示**、**转换已支持**、**允许发布**，不能因为补齐枚举就自动改变报告覆盖率。

| 映射组 | 属性 | 迁移要求 |
|---|---|---|
| 已有指针与范围 | `NonNull`、`Align`、`Allocated`、`InBound`、`Init`、`Typed` | 保留已有字段与类型检查；短形式、附加参数、纯类型目标按 builder 的实际输出单列测试。 |
| 已有专项 | `NonOverlap`、`ValidString`、`ValidCStr`、`Unwrap`、`ValidNum` | 保留两种 NonOverlap、两种 ValidNum、variant 名、谓词次序及嵌套表达式。 |
| 其他值、关系、可达性 | `Null`、`Owning`、`Opened`、`Unreachable`、`NonVolatile`、`Alias`、`Alive`、`Pinned` | 各自定义独立的强类型变体及转换决策；不得把布尔 guard 误报为无条件的调用要求。 |
| 类型与布局 | `Size`、`NoPadding`、`Trait`、`ValidTransmute`、`SplitTransmute`、`ContainNoType`、`NoRawPtr`、`NoInternalMut`、`UniInternalMut`、`AtomicUpdate`、`RefSend` | 明确类型、标识符、表达式等字段。纯类型条件不伪造输入依赖，不因无值参数而改变 testgen 权重。 |
| 未定义语义 | `PropertyKind::Unknown` | 显式处理为不支持的属性；不同于已知 Contract 中的 `Expr::Unknown`。 |

- [ ] 对 `PropertyKind` 做穷尽匹配，禁止顶层 `_ => None` 隐藏新属性；按 `builder.rs` 产出的 `AtomProperty.args` 校验形状，而不是直接照搬源码标签的参数表。每种具体属性都有设计归属；暂未启用的转换显式列出原因，不引入万能字符串变体。
- [ ] A 阶段保持当前提取范围：`And/Or` 都收集可表示的候选，不代表候选全部必须成立。外层 origin 优先，`for_each`、不支持形状和不支持分支不影响兄弟分支。保留 `contract_typed_skips_type_targets_before_signature_filtering` 的约束。
- [ ] 新增属性的**实际输出**按组另做语义验收，至少有正例、非法形状、跨调用代入及明确的依赖规则。未验证前不改变默认结果；不改变 verifier 的 `Precond/Hazard/Option` 解释。

## 5. 依赖、地址与统一代入

### 5.1 依赖的定义

以契约判定为观察点：某个输入或外部状态改变后，若可能改变条件是否成立，就必须保守地纳入依赖。不是精确的最小因果集合；分析不知道时允许多保留，不允许静默漏掉。候选是否可达与谓词真假是不同问题，本轮不增加全程序路径条件求解。

| 属性 | 需要观察的内容 |
|---|---|
| `NonNull(p)`、`Align(p, T)` | 指针值、地址计算中的基址与索引；不因读取所指字节而增加依赖。 |
| `Allocated`、`InBound` | 地址、范围长度、有关分配的有效性及边界，不把任意字节内容当成长度。 |
| `Init`、`Typed`、`ValidString`、`ValidCStr` | 按属性分别观察初始化状态、值有效性或内容，以及所需的地址和范围。不能把所有写入值都视为影响所有属性。 |
| `NonOverlap`、`ValidNum`、`Unwrap` | 分别观察两个地址及跨度或索引、数值各操作数、目标的判别值。 |

`Contract` 决定观察方式，`Expr` 执行位置和值遍历，数据流负责穿过写入和调用。区分“读指针的值”“计算位置地址”“观察目标存储状态”。例如 `&raw const (*p).f` 需要读取 p 并计算偏移，不自动读取字段内容；`*p = v` 是写入，取 `&raw mut *p` 本身不是写入。

**不可绕过的正确性检查**：`x = y` 不会把 `&x` 变成 `&y`，但通过 `&x` 检查内容时可能需要追溯 y。单纯遍历最终地址树无法恢复这条历史。对已确定的写入先转移相应的内容观察；无法精确表达时把受影响的观察降为携带来源的 `Unknown`，保留同一契约其余确定部分。若仍需保留精确地址及其额外内容来源，先在分析期保留对应的观察信息，证明可以无损归约后才能删除旧通道。**不允许把丢失的依赖移入 Evidence，也不允许把依赖集合当成候选值。**

### 5.2 统一规则

| 事件 | 目标行为 |
|---|---|
| `x = y` | `Read(x.f)` 变 `Read(y.f)`；`AddrOf(x.f)` 仍为原存储地址；`AddrOf((*x).f)` 跟随指针值。此处 `AddrOf` 是 `Ref` / `RawPtr` 的统称。 |
| `x = &raw const y` | `Read(x)` 变为取址；`Read((*x).f)` 可归约到 `Read(y.f)`。存储地址和引用指向的对象不得混用。 |
| `&*p`、`&raw const *p` | 仅在类型、借用种类、元数据及可用语义允许时折叠；不能仅凭一个 `Deref` 就消除转换。保留 `FakeForPtrMetadata` 的区别，不由裸指针推断引用保证。 |
| `Unknown([x])` 遇到 `x = y + z` | 变为 `Unknown([y,z])`；遇到标量常量赋值变为 `Unknown([])`，仍是未知值。去重后顺序不影响 Eq/Hash。 |
| 写入 `s.f` | 覆盖的部分追溯 RHS，严格父位置保留未写部分，兄弟字段不变；可能别名时保留写前位置及可能来源。未知调用和间接覆盖不能留下虚假的精确值。 |
| 实参代入 | 只代入 callee 形参槽，同步一次完成；`_0` 约束不作为 caller 前置条件。按值形参自身的栈地址不能替换成调用方实参的存储地址。 |
| 返回关系代入 | 先匹配 `_0` 的精确投影，再取最长前缀；只用 `ValueSet::is_precise()` 的穷尽集合。相同目标身份共用一个候选，独立身份才做笛卡尔积。单个身份中任一候选失败则整体降级该身份。 |
| 超限、未知返回、不可表达投影 | 先收集依赖再降级，保留未受影响的叶子。getter 代入失败保留原式交给通用转移。仅有依赖没有值身份时，空积仍执行一次。 |

保留 `CallInputs` 作为实参和依赖回退入口；能由 `Expr` 准确表示的 `Replacement`、`TransferCandidate` 字段在迁移后删除。失败策略不能因共用遍历而合并。所有类型、字段投影和 MIR 常量只在进入查询语境时实例化一次，贯穿根 `TypingEnv`；位置编号始终属于当前函数帧。

## 6. 外部可见性和最终校验

`ContractDomain::finalize` 是本地 MIR 的归约入口；最终由 `ApiContracts` 的受控构造入口验证。标准库 JSON 叶子、无 MIR、递归底值和截断结果也要满足结果不变量，不要求注解函数一定存在本地 `Body`。

1. 先执行转移时的来源证明，再在函数入口 `sanitize_final`，两者都仅删除已证明成立的条件。关闭 sanitize 仍执行精确的切片指针和长度代入。未知 layout 不得当作 0 或 1；packed 字段存储不继承字段中引用的对齐保证。
2. 归约所有表达式、符号解引用基值、投影中的索引以及 `Unknown` 中的依赖。逐项检查类型与位置上下文，禁止临时 local、外来形参编号或未转换的索引泄漏。能降级的只降级对应叶子；无法保守表示时保留相应 incomplete 标志，不能伪装成无依赖。
3. A 阶段沿用生存规则：至少有一个确定的签名位置，`_0` 或 `1..=arg_count`；只有 `?` 或纯标量的条件不能靠隐藏依赖“复活”。B 阶段扩展到能识别的外部存储位置。按值形参的**值**可见，但其栈槽地址并非外部地址。
4. `partial` 由契约中是否存在 `Unknown` 派生；汇总 `recursion`、`indirect_call`、`unresolved_local`、`unsupported_assign`、`unknown_return`、`partial_contract`，不清除已传播的标志。只带标志的实例仍可展示。归约合并键时合并全部对应证据。
5. 发布前的校验在正常构建也生效，不仅是 `debug_assert!`。无有效签名及无外部依据的 `NonNull(?)` 不作为可检查条件。testgen 只得到可控输入，不能把静态变量或返回值编码成参数号。

### B 阶段：固定地址与外部状态

- 区分 `*const T` 的只读指针类型、整数形成的固定地址、静态分配地址及其存储内容。`&GLOBAL` 是地址值，`GLOBAL` 是对存储的读取。固定地址不等于已分配、可读、可写或对齐。
- 在 `local_operand`、cast、getter 和返回候选路径保留 MIR 常量，不只调用 `try_to_scalar_int()`。优先用 `ConstOperand::check_static_ptr`，再按需要识别 `GlobalAlloc::Static/Memory`、未求值常量和 `ThreadLocalRef`。`check_static_ptr` 只给出静态项身份，不代表偏移为零。不能把初始化器内容当成可变静态的运行时值。
- 静态名与偏移可稳定显示，例如 `&BUF`、`&BUF + 1`。避免把编译会话的 `AllocId` 或进程地址写成跨会话身份。数字地址保留转换及来源限制；不可确定时保守降级，不补造指针 provenance。常量指针的内存来源与契约的调用路径 `Provenance` 无关。
- `BUF: [u8; 4]` 从基址和从第 1 字节开始取长度 n，必须能区分两个起点，依赖都包含 n。要求保留范围条件，不要求本轮直接求解 `n <= 4` 或 `n <= 3`。
- 标准库标注带来的未证明外部条件即使没有可控参数，也不能仅因 `input_places()` 为空而消失。对已证明条件可正常过滤。直接 `SLOT = x` 或 `return SLOT` 不凭空添加 `Init` 等前置条件；如果要报告全部外部读写，另在 mutation/effect 设计中扩展可观察根。

## 7. 收敛、缓存与报告

- **函数内**：同键证据取并集。键、标志或证据有新增时 `join` 都要通知工作队列，否则后到达的分支路径会丢失。纯代入或过滤按 Contract 键执行，不按证据条数重复执行。
- **过程间**：保留 `QueryKey=(DefId, GenericArgsRef, TypingEnv)`，轮次摘要还区分深度。回边读取上一轮结果，当前轮所有参与者按语义键和 flags 比较；增长的递归路径不参与收敛。不能只比较 map 长度。保留当前有限轮次产生的见证，不枚举无限递归路径。
- **发布**：不把临时轮次或被深度截断的摘要写入完整根缓存。保留已有注解声明优先、具体 trait 实现解析、未知分派标记，以及 mutation 查询的根环境传递。
- **展示**：内部不能按渲染字符串判等。报告沿用 `(contract 文本, origin)` 聚合、路径保序去重、依赖并集和 partial 标记；先确定遍历顺序再合并。多个隐藏依赖不同但都显示为 `?` 的条件只在展示时合并。`--glob`、`--mono`、`--disable-sanitize`、`--dump`、空 mono 分组、JSON 字段及统计口径不变。
- **依赖兼容**：既有 JSON `depends` 保持可控输入位置约定，外部位置先由契约文本和内部语义依赖保留，不偷偷改变 testgen 的评分单位。`num_contract` 统计实际报告项；`num_sanitize` 仍按关闭过滤的对照查询计算，不能用语义键数或路径数替代。

## 8. 按顺序交付的任务

每项完成后保持可编译、跑对应测试、记录差异。每次只迁移一个行为维度。可回退到上一项的实现，不回滚用户工作，不提交临时对照代码。

### P0 · 冻结当前行为

- [x] 在独立 worktree 记录 HEAD、当前源码差异、工具链和测试前的生成文件状态，不把裸 `HEAD` 当作基线。
- [x] 冻结六组报告和文本、mutation、testgen 等共 21 份输出。主审对照上一轮的六组 JSON 及第二次采集结果，均一致。
- [x] 新增 `contract_addresses` 夹具，覆盖菱形调用的路径与来源配对、隐藏依赖和 B 阶段的地址反例。两项新断言经修正后独立复跑通过；B 阶段不锁定错误输出，组合上限由 P3 验证。

### P1 · 收窄对外接口，暂不换存储

- [x] 在 `contract.rs` 给现有 `ApiContracts` 增加只读访问和 `input_places()`，先由旧 depends 实现。三个 testgen 消费点已迁移；评分保留完整字段路径，关系及覆盖分母按参数号去重。
- [x] 限制直接构造，`mod.rs`、`query.rs` 和 dataflow 通过接口读取。主审核对 7 份文件差异，独立复跑契约库测试 4/4；对照报告 21/21 一致，相关集成 122/122 通过。全库 18/19，仅第 10 节的已知失败。

### P2 · 独立 Contract 与递归 Expr

- [x] P2a 主审通过：移除独立的未使用枚举，`Contract` 内联字段；`convert_atom` 穷尽 31 项，30 种具体属性可按支持形状转换，`Unknown` 拒绝。`is_candidate` 只发布原 11 种属性（12 个变体）。主审复跑库测试 4/4，核对 21/21 份输出一致。其余属性未启用跨调用发布。旧单条包装只作为迁移载体。
- [x] P2b：在 `api_contracts/expr.rs` 实现 `Read/Ref/RawPtr/Cast/Const` 与 `Unknown`。原生路径只存 MIR `Place`，仅非原生符号位置使用 `Deref`；统一遍历、实例化、深度/投影限制与渲染。非标量地址接入留到 P5。
- [x] P2b：迁移 mutation 的 `ValueSet`、模板、算术、打印和 testgen 导入。主审核实定向库测试 7/7、21 份报告逐字节一致、隔离集成测试 122/122。额外发现的别名投影漏依赖独立记录在 P5，不计入本步已修复项。

### P3 · 统一代入，双算依赖

- [x] 局部、实参、getter、返回值、覆盖写及签名归约已共用表达式遍历，保留各自的失败策略、返回值穷尽性和 `_0` 拒绝规则。
- [x] 调试构建提供独立旧依赖对照，不用旧 depends 回填新结果。固定夹具 34,531 次检查（实际深度截断 27）零差异；主审另用关联候选与槽位重赋值探针验证。修复前钩子实际检出 84 条和槽位漏项，修复后探针 1,674 / 908 次检查零差异，JSON 与 P2b 逐字节一致。
- [x] 覆盖 Unknown、同身份多候选、64/65 组合、空积、父子字段/别名、getter、深度和投影上限。主审独立复跑库测试 7/7、隔离集成测试 122/122，21 份报告一致。旧 depends 仍保留，待 P4 原子删除。

### P4 · 按语义键组织域与证据

- [x] 已切换到确定顺序的 `ContractSet = IndexMap<Contract, EvidenceSet>`，Evidence 成对保存 origin/provenance。删除单条 `ApiContract`、手写 Hash、完整 depends、旧返回依赖重算、候选依赖副本及 P3 调试钩子。testgen 输入由表达式和 Unknown/Observed 派生。
- [x] join 对新增键或证据返回 changed；转移按键执行一次，过滤删除整组证据，递归收敛只比较键和 flags。输出前沿用 P0 排序键，避免哈希迭代影响报告和见证顺序。
- [x] 主审核对证据配对、同键转移、未知依赖键及互递归/截断；两次独立采集均 21/21 一致，frame/slot 探针一致，库定向 10/10、隔离集成 122/122。全库 24/25，仅已知评分断言失败。规模性能测量留 P6。

### P5 · 修正地址、内容与外部状态语义

- [x] P5a：`MutationDomain::project_value` 先继承 `v.impact`，再累积 join 的字段输入，不再覆盖依赖。别名投影回归保留 alias impact 与字段输入；主审复验直接、引用、裸指针和副本读取均保留 n。`loop_accum` 的 k 经 Range.end → Iterator::next 实参进入既有未知调用失效规则，更新一条断言及快照一行并注明理由。其余 19 份基线报告不变，主审隔离集成 122/122，frame/slot 探针不变。
- [x] P5b1：按值形参栈槽不再充当外部地址锚点，逐叶子降级为保留内容来源的 Unknown，不丢弃同契约的其他输入指针或长度条件。take_local/take_copy 不发布栈槽伪契约，copied_pointer 正例不变，混合长度条件保留 partial。testgen need_whole 评分相应从 1 降为 0，引用字段正例不变。主审复跑库定向 10/10、隔离集成 124/124；除该评分及 P5a 两行外，冻结报告不变，静态地址输出未变。
- [x] 按属性区分直接 MIR 部分写：地址/对齐及分配范围的 Ref/RawPtr 地址跨内容写保留，len 仍按写传播；仅精确同位置、同类型、单元素写移除已满足的 Init/Typed。OverwriteMode 将 DirectAssign 与未知调用/返回等 Conservative 严格分开，未放宽 deallocation 或未知调用。write_field/partial_write 保留四项真实条件，任意 len Init 与 maybe_alias 不放宽。主审隔离集成 129/129，受管快照与当前 simple JSON 完全一致。
- [x] P5b2：保留静态 MIR 常量指针和固定字节偏移，支持静态读写、固定数值地址及可证明的常量索引。稳定显示 SLOT、BUF、BUF + 1 bytes、WIDE + 2 bytes 和数值地址，不泄漏 AllocId/DefId 调试串；零输入外部条件可发布，testgen 输入仍只用 MIR Place。from_end、动态非常量索引、其他分配及 unsized 目标保守降级。主审复跑集成 128/128，六组常规基线不变。
- [x] 常量指针入口、跨私有调用/标准库叶子传递、固定偏移、静态读写和数值地址均有正反例；直接静态读写和 plain_number 不新增条件，未识别外部内存保守降级。P5b1/b2/b3 的可观察差异均逐项记录，testgen 仅接收可控输入。
- [x] testgen contract-score、参数身份、mutation-use 与覆盖统计随全套回归验证；仅按值栈槽伪契约消失导致 need_whole 的预期评分和 contract 标记有理由地减少，其余字段/引用正例保持。

### P6 · 清理与交付

- [x] P6 审查未发现需要保留的调试代码或迁移残骸，生产源码无额外清理 diff。P3 双算和旧 depends 已在 P4 删除；Expr、独立 Contract、ContractSet/Evidence 保持既定设计。最终 rustfmt 与 git diff --check 通过，无测试生成物混入受管目录。
- [x] 最终定向库 9/9，排除已知评分断言后全库 24/24，原全库仅该旧断言失败；独立集成 129/129。P6 后 21 份报告与 P5 逐字节一致。受控 1/4/8 层分支链均为 6 个语义键、6 个报告项，见证分别 12/96/1536（每键 2/16/256）；plain wall 0.47/0.49/0.67 秒，最大 RSS 约 132/135/139 MiB。主审从 JSON 独立重算计数。路径仍指数增长，不作压缩或普遍性能承诺。证据在 target/p6-final/。

## 9. 最低回归矩阵

| 场景 | 必须断言 |
|---|---|
| `contract_property_candidates`、Typed 的 type-only 目标、非法形状、`Or` | 属性映射穷尽、候选兄弟不丢、origin 不串、原有支持范围不变。 |
| `contract_preserves_expression_and_argument_identity` | 不合并不同算术分组与解构参数。`size_of`、`align_of`、`Min/Max`、数值常量不因迁移失真。 |
| `contract_dump_json_depends`、`contract_sanitize_slice_len_depend_json` | `Init(p,u8,?)` 对矩阵保留 `*(data),i,j,p`；对切片保留 `p,s`；不同 `Unknown` 身份独立，顺序不同的相同依赖集合相等。 |
| `contract_deep_projection_preserves_partial_and_dependencies` | 超过 8 层保留 `Init(p,u8,?)`、`p` 和可表达字段前缀，不恢复错误的精确值。 |
| `contract_ret_transfer_*` | `q` 同时作 ptr 和 len 时只允许同候选；前缀投影、地址、泛型、未知返回和仅依赖路径保留。补 64 / 65 组合边界的单元测试。 |
| `contract_sanitize_*`、`contract_packed_reference_field_address` | 开关成对核对；同类型对齐、未知长度数组、空切片、packed 存储、非标准库同名类型、高对齐 ZST 不误删。 |
| `contract_*recursion*`、`contract_depth_cutoff_*`、`contract_loop_expression_growth_is_bounded` | 终止、单查和全量一致、浅层缓存不受截断污染、路径不参与语义收敛。 |
| 泛型换位、相同投影不同根环境、trait 分派 | 不重复实例化，不泄漏 callee 类型，不 ICE；有注解的 trait 声明优先。 |
| 新增：`x=y` 后分别读取值、取 `&x`、取 `&*x`、取字段地址 | 复制值不等于复制存储身份；局部副本不凭空给调用方增加栈槽对齐义务。 |
| 新增：同一地址仅改变字节内容、部分写和不确定别名 | 地址型条件不凭空依赖写入值；内容型条件保留可能来源。对照直接访问和跨函数访问。 |
| 新增：静态读写、`BUF` / `BUF[1]`、固定数值地址、普通整数 | 地址身份与偏移可区分，长度 n 仍是输入；不把整数当成已分配地址，不把直接写入误报成读取旧值的契约。只编译分析，不执行裸地址操作。 |
| 新增：菱形调用、相同键不同来源、相同文本不同隐藏依赖 | 保留所有已见 `(origin, path)`，不产生错误组合；输入并集正确，报告次序稳定。 |
| mutation / testgen / CLI | `ValueSet` 未知与精确值不混淆；参数、字段、评分、覆盖统计、flags、mono、glob、JSON 结构不回退。 |

现有集成断言在 `rapx/tests/suites/analyze.rs`，testgen 回归在 `rapx/tests/tests.rs`。新用例优先复用现有夹具；静态与地址组可单独建 `rapx/tests/analyze/contract_addresses`，避免混入旧统计。新增反例使用 `run_with_watchdog`，负断言必须同时有成功退出及正向对照。

## 10. 验证与发布门槛

在 worktree 根目录运行，不改 `rust-toolchain.toml`。以下是实施时的命令，不是本计划已经执行的结果。

```bash
export RUSTUP_TOOLCHAIN=nightly-2026-09-15
export CARGO_NET_OFFLINE=true  # 本机已有依赖缓存
cargo build -p rapx --bins
cargo test -p rapx --lib -- api_contracts --test-threads=1
cargo test -p rapx --test tests -- contract_ mutation_ test_testgen_contract test_testgen_mutation --test-threads=1
cargo test -p rapx --lib -- --test-threads=1
```

用同一脚本分别对基线、A 和 B 采集报告；每次先重建本工作树的两个二进制。命令示例：

```bash
set -eu
root=$PWD
out=$(mktemp -d "$root/target/contracts.XXXXXX")
export PATH="$root/target/debug:$PATH"
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib:${LD_LIBRARY_PATH:-}"
report() (
    fixture=$1; name=$2; shift 2
    cd "$root/rapx/tests/analyze/$fixture"
    touch src/lib.rs
    timeout -k 5s 60s "$root/target/debug/cargo-rapx" rapx analyze contract "$@" --dump "$out/$name.json"
    test -s "$out/$name.json"
)
report contract_simple simple
report contract_simple simple-raw --disable-sanitize
report contract_nested_env nested
report contract_nested_env nested-raw --disable-sanitize
report contract_recursion recursion
report mono mono --mono
printf 'reports: %s\n' "$out"
```

- **防假绿**：Cargo 指纹不包含 RAPx 二进制；手动运行要刷新夹具时间戳、校验退出码和本次新生成的报告。共享 dump 的集成测试串行执行，生成文件与用户已有快照分开处理。
- **A 门槛**：固定工具链、固定夹具下，对比 API/mono 成员和顺序、文本、origin、完整路径、depends、partial、六个 flags、options 和 stats。当前六组 `num_contract` 分别为 `284 / 346 / 78 / 86 / 57 / 6`，只是快速检查，不能代替逐项 diff。语义对比应在渲染前另做，避免展示合并掩盖缺陷。
- **B 门槛**：只接受带回归样例的定向差异；逐项指出旧结果、新结果和错误原因。不能通过删测试、清空 flags、缩短来源列表或笼统忽略排序来达标。
- **已知例外**：上一轮相关集成测试 120/120；库测试 16/17。`rapx/src/analysis/testgen/contract_score.rs:89` 原有测试期望 `2.5849624`，实现为 `3.0`，已在基线独立复现。必须报告这项失败，不顺手改权重或放宽断言。新增用例后按实际测试数汇报。
- **规模检查**：用 1、4、8 层双分支链记录不同条件数、见证数、同键转移次数、时间和峰值内存；分开测无 dump 与 dump。语义去重不等于路径压缩，输出所有见证仍可能指数增长。没有测量不承诺性能倍数。
- **收尾**：仅对改动文件执行适用 edition 的 `rustfmt --check`，再执行 `git diff --check` 和 `git status --short`。不修改原工作区、工具链或评分策略，不自动提交。

## 11. 参考与后续边界

- [MIR 契约分析原始设计](../specs/2026-10-11-mir-dataflow-api-contracts-design.md)
- [跨调用返回值转移](../specs/2026-10-19-contract-return-transfer-design.md)
- [mutation 关系](../specs/2026-10-18-mutation-relations-design.md)
- [testgen 的依赖匹配](../specs/2026-11-15-testgen-contract-guided-weight-design.md)
- [sanitize 规则](../specs/2026-11-25-contract-sanitize-design.md)

不在本轮实施：全量 GVN、表达式 DAG/驻留池、无限递归路径枚举、完整别名或路径敏感求解、通用外部 effect 报告、新 CLI 模式。若规模测试证明证据存储是瓶颈，再单独设计路径后缀共享。若依赖对照尚未通过，保留可验证的过渡实现并明确阻塞样例，不宣称已完成简化。
