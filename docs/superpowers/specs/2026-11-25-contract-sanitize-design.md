# Safety Contract Sanitize Rules

日期：2026-11-25
分支：contract-fuzz
状态：设计讨论已完成；待 builder check 与实现计划

## 背景与目标

`api_contracts` 通过 MIR 反向数据流，把 callee 的 safety contracts 归约为 caller 参数上的前置条件。部分 contract 已经由指针的产生方式或 Rust 类型不变量保证，继续输出会让下游重复检查，也会制造无意义的 `unresolved_local` / `partial_contract` 标记。

本次增加 sanitize：只在能够证明 contract 对所有有定义的 Rust 执行必然成立时删除它。无法证明时保留原 contract 和原有数据流行为。

例如：

- `p = r as *const T`，其中 `r: &T`：`p` 必然非空。
- `p = nn.as_ptr()`，其中 `nn: NonNull<T>`：`p` 必然非空。
- 最终 contract 的指针表达式是 `a.b.ptr`，且该 place 是 `NonNull<T>` 内的 raw-pointer field：它必然非空。

“有定义的执行”是 soundness 边界：通过 `NonNull::new_unchecked(null)` 制造无效值本身已经是 UB，不妨碍使用 `NonNull<T>` 的类型不变量。

## Goals

1. 将引用来源和 `NonNull` 来源的 sanitize 作为 transfer function 的一部分执行。
2. 数据流结束后，再以类型不变量做一次兜底 sanitize。
3. 支持数组/切片引用的精确范围事实：数组常量 `len <= N`，切片 `len == Len(source)`。
4. sanitize 后的 callee query 结果进入 cache，避免 caller 继续传播已满足的 contract。
5. sanitize 本身不新增 incomplete flag；其他 contract 产生的 flags 原样保留。
6. 用正例和负例覆盖每一条规则，尤其防止误删 `Align`、`Init`、`Allocated`、`InBound`。
7. 规则实现与数据流替换逻辑解耦，后续增加 sanitize rule 时不需要修改 substitution、kill 或结果输出框架。

## Non-goals

本次不实现：

- 非零常量地址、空范围、ZST、`MaybeUninit` 或 `ValidNum` 常量求值规则。
- `Box`、`Rc`、`Vec`、`String` 等容器 API 的独立来源建模。
- 除数组常量上界和切片 `Len(source)` 等式以外的长度/范围算术。
- 指针偏移算术、写入后的初始化事实。
- 分支、断言或其他路径敏感 sanitize。
- 新增 JSON 字段、配置开关或 sanitize reason 报告。
- 为尚未出现的规则引入动态插件、注册表或通用规则 DSL。

现有 `Vec` 等类型中只有最终投影链明确进入编译器已知的 `core::ptr::NonNull` 时，才适用通用 `NonNull` type invariant；这不是容器 API 建模。

## 总体结构

### 第一层：transfer-time sanitize

在 statement / call-return 的 transfer 中，先利用当前 MIR 操作刚建立的事实删除 destination 上的 contract，再对剩余 contract 执行原有 substitution、penetration 或 kill。

只在 contract 的指针参数恰好是 `CNumExpr::Place(Place::from(destination))` 时适用。destination 仅出现在 `depends`、带有额外 projection、或嵌在其他表达式中，都不能仅凭此规则删除 contract。

先 sanitize 再做原有 transfer，避免已满足 contract 被降级为 `InternalLocal` 或触发 incomplete flag。未删除的 contract 必须走与现在完全相同的 transfer。

### 第二层：final type-invariant sanitize

`run_body_dataflow` 得到入口 domain 后，在以下步骤之前执行 final sanitize：

1. out-of-signature place 转 `InternalLocal`；
2. `has_signature_place` 存活检查；
3. incomplete flag 标记。

final pass 重新应用所有能由最终类型和表达式结构证明的规则，用于覆盖 transfer 中遗漏的来源。首版包括 `NonNull` direct/field invariant，以及引用 place 已经直接表达为 `&[E]` / `&[E; N]` 时的数组/切片范围规则。由于它在 `analyze_body` 返回前执行，caller 查询到的 callee 结果已经 sanitize；不是仅在文本/JSON 输出阶段隐藏 contract。std/core 的 JSON leaf 没有 MIR transfer 或 body type 可供检查，因此不单独 sanitize；其 contract 传播到本地 MIR body 后由该 body 的 transfer/final pass 统一处理。

所有类型、place projection 和 layout 判断必须复用当前 query 传入的 `typing_env`。不得用 nested callee 自己的环境重新 normalize caller 的泛型投影。

## 扩展性设计

sanitize 逻辑集中在专用模块中，数据流代码只负责两件事：从当前 MIR 操作提取**结构化来源事实**，以及调用统一的 contract 过滤驱动。规则本身不访问或修改 `ContractDomain` 的替换、kill、flags 和输出逻辑。

首版事实包括引用来源（destination、referent `T`、数组长度或切片 `Len(source)`）、`NonNull` getter 返回值，以及 final pass 的类型不变量。每条规则实现为一个可独立测试的 contract-level 判定；判定结果为 `Option<SanitizeReason>`，`Some(reason)` 表示 contract 被该规则保证并删除，`None` 表示保留。驱动统一根据 verdict 保留或删除 contract。

`SanitizeReason` 只存在于内部（例如 reference-non-null、reference-align、reference-range、nonnull-getter、nonnull-type-invariant），用于单元测试和调试，不加入报告 schema。规则单元测试可以断言命中原因；集成测试断言最终 contract 与 flags。新增规则时，应只增加事实/上下文数据、对应判定规则和测试，不改动 substitution、kill 或结果提取框架。当前规则集合很小，使用普通 Rust enum/match 和函数即可，不抽象成 trait 对象或动态注册表。

## Transfer-time 规则

### R1：引用值 cast 为 raw pointer

识别现有 statement transfer 已支持的地址保持转换：source operand 类型为 `&T` 或 `&mut T`，destination 类型为 raw pointer。

设 source referent 为 `T`，destination 为 `p`，删除：

- `NonNull(p)`：有效引用必然非空。
- `Align(p, U)`：当 `U == T`，或双方 layout 可确定且 `align_of<U> <= align_of<T>`。
- `Init(p, T, 1)`、`Allocated(p, T, 1)`、`InBound(p, T, 1)`：contract 类型必须与 source referent 完全相同，且 len 恰好为 `CNumExpr::Const(1)`。
- source referent 是数组或切片时，元素类型的范围 contract 改由 R4 判断；空切片不保证 `len == 1`，不能用单元素规则误删。

`U == T` 允许泛型同类型直接证明对齐；只有无法取得 layout 时才保守保留，不得把未知 layout 当作 0 或 1。

MIR local type 属于被分析 body 的泛型 frame，而 contract 中的类型已经实例化到当前 query frame。比较前必须用当前 query 的 `generic_args` 和 `typing_env` 实例化 source referent `T`；contract 一侧使用已有实例化结果。layout 查询同样使用该 typing env，不复用会自行构造 `post_analysis(caller)` 环境或把未知 Param layout 映射成 `(0, 0)` 的 helper。实例化或 layout 失败时不 sanitize。

不得使用 `size_of` 判断 `Align`。例如高对齐 ZST 的 size 为 0，但引用来源仍可能不满足它的对齐。

### R2：对引用 referent 使用 raw address-of

识别 MIR 中的 raw address-of dereference，例如：

```text
_2 = copy (_1.0: &T);       // 字段中的引用常先被复制到临时变量
_0 = &raw const (*_2);

// 或直接出现投影形态：
_0 = &raw const (*(*_1).f)
```

一般判定是：source place 的最后一个 projection 是一次 `Deref`，而该 `Deref` 之前的 prefix place 类型为 `&T` 或 `&mut T`。prefix 可以是普通临时 local，也可以包含 `Field` / `Deref`，用于先取得存放在字段中的引用；不允许 `Index`、`Downcast`，也不允许最终 `Deref` 之后还有 projection。实现按 place 类型判断，不按 surface Rust 的 `b.f` 语法匹配。

对 destination（上例中的 `_0`）删除的 contract 与 R1 相同。

这里读取的是字段中保存的引用值，再取该引用 referent 的地址；引用的非空、对齐和初始化保证与字段在 outer struct 中的存储位置无关。packed outer struct 不改变 referent `T` 的对齐保证。

首版仍不推广到 `&raw const (*_b).field` 这类“取字段本身地址”的形态：最终地址是字段存储位置，packed field 和字段实际对齐需要额外布局信息。也不把 `&raw const _b`（指向引用对象本身）误认为指向 referent。

### R3：数组/切片引用的元素范围

当引用来源暴露的是元素指针而不是整个 referent 对象时，额外支持：

- source referent 为 `[E; N]`：元素类型为 `E`，长度上界是具体常量 `N`。
- source referent 为 `[E]`：元素类型为 `E`，长度事实是 `Len(source_place)`。

可删除：

- `NonNull(p)` 与 `Align(p, E)`：元素指针来自有效数组/切片引用。
- `Init(p, E, len)`、`Allocated(p, E, len)`、`InBound(p, E, len)`：
  - 数组来源：`len` 能求值为常量 `n` 且 `n <= N`；
  - 切片来源：`len` 表达式恰好等于 `Len(source_place)`。

`slice::as_ptr` / `slice::as_mut_ptr` 是引用来源暴露元素指针的标准 MIR 形态，按 R3 处理；这只是引用规则的载体，不扩展到 `Vec`、`String` 等容器 API。若 transfer 时 `Len(source_place)` 关系尚未归约出来，先保留 contract，由 final pass 在表达式归约后重试。

常量 `len == 1` 不能用于可能为空的切片；`len < Len(source)`、`len + k <= Len(source)` 等算术关系不在首版范围。

### R4：`NonNull::as_ptr`

在 call-return transfer 中，若 callee 是现有 `def_id::nonnull_as_ptr()` 集合识别的 `core::ptr::NonNull::as_ptr`，删除返回 destination 上的 `NonNull(destination)`。其他 contract 继续执行原有 call-result transfer。

`NonNull::as_mut` 返回 `&mut T` 而不是 raw pointer，不增加独立 getter 模型；后续引用 cast / raw address-of 由 R1/R2 覆盖。其他 `NonNull` 方法不在本次扩大范围。

## Final type-invariant 规则

final pass 对每条 contract 重试所有可由最终 place/type/expression 结构证明的规则：

### F1：`NonNull` 类型不变量

仅对 `NonNull(ptr)` 检查 `ptr == CNumExpr::Place(place)`，以下两种情况删除：

1. `place` 自身的类型是编译器已知的 `core::ptr::NonNull<T>`。
2. `place` 最终类型是 raw pointer（允许 rustc 新版本在 `NonNull` 内部使用的 pattern type 包装），并且其某个 projection prefix 的类型是 `core::ptr::NonNull<T>`；该 prefix 之后只允许 field projection，不允许继续 deref。

第二种情况覆盖 `a.b.ptr`、引用 deref 后进入 `NonNull` 再读取 pointer field，以及 `Vec` 内部投影恰好已经归约到 `NonNull.pointer` 的情况。

类型识别使用现有解析出的 std `NonNull` `DefId`，并排除 local-crate 同名 ADT。不能仅凭用户类型叫 `NonNull` 就赋予类型不变量。std 对 `NonNull` 的 re-export 最终指向同一个 core ADT，不受路径字符串影响。

其他 expression（包括 `InternalLocal`、`AddrOf`、算术表达式）在 F1 中保守保留。

### F2：引用与数组/切片结构

当 contract 的指针表达式本身仍是引用 place（address-of convention），按 R1/R3 重试：

- `&T` / `&mut T`：`NonNull`、同类型 `Align`、同类型且 `len == 1` 的范围 contract；引用 place 可以带 `Field` / `Deref` 前缀，例如 `s.f` 或 `(*s).f`。
- `&[E; N]` / `&mut [E; N]`：元素 `Align`，以及常量 `len <= N` 的元素范围 contract。
- `&[E]` / `&mut [E]`：元素 `Align`，以及 len 恰好为 `Len(同一 source place)` 的元素范围 contract。

final pass 不从无关 raw-pointer local 反推引用来源；只有最终表达式仍保留上述结构时才删除。

## 正确性约束

- 引用只证明其 referent 的非空、对齐和已覆盖范围；数组只到常量 `N`，切片只到精确的 `Len(source)`，不证明任意 len 或任意 cast 目标类型的对齐。
- `NonNull<T>` 只证明非空，不证明 aligned、initialized、allocated 或 in-bounds。
- sanitize 不删除同来源的其他 primitive contract；每个 `ApiContractKind` 独立判断。
- sanitize 不把其他分析步骤已经设置的 flags 清零。
- 不做路径敏感推断，不把某一分支的事实用于整个函数。
- 不做名称启发式，不从不支持的 rvalue / unknown return 推测指针性质。

## 测试设计

扩展 `contract_simple` fixture 和 contract integration tests，必要时更新 committed `api_contracts.json`：

### 正例

- `&T as *const T` 与 `&mut T as *mut T`：`NonNull`、同类型 `Align`、单元素 `Init` / `Allocated` / `InBound` 被删除。
- `&raw const (*r)` / `&raw mut (*r)`：结果与 cast 形式一致。
- 字段中的引用：源码中的 `s.f` / `(*s).f` 可能先被 MIR 复制到临时 local；无论直接投影还是临时 local，都按同一引用来源处理。
- `&[E; N]` 元素指针：常量 `len <= N` 时删除元素 `Init` / `Allocated` / `InBound`；`Align(p, E)` 删除。
- `&[E]` 元素指针：len 恰好为 `Len(source)` 时删除元素 `Init` / `Allocated` / `InBound`；`Align(p, E)` 删除。
- 同类型泛型 `T`：即使 layout 不是具体常数，也能删除同类型 `Align` 和单元素范围 contract。
- 嵌套单态化：root 调用 `f::<u8>(r: &u8)`，而 `f<T>` 内部把 `r` 转为 raw pointer；比较前实例化 referent 后，root 结果中不得继续传播已满足的 contract。
- `NonNull::as_ptr`：现有 `bar_nonnull` 的两条 `NonNull(ptr)` 都消失，`Align` / `Init` 保留，既有 unrelated flags 不被清零。
- final direct type：`NonNull<T>` place 上的 `NonNull` 被删除。
- final field prefix：现有 `bar_vec` 中进入 `NonNull.pointer` 的 `NonNull` 被删除，`Align` / `Init` 保留。

### 负例

- 普通 raw-pointer 参数（如 `make_slice`）的 `NonNull` 保留。
- 引用来源但 `len == 2`：`NonNull` / 可满足的对齐规则可删除，`Init` / `Allocated` / `InBound` 保留。
- 数组来源但常量 `len > N`：元素范围 contract 保留。
- 切片来源但 len 不是精确的 `Len(source)`（包括 `Len(source) + 1` 和空切片可能不满足的常量 1）：元素范围 contract 保留。
- 引用来源 cast 到更高对齐类型：`Align` 保留；高对齐 ZST 作为专门回归。
- `&raw const (*s).field`（字段本身的地址，而非字段中引用的 referent）：在 packed 或字段对齐未证明时，`Align` 保留。
- contract 类型与 referent 不同：单元素 `Init` / `Allocated` / `InBound` 保留。
- `NonNull` 来源上的 `Align` / `Init` / `Allocated` / `InBound` 不因 type invariant 被删除。
- local-crate 自定义同名 `NonNull`：不能删除其内部 raw pointer 的 `NonNull`。
- 带额外 projection、`InternalLocal` 或未知返回的表达式不误删。

测试应断言具体 contract 和 flags，而不只断言 API 是否出现，避免“整个 API 被跳过”造成假绿。

## 实现者可以决定的事项

- sanitize helper 放在 `dataflow.rs` 还是同模块的小文件中。
- 复用现有 place/type 遍历方式的具体实现。
- 在不改变上述语义的前提下，复用现有 `DefId`、layout 和 mutation-transfer helper。
- 测试 helper 的具体组织方式。
