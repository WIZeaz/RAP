# MIR Dataflow API Contracts 重构实现计划

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** 将 `rapx/src/analysis/api_contracts.rs` 从 callgraph DFS 重构为 MIR backward 数据流分析，产出以 API 参数表达、带 provenance 的 contracts。

**Architecture:** `query_contracts(def_id, generic_args)` memoized 查询为核心；std 函数走 JSON 标注（无标注则深入 MIR）；函数体内用 `rustc_mir_dataflow` backward 分析（Call terminator 实例化并集 + Assign 的 WP 代入）；递归用从 ∅ 出发的 Kleene 迭代逼近。place 直接复用 `mir::Place<'tcx>`（Local 编号约定：`Local(0)`=返回值，`Local(n+1)`=第 n 个参数）。每种 contract kind 的参数形状内联在 enum variant 中。

**Tech Stack:** Rust + rustc internal API（rustc_middle::mir / rustc_mir_dataflow），nightly 1.100.0-nightly (215a8af4b 2026-09-15)。

**Spec:** `docs/superpowers/specs/2026-10-11-mir-dataflow-api-contracts-design.md`（先读它）

## Global Constraints

- 工具链：repo 根 `rust-toolchain.toml`，`channel = "nightly"`（当前解析为 1.100.0-nightly 215a8af4b）。
- 新代码按当前工具链写（`rapx_ge_100` 形态：`Analysis` 方法为 `&self`，`apply_primary_terminator_effect` 返回 `()`）。若编译器报签名不匹配，仿照 `rapx/src/analysis/alias/mfp/intraproc.rs` 的 cfg 双实现模式。
- `ApiContract` 等类型不复用 `crate::verify::contract::Property`；但叶子枚举 `NumericBinOp` / `RelOp` 可以复用（`crate::verify::contract::types`）。
- **place 一律用 `rustc_middle::mir::Place<'tcx>`**，Local 编号约定：`Local(0)`=返回值，`Local(n+1)`=第 n 个参数。投影只接受 Deref/Field/Downcast（白名单过滤）。
- **contract 的参数形状内联在 `ApiContractKind` 的 enum variant 里**（不用 `Vec<CArg>`）；所有对 expr 的遍历/代入/实例化都经过 `ApiContractKind::for_each_expr` / `map_exprs_tys` 两个统一入口。
- 每个 task 结束跑 `cargo fmt` 并 commit（commit message 末尾带 `Co-Authored-By: Claude Code <noreply@anthropic.com>`）。
- 测试命令：`cd /home/wizeaz/RAP/rapx && cargo test --test tests contract`（substring 过滤）。
- 只支持 6 种 contract kind：NonNull / Allocated / InBound / Init / Align / ValidNum；其余静默丢弃。ForEach（`iter()`）contract 静默丢弃。转换时 arity 形状不符静默丢弃。
- `rapx/src/analysis/api_contracts/` 为目录模块，替换旧单文件；`rapx/src/analysis/mod.rs` 中的 `mod api_contracts;` 声明不变。

## 背景知识（执行者需要知道的）

- 旧实现参考：`rapx/src/analysis/api_contracts.rs`（本计划 Task 1 删除）。
- `query_json_contracts(tcx, def_id) -> Vec<Property<'tcx>>`（`rapx/src/verify/contract/json.rs`）返回 std 函数的 `requires` contracts，place 以 `PlaceBase::Arg(n)` 表达。
- `Property` = `Atom(AtomProperty) | And | Or`；`AtomProperty { kind, args: Vec<PropertyArg>, contract_kind, for_each: Option<ContractPlace>, origin: Option<ContractOrigin> }`。
- `PropertyArg = Ty(Ty) | Expr(ContractExpr) | Predicates(Vec<NumericPredicate>) | Ident(String)`。
- `ContractExpr = Place(ContractPlace) | Const(u128) | ConstParam{..} | SizeOf(Ty) | AlignOf(Ty) | Len(Box) | IndexAccess{..} | Binary{..} | Unary{..}`。
- `ContractPlace { base: PlaceBase, projections: Vec<ContractProjection> }`；`PlaceBase = Return | Arg(usize) | Local(usize)`；`ContractProjection = Field{index, ty: Option<Ty>} | Downcast{variant_index} | ForEach`。
- JSON 条目的实际形状（assets/std-api-requires.json）：`NonNull(ptr)`；`Allocated(ptr, T, len)`；`InBound(ptr, T, len)`；`Init(ptr, T, len)`；`Align(ptr, T)`；`ValidNum` 有两种形态：`["size_of(T) * len <= isize::MAX"]`（单个谓词字符串）和 `["self.iter()", "[0, 127]"]`（目标 + 区间；该条是 ForEach，会被丢弃）。
- `mir::Place<'tcx> { local: Local, projection: &'tcx List<PlaceElem<'tcx>> }`，实现 `Copy + Eq + Hash + TypeFoldable`；构建投影列表用 `tcx.mk_place_elems(iter)`。
- `is_std_crate_def_id(tcx, def_id)`（`rapx/src/helpers/mir_utils.rs`）判断 core/std/alloc。
- `crate::compat::FxHashMap`（`pub use rustc_hash::FxHashMap`）；`FxHashSet` 同样从 `rustc_hash` 来。
- MIR Call 解析：旧代码与 mfp 均用 `if let Operand::Constant(c) = func { if let ty::FnDef(def_id, args) = c.ty().kind() }`。
- 引擎范式（mfp/mod.rs）：`analyzer.iterate_to_fixpoint(tcx, body, None).into_results_cursor(body)`，之后 `cursor.seek_to_block_start(bb)` / `cursor.get()` / `cursor.analysis()`。
- 分析器入口接线（`rapx/src/lib.rs:237-240`）：`ApiContractsAnalyzer::new(tcx, glob.clone(), dump.clone())` + `.run()` —— **new 的签名保持不变**，lib.rs 不改。
- 参数名获取：`crate::helpers::name::parse_signature(tcx, def_id) -> (Vec<String>, _)`（json.rs 用过）。
- **参数替换必须单遍同时完成**：callee contract 的 `Local(1..=n)` 要在一次遍历里全部替换为对应 operand——逐参数顺序替换会把刚写入的 caller local 误当作下一个 callee 参数再次替换（捕获 bug）。

---

### Task 1: `contract.rs` — ApiContract 类型与 Property 转换

**Files:**
- Create: `rapx/src/analysis/api_contracts/mod.rs`（暂时只含模块声明 + analyzer 桩）
- Create: `rapx/src/analysis/api_contracts/contract.rs`
- Delete: `rapx/src/analysis/api_contracts.rs`（`git rm`）

**Interfaces:**
- Produces（后续 task 依赖这些名字，签名必须一致）:
  - `CNumExpr<'tcx> { Place(Place<'tcx>), Const(u128), SizeOf(Ty<'tcx>), AlignOf(Ty<'tcx>), Len(Box<CNumExpr<'tcx>>), Binary{op: NumericBinOp, lhs: Box<CNumExpr<'tcx>>, rhs: Box<CNumExpr<'tcx>>} }`
  - `CNumericPredicate<'tcx> { lhs: CNumExpr<'tcx>, op: RelOp, rhs: CNumExpr<'tcx> }`
  - `ApiContractKind<'tcx> { NonNull{ptr}, Allocated{ptr,ty,len}, InBound{ptr,ty,len}, Init{ptr,ty,len}, Align{ptr,ty}, ValidNum{target: Option<CNumExpr>, predicates: Vec<CNumericPredicate>} }`
  - `COrigin { name: String, args: Vec<String>, meaning: Option<String> }`
  - `Provenance { source: DefId, path: Vec<(DefId, Location)> }`
  - `ApiContract<'tcx> { kind: ApiContractKind<'tcx>, origin: Option<COrigin>, provenance: Provenance }`
  - `Incompleteness { recursion: bool, indirect_call: bool, unresolved_local: bool, unsupported_assign: bool }`
  - `ApiContracts<'tcx> { contracts: Vec<ApiContract<'tcx>>, flags: Incompleteness }`
  - `ApiContractKind::for_each_expr(&self, f: &mut dyn FnMut(&CNumExpr<'tcx>))`
  - `ApiContractKind::map_exprs_tys(&self, fe: &mut dyn FnMut(&CNumExpr<'tcx>) -> Option<CNumExpr<'tcx>>, ft: &mut dyn FnMut(Ty<'tcx>) -> Ty<'tcx>) -> Option<ApiContractKind<'tcx>>`（`fe` 返回 None = 丢弃整个 contract）
  - `pub fn contracts_from_property<'tcx>(tcx: TyCtxt<'tcx>, prop: &Property<'tcx>, source: DefId) -> Vec<ApiContract<'tcx>>`

- [ ] **Step 1: 删除旧文件，建立模块骨架**

```bash
cd /home/wizeaz/RAP
git rm rapx/src/analysis/api_contracts.rs
mkdir -p rapx/src/analysis/api_contracts
```

`rapx/src/analysis/api_contracts/mod.rs`：

```rust
//! API contract inference via interprocedural backward dataflow on MIR.
//! See docs/superpowers/specs/2026-10-11-mir-dataflow-api-contracts-design.md.

pub mod contract;

// TODO(task-4): replaced by the real analyzer. lib.rs calls
// `ApiContractsAnalyzer::new(tcx, glob, dump)` and `.run()`.
pub struct ApiContractsAnalyzer;
impl ApiContractsAnalyzer {
    pub fn new(
        _tcx: rustc_middle::ty::TyCtxt<'_>,
        _glob: Option<String>,
        _dump: Option<std::path::PathBuf>,
    ) -> Self {
        Self
    }
    pub fn run(&mut self) {}
}
```

（Task 4 删除此桩。）

- [ ] **Step 2: 写 `contract.rs` 类型定义 + `for_each_expr` / `map_exprs_tys`**

```rust
//! API-signature-view contract types, converted from `verify::contract::Property`.
//!
//! Places reuse `mir::Place` with the standard local-numbering convention:
//! `Local(0)` = return value, `Local(n+1)` = n-th parameter.
//! Each kind's argument shape is fixed inline in its enum variant.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Location, Place};
use rustc_middle::ty::Ty;

use crate::verify::contract::types::{NumericBinOp, RelOp};

/// Numeric/value expression: places, constants, and size/align arithmetic.
/// Place arguments and numeric exprs are one tree so WP substitution is a
/// single recursive traversal.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CNumExpr<'tcx> {
    Place(Place<'tcx>),
    Const(u128),
    SizeOf(Ty<'tcx>),
    AlignOf(Ty<'tcx>),
    Len(Box<CNumExpr<'tcx>>),
    Binary {
        op: NumericBinOp,
        lhs: Box<CNumExpr<'tcx>>,
        rhs: Box<CNumExpr<'tcx>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CNumericPredicate<'tcx> {
    pub lhs: CNumExpr<'tcx>,
    pub op: RelOp,
    pub rhs: CNumExpr<'tcx>,
}

/// The six supported safety-property kinds, argument shapes fixed per variant.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ApiContractKind<'tcx> {
    NonNull {
        ptr: CNumExpr<'tcx>,
    },
    Allocated {
        ptr: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
        len: CNumExpr<'tcx>,
    },
    InBound {
        ptr: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
        len: CNumExpr<'tcx>,
    },
    Init {
        ptr: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
        len: CNumExpr<'tcx>,
    },
    Align {
        ptr: CNumExpr<'tcx>,
        ty: Ty<'tcx>,
    },
    /// `ValidNum(size_of(T)*len <= MAX)` => target=None;
    /// `ValidNum(place, [lo, hi])` => target=Some.
    ValidNum {
        target: Option<CNumExpr<'tcx>>,
        predicates: Vec<CNumericPredicate<'tcx>>,
    },
}

impl<'tcx> ApiContractKind<'tcx> {
    /// Visit every expression in this contract (target + predicates included).
    pub fn for_each_expr(&self, f: &mut dyn FnMut(&CNumExpr<'tcx>)) {
        match self {
            Self::NonNull { ptr } => f(ptr),
            Self::Allocated { ptr, len, .. }
            | Self::InBound { ptr, len, .. }
            | Self::Init { ptr, len, .. } => {
                f(ptr);
                f(len);
            }
            Self::Align { ptr, .. } => f(ptr),
            Self::ValidNum { target, predicates } => {
                if let Some(t) = target {
                    f(t);
                }
                for p in predicates {
                    f(&p.lhs);
                    f(&p.rhs);
                }
            }
        }
    }

    /// Map every expression (fe; None = drop the whole contract) and every
    /// type (ft) in this contract.
    pub fn map_exprs_tys(
        &self,
        fe: &mut dyn FnMut(&CNumExpr<'tcx>) -> Option<CNumExpr<'tcx>>,
        ft: &mut dyn FnMut(Ty<'tcx>) -> Ty<'tcx>,
    ) -> Option<ApiContractKind<'tcx>> {
        Some(match self {
            Self::NonNull { ptr } => Self::NonNull { ptr: fe(ptr)? },
            Self::Allocated { ptr, ty, len } => Self::Allocated {
                ptr: fe(ptr)?,
                ty: ft(*ty),
                len: fe(len)?,
            },
            Self::InBound { ptr, ty, len } => Self::InBound {
                ptr: fe(ptr)?,
                ty: ft(*ty),
                len: fe(len)?,
            },
            Self::Init { ptr, ty, len } => Self::Init {
                ptr: fe(ptr)?,
                ty: ft(*ty),
                len: fe(len)?,
            },
            Self::Align { ptr, ty } => Self::Align {
                ptr: fe(ptr)?,
                ty: ft(*ty),
            },
            Self::ValidNum { target, predicates } => Self::ValidNum {
                target: match target {
                    Some(t) => Some(fe(t)?),
                    None => None,
                },
                predicates: predicates
                    .iter()
                    .map(|p| {
                        Some(CNumericPredicate {
                            lhs: fe(&p.lhs)?,
                            op: p.op,
                            rhs: fe(&p.rhs)?,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            },
        })
    }
}

/// Display metadata from a compound-property expansion (own copy of
/// `ContractOrigin` so we can derive Eq/Hash).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct COrigin {
    pub name: String,
    pub args: Vec<String>,
    pub meaning: Option<String>,
}

/// Where a contract came from: `source` is the leaf (usually std) function;
/// `path[i] = (caller, callsite)` from the queried root down to `source`'s
/// direct caller.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Provenance {
    pub source: DefId,
    pub path: Vec<(DefId, Location)>,
}

/// One inferred contract, And-related to all others in an `ApiContracts`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ApiContract<'tcx> {
    pub kind: ApiContractKind<'tcx>,
    pub origin: Option<COrigin>,
    pub provenance: Provenance,
}

/// Why a result may be incomplete. Propagates up the call chain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Incompleteness {
    pub recursion: bool,
    pub indirect_call: bool,
    pub unresolved_local: bool,
    pub unsupported_assign: bool,
}

/// Contracts of one API instance: a flat, And-related set plus flags.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ApiContracts<'tcx> {
    pub contracts: Vec<ApiContract<'tcx>>,
    pub flags: Incompleteness,
}
```

注意：`Property`/`PropertyKind` 等是 `pub(crate)`，本模块同 crate 可直接用；若 `types` 子模块不公开，从 `crate::verify::contract` 的 re-export 导入（参照旧 `api_contracts.rs` 的 `use crate::verify::contract::Property;`）。

- [ ] **Step 3: 写 `contracts_from_property` 转换（含 arity 校验）**

追加到 `contract.rs`：

```rust
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_middle::mir::{Local, PlaceElem};
use rustc_middle::ty::TyCtxt;

use crate::verify::contract::types::{
    ContractExpr, ContractPlace, ContractProjection, PlaceBase, Property, PropertyArg,
    PropertyKind,
};

/// ContractPlace -> mir::Place. None = drop the whole contract silently:
/// `ForEach` (element quantification) is unsupported by design, and a `Field`
/// projection without its `Ty` cannot be built in MIR.
fn convert_place(tcx: TyCtxt<'tcx>, place: &ContractPlace<'tcx>) -> Option<Place<'tcx>> {
    let local = match place.base {
        PlaceBase::Arg(n) => Local::from_usize(n + 1),
        PlaceBase::Return => Local::from_usize(0),
        PlaceBase::Local(n) => Local::from_usize(n),
    };
    let mut elems: Vec<PlaceElem<'tcx>> = Vec::new();
    for proj in &place.projections {
        match proj {
            ContractProjection::Field { index, ty: Some(ty) } => {
                elems.push(PlaceElem::Field(FieldIdx::from_usize(*index), *ty))
            }
            ContractProjection::Field { ty: None, .. } => return None,
            ContractProjection::Downcast { variant_index } => {
                elems.push(PlaceElem::Downcast(None, VariantIdx::from_usize(*variant_index)))
            }
            ContractProjection::ForEach => return None,
        }
    }
    Some(Place {
        local,
        projection: tcx.mk_place_elems(elems.iter().copied()),
    })
}

/// None = unsupported expression variant (ConstParam / IndexAccess / Unary):
/// the whole contract is silently dropped.
fn convert_expr(tcx: TyCtxt<'tcx>, expr: &ContractExpr<'tcx>) -> Option<CNumExpr<'tcx>> {
    Some(match expr {
        ContractExpr::Place(p) => CNumExpr::Place(convert_place(tcx, p)?),
        ContractExpr::Const(n) => CNumExpr::Const(*n),
        ContractExpr::SizeOf(ty) => CNumExpr::SizeOf(*ty),
        ContractExpr::AlignOf(ty) => CNumExpr::AlignOf(*ty),
        ContractExpr::Len(inner) => CNumExpr::Len(Box::new(convert_expr(tcx, inner)?)),
        ContractExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(convert_expr(tcx, lhs)?),
            rhs: Box::new(convert_expr(tcx, rhs)?),
        },
        _ => return None,
    })
}

fn convert_predicates(
    tcx: TyCtxt<'tcx>,
    preds: &[crate::verify::contract::types::NumericPredicate<'tcx>],
) -> Option<Vec<CNumericPredicate<'tcx>>> {
    preds
        .iter()
        .map(|p| {
            Some(CNumericPredicate {
                lhs: convert_expr(tcx, &p.lhs)?,
                op: p.op,
                rhs: convert_expr(tcx, &p.rhs)?,
            })
        })
        .collect()
}

/// Match the atom's args against the fixed shape of its kind.
/// Shape mismatch (or any unsupported arg) drops the contract silently.
fn convert_atom(
    tcx: TyCtxt<'tcx>,
    atom: &crate::verify::contract::types::AtomProperty<'tcx>,
    source: DefId,
) -> Option<ApiContract<'tcx>> {
    use ApiContractKind as K;
    use PropertyArg as A;
    let args = &atom.args;
    let kind = match atom.kind {
        PropertyKind::NonNull => match args.as_slice() {
            [A::Expr(ptr)] => K::NonNull {
                ptr: convert_expr(tcx, ptr)?,
            },
            _ => return None,
        },
        PropertyKind::Allocated | PropertyKind::InBound | PropertyKind::Init => {
            let (ptr, ty, len) = match args.as_slice() {
                [A::Expr(ptr), A::Ty(ty), A::Expr(len)] => {
                    (convert_expr(tcx, ptr)?, *ty, convert_expr(tcx, len)?)
                }
                _ => return None,
            };
            match atom.kind {
                PropertyKind::Allocated => K::Allocated { ptr, ty, len },
                PropertyKind::InBound => K::InBound { ptr, ty, len },
                _ => K::Init { ptr, ty, len },
            }
        }
        PropertyKind::Align => match args.as_slice() {
            [A::Expr(ptr), A::Ty(ty)] => K::Align {
                ptr: convert_expr(tcx, ptr)?,
                ty: *ty,
            },
            _ => return None,
        },
        PropertyKind::ValidNum => match args.as_slice() {
            [A::Predicates(ps)] => K::ValidNum {
                target: None,
                predicates: convert_predicates(tcx, ps)?,
            },
            [A::Expr(target), A::Predicates(ps)] => K::ValidNum {
                target: Some(convert_expr(tcx, target)?),
                predicates: convert_predicates(tcx, ps)?,
            },
            _ => return None,
        },
        _ => return None, // unsupported kind: silently dropped
    };
    Some(ApiContract {
        kind,
        origin: atom.origin.as_ref().map(|o| COrigin {
            name: o.name.clone(),
            args: o.args.clone(),
            meaning: o.meaning.clone(),
        }),
        provenance: Provenance {
            source,
            path: Vec::new(),
        },
    })
}

/// Convert one `Property` into zero or more `ApiContract`s.
/// `And` flattens; `Or`, unsupported kinds/shapes, and `for_each` properties
/// are silently dropped.
pub fn contracts_from_property<'tcx>(
    tcx: TyCtxt<'tcx>,
    prop: &Property<'tcx>,
    source: DefId,
) -> Vec<ApiContract<'tcx>> {
    let mut out = Vec::new();
    match prop {
        Property::And(and) => {
            for conjunct in &and.conjuncts {
                out.extend(contracts_from_property(tcx, conjunct, source));
            }
        }
        Property::Or(_) => {}
        Property::Atom(atom) => {
            if atom.for_each.is_none() {
                out.extend(convert_atom(tcx, atom, source));
            }
        }
    }
    out
}
```

- [ ] **Step 4: 编译检查**

Run: `cd /home/wizeaz/RAP/rapx && cargo check 2>&1 | tail -20`
Expected: 编译通过（在 `pub mod contract;` 上加 `#[allow(dead_code)]`）。常见修补点：`tcx.mk_place_elems` 的精确签名；`PlaceElem::Downcast` 的第一个字段类型（`Option<Symbol>`）；`AtomProperty`/`NumericPredicate` 的可见性路径。

- [ ] **Step 5: Commit**

```bash
cd /home/wizeaz/RAP
cargo fmt
git add rapx/src/analysis/api_contracts/
git commit -m "refactor(analysis): add ApiContract types and Property conversion

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 2: `query.rs` — memoized 查询与 Kleene 迭代（body 分析留桩）

**Files:**
- Create: `rapx/src/analysis/api_contracts/query.rs`
- Modify: `rapx/src/analysis/api_contracts/mod.rs`（加 `pub mod query;`）

**Interfaces:**
- Consumes: Task 1 的 `ApiContracts`, `Incompleteness`, `contracts_from_property`。
- Produces:
  - `pub struct ContractQuery<'tcx>` 含字段 `pub tcx: TyCtxt<'tcx>`
  - `impl<'tcx> ContractQuery<'tcx> { pub fn new(tcx: TyCtxt<'tcx>) -> Self; pub fn query_contracts(&self, def_id: DefId, generic_args: GenericArgsRef<'tcx>) -> Rc<ApiContracts<'tcx>>; }`
  - `pub const MAX_QUERY_DEPTH: usize = 32;`
  - `fn analyze_body(&self, def_id: DefId, generic_args: GenericArgsRef<'tcx>) -> ApiContracts<'tcx>`（Task 3 填充为真实数据流；本 task 为返回 `Default::default()` 的桩）

- [ ] **Step 1: 写 `query.rs`**

```rust
//! Memoized interprocedural contract query with Kleene-iteration recursion
//! handling (spec §"过程间查询、递归与终止性").

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgsRef, TyCtxt};

use super::contract::{ApiContracts, Incompleteness, contracts_from_property};
use crate::helpers::mir_utils::is_std_crate_def_id;
use crate::verify::contract::json::query_json_contracts;

/// Backstop for monomorphization-divergent recursion (`f<T>` -> `f<Vec<T>>`),
/// where cache keys never repeat and cycle detection cannot fire.
pub const MAX_QUERY_DEPTH: usize = 32;

pub struct ContractQuery<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    cache: RefCell<FxHashMap<(DefId, GenericArgsRef<'tcx>), Rc<ApiContracts<'tcx>>>>,
    in_progress: RefCell<FxHashSet<(DefId, GenericArgsRef<'tcx>)>>,
    /// Set when a query reads an in-progress entry (i.e. is on a cycle).
    hit_in_progress: Cell<bool>,
    depth: Cell<usize>,
}

impl<'tcx> ContractQuery<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            cache: RefCell::new(FxHashMap::default()),
            in_progress: RefCell::new(FxHashSet::default()),
            hit_in_progress: Cell::new(false),
            depth: Cell::new(0),
        }
    }

    pub fn query_contracts(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> Rc<ApiContracts<'tcx>> {
        let key = (def_id, generic_args);
        if let Some(hit) = self.cache.borrow().get(&key) {
            if self.in_progress.borrow().contains(&key) {
                self.hit_in_progress.set(true);
            }
            return hit.clone();
        }
        if self.depth.get() >= MAX_QUERY_DEPTH {
            return Rc::new(ApiContracts {
                contracts: Vec::new(),
                flags: Incompleteness {
                    recursion: true,
                    ..Default::default()
                },
            });
        }

        // Leaf: std/core/alloc with JSON annotations takes priority.
        if is_std_crate_def_id(self.tcx, def_id) {
            let props = query_json_contracts(self.tcx, def_id);
            if !props.is_empty() {
                let contracts = props
                    .iter()
                    .flat_map(|p| contracts_from_property(self.tcx, p, def_id))
                    .collect();
                let result = Rc::new(ApiContracts {
                    contracts,
                    flags: Incompleteness::default(),
                });
                self.cache.borrow_mut().insert(key, result.clone());
                return result;
            }
        }

        // No MIR (extern fns etc.): empty.
        if !self.tcx.is_mir_available(def_id) {
            let result = Rc::new(ApiContracts::default());
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }

        // Kleene iteration from the empty set. Transfers/meets are monotone
        // (union), so iterating to a fixed point yields the least solution.
        self.cache.borrow_mut().insert(key, Rc::new(ApiContracts::default()));
        self.in_progress.borrow_mut().insert(key);
        self.depth.set(self.depth.get() + 1);
        let result = loop {
            let outer_hit = self.hit_in_progress.replace(false);
            let new = Rc::new(self.analyze_body(def_id, generic_args));
            let hit = self.hit_in_progress.get();
            self.hit_in_progress.set(outer_hit);
            let changed = *self.cache.borrow().get(&key).unwrap() != *new;
            // Propagate the recursion informational flag.
            let new = if hit {
                let mut n = (*new).clone();
                n.flags.recursion = true;
                Rc::new(n)
            } else {
                new
            };
            self.cache.borrow_mut().insert(key, new.clone());
            if !changed || !hit {
                break new;
            }
        };
        self.depth.set(self.depth.get() - 1);
        self.in_progress.borrow_mut().remove(&key);
        result
    }

    /// Task 3 replaces this stub with the real dataflow analysis.
    fn analyze_body(
        &self,
        _def_id: DefId,
        _generic_args: GenericArgsRef<'tcx>,
    ) -> ApiContracts<'tcx> {
        ApiContracts::default()
    }
}
```

`mod.rs` 加 `#[allow(dead_code)] pub mod query;`。

- [ ] **Step 2: 编译检查**

Run: `cd /home/wizeaz/RAP/rapx && cargo check 2>&1 | tail -20`
Expected: 通过。

- [ ] **Step 3: Commit**

```bash
cd /home/wizeaz/RAP
cargo fmt
git add rapx/src/analysis/api_contracts/
git commit -m "refactor(analysis): add memoized contract query with Kleene iteration

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 3: `dataflow.rs` — backward 数据流分析

**Files:**
- Create: `rapx/src/analysis/api_contracts/dataflow.rs`
- Modify: `rapx/src/analysis/api_contracts/mod.rs`（加 `pub mod dataflow;`）
- Modify: `rapx/src/analysis/api_contracts/query.rs`（`analyze_body` 桩 → 真实实现）

**Interfaces:**
- Consumes: Task 1 类型（`ApiContractKind::map_exprs_tys` / `for_each_expr` 是唯一的遍历入口）；Task 2 的 `ContractQuery`。
- Produces:
  - `pub struct ContractDomain<'tcx> { pub set: FxHashSet<ApiContract<'tcx>>, pub flags: Incompleteness }`（`Clone + Debug + Default + PartialEq`，实现 `JoinSemiLattice`）
  - `pub struct ContractDataflow<'a, 'tcx>`（实现 `Analysis<'tcx>`，backward）
  - `pub fn run_body_dataflow(query: &ContractQuery<'tcx>, def_id: DefId, generic_args: GenericArgsRef<'tcx>) -> ApiContracts<'tcx>` —— 跑引擎 + 提取 IN[START_BLOCK] + 存活规则过滤
  - `const MAX_PROJ_LEN: usize = 8;`

- [ ] **Step 1: 写 domain 与 operand 转换（`dataflow.rs` 上半）**

```rust
//! Intraprocedural backward dataflow (spec §"过程内数据流分析").

use rustc_hash::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, Location, Operand, Place, PlaceElem, Rvalue, Statement,
    StatementKind, Terminator, TerminatorKind,
};
use rustc_middle::ty::{self, EarlyBinder, GenericArgsRef, TyCtxt, TypingEnv};
use rustc_mir_dataflow::{Analysis, Direction, JoinSemiLattice};

use super::contract::{ApiContract, ApiContracts, CNumExpr, Incompleteness};
use super::query::ContractQuery;

/// Cap on projection-chain length after substitution: bounds the contract
/// universe so loop-carried substitution (`_3=_4; _4=_3`) cannot diverge.
/// (Approximates the spec's "substitution depth 8".)
const MAX_PROJ_LEN: usize = 8;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ContractDomain<'tcx> {
    pub set: FxHashSet<ApiContract<'tcx>>,
    pub flags: Incompleteness,
}

impl<'tcx> JoinSemiLattice for ContractDomain<'tcx> {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for c in &other.set {
            changed |= self.set.insert(c.clone());
        }
        let old = self.flags;
        self.flags.recursion |= other.flags.recursion;
        self.flags.indirect_call |= other.flags.indirect_call;
        self.flags.unresolved_local |= other.flags.unresolved_local;
        self.flags.unsupported_assign |= other.flags.unsupported_assign;
        changed || self.flags != old
    }
}

/// Projection whitelist: only Deref/Field/Downcast can appear in contracts.
fn projections_supported(place: &Place<'tcx>) -> bool {
    place
        .projection
        .iter()
        .all(|e| matches!(e, PlaceElem::Deref | PlaceElem::Field(..) | PlaceElem::Downcast(..)))
}

/// Call operand -> expression. Constants become `CNumExpr::Const`;
/// places with unsupported projections yield None (caller drops the contract
/// and sets `unresolved_local`).
fn operand_to_cexpr(op: &Operand<'tcx>) -> Option<CNumExpr<'tcx>> {
    match op {
        Operand::Copy(p) | Operand::Move(p) if projections_supported(p) => {
            Some(CNumExpr::Place(*p))
        }
        Operand::Constant(c) => c
            .const_
            .try_to_scalar_int()
            .map(|int| CNumExpr::Const(int.to_bits(int.size()))),
        _ => None,
    }
}
```

- [ ] **Step 2: 写代入原语（`dataflow.rs` 中段）**

代入 = 把 local 为 `target` 的 place 替换为 replacement（place → 投影前拼接；常量 → 仅当原 place 无投影）。通过 `map_exprs_tys` 应用到整个 contract：

```rust
/// Substitute every place with local == `target` inside one contract.
/// None = substitution impossible (const under projections / chain too
/// long): the caller drops the contract.
fn subst_contract_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    c: &ApiContract<'tcx>,
    target: Local,
    replacement: &CNumExpr<'tcx>,
) -> Option<ApiContract<'tcx>> {
    let kind = c.kind.map_exprs_tys(
        &mut |expr| subst_expr_local(tcx, expr, target, replacement),
        &mut |ty| ty,
    )?;
    Some(ApiContract {
        kind,
        origin: c.origin.clone(),
        provenance: c.provenance.clone(),
    })
}

fn subst_expr_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    expr: &CNumExpr<'tcx>,
    target: Local,
    replacement: &CNumExpr<'tcx>,
) -> Option<CNumExpr<'tcx>> {
    Some(match expr {
        CNumExpr::Place(p) => {
            if p.local != target {
                return Some(CNumExpr::Place(*p));
            }
            match replacement {
                CNumExpr::Place(src) => {
                    if src.projection.len() + p.projection.len() > MAX_PROJ_LEN {
                        return None;
                    }
                    let projection =
                        tcx.mk_place_elems(src.projection.iter().chain(p.projection.iter()));
                    CNumExpr::Place(Place {
                        local: src.local,
                        projection,
                    })
                }
                CNumExpr::Const(n) => {
                    if !p.projection.is_empty() {
                        return None;
                    }
                    CNumExpr::Const(*n)
                }
                _ => unreachable!("replacements are only Place/Const"),
            }
        }
        CNumExpr::Const(n) => CNumExpr::Const(*n),
        CNumExpr::SizeOf(t) => CNumExpr::SizeOf(*t),
        CNumExpr::AlignOf(t) => CNumExpr::AlignOf(*t),
        CNumExpr::Len(inner) => {
            CNumExpr::Len(Box::new(subst_expr_local(tcx, inner, target, replacement)?))
        }
        CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(subst_expr_local(tcx, lhs, target, replacement)?),
            rhs: Box::new(subst_expr_local(tcx, rhs, target, replacement)?),
        },
    })
}

/// Replace callee parameter slots with call-site operands in ONE pass
/// (simultaneous substitution — sequential per-arg passes would re-match
/// freshly written caller locals). `operands[i]` is the replacement for
/// `Local(i+1)`; None operand = unsupported actual: drop the contract.
/// `Local(0)` (callee return value) in a precondition: drop the contract.
fn instantiate_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    c: &ApiContract<'tcx>,
    operands: &[Option<CNumExpr<'tcx>>],
) -> Option<ApiContract<'tcx>> {
    let kind = c.kind.map_exprs_tys(
        &mut |expr| instantiate_expr_args(tcx, expr, operands),
        &mut |ty| ty,
    )?;
    Some(ApiContract {
        kind,
        origin: c.origin.clone(),
        provenance: c.provenance.clone(),
    })
}

fn instantiate_expr_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    expr: &CNumExpr<'tcx>,
    operands: &[Option<CNumExpr<'tcx>>],
) -> Option<CNumExpr<'tcx>> {
    Some(match expr {
        CNumExpr::Place(p) => {
            let i = p.local.as_usize();
            if i == 0 {
                return None; // callee return value
            }
            if i <= operands.len() {
                match &operands[i - 1] {
                    None => return None,
                    Some(CNumExpr::Const(n)) => {
                        if !p.projection.is_empty() {
                            return None;
                        }
                        CNumExpr::Const(*n)
                    }
                    Some(CNumExpr::Place(src)) => {
                        if src.projection.len() + p.projection.len() > MAX_PROJ_LEN {
                            return None;
                        }
                        let projection = tcx
                            .mk_place_elems(src.projection.iter().chain(p.projection.iter()));
                        CNumExpr::Place(Place {
                            local: src.local,
                            projection,
                        })
                    }
                    _ => unreachable!("operands are only Place/Const"),
                }
            } else {
                // Not a parameter slot (already a caller local): untouched.
                CNumExpr::Place(*p)
            }
        }
        CNumExpr::Const(n) => CNumExpr::Const(*n),
        CNumExpr::SizeOf(t) => CNumExpr::SizeOf(*t),
        CNumExpr::AlignOf(t) => CNumExpr::AlignOf(*t),
        CNumExpr::Len(inner) => CNumExpr::Len(Box::new(instantiate_expr_args(tcx, inner, operands)?)),
        CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
            op: *op,
            lhs: Box::new(instantiate_expr_args(tcx, lhs, operands)?),
            rhs: Box::new(instantiate_expr_args(tcx, rhs, operands)?),
        },
    })
}
```

- [ ] **Step 3: 写 `ContractDataflow` 的 `Analysis` 实现（`dataflow.rs` 下半）**

```rust
pub struct ContractDataflow<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub def_id: DefId,
    pub generic_args: GenericArgsRef<'tcx>,
    pub typing_env: TypingEnv<'tcx>,
    pub query: &'a ContractQuery<'tcx>,
}

impl<'tcx> Analysis<'tcx> for ContractDataflow<'_, 'tcx> {
    type Domain = ContractDomain<'tcx>;

    const NAME: &'static str = "ContractDataflow";
    const DIRECTION: Direction = Direction::Backward;

    fn bottom_value(&self, _body: &Body<'tcx>) -> Self::Domain {
        ContractDomain::default()
    }

    fn initialize_start_block(&self, _body: &Body<'tcx>, _state: &mut Self::Domain) {}

    fn apply_primary_statement_effect(
        &self,
        state: &mut Self::Domain,
        statement: &Statement<'tcx>,
        _location: Location,
    ) {
        self.statement_effect(state, statement);
    }

    fn apply_primary_terminator_effect<'mir>(
        &self,
        state: &mut Self::Domain,
        terminator: &'mir Terminator<'tcx>,
        location: Location,
    ) {
        self.terminator_effect(state, terminator, location);
    }

    fn apply_call_return_effect(
        &self,
        _state: &mut Self::Domain,
        _block: BasicBlock,
        _return_places: rustc_middle::mir::CallReturnPlaces<'_, 'tcx>,
    ) {
    }
}
```

statement effect（WP 代入）与 terminator effect（Call 实例化）：

```rust
impl<'a, 'tcx> ContractDataflow<'a, 'tcx> {
    /// WP-style substitution for Copy/Move/reborrow/const assignments:
    /// `IN = OUT[dst := src]`; any other rvalue kills contracts mentioning dst.
    fn statement_effect(&self, state: &mut ContractDomain<'tcx>, statement: &Statement<'tcx>) {
        let StatementKind::Assign(assign) = &statement.kind else {
            return;
        };
        let (dst, rvalue) = &**assign;
        if !dst.projection.is_empty() {
            return; // partial writes: out of scope
        }
        let replacement: Option<CNumExpr<'tcx>> = match rvalue {
            Rvalue::Use(op) => operand_to_cexpr(op),
            Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) | Rvalue::CopyForDeref(p)
                if projections_supported(p) =>
            {
                Some(CNumExpr::Place(*p))
            }
            _ => None,
        };
        let dst_local = dst.local;
        match replacement {
            Some(target_expr) => {
                let tcx = self.tcx;
                let mut new_set = FxHashSet::default();
                for c in state.set.drain() {
                    match subst_contract_local(tcx, &c, dst_local, &target_expr) {
                        Some(nc) => {
                            new_set.insert(nc);
                        }
                        None => state.flags.unresolved_local = true,
                    }
                }
                state.set = new_set;
            }
            None => {
                // Unsupported rvalue: kill contracts mentioning dst.
                let before = state.set.len();
                state.set.retain(|c| {
                    let mut mentions = false;
                    c.kind
                        .for_each_expr(&mut |e| mentions |= expr_mentions_local(e, dst_local));
                    !mentions
                });
                if state.set.len() != before {
                    state.flags.unsupported_assign = true;
                }
            }
        }
    }

    fn terminator_effect(
        &self,
        state: &mut ContractDomain<'tcx>,
        terminator: &Terminator<'tcx>,
        location: Location,
    ) {
        let TerminatorKind::Call { func, args, .. } = &terminator.kind else {
            return;
        };
        let Some((callee, raw_callee_args)) = (match func {
            Operand::Constant(c) => match c.ty().kind() {
                ty::FnDef(def_id, args) => Some((*def_id, *args)),
                _ => None,
            },
            _ => None,
        }) else {
            state.flags.indirect_call = true;
            return;
        };
        let callee_args = self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(raw_callee_args),
        );
        let callee_contracts = self.query.query_contracts(callee, callee_args);
        // Propagate flags upward.
        state.flags.recursion |= callee_contracts.flags.recursion;
        state.flags.indirect_call |= callee_contracts.flags.indirect_call;
        state.flags.unresolved_local |= callee_contracts.flags.unresolved_local;
        state.flags.unsupported_assign |= callee_contracts.flags.unsupported_assign;

        let operands: Vec<Option<CNumExpr<'tcx>>> =
            args.iter().map(|a| operand_to_cexpr(&a.node)).collect();
        for c in &callee_contracts.contracts {
            // Instantiate types (incl. Tys embedded in place projections)
            // with this caller's generic args.
            let Some(instantiated) = c.kind.map_exprs_tys(
                &mut |e| Some(self.inst_expr(e)),
                &mut |t| self.inst_ty(t),
            ) else {
                continue; // inst_expr never fails today
            };
            let c = ApiContract {
                kind: instantiated,
                origin: c.origin.clone(),
                provenance: c.provenance.clone(),
            };
            // Simultaneous arg substitution (see Global Constraints).
            let Some(mut substituted) = instantiate_args(self.tcx, &c, &operands) else {
                state.flags.unresolved_local = true;
                continue;
            };
            // Prepend this call edge to the provenance path.
            substituted.provenance.path.insert(0, (self.def_id, location));
            state.set.insert(substituted);
        }
    }

    fn inst_ty(&self, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(t),
        )
    }

    fn inst_expr(&self, e: &CNumExpr<'tcx>) -> CNumExpr<'tcx> {
        match e {
            CNumExpr::Place(p) => CNumExpr::Place(self.tcx.instantiate_and_normalize_erasing_regions(
                self.generic_args,
                self.typing_env,
                EarlyBinder::bind(*p),
            )),
            CNumExpr::SizeOf(t) => CNumExpr::SizeOf(self.inst_ty(*t)),
            CNumExpr::AlignOf(t) => CNumExpr::AlignOf(self.inst_ty(*t)),
            CNumExpr::Len(inner) => CNumExpr::Len(Box::new(self.inst_expr(inner))),
            CNumExpr::Binary { op, lhs, rhs } => CNumExpr::Binary {
                op: *op,
                lhs: Box::new(self.inst_expr(lhs)),
                rhs: Box::new(self.inst_expr(rhs)),
            },
            CNumExpr::Const(n) => CNumExpr::Const(*n),
        }
    }
}

fn expr_mentions_local(e: &CNumExpr<'_>, local: Local) -> bool {
    match e {
        CNumExpr::Place(p) => p.local == local,
        CNumExpr::Len(inner) => expr_mentions_local(inner, local),
        CNumExpr::Binary { lhs, rhs, .. } => {
            expr_mentions_local(lhs, local) || expr_mentions_local(rhs, local)
        }
        _ => false,
    }
}
```

注意：`args` 元素是 `Spanned<Operand>`（见 mfp 中 `spanned_arg.node`）；`Operand::Constant` 的 `c.const_` 字段/`try_to_scalar_int` 名称以编译器为准。

- [ ] **Step 4: 写 `run_body_dataflow`（提取 + 存活规则），并接通 `query.rs`**

`dataflow.rs` 末尾：

```rust
/// Run the fixpoint over `def_id`'s optimized MIR and extract the
/// signature-view contracts from IN[START_BLOCK].
///
/// Survival rule: every place in the contract must have `local <= arg_count`
/// (Local(0)=return, Local(1..=arg_count)=parameters) and at least one place
/// must exist; otherwise the contract constrains nothing at the API boundary
/// and is dropped with `unresolved_local`.
pub fn run_body_dataflow<'tcx>(
    query: &ContractQuery<'tcx>,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> ApiContracts<'tcx> {
    let tcx = query.tcx;
    let body = tcx.optimized_mir(def_id);
    let typing_env = TypingEnv::post_analysis(tcx, def_id);
    let analysis = ContractDataflow {
        tcx,
        def_id,
        generic_args,
        typing_env,
        query,
    };
    let mut cursor = analysis
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);
    cursor.seek_to_block_start(BasicBlock::ZERO);
    let domain = cursor.get().clone();

    let arg_count = body.arg_count;
    let mut flags = domain.flags;
    let mut contracts: Vec<ApiContract<'tcx>> = Vec::new();
    for c in domain.set {
        let mut has_place = false;
        let mut out_of_signature = false;
        c.kind.for_each_expr(&mut |e| visit_expr_places(e, &mut |p| {
            has_place = true;
            if p.local.as_usize() > arg_count {
                out_of_signature = true;
            }
        }));
        if out_of_signature || !has_place {
            flags.unresolved_local = true;
            continue;
        }
        contracts.push(c);
    }
    contracts.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
    ApiContracts { contracts, flags }
}

fn visit_expr_places<'tcx>(e: &CNumExpr<'tcx>, f: &mut dyn FnMut(&Place<'tcx>)) {
    match e {
        CNumExpr::Place(p) => f(p),
        CNumExpr::Len(inner) => visit_expr_places(inner, f),
        CNumExpr::Binary { lhs, rhs, .. } => {
            visit_expr_places(lhs, f);
            visit_expr_places(rhs, f);
        }
        _ => {}
    }
}
```

`query.rs` 中把 `analyze_body` 桩替换为：

```rust
    fn analyze_body(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> ApiContracts<'tcx> {
        super::dataflow::run_body_dataflow(self, def_id, generic_args)
    }
```

`mod.rs` 加 `#[allow(dead_code)] pub mod dataflow;`。

- [ ] **Step 5: 编译检查**

Run: `cd /home/wizeaz/RAP/rapx && cargo check 2>&1 | tail -30`
Expected: 通过。常见修补点：`iterate_to_fixpoint` 的参数、`Const::try_to_scalar_int` 名称、`BasicBlock::ZERO`、`instantiate_and_normalize_erasing_regions` 的 `TypingEnv` 参数——按编译器提示修，参照 `rapx/src/analysis/alias/mfp/` 的现有用法。

- [ ] **Step 6: Commit**

```bash
cd /home/wizeaz/RAP
cargo fmt
git add rapx/src/analysis/api_contracts/
git commit -m "refactor(analysis): add backward dataflow for contract inference

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 4: `mod.rs` — ApiContractsAnalyzer 重写（API 视角报告 + JSON dump）

**Files:**
- Modify: `rapx/src/analysis/api_contracts/mod.rs`（删桩，写真实 analyzer）
- Modify: `rapx/src/analysis/api_contracts/contract.rs`（加渲染函数）

**Interfaces:**
- Consumes: `ContractQuery::new` / `query_contracts`；Task 1 类型。
- Produces（外部接线不变，lib.rs 不改）:
  - `pub struct ApiContractsAnalyzer<'tcx>`，`pub fn new(tcx: TyCtxt<'tcx>, glob: Option<String>, dump: Option<PathBuf>) -> Self`，`impl Analysis for ApiContractsAnalyzer { fn run(&mut self) }`
  - `pub fn render_contract(c: &ApiContract<'tcx>, param_names: &[String]) -> String`（contract.rs）
  - `pub fn render_provenance(tcx: TyCtxt<'tcx>, prov: &Provenance) -> String`

- [ ] **Step 1: 在 `contract.rs` 加渲染**

```rust
use rustc_middle::ty::TyCtxt;

fn render_place(place: &Place<'_>, param_names: &[String]) -> String {
    use rustc_middle::mir::PlaceElem;
    let idx = place.local.as_usize();
    let mut s = if idx == 0 {
        "ret".to_string()
    } else {
        param_names
            .get(idx - 1)
            .cloned()
            .unwrap_or_else(|| format!("arg{}", idx - 1))
    };
    for elem in place.projection.iter() {
        match elem {
            PlaceElem::Field(i, _) => s.push_str(&format!(".{}", i.as_usize())),
            PlaceElem::Deref => s = format!("*({s})"),
            PlaceElem::Downcast(_, v) => s.push_str(&format!(" as variant#{}", v.as_usize())),
            _ => s.push_str(".?"),
        }
    }
    s
}

pub fn render_expr(expr: &CNumExpr<'_>, param_names: &[String]) -> String {
    match expr {
        CNumExpr::Place(p) => render_place(p, param_names),
        CNumExpr::Const(n) => n.to_string(),
        CNumExpr::SizeOf(t) => format!("size_of({t})"),
        CNumExpr::AlignOf(t) => format!("align_of({t})"),
        CNumExpr::Len(inner) => format!("len({})", render_expr(inner, param_names)),
        CNumExpr::Binary { op, lhs, rhs } => format!(
            "{} {:?} {}",
            render_expr(lhs, param_names),
            op,
            render_expr(rhs, param_names)
        ),
    }
}

/// `Kind(arg0, arg1, ...)`; ValidNum renders its predicates.
pub fn render_contract(c: &ApiContract<'_>, param_names: &[String]) -> String {
    use ApiContractKind as K;
    match &c.kind {
        K::NonNull { ptr } => format!("NonNull({})", render_expr(ptr, param_names)),
        K::Allocated { ptr, ty, len } => format!(
            "Allocated({}, {}, {})",
            render_expr(ptr, param_names),
            ty,
            render_expr(len, param_names)
        ),
        K::InBound { ptr, ty, len } => format!(
            "InBound({}, {}, {})",
            render_expr(ptr, param_names),
            ty,
            render_expr(len, param_names)
        ),
        K::Init { ptr, ty, len } => format!(
            "Init({}, {}, {})",
            render_expr(ptr, param_names),
            ty,
            render_expr(len, param_names)
        ),
        K::Align { ptr, ty } => format!("Align({}, {})", render_expr(ptr, param_names), ty),
        K::ValidNum { target, predicates } => {
            let preds = predicates
                .iter()
                .map(|p| {
                    format!(
                        "{} {:?} {}",
                        render_expr(&p.lhs, param_names),
                        p.op,
                        render_expr(&p.rhs, param_names)
                    )
                })
                .collect::<Vec<_>>()
                .join(" && ");
            match target {
                Some(t) => format!("ValidNum({}, {})", render_expr(t, param_names), preds),
                None => format!("ValidNum({preds})"),
            }
        }
    }
}

pub fn render_provenance(tcx: TyCtxt<'_>, prov: &Provenance) -> String {
    let mut parts: Vec<String> = prov
        .path
        .iter()
        .map(|(caller, loc)| format!("{}@bb{}", tcx.def_path_str(caller), loc.block.as_usize()))
        .collect();
    parts.push(tcx.def_path_str(prov.source));
    parts.join(" -> ")
}
```

- [ ] **Step 2: 写 analyzer（`mod.rs`）**

删除 Task 1 的桩，写入（`pub mod contract;` 已在）：

```rust
//! API contract inference via interprocedural backward dataflow on MIR.
//! See docs/superpowers/specs/2026-10-11-mir-dataflow-api-contracts-design.md.

pub mod contract;
pub mod dataflow;
pub mod query;

use std::path::PathBuf;
use std::rc::Rc;

use glob::Pattern;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use serde::Serialize;

use crate::analysis::Analysis;
use crate::analysis::api_dependency::is_def_id_public;

use contract::{ApiContracts, render_contract, render_provenance};
use query::ContractQuery;

pub struct ApiContractsAnalyzer<'tcx> {
    tcx: TyCtxt<'tcx>,
    glob: Option<Pattern>,
    dump: Option<PathBuf>,
    query: ContractQuery<'tcx>,
    report: Vec<(DefId, Rc<ApiContracts<'tcx>>)>,
}

impl<'tcx> Analysis for ApiContractsAnalyzer<'tcx> {
    fn run(&mut self) {
        for api in self.public_apis() {
            let args = rustc_middle::ty::GenericArgs::identity_for_item(self.tcx, api);
            let contracts = self.query.query_contracts(api, args);
            if contracts.contracts.is_empty() {
                continue;
            }
            self.report.push((api, contracts));
        }
        if self.dump.is_none() {
            self.emit_text();
        }
        self.emit_json();
    }
}

impl<'tcx> ApiContractsAnalyzer<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, glob: Option<String>, dump: Option<PathBuf>) -> Self {
        let glob = glob.map(|pattern| {
            Pattern::new(&pattern)
                .unwrap_or_else(|err| panic!("invalid glob pattern `{pattern}`: {err}"))
        });
        Self {
            tcx,
            glob,
            dump,
            query: ContractQuery::new(tcx),
            report: Vec::new(),
        }
    }

    fn public_apis(&self) -> Vec<DefId> {
        let mut apis = Vec::new();
        for local_def_id in self.tcx.mir_keys(()) {
            let def_id = local_def_id.to_def_id();
            if !matches!(self.tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
                continue;
            }
            if !is_def_id_public(def_id, self.tcx) {
                continue;
            }
            if let Some(pattern) = &self.glob {
                if !pattern.matches(&self.tcx.def_path_str(def_id)) {
                    continue;
                }
            }
            apis.push(def_id);
        }
        apis.sort_by_key(|id| self.tcx.def_path_str(*id));
        apis
    }

    fn param_names(&self, api: DefId) -> Vec<String> {
        crate::helpers::name::parse_signature(self.tcx, api).0
    }

    /// Dedup contracts sharing one compound origin (render the origin once).
    fn render_api_contracts(
        &self,
        api: DefId,
        contracts: &ApiContracts<'tcx>,
    ) -> Vec<(String, String)> {
        let names = self.param_names(api);
        let mut seen_origins = std::collections::HashSet::new();
        let mut out = Vec::new();
        for c in &contracts.contracts {
            let text = if let Some(origin) = &c.origin {
                if !seen_origins.insert(origin.name.clone()) {
                    continue;
                }
                format!("{}({})", origin.name, origin.args.join(", "))
            } else {
                render_contract(c, &names)
            };
            out.push((text, render_provenance(self.tcx, &c.provenance)));
        }
        out
    }

    fn emit_text(&self) {
        let mut out = String::from("API Contracts Report:\n");
        for (api, contracts) in &self.report {
            out.push_str(&format!("API: {}:\n", self.tcx.def_path_str(api)));
            let flags = contracts.flags;
            if flags != Default::default() {
                out.push_str(&format!("  incomplete: {flags:?}\n"));
            }
            for (text, prov) in self.render_api_contracts(*api, contracts) {
                out.push_str(&format!("  contract: {text}\n"));
                out.push_str(&format!("    from: {prov}\n"));
            }
        }
        rap_info!("{out}");
    }

    fn emit_json(&self) {
        let Some(path) = &self.dump else {
            return;
        };
        let report = JsonReport {
            apis: self
                .report
                .iter()
                .map(|(api, contracts)| JsonApi {
                    api: self.tcx.def_path_str(*api),
                    contracts: self
                        .render_api_contracts(*api, contracts)
                        .into_iter()
                        .map(|(contract, provenance)| JsonContract {
                            contract,
                            provenance,
                        })
                        .collect(),
                })
                .collect(),
        };
        let json = serde_json::to_string_pretty(&report)
            .expect("failed to serialize API contracts report");
        std::fs::write(path, &json)
            .unwrap_or_else(|err| panic!("failed to write {}: {err}", path.display()));
        rap_info!("API contracts report dumped to {}", path.display());
    }
}

#[derive(Serialize)]
struct JsonReport {
    apis: Vec<JsonApi>,
}

#[derive(Serialize)]
struct JsonApi {
    api: String,
    contracts: Vec<JsonContract>,
}

#[derive(Serialize)]
struct JsonContract {
    contract: String,
    provenance: String,
}
```

- [ ] **Step 3: 编译 + 冒烟**

Run: `cd /home/wizeaz/RAP/rapx && cargo check 2>&1 | tail -20`
Expected: 通过。

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests contract 2>&1 | tail -40`
Expected: contract 测试**失败**（输出形态已变）——这是预期的，Task 5 更新断言。

- [ ] **Step 4: Commit**

```bash
cd /home/wizeaz/RAP
cargo fmt
git add rapx/src/analysis/api_contracts/
git commit -m "refactor(analysis): rewrite ApiContractsAnalyzer on dataflow query

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 5: 集成测试更新与新用例

**Files:**
- Modify: `rapx/tests/analyze/contract_simple/src/lib.rs`（加用例）
- Modify: `rapx/tests/suites/analyze.rs`（更新既有 contract 断言 + 加新测试）
- Regenerate: `rapx/tests/analyze/contract_simple/api_contracts.json`（由 dump 测试自动生成，git add）

**Interfaces:**
- Consumes: Task 4 的输出格式（`API: <path>:` / `  contract: <text>` / `    from: <path>`）。
- 测试命令常量（`rapx/tests/tests.rs:239` 附近）：`CMD_ANALYZE_CONTRACT = &["analyze", "contract"]`、`CMD_ANALYZE_CONTRACT_GLOB`、`CMD_ANALYZE_CONTRACT_DUMP`（已存在，不改）。

- [ ] **Step 1: 扩展 fixture**

追加到 `rapx/tests/analyze/contract_simple/src/lib.rs`：

```rust
/// Copy-chain reduction: the contract must reduce through `let q = p`
/// back to the parameter.
pub unsafe fn write_via_copy(p: *mut u8, v: u8) {
    let q = p;
    unsafe { core::ptr::write(q, v) }
}

/// Constant actual argument: the length must be kept as a constant.
pub unsafe fn slice_const_len(data: *const u8) -> &'static [u8] {
    unsafe { core::slice::from_raw_parts(data, 8) }
}

/// Direct recursion: Kleene iteration must terminate and still surface the
/// leaf's contracts on the parameters.
pub unsafe fn rec_slice(data: *const u8, len: usize) -> &'static [u8] {
    if len == 0 {
        unsafe { core::slice::from_raw_parts(data, len) }
    } else {
        unsafe { rec_slice(data, len - 1) }
    }
}

/// Generic API: type arguments in contracts stay in terms of `T`
/// (identity substs at the entry).
pub unsafe fn read_generic<T: Copy>(p: *const T) -> T {
    unsafe { core::ptr::read(p) }
}
```

- [ ] **Step 2: 先跑一次看真实输出**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests contract_simple 2>&1 | grep -A 60 "API Contracts Report" | head -80`

人工核对输出语义（对照 spec）：
- `make_slice`：应有 `NonNull(data)`、`Align(data, u8)`、`Init(...)`、`ValidNum(...)`（或由 ValidPtr compound origin 渲染出的 `ValidPtr(data, T, len)`）。
- `write_via_copy`：contract 应作用在 `p` 上（不是 `_3` 之类的临时变量）。
- `slice_const_len`：长度位置应出现常量 `8`。
- `rec_slice`：有 contracts 且带 `recursion` 相关 incomplete 标志。
- `read_generic`：contract 中类型为 `T`。

**如果语义不对，修代码（回到 Task 3/4），不要靠改断言迁就错误输出。**

- [ ] **Step 3: 更新 `tests/suites/analyze.rs` 三个既有测试**

`contract_simple`（保留原结构，替换断言）：

```rust
#[test]
fn contract_simple() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    // Both public APIs must be listed, signature view.
    assert_contain(&output, "API: contract_simple::make_slice:");
    assert_contain(&output, "API: contract_simple::make_slice_via_helper:");
    assert_contain(&output, "NonNull(data)");
    // The intermediate private function must show up in a provenance path.
    assert_contain(&output, "slice_helper");
}
```

注意：def_path_str 是否带 crate 前缀以 Step 2 真实输出为准调整。

`contract_glob_filter`、`contract_dump_json`：保留过滤/不在 stdout 的断言，把对旧 JSON 字段（`call_paths`、`std_callees`）的断言改为新字段（`contract`、`provenance`），把 `ValidPtr` 相关断言改为 Step 2 确认的实际渲染。

- [ ] **Step 4: 新增行为测试**

追加到 `tests/suites/analyze.rs` contract 区域：

```rust
#[test]
fn contract_copy_chain_reduction() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: contract_simple::write_via_copy:");
    // The contract must mention the parameter `p`, not a MIR temporary.
    // (Exact predicate text verified against real output, e.g. NonNull(p).)
}

#[test]
fn contract_const_argument() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: contract_simple::slice_const_len:");
    // The constant length 8 must survive into the rendered contract.
    assert_contain(&output, "8");
}

#[test]
fn contract_recursion_terminates() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: contract_simple::rec_slice:");
    assert_contain(&output, "NonNull(data)");
}

#[test]
fn contract_generic_api() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: contract_simple::read_generic:");
    // Type parameter appears generically (identity substs at the entry).
    assert_contain(&output, "T");
}
```

按 Step 2 的真实输出补全/修正每条断言（语义必须正确，断言文字可对齐输出）。

- [ ] **Step 5: 全量跑 contract 测试 + 重新生成 JSON**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests contract 2>&1 | tail -20`
Expected: 全绿。`contract_dump_json` 会重写 `tests/analyze/contract_simple/api_contracts.json`，`git diff` 检查内容符合新形态后加入。

- [ ] **Step 6: 回归 + Commit**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests 2>&1 | tail -10`
Expected: 全部测试通过（确认没有影响其他 analysis 套件）。

```bash
cd /home/wizeaz/RAP
cargo fmt
git add rapx/tests/ rapx/src/analysis/api_contracts/
git commit -m "test(analysis): update contract tests for dataflow-based inference

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

## Self-Review 记录

- Spec 覆盖：核心 API + 记忆化（Task 2）、generic_args（Task 2/3）、6-kind variant 内联 + arity 校验 + ForEach 丢弃（Task 1）、backward dataflow + WP 代入 + 投影长度上限（Task 3）、单遍同时替换（Task 3 `instantiate_args` + Global Constraints）、Kleene 迭代 + 深度上限 32（Task 2）、JSON 优先/无标注深入 MIR（Task 2）、常量保留 + 存活规则（Task 3）、provenance（Task 1/3/4）、API 视角报告 + JSON dump + glob（Task 4）、删除 CallGraph 依赖（Task 4，新代码不再 import callgraph）、测试更新（Task 5）。
- 已知偏差（相对 spec，有意为之）：代入深度上限以投影链长度 8 近似；`COrigin` 为自有类型以获得 Eq/Hash；provenance 渲染含 basic block 号而非源码行号。
- 风险点（执行时注意）：`iterate_to_fixpoint`/`into_results_cursor` 在当前 nightly 的精确签名；`Const::try_to_scalar_int` 名称；`tcx.mk_place_elems` 签名；`GenericArgs::identity_for_item` 路径；`PlaceElem::Downcast` 字段；`AtomProperty`/`NumericPredicate` 的可见性路径。编译器报错时以 `rapx/src/analysis/alias/mfp/` 的现有用法为准修复。
