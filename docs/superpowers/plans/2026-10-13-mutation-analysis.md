# Field-Sensitive Mutation Analysis Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** 为 RAPx 新增 `analysis/mutation` 模块：对每个 public API 做 field-sensitive 的 forward 数据流分析，报告其修改了输入参数的哪些 field（`cargo rapx analyze mutation`）。

**Architecture:** 镜像 `analysis/api_contracts/` 的过程间架构（memoized query + Kleene 迭代 + 深度帽），但方向为 forward。核心机制：过程内维护"指针 local → 签名 place"的 derivation map，写入/调用时把目标解析回参数根的 `mir::Place`；内部可变性与索引访问器靠手工表（def path 匹配 + Index/IndexMut/Deref/DerefMut trait-impl fallback），不做通用 ret 推导。

**Tech Stack:** rustc internals（`rustc_middle::mir`、`rustc_mir_dataflow`）、serde/serde_json、glob；测试用 tests.rs harness（`include!` 套件 + fixture crate + `run_with_args`）。

**Spec:** `docs/superpowers/specs/2026-10-13-mutation-analysis-design.md`

## Global Constraints

- Place 一律复用 `rustc_middle::mir::Place<'tcx>`；`Local(0)`=返回值、`Local(n+1)`=第 n 个参数。
- 投影链长度上限 `MAX_PROJ_LEN: usize = 8`；查询深度上限 `MAX_QUERY_DEPTH: usize = 32`（超限返回空集 + `recursion` flag）。
- callee 解析优先级：**手工表 → MIR → 空集 + `unknown_callee` flag**。
- 可观察性：write place 保留 ⟺ 根 local ∈ `1..=arg_count` 且投影含 ≥1 个 `Deref`。
- 报告仅参数 mutation；`_0`（返回值）写入一律不记录。
- Index 族投影（`Index`/`ConstantIndex`/`Subslice`）在解析时**截断**（`self.buf[i]=x` ⇒ `arg0.buf`）；其余非 Deref/Field/Downcast 投影 → 解析失败置 `unresolved_place`。
- `MutationSummary { writes, ret_derives, flags }` 不用 Result；flags 是覆盖度标注，join = 逐分量 union/`or`。
- rustc 版本兼容沿用现有 cfg 模式（如 `#[cfg(rapx_ge_99)]` 的 `skip_binder()`，参照 `api_contracts/dataflow.rs:352`）。
- 输出确定性：报告与 JSON 中的列表均排序（按 Debug 字符串）。
- 测试命令：`cd /home/wizeaz/RAP/rapx && cargo test --test tests <filter>`（toolchain 由 `/home/wizeaz/RAP/rust-toolchain.toml` 固定）。编译检查：`cd /home/wizeaz/RAP/rapx && cargo check`。
- commit 信息风格参照 git log（`feat(analysis): ...`），末尾加 `Co-Authored-By: Claude Code <noreply@anthropic.com>`。

## 关键参考文件（实现前必读）

- `rapx/src/analysis/api_contracts/{mod.rs,query.rs,dataflow.rs}` — 架构模板（analyzer/query/dataflow 三段式）
- `rapx/src/cli/analyze.rs:61-74` — `Contract` CLI 变体（`Mutation` 照此添加）
- `rapx/src/lib.rs:237-240` — `AnalysisKind::Contract` 的接线处
- `rapx/src/helpers/name.rs:13` — `get_cleaned_def_path_name(tcx, def_id) -> String`（表匹配用）
- `rapx/src/helpers/name.rs:234` — `parse_signature(tcx, def_id) -> (Vec<String>, Vec<Ty>)`（参数名）
- `rapx/src/analysis/alias/mod.rs:169` — `adt_from_ty(ty) -> Option<(DefId, GenericArgsRef)>`（field 链 walker 用）
- `rapx/tests/analyze/contract_simple/` — fixture crate 结构（`[workspace]` 隔离）

---

### Task 1: 模块骨架、CLI 接线、fixture crate 与空报告

**Files:**
- Create: `rapx/src/analysis/mutation/mod.rs`
- Create: `rapx/src/analysis/mutation/summary.rs`
- Create: `rapx/src/analysis/mutation/query.rs`
- Create: `rapx/src/analysis/mutation/dataflow.rs`
- Create: `rapx/src/analysis/mutation/table.rs`
- Modify: `rapx/src/analysis/mod.rs`（注册 `pub mod mutation;`）
- Modify: `rapx/src/cli/analyze.rs`（新增 `AnalysisKind::Mutation`）
- Modify: `rapx/src/lib.rs`（`AnalysisKind::Mutation` 分支）
- Create: `rapx/tests/analyze/mutation_simple/Cargo.toml`
- Create: `rapx/tests/analyze/mutation_simple/src/lib.rs`
- Modify: `rapx/tests/tests.rs`（CMD 常量）
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Produces: `MutationAnalyzer::new(tcx, glob: Option<String>, dump: Option<PathBuf>)` + `Analysis::run`；`summary::{MutationSummary, Incompleteness}`；`query::MutationQuery::query_mutations(def_id, generic_args) -> Rc<MutationSummary>`；`dataflow::run_body_dataflow(&MutationQuery, DefId, GenericArgsRef) -> MutationSummary`；`table::lookup(tcx, DefId) -> Option<TableEntry>`。
- Consumes: `crate::helpers::name::parse_signature`、`crate::analysis::api_dependency::is_def_id_public`。

- [ ] **Step 1: 创建 fixture crate（全量 API，后续 task 的测试都跑它）**

`rapx/tests/analyze/mutation_simple/Cargo.toml`（与 `contract_simple/Cargo.toml` 相同形态）：

```toml
[package]
name = "mutation_simple"
version = "0.1.0"
edition = "2021"

[dependencies]

[workspace]
```

`rapx/tests/analyze/mutation_simple/src/lib.rs`：

```rust
//! Fixture for `cargo rapx analyze mutation`.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

pub struct Inner {
    pub x: i32,
}

pub struct S {
    a: i32,
    b: i32,
    cell: Cell<i32>,
    refcell: RefCell<i32>,
    buf: [i32; 4],
    vec: Vec<i32>,
    rc: Rc<i32>,
}

impl S {
    /// Task 2: direct write through &mut self.
    pub fn direct_field_write(&mut self) {
        self.a = 1;
    }

    /// Task 2: by-value param writes are callee-local, not reported.
    pub fn by_value_param(mut x: S) -> S {
        x.a = 1;
        x
    }

    /// Task 2: constructor writes to _0 are not reported.
    pub fn new() -> S {
        S {
            a: 0,
            b: 0,
            cell: Cell::new(0),
            refcell: RefCell::new(0),
            buf: [0; 4],
            vec: Vec::new(),
            rc: Rc::new(0),
        }
    }

    /// Task 3: reborrow chain.
    pub fn reborrow_chain(&mut self) {
        let q = &mut self.a;
        *q = 1;
    }

    /// Task 3: reassignment kills the old derivation; only b reported.
    pub fn reassign_kills(&mut self) {
        let mut q = &mut self.a;
        q = &mut self.b;
        *q = 1;
    }

    /// Task 3/6: index write on array field truncates to the field.
    pub fn index_write_array(&mut self, i: usize) {
        self.buf[i] = 1;
    }

    /// Task 4: Cell::set via table.
    pub fn cell_set(&self) {
        self.cell.set(1);
    }

    /// Task 4: RefCell::borrow_mut + DerefMut chain via table.
    pub fn refcell_write(&self) {
        *self.refcell.borrow_mut() = 1;
    }

    /// Task 4: Cell::as_ptr ret_derives via table.
    pub fn cell_as_ptr_write(&self) {
        unsafe { *self.cell.as_ptr() = 1 };
    }

    /// Task 4: Rc::make_mut ret_derives via table.
    pub fn rc_make_mut(&mut self) {
        *Rc::make_mut(&mut self.rc) = 1;
    }

    /// Task 4: Vec index via IndexMut trait fallback + write through result.
    pub fn index_write_vec(&mut self, i: usize) {
        self.vec[i] = 1;
    }

    /// Task 5: callee summary propagation through MIR analysis.
    pub fn via_helper(&mut self) {
        write_field(&mut self.a);
    }
}

fn write_field(p: &mut i32) {
    *p = 1;
}

/// Task 2: whole-pointee write through a raw pointer param.
pub unsafe fn raw_ptr_write(p: *mut i32) {
    unsafe { *p = 1 };
}

/// Task 3: copy of a raw-pointer param.
pub unsafe fn ptr_param_copy(p: *mut i32) {
    let q = p;
    unsafe { *q = 1 };
}

/// Task 5: direct recursion must terminate and still report the write.
pub fn recursive(n: &mut i32, depth: usize) {
    if depth > 0 {
        *n = depth as i32;
        recursive(n, depth - 1);
    }
}

/// Task 5: monomorphization-divergent recursion hits the depth cap.
pub fn divergent<T>(x: &mut T, depth: usize) {
    if depth > 0 {
        let mut v: Vec<T> = Vec::new();
        divergent(&mut v, depth - 1);
        let _ = &mut *x;
    }
}

/// Task 5: indirect call (function pointer) -> flag only.
pub fn indirect_call_api(p: &mut i32, f: fn(&mut i32)) {
    f(p);
}

extern "C" {
    fn ffi_write(p: *mut i32);
}

/// Task 5: no-MIR, no-table callee -> unknown_callee flag only.
pub unsafe fn unknown_callee_api(p: *mut i32) {
    unsafe { ffi_write(p) };
}
```

- [ ] **Step 2: `summary.rs`——类型与 place 工具**

```rust
//! Mutation summary types and place utilities (spec §"数据类型").

use rustc_hash::FxHashSet;
use rustc_middle::mir::{Place, PlaceElem};
use rustc_middle::ty::TyCtxt;
use serde::Serialize;

/// Cap on projection-chain length after substitution: bounds the place
/// universe so loop-carried derivation cannot diverge.
pub(crate) const MAX_PROJ_LEN: usize = 8;

/// Coverage annotations (NOT an error type): `writes` always holds; flags only
/// record known gaps. Kept as a struct (not Result) because the dataflow join
/// and call-chain propagation are component-wise unions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub(crate) struct Incompleteness {
    pub recursion: bool,
    pub indirect_call: bool,
    pub unknown_callee: bool,
    pub unresolved_place: bool,
    pub unsupported_rvalue: bool,
}

impl Incompleteness {
    pub(crate) fn or_assign(&mut self, other: &Self) {
        self.recursion |= other.recursion;
        self.indirect_call |= other.indirect_call;
        self.unknown_callee |= other.unknown_callee;
        self.unresolved_place |= other.unresolved_place;
        self.unsupported_rvalue |= other.unsupported_rvalue;
    }
}

/// Mutation summary of one function instance (the memoization unit).
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct MutationSummary<'tcx> {
    /// Signature-rooted places that may be written (observable writes only).
    pub writes: FxHashSet<Place<'tcx>>,
    /// Argument-rooted places the return value may point into. ONLY populated
    /// from the hand-written table (interior-mutability accessors); MIR
    /// analysis never produces ret derivations in v1.
    pub ret_derives: FxHashSet<Place<'tcx>>,
    pub flags: Incompleteness,
}

impl MutationSummary<'_> {
    /// No known gaps. Consumers (e.g. a fuzzer) may use this to pick a trust level.
    #[allow(dead_code)]
    pub fn is_complete(&self) -> bool {
        self.flags == Incompleteness::default()
    }
}

/// A write is caller-observable iff it is rooted at a parameter local and its
/// projection goes through at least one Deref (writes to by-value params' own
/// memory are callee-local and never reported).
pub(crate) fn is_observable(place: &Place<'_>, arg_count: usize) -> bool {
    let idx = place.local.as_usize();
    idx >= 1
        && idx <= arg_count
        && place
            .projection
            .iter()
            .any(|e| matches!(e, PlaceElem::Deref))
}

/// Index-family projections are handled by truncation (spec §Index 近似):
/// `(*_1).0[i]` resolves to `(*_1).0`.
pub(crate) fn is_index_elem<'tcx>(e: &PlaceElem<'tcx>) -> bool {
    matches!(
        e,
        PlaceElem::Index(_)
            | PlaceElem::ConstantIndex { .. }
            | PlaceElem::Subslice { .. }
    )
}

/// Append `tail` to `place`'s projection, truncating at the first Index-family
/// element and enforcing MAX_PROJ_LEN. None = chain too long.
pub(crate) fn append_projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    place: &Place<'tcx>,
    tail: &[PlaceElem<'tcx>],
) -> Option<Place<'tcx>> {
    let mut elems: Vec<PlaceElem<'tcx>> = place.projection.to_vec();
    for e in tail {
        if is_index_elem(e) {
            break;
        }
        elems.push(*e);
    }
    if elems.len() > MAX_PROJ_LEN {
        return None;
    }
    Some(Place {
        local: place.local,
        projection: tcx.mk_place_elems(&elems),
    })
}
```

- [ ] **Step 3: `query.rs` / `dataflow.rs` / `table.rs` 骨架（可编译的最小行为）**

`query.rs`（本 task 已含深度帽与占位缓存保证环上终止；完整 Kleene 迭代 + hit_in_progress 在 Task 5 补全）：

```rust
//! Memoized interprocedural mutation query (spec §"过程间查询").

use std::cell::RefCell;
use std::rc::Rc;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgsRef, TyCtxt};

use super::summary::{Incompleteness, MutationSummary};
use crate::compat::FxHashMap;

/// Backstop for monomorphization-divergent recursion (f<T> -> f<Vec<T>>).
pub const MAX_QUERY_DEPTH: usize = 32;

pub(crate) struct MutationQuery<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    cache: RefCell<FxHashMap<(DefId, GenericArgsRef<'tcx>), Rc<MutationSummary<'tcx>>>>,
    depth: std::cell::Cell<usize>,
}

impl<'tcx> MutationQuery<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            cache: RefCell::new(FxHashMap::default()),
            depth: std::cell::Cell::new(0),
        }
    }

    pub(crate) fn query_mutations(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> Rc<MutationSummary<'tcx>> {
        let key = (def_id, generic_args);
        if let Some(hit) = self.cache.borrow().get(&key) {
            return hit.clone();
        }
        // Depth cap: monomorphization-divergent recursion (f<T> -> f<Vec<T>>)
        // never repeats a cache key; over the limit return empty + recursion
        // flag (under-approximation). (Full Kleene iteration lands in Task 5.)
        if self.depth.get() >= MAX_QUERY_DEPTH {
            return Rc::new(MutationSummary {
                flags: Incompleteness {
                    recursion: true,
                    ..Default::default()
                },
                ..Default::default()
            });
        }
        // Placeholder BEFORE analysis so re-entrant queries on a cycle
        // terminate (they read the empty placeholder). Task 5 replaces this
        // with full Kleene iteration + hit_in_progress tracking.
        self.cache
            .borrow_mut()
            .insert(key, Rc::new(MutationSummary::default()));
        self.depth.set(self.depth.get() + 1);
        let result = Rc::new(if self.tcx.is_mir_available(def_id) {
            super::dataflow::run_body_dataflow(self, def_id, generic_args)
        } else {
            MutationSummary::default()
        });
        self.depth.set(self.depth.get() - 1);
        self.cache.borrow_mut().insert(key, result.clone());
        result
    }
}
```

`dataflow.rs` 骨架（Task 2 填充 transfer；本 task 返回空 summary）：

```rust
//! Intraprocedural forward dataflow (spec §"过程内数据流分析").

use rustc_hir::def_id::DefId;
use rustc_middle::ty::GenericArgsRef;

use super::query::MutationQuery;
use super::summary::MutationSummary;

/// Run the forward fixpoint over `def_id`'s optimized MIR and extract the
/// signature-view mutation summary.
pub(crate) fn run_body_dataflow<'tcx>(
    query: &MutationQuery<'tcx>,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> MutationSummary<'tcx> {
    let _ = (query, def_id, generic_args);
    MutationSummary::default()
}
```

`table.rs` 骨架（Task 4 填充条目与匹配）：

```rust
//! Hand-written summaries for std interior-mutability types, write
//! primitives, and index accessors (spec §"手工表"). Table entries take
//! precedence over MIR analysis.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

/// A template place: start from parameter `base` (0-indexed), optionally
/// deref once, then follow `fields`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PlaceTemplate {
    pub base: usize,
    pub deref: bool,
    pub fields: &'static [u32],
}

/// Hand-written summary template for one known function.
#[derive(Clone, Debug, Default)]
pub(crate) struct TableEntry {
    pub writes: Vec<PlaceTemplate>,
    pub ret_derives: Vec<PlaceTemplate>,
}

/// Look up a callee in the table. None = analyze its MIR instead.
pub(crate) fn lookup(tcx: TyCtxt<'_>, def_id: DefId) -> Option<TableEntry> {
    let _ = (tcx, def_id);
    None
}
```

- [ ] **Step 4: `mod.rs`——analyzer、public API 枚举、文本/JSON 报告框架**

```rust
//! Field-sensitive mutation analysis. See
//! docs/superpowers/specs/2026-10-13-mutation-analysis-design.md.

pub mod dataflow;
pub mod query;
pub mod summary;
pub mod table;

use std::path::PathBuf;
use std::rc::Rc;

use glob::Pattern;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use serde::Serialize;

use crate::analysis::Analysis;
use crate::analysis::api_dependency::is_def_id_public;

use query::MutationQuery;
use summary::{Incompleteness, MutationSummary};

pub struct MutationAnalyzer<'tcx> {
    tcx: TyCtxt<'tcx>,
    glob: Option<Pattern>,
    dump: Option<PathBuf>,
    query: MutationQuery<'tcx>,
    report: Vec<(DefId, Rc<MutationSummary<'tcx>>)>,
}

impl<'tcx> Analysis for MutationAnalyzer<'tcx> {
    fn run(&mut self) {
        for api in self.public_apis() {
            let args = rustc_middle::ty::GenericArgs::identity_for_item(self.tcx, api);
            let summary = self.query.query_mutations(api, args);
            // Skip APIs carrying no information at all; an API with flags but
            // no writes is still worth reporting ("analysis was incomplete").
            if summary.writes.is_empty() && summary.flags == Incompleteness::default() {
                continue;
            }
            self.report.push((api, summary));
        }
        if self.dump.is_none() {
            self.emit_text();
        }
        self.emit_json();
    }
}

impl<'tcx> MutationAnalyzer<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, glob: Option<String>, dump: Option<PathBuf>) -> Self {
        let glob = glob.map(|pattern| {
            Pattern::new(pattern.as_str())
                .unwrap_or_else(|err| panic!("invalid glob pattern `{pattern}`: {err}"))
        });
        Self {
            tcx,
            glob,
            dump,
            query: MutationQuery::new(tcx),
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

    /// Render one write place in parameter view, e.g. `self.a` / `*p`.
    /// (Task 6 appends the type-level chain `(S::a)`.)
    fn render_place(&self, api: DefId, place: &rustc_middle::mir::Place<'tcx>) -> String {
        let _ = self.param_names(api);
        format!("{place:?}") // Task 2 起替换为参数视角渲染
    }

    fn emit_text(&self) {
        let mut out = String::from("Mutation Report:\n");
        for (api, summary) in &self.report {
            out.push_str(&format!("API: {}:\n", self.tcx.def_path_str(*api)));
            let flags = summary.flags;
            if flags != Incompleteness::default() {
                out.push_str(&format!("  incomplete: {flags:?}\n"));
            }
            let mut writes: Vec<String> = summary
                .writes
                .iter()
                .map(|p| self.render_place(*api, p))
                .collect();
            writes.sort();
            writes.dedup();
            for w in writes {
                out.push_str(&format!("  mutates: {w}\n"));
            }
        }
        rap_info!("{out}");
    }

    fn emit_json(&self) {
        let Some(path) = &self.dump else { return };
        let report = JsonReport {
            apis: self
                .report
                .iter()
                .map(|(api, summary)| JsonApi {
                    api: self.tcx.def_path_str(*api),
                    flags: summary.flags,
                    mutations: {
                        let mut v: Vec<JsonMutation> = summary
                            .writes
                            .iter()
                            .map(|p| JsonMutation {
                                place: self.render_place(*api, p),
                                fields: Vec::new(), // Task 6 填充
                            })
                            .collect();
                        v.sort_by(|a, b| a.place.cmp(&b.place));
                        v
                    },
                })
                .collect(),
        };
        let json = serde_json::to_string_pretty(&report)
            .expect("failed to serialize mutation report");
        std::fs::write(path, &json)
            .unwrap_or_else(|err| panic!("failed to write {}: {err}", path.display()));
        rap_info!("Mutation report dumped to {}", path.display());
    }
}

#[derive(Serialize)]
struct JsonReport {
    apis: Vec<JsonApi>,
}

#[derive(Serialize)]
struct JsonApi {
    api: String,
    flags: Incompleteness,
    mutations: Vec<JsonMutation>,
}

#[derive(Serialize)]
struct JsonMutation {
    place: String,
    fields: Vec<JsonField>,
}

#[derive(Serialize)]
struct JsonField {
    ty: String,
    field: String,
    index: usize,
}
```

- [ ] **Step 5: 接线（analysis/mod.rs、cli/analyze.rs、lib.rs）**

`rapx/src/analysis/mod.rs`：按字母序在 `pub mod points_to;` 前插入 `pub mod mutation;`。

`rapx/src/cli/analyze.rs`：在 `Contract { .. }` 变体后添加：

```rust
    /// field-sensitive mutation analysis: which argument fields each public API may write
    Mutation {
        /// glob pattern to filter API function names (e.g. "my_crate::*")
        #[arg(long)]
        glob: Option<String>,
        /// dump the report as JSON.
        /// default PATH = `./api_mutations.json`.
        #[arg(
            long,
            default_missing_value = "./api_mutations.json",
            value_name = "PATH"
        )]
        dump: Option<PathBuf>,
    },
```

`rapx/src/lib.rs`：在 `AnalysisKind::Contract` 分支后添加：

```rust
            AnalysisKind::Mutation { glob, dump } => {
                let mut analyzer = MutationAnalyzer::new(tcx, glob.clone(), dump.clone());
                analyzer.run();
            }
```

并在 `use analysis::{...}` 处加入 `mutation::MutationAnalyzer`。

- [ ] **Step 6: 写失败测试**

`rapx/tests/tests.rs`（在 `CMD_ANALYZE_CONTRACT_DUMP` 常量后）：

```rust
const CMD_ANALYZE_MUTATION: &[&str] = &["analyze", "mutation"];
const CMD_ANALYZE_MUTATION_GLOB: &[&str] = &["analyze", "mutation", "--glob", "*direct*"];
const CMD_ANALYZE_MUTATION_DUMP: &[&str] =
    &["analyze", "mutation", "--dump", "api_mutations.json"];
```

`rapx/tests/suites/analyze.rs`（在 contract 测试块后追加；`mutation_block` 复用 `contract_block` 的写法，直接复制其函数体改 marker——report 头格式相同）：

```rust
// ===============Mutation Analysis Tests==============

/// Extract the report block for one API: from its `API: <api>:` header to the
/// next `API: ` header (or end of output). Empty string if the API is absent.
fn mutation_block<'a>(output: &'a str, api: &str) -> &'a str {
    let marker = format!("API: {api}:");
    let Some(pos) = output.find(&marker) else { return "" };
    let rest = &output[pos + marker.len()..];
    match rest.find("API: ") {
        Some(end) => &rest[..end],
        None => rest,
    }
}

#[test]
fn mutation_report_header_and_glob() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    assert_contain(&output, "Mutation Report:");
    let globbed = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_GLOB);
    // Glob keeps only matching APIs; nothing matches yet (no writes, no flags),
    // so the globbed report has no API blocks at all.
    assert_not_contain(&globbed, "API: ");
}

#[test]
fn mutation_dump_json_creates_file() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    assert_not_contain(&output, "Mutation Report:");
    let json =
        std::fs::read_to_string(project_path("analyze/mutation_simple").join("api_mutations.json"))
            .expect("read api_mutations.json fail");
    assert_contain(&json, "\"apis\"");
}
```

- [ ] **Step 7: 运行测试确认失败**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_`
Expected: FAIL（`analyze mutation` 子命令不存在 / 编译错误）

- [ ] **Step 8: 完成 Step 1-5 的实现，运行测试确认通过**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_report_header_and_glob mutation_dump_json_creates_file`
Expected: PASS（此时所有 API 的 writes 为空且无 flag → 报告无 API 块；glob 测试断言无 `API: ` 出现）

- [ ] **Step 9: Commit**

```bash
cd /home/wizeaz/RAP && git add rapx/src/analysis/mutation rapx/src/analysis/mod.rs rapx/src/cli/analyze.rs rapx/src/lib.rs rapx/tests/analyze/mutation_simple rapx/tests/tests.rs rapx/tests/suites/analyze.rs
git commit -m "feat(analysis): scaffold mutation analysis module with CLI and report skeleton

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 2: 直接写入检测（forward dataflow 核心）

**Files:**
- Modify: `rapx/src/analysis/mutation/summary.rs`（新增 `resolve_place` / `ResolveOutcome`）
- Modify: `rapx/src/analysis/mutation/dataflow.rs`（完整 Analysis 实现）
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Produces: `summary::resolve_place(derivation, arg_count, place) -> ResolveOutcome`（Task 3-5 的 transfer 全部经它解析 place）；`dataflow::MutationDomain`。
- Consumes: Task 1 的 `append_projection` / `is_observable`。

核心设计（plan 级约定，spec §"过程内数据流分析"的实现形态）：**所有 place 解析走统一的 `resolve_place`**，返回三态：

- `Places(S)`：`p` 的内存就是这些签名 place（写入目标、ref 源）；
- `ContainerOf(D)`：`p` 是持有指向 `D` 的指针的容器（RefMut guard 等，用于容器规则）；
- `Unknown`：解析不到（调用方按需要置 `unresolved_place`）。

注意：参数 local 直接命中 case 1（签名根），因此**不需要入口播种**；`_1: &mut S` 的 pointee 通过 `resolve_place(_1 ++ [Deref])` 得到 `{*_1}`。

- [ ] **Step 1: 写失败测试**

`rapx/tests/suites/analyze.rs` 追加：

```rust
#[test]
fn mutation_direct_field_write() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::direct_field_write");
    assert_contain(block, "mutates: self.a");
}

#[test]
fn mutation_by_value_param_not_reported() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    // by_value_param 只写 by-value 参数：整块不应出现在报告中
    // （无 writes 且无 flags 的 API 被跳过）。
    assert_not_contain(&output, "API: S::by_value_param:");
}

#[test]
fn mutation_constructor_ret_writes_not_reported() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    // S::new 写 _0（构造）：不得出现任何 mutates 行。
    // 注：Task 5 起 S::new 会因 Rc::new → alloc 链上的 extern callee
    // 带上 unknown_callee flag 而出现在报告中，因此按块断言而非按存在性断言。
    let block = mutation_block(&output, "S::new");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_raw_ptr_whole_pointee() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "raw_ptr_write");
    assert_contain(block, "mutates: *p");
}
```

同时把 `mod.rs` 的 `render_place` 替换为参数视角渲染（本 task 一并实现，测试才过得去）：

```rust
    /// Render one write place in parameter view: root local -> parameter name
    /// (`self` for receivers), leading Deref elided for Ref/Box params
    /// (`self.a`), kept for raw pointers (`*p`).
    fn render_place(&self, api: DefId, place: &rustc_middle::mir::Place<'tcx>) -> String {
        use rustc_middle::mir::PlaceElem;
        let names = self.param_names(api);
        let idx = place.local.as_usize();
        let mut s = if idx == 0 {
            "ret".to_string()
        } else {
            names
                .get(idx - 1)
                .cloned()
                .unwrap_or_else(|| format!("arg{}", idx - 1))
        };
        let body = self.tcx.optimized_mir(api);
        let mut ty = body.local_decls[place.local].ty;
        for (i, e) in place.projection.iter().enumerate() {
            match e {
                PlaceElem::Deref => {
                    // 仅当投影在首个 Deref 之后还有内容时才省略显式 *：
                    // (*_1).0 显示 "self.a"，而 *_1 整体写仍显示 "*p"。
                    let elide = i == 0
                        && place.projection.len() > 1
                        && (matches!(ty.kind(), rustc_middle::ty::TyKind::Ref(..))
                            || ty.is_box());
                    if !elide {
                        s = format!("*{s}");
                    }
                    ty = match ty.kind() {
                        rustc_middle::ty::TyKind::Ref(_, inner, _)
                        | rustc_middle::ty::TyKind::RawPtr(inner, _) => *inner,
                        _ if ty.is_box() => ty.boxed_ty(),
                        _ => return s, // 不应发生；保守返回已渲染前缀
                    };
                }
                PlaceElem::Field(field, fty) => {
                    // 字段名：非 enum 的 ADT 取字段名，其余取序号；std 透明包裹
                    // （Cell/RefCell/UnsafeCell）的 hop 在 Task 6 折叠。
                    let name = match ty.kind() {
                        rustc_middle::ty::TyKind::Adt(adt, _) if !ty.is_box() && !adt.is_enum() => {
                            let v = adt.non_enum_variant();
                            v.fields.get(field).map(|f| f.name.to_string())
                        }
                        _ => None,
                    };
                    match name {
                        Some(n) => s.push_str(&format!(".{n}")),
                        None => s.push_str(&format!(".{}", field.index())),
                    }
                    ty = *fty;
                }
                _ => {}
            }
        }
        s
    }
```

- [ ] **Step 2: 运行测试确认失败**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_direct_field_write`
Expected: FAIL（API 块不存在——writes 仍为空）

- [ ] **Step 3: `summary.rs` 增加 `resolve_place`**

```rust
use rustc_hash::FxHashMap;
use rustc_middle::mir::Local;

/// Result of resolving a MIR place to signature-rooted places.
pub(crate) enum ResolveOutcome<'tcx> {
    /// The place's memory coincides with these signature places.
    Places(FxHashSet<Place<'tcx>>),
    /// The place is a container holding pointers into these signature places
    /// (e.g. a RefMut guard local); used by the container rule.
    ContainerOf(FxHashSet<Place<'tcx>>),
    Unknown,
}

/// Resolve a place through the derivation map (spec 的三态解析).
/// `arg_count` = body.arg_count；`derivation` 只含临时 local（参数不入表）。
pub(crate) fn resolve_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    derivation: &FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    arg_count: usize,
    place: &Place<'tcx>,
) -> ResolveOutcome<'tcx> {
    let idx = place.local.as_usize();
    // case 1: signature-rooted（含参数与 _0），截断后原样返回
    if idx <= arg_count {
        return match append_projection(tcx, &Place::from(place.local), &place.projection) {
            Some(p) => ResolveOutcome::Places(FxHashSet::from_iter([p])),
            None => ResolveOutcome::Unknown,
        };
    }
    let starts_deref = matches!(place.projection.first(), Some(PlaceElem::Deref));
    if let Some(d) = derivation.get(&place.local) {
        if starts_deref {
            // case 2: 透过派生指针：pointee ++ 剩余投影（截断/投影帽）
            let mut out = FxHashSet::default();
            for q in d {
                match append_projection(tcx, q, &place.projection[1..]) {
                    Some(p) => {
                        out.insert(p);
                    }
                    None => return ResolveOutcome::Unknown,
                }
            }
            return ResolveOutcome::Places(out);
        }
        // case 3: 容器规则
        return ResolveOutcome::ContainerOf(d.clone());
    }
    ResolveOutcome::Unknown
}
```

- [ ] **Step 4: `dataflow.rs`——Forward Analysis 实现**

```rust
//! Intraprocedural forward dataflow (spec §"过程内数据流分析").

use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, Location, Place, Statement, StatementKind, Terminator,
    TerminatorKind,
};
use rustc_middle::ty::{GenericArgsRef, TyCtxt, TypingEnv};
use rustc_mir_dataflow::fmt::DebugWithContext;
use rustc_mir_dataflow::{Analysis, Forward, JoinSemiLattice};

use super::query::MutationQuery;
use super::summary::{
    Incompleteness, MutationSummary, ResolveOutcome, is_observable, resolve_place,
};

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct MutationDomain<'tcx> {
    /// temp local -> 它作为指针指向的签名 place 集合（pointee 语义）。
    pub(crate) derivation: FxHashMap<Local, FxHashSet<Place<'tcx>>>,
    pub(crate) writes: FxHashSet<Place<'tcx>>,
    pub(crate) flags: Incompleteness,
}

impl<'tcx> JoinSemiLattice for MutationDomain<'tcx> {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (local, set) in &other.derivation {
            let entry = self.derivation.entry(*local).or_default();
            for p in set {
                changed |= entry.insert(*p);
            }
        }
        for w in &other.writes {
            changed |= self.writes.insert(*w);
        }
        let old = self.flags;
        self.flags.or_assign(&other.flags);
        changed || self.flags != old
    }
}

impl<'tcx> DebugWithContext<MutationDataflow<'_, 'tcx>> for MutationDomain<'tcx> {}

pub(crate) struct MutationDataflow<'a, 'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    pub(crate) def_id: DefId,
    pub(crate) generic_args: GenericArgsRef<'tcx>,
    pub(crate) typing_env: TypingEnv<'tcx>,
    pub(crate) arg_count: usize,
    pub(crate) query: &'a MutationQuery<'tcx>,
}

impl<'tcx> Analysis<'tcx> for MutationDataflow<'_, 'tcx> {
    type Domain = MutationDomain<'tcx>;
    const NAME: &'static str = "MutationDataflow";
    type Direction = Forward;

    fn bottom_value(&self, _body: &Body<'tcx>) -> Self::Domain {
        MutationDomain::default()
    }

    fn initialize_start_block(&self, _body: &Body<'tcx>, _state: &mut Self::Domain) {}

    fn apply_primary_statement_effect(
        &self,
        state: &mut Self::Domain,
        statement: &Statement<'tcx>,
        _location: Location,
    ) {
        match &statement.kind {
            StatementKind::Assign(assign) => {
                let (dst, _rvalue) = &**assign;
                let starts_deref =
                    matches!(dst.projection.first(), Some(rustc_middle::mir::PlaceElem::Deref));
                if starts_deref {
                    self.record_write(state, dst);
                } else if dst.projection.is_empty() {
                    // 纯 local 写：kill 旧派生（传播规则在 Task 3 加入）。
                    state.derivation.remove(&dst.local);
                }
                // 投影非空且非 Deref 开头（local 的部分写）：不记录，也不动派生表
                // （may 近似）。
            }
            StatementKind::StorageDead(local) => {
                state.derivation.remove(local);
            }
            _ => {}
        }
    }

    fn apply_primary_terminator_effect<'mir>(
        &self,
        state: &mut Self::Domain,
        terminator: &'mir Terminator<'tcx>,
        _location: Location,
    ) {
        // Task 4/5 填充 call 处理；本 task 仅标记。
        if let TerminatorKind::Call { func, destination, .. } = &terminator.kind {
            state.derivation.remove(&destination.local);
            use rustc_middle::mir::Operand;
            if !matches!(func, Operand::Constant(c) if matches!(c.ty().kind(), rustc_middle::ty::TyKind::FnDef(..)))
            {
                state.flags.indirect_call = true;
            }
        }
    }
}

impl<'a, 'tcx> MutationDataflow<'a, 'tcx> {
    /// 写入目标解析：deref 开头的 LHS → 签名 place，可观察才记录。
    fn record_write(&self, state: &mut MutationDomain<'tcx>, dst: &Place<'tcx>) {
        match resolve_place(self.tcx, &state.derivation, self.arg_count, dst) {
            ResolveOutcome::Places(ps) => {
                for p in ps {
                    if is_observable(&p, self.arg_count) {
                        state.writes.insert(p);
                    }
                }
            }
            // 透过未派生指针的写入（目标与签名无关，如纯局部堆内存）：静默；
            // 只有本应可解析却失败时才值得 flag——由 Task 3/4 的传播路径补充。
            _ => {}
        }
    }
}

/// Forward 提取：writes 单调不减，取所有 block 出口状态的并集
/// （覆盖 return 与 unwind 路径）。
pub(crate) fn run_body_dataflow<'tcx>(
    query: &MutationQuery<'tcx>,
    def_id: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> MutationSummary<'tcx> {
    let tcx = query.tcx;
    let body = tcx.optimized_mir(def_id);
    let typing_env = TypingEnv::post_analysis(tcx, def_id);
    let analysis = MutationDataflow {
        tcx,
        def_id,
        generic_args,
        typing_env,
        arg_count: body.arg_count,
        query,
    };
    let mut cursor = analysis
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);
    let mut out = MutationSummary::default();
    for (bb, _data) in body.basic_blocks.iter_enumerated() {
        cursor.seek_to_block_end(bb);
        let state: &MutationDomain<'tcx> = cursor.get();
        for w in &state.writes {
            out.writes.insert(*w);
        }
        out.flags.or_assign(&state.flags);
    }
    out
}
```

- [ ] **Step 5: 运行测试确认通过**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_`
Expected: 本 task 4 个新测试 PASS；Task 1 的 glob 测试可能因 `direct_field_write` 现在有输出而需要调整——把 `mutation_report_header_and_glob` 的 glob 断言改为：

```rust
    assert_contain(&globbed, "API: S::direct_field_write:");
    assert_not_contain(&globbed, "API: raw_ptr_write:");
```

- [ ] **Step 6: Commit**

```bash
cd /home/wizeaz/RAP && git add rapx/src/analysis/mutation rapx/tests/suites/analyze.rs
git commit -m "feat(analysis): forward dataflow core for mutation writes

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 3: 派生传播规则（Ref/Use/Cast/容器规则 + Index 截断生效）

**Files:**
- Modify: `rapx/src/analysis/mutation/dataflow.rs`（`derive_from_rvalue` + Assign 更新）
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Consumes: `resolve_place` / `ResolveOutcome`（Task 2）、`append_projection`（Task 1）。
- Produces: `MutationDataflow::derive_from_rvalue(&self, state, rvalue) -> Option<FxHashSet<Place>>`。

派生传播规则（spec §"派生传播"）：

| rvalue | 规则 |
|---|---|
| `Ref` / `RawPtr` / `CopyForDeref(src)` | `resolve_place(src)`：`Places(S)` → S；`ContainerOf(D)` → D（容器规则）；`Unknown` → ∅ |
| `Use(Copy/Move src)`、`Cast(.., src, _)`，且 src 类型为 Ref/RawPtr/Box | `Places(S)` → 每个 `q ++ [Deref]`（从签名 place load 出的指针指向 `*Q`）；`ContainerOf(D)` → D；`Unknown` → ∅ |
| 其他（常量、算术、Aggregate 等） | 不传播（∅） |

- [ ] **Step 1: 写失败测试**

```rust
#[test]
fn mutation_reborrow_chain() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::reborrow_chain");
    assert_contain(block, "mutates: self.a");
}

#[test]
fn mutation_reassign_kills() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::reassign_kills");
    assert_contain(block, "mutates: self.b");
    assert_not_contain(block, "mutates: self.a");
}

#[test]
fn mutation_ptr_param_copy() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "ptr_param_copy");
    assert_contain(block, "mutates: *p");
}

#[test]
fn mutation_index_write_array_truncates() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::index_write_array");
    assert_contain(block, "mutates: self.buf");
}
```

- [ ] **Step 2: 运行测试确认失败**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_reborrow_chain mutation_reassign_kills mutation_ptr_param_copy mutation_index_write_array_truncates`
Expected: FAIL（`reborrow_chain`/`ptr_param_copy` 无派生传播；`reassign_kills` 的 kill 已有但传播无；`index_write_array` 的 `Index` 投影在 `resolve_place` 中尚无截断——检查：`append_projection` 已含截断，故该用例在 Task 2 后可能已 PASS，属预期）

- [ ] **Step 3: 实现 `derive_from_rvalue` 并接入 Assign**

```rust
use rustc_middle::mir::{Operand, Rvalue};

impl<'a, 'tcx> MutationDataflow<'a, 'tcx> {
    /// 派生传播（spec §"派生传播"）。None = 不支持的 rvalue（kill 即可）。
    /// `body` 取自 `self.body`（见下方结构体字段说明）。
    fn derive_from_rvalue(
        &self,
        state: &MutationDomain<'tcx>,
        rvalue: &Rvalue<'tcx>,
    ) -> Option<FxHashSet<Place<'tcx>>> {
        let body = self.body;
        match rvalue {
            Rvalue::Ref(_, _, src) | Rvalue::RawPtr(_, src) | Rvalue::CopyForDeref(src) => {
                match resolve_place(self.tcx, &state.derivation, self.arg_count, src) {
                    ResolveOutcome::Places(s) => Some(s),
                    ResolveOutcome::ContainerOf(d) => Some(d),
                    ResolveOutcome::Unknown => None,
                }
            }
            Rvalue::Use(op) | Rvalue::Cast(_, op, _) => {
                let src = op.place()?;
                let ty = src.ty(&body.local_decls, self.tcx).ty;
                let ptr_like = matches!(
                    ty.kind(),
                    rustc_middle::ty::TyKind::Ref(..) | rustc_middle::ty::TyKind::RawPtr(..)
                ) || ty.is_box();
                if !ptr_like {
                    return None;
                }
                match resolve_place(self.tcx, &state.derivation, self.arg_count, &src) {
                    // 从签名 place load 出的指针：pointee = *Q
                    ResolveOutcome::Places(s) => {
                        let mut out = FxHashSet::default();
                        for q in s {
                            out.insert(super::summary::append_projection(
                                self.tcx,
                                &q,
                                &[rustc_middle::mir::PlaceElem::Deref],
                            )?);
                        }
                        Some(out)
                    }
                    // 容器字段 load（如从 RefMut move 出 &mut）：继承容器派生
                    ResolveOutcome::ContainerOf(d) => Some(d),
                    ResolveOutcome::Unknown => None,
                }
            }
            _ => None,
        }
    }
}
```

`apply_primary_statement_effect` 的 Assign 分支改为（调用处不再传 `body`）：

```rust
            StatementKind::Assign(assign) => {
                let (dst, rvalue) = &**assign;
                let starts_deref =
                    matches!(dst.projection.first(), Some(rustc_middle::mir::PlaceElem::Deref));
                if starts_deref {
                    self.record_write(state, dst);
                } else if dst.projection.is_empty() {
                    state.derivation.remove(&dst.local);
                    if let Some(d) = self.derive_from_rvalue(state, rvalue) {
                        if !d.is_empty() {
                            state.derivation.insert(dst.local, d);
                        }
                    }
                }
            }
```

结构体改动：`MutationDataflow` 增加 `body: &'tcx Body<'tcx>` 字段（`run_body_dataflow` 构造时传入；`derive_from_rvalue` 里用 `self.body` 取 `local_decls` 做 `src.ty(&self.body.local_decls, self.tcx)`）。同时把 Task 2 结构体定义同步更新。

- [ ] **Step 4: 运行测试确认通过**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_`
Expected: PASS（全部既有 mutation 测试）

- [ ] **Step 5: Commit**

```bash
cd /home/wizeaz/RAP && git add rapx/src/analysis/mutation rapx/tests/suites/analyze.rs
git commit -m "feat(analysis): derivation propagation for mutation analysis

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 4: 手工表 + Call 表路径（内部可变性穿透）

**Files:**
- Modify: `rapx/src/analysis/mutation/table.rs`（完整条目 + 匹配 + trait fallback）
- Modify: `rapx/src/analysis/mutation/summary.rs`（模板实例化）
- Modify: `rapx/src/analysis/mutation/dataflow.rs`（Call 完整 transfer）
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Produces: `table::lookup(tcx, def_id) -> Option<TableEntry>`；`summary::instantiate_templates(tcx, callee, callee_args, entry) -> MutationSummary`；dataflow 的 Call 处理（后续 Task 5 复用同一代入路径）。
- Consumes: `crate::helpers::name::get_cleaned_def_path_name`；`crate::analysis::alias::adt_from_ty`。

- [ ] **Step 1: 写失败测试**

```rust
#[test]
fn mutation_cell_set_via_table() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::cell_set");
    assert_contain(block, "mutates: self.cell");
}

#[test]
fn mutation_refcell_write_via_table() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::refcell_write");
    assert_contain(block, "mutates: self.refcell");
}

#[test]
fn mutation_cell_as_ptr_write() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::cell_as_ptr_write");
    assert_contain(block, "mutates: self.cell");
}

#[test]
fn mutation_rc_make_mut() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::rc_make_mut");
    assert_contain(block, "mutates: self.rc");
}

#[test]
fn mutation_index_write_vec() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::index_write_vec");
    assert_contain(block, "mutates: self.vec");
}
```

- [ ] **Step 2: 运行测试确认失败**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_cell_set_via_table`
Expected: FAIL（表为空，call 不做任何代入）

- [ ] **Step 3: `table.rs`——条目、def path 匹配、trait-impl fallback**

匹配基于 `get_cleaned_def_path_name` 的输出。**键采用 module::name 形式**（如 `core::cell::set`、`alloc::rc::make_mut`、`core::ptr::write`），因为 impl 类型段在不同 rustc 版本/条目形态不稳定（db 证据：`core::ptr::mut_ptr::write`、`alloc::rc::from_raw`、`std::boxed::Box::<T>::from_raw` 并存）。`lookup` 对 cleaned path 生成多个候选归一化形式再查表：

```rust
use crate::helpers::name::get_cleaned_def_path_name;

const fn t(base: usize, deref: bool, fields: &'static [u32]) -> PlaceTemplate {
    PlaceTemplate { base, deref, fields }
}

/// (*arg0) —— 整体 pointee
const W_POINTEE0: &[PlaceTemplate] = &[t(0, true, &[])];
/// (*arg0).0 —— 内部可变性类型的值字段（Cell/RefCell 的 UnsafeCell 字段）
const W_FIELD0: &[PlaceTemplate] = &[t(0, true, &[0])];
const R_POINTEE0: &[PlaceTemplate] = &[t(0, true, &[])];
const R_FIELD0: &[PlaceTemplate] = &[t(0, true, &[0])];

fn entry(writes: &'static [PlaceTemplate], ret_derives: &'static [PlaceTemplate]) -> TableEntry {
    TableEntry {
        writes: writes.to_vec(),
        ret_derives: ret_derives.to_vec(),
    }
}

/// cleaned path 的候选归一化（impl 段/类型段随 rustc 版本形态不一）：
///   c1: 原样；c2: 去掉以 '<'/'{'/'[' 开头的段；c3: c2 再去掉类型段（首字母大写）。
fn path_candidates(path: &str) -> Vec<String> {
    let c1 = path.to_string();
    let segs: Vec<&str> = path.split("::").collect();
    let c2: Vec<&str> = segs
        .iter()
        .copied()
        .filter(|s| !s.starts_with('<') && !s.starts_with('{') && !s.starts_with('['))
        .collect();
    let c3: Vec<&str> = c2
        .iter()
        .copied()
        .filter(|s| !s.chars().next().is_some_and(char::is_uppercase))
        .collect();
    let mut out = vec![c1, c2.join("::"), c3.join("::")];
    out.dedup();
    out
}

/// 精确条目（键为 module::name 形式）。
/// 注：`core::cell::get` 目前唯一对应 UnsafeCell::get；若未来加入 Cell::get
///（纯读，无派生语义）需换用更精确的匹配。
fn exact_entry(path: &str) -> Option<TableEntry> {
    Some(match path {
        // 内部可变性写（Cell::replace 与 RefCell::replace 模板相同）
        "core::cell::set" | "core::cell::replace" => entry(W_FIELD0, &[]),
        // Cell::swap 与 RefCell::swap 模板相同：两个 cell 的值互换
        "core::cell::swap" => entry(&[t(0, true, &[0]), t(1, true, &[0])], &[]),
        // 内部可变性访问器
        "core::cell::get" => entry(&[], R_POINTEE0),      // UnsafeCell::get
        "core::cell::as_ptr" => entry(&[], R_FIELD0),     // Cell::as_ptr
        "core::cell::get_mut" => entry(&[], R_POINTEE0),  // Cell::get_mut / RefCell::get_mut
        "core::cell::borrow" | "core::cell::borrow_mut" => entry(&[], R_FIELD0),
        "alloc::rc::make_mut" | "alloc::rc::get_mut" => entry(&[], R_POINTEE0),
        "alloc::sync::make_mut" | "alloc::sync::get_mut" => entry(&[], R_POINTEE0),
        // 裸写/交换原语
        "core::ptr::write" | "core::ptr::mut_ptr::write" => entry(W_POINTEE0, &[]),
        "core::ptr::write_volatile" | "core::ptr::mut_ptr::write_volatile" => {
            entry(W_POINTEE0, &[])
        }
        "core::ptr::swap" | "core::ptr::mut_ptr::swap" | "core::mem::swap" => {
            entry(&[t(0, true, &[]), t(1, true, &[])], &[])
        }
        "core::ptr::copy" | "core::ptr::copy_nonoverlapping" => entry(&[t(1, true, &[])], &[]),
        "core::mem::replace" => entry(W_POINTEE0, &[]),
        _ => return None,
    })
}

pub(crate) fn lookup(tcx: TyCtxt<'_>, def_id: DefId) -> Option<TableEntry> {
    let path = get_cleaned_def_path_name(tcx, def_id);
    for cand in path_candidates(&path) {
        if let Some(e) = exact_entry(&cand) {
            return Some(e);
        }
    }
    trait_fallback(tcx, def_id)
}

/// Index/IndexMut/Deref/DerefMut 的 impl 方法：返回值指向 *self（trait 语义
/// 保证），对一切实现统一适用（RefMut/Box/Vec 索引/用户 Deref 类型全覆盖）。
fn trait_fallback(tcx: TyCtxt<'_>, def_id: DefId) -> Option<TableEntry> {
    let item = tcx.opt_associated_item(def_id)?;
    let rustc_middle::ty::AssocItemContainer::ImplContainer = item.container else {
        return None;
    };
    let impl_did = item.container_id(tcx);
    let trait_ref = tcx.impl_trait_ref(impl_did)?.skip_binder();
    let trait_path = get_cleaned_def_path_name(tcx, trait_ref.def_id);
    if !matches!(
        trait_path.as_str(),
        "core::ops::Index" | "core::ops::IndexMut" | "core::ops::Deref" | "core::ops::DerefMut"
    ) {
        return None;
    }
    let name = tcx.item_name(def_id);
    if matches!(name.as_str(), "index" | "index_mut" | "deref" | "deref_mut") {
        Some(entry(&[], R_POINTEE0))
    } else {
        None
    }
}
```

注意点（实现时校准）：`container_id` 的精确 API 随 rustc 版本变化（备选：`tcx.impl_of_assoc_item(def_id)` 或 `item.container_id(tcx)`）。**键校准以本 task 的 fixture 测试为准**（`mutation_cell_set_via_table` 等即校准 oracle）：若某表项未命中，在 `lookup` 入口临时 `rap_debug!("{path}")` 打印实际 cleaned path，把 `exact_entry` 的键改为打印出的 module::name 形式后移除调试打印。`path_candidates` 负责吸收 impl/类型段形态差异；若打印显示连候选形式也对不上（例如路径结构完全不同），以实际形态为准调整 `path_candidates`。

- [ ] **Step 4: `summary.rs`——模板实例化（类型 walker，Task 6 渲染复用）**

```rust
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Place, PlaceElem};
use rustc_middle::ty::{GenericArgsRef, Ty, TyKind};
use rustc_abi::FieldIdx;

use crate::analysis::alias::adt_from_ty;
use super::table::{PlaceTemplate, TableEntry};

/// 剥一层 Ref/RawPtr/Box，返回内部类型。pub(crate)：Task 6 的类型链 walker 复用。
pub(crate) fn peel_ptr(ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    match ty.kind() {
        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => Some(*inner),
        _ if ty.is_box() => Some(ty.boxed_ty()),
        _ => None,
    }
}

/// 把模板实例化为 callee frame 的 Place（Field 投影需要真实 Ty）。
fn instantiate_template<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    callee_args: GenericArgsRef<'tcx>,
    t: &PlaceTemplate,
) -> Option<Place<'tcx>> {
    // 注意：`tcx.fn_sig(...).instantiate(...)` 返回 Binder<FnSig>；inputs 走
    // Binder 辅助方法（与 helpers/name.rs:179 的 parse_outside_signature 同型）。
    let sig = tcx.fn_sig(callee).instantiate(tcx, callee_args);
    let inputs = sig.inputs().skip_binder();
    let mut ty = *inputs.get(t.base)?;
    let mut elems: Vec<PlaceElem<'tcx>> = Vec::new();
    if t.deref {
        ty = peel_ptr(ty)?;
        elems.push(PlaceElem::Deref);
    }
    for &f in t.fields {
        let (adt_did, args) = adt_from_ty(ty)?;
        let adt = tcx.adt_def(adt_did);
        let field = adt.all_fields().nth(f as usize)?;
        // 复用仓库既有 helper（alias 模块同款），避免 FieldDef::ty 的版本差异。
        let fty = crate::helpers::mir_utils::field_ty(tcx, field, args);
        elems.push(PlaceElem::Field(FieldIdx::from_usize(f as usize), fty));
        ty = fty;
    }
    Some(Place {
        local: Local::from_usize(t.base + 1),
        projection: tcx.mk_place_elems(&elems),
    })
}

/// 表条目 → callee frame 的 MutationSummary。
pub(crate) fn instantiate_templates<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    callee_args: GenericArgsRef<'tcx>,
    entry: &TableEntry,
) -> MutationSummary<'tcx> {
    let mut out = MutationSummary::default();
    for t in &entry.writes {
        match instantiate_template(tcx, callee, callee_args, t) {
            Some(p) => {
                out.writes.insert(p);
            }
            None => out.flags.unresolved_place = true,
        }
    }
    for t in &entry.ret_derives {
        match instantiate_template(tcx, callee, callee_args, t) {
            Some(p) => {
                out.ret_derives.insert(p);
            }
            None => out.flags.unresolved_place = true,
        }
    }
    out
}
```

（`PlaceElem`/`FieldIdx` 的 import 按上方 block；Field 投影构造用 `FieldIdx::from_usize`，与 `api_contracts/contract.rs:203` 一致。）

- [ ] **Step 5: `dataflow.rs`——Call 完整 transfer**

`apply_primary_terminator_effect` 的 Call 分支替换为：

```rust
        let TerminatorKind::Call { func, args, destination, .. } = &terminator.kind else {
            return;
        };
        state.derivation.remove(&destination.local);

        use rustc_middle::mir::Operand;
        use rustc_middle::ty::{self, EarlyBinder};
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
        #[cfg(rapx_ge_99)]
        let raw_callee_args = raw_callee_args.skip_binder();
        let callee_args = self.tcx.instantiate_and_normalize_erasing_regions(
            self.generic_args,
            self.typing_env,
            EarlyBinder::bind(self.tcx, raw_callee_args),
        );
        let summary = self.query.query_mutations(callee, callee_args);
        state.flags.or_assign(&summary.flags);

        // 预先解析每个实际参数的 pointee（callee 的 *arg_k 对应内存）。
        let actuals: Vec<Option<rustc_hash::FxHashSet<Place<'tcx>>>> = args
            .iter()
            .map(|a| {
                let p = a.node.place()?;
                let pointee = super::summary::append_projection(
                    self.tcx,
                    &p,
                    &[rustc_middle::mir::PlaceElem::Deref],
                )?;
                match resolve_place(self.tcx, &state.derivation, self.arg_count, &pointee) {
                    ResolveOutcome::Places(s) => Some(s),
                    _ => None, // 常量实参/容器/未知：无法代入
                }
            })
            .collect();

        // 写入代入（单遍）：callee write 剥掉首个 Deref，拼到实际参数 pointee 上。
        for w in &summary.writes {
            let k = w.local.as_usize();
            if k == 0 || k > actuals.len() {
                continue;
            }
            if !matches!(w.projection.first(), Some(rustc_middle::mir::PlaceElem::Deref)) {
                continue; // callee 局部写，不可观察
            }
            let Some(targets) = &actuals[k - 1] else { continue };
            for a in targets {
                match super::summary::append_projection(self.tcx, a, &w.projection[1..]) {
                    Some(p) if is_observable(&p, self.arg_count) => {
                        state.writes.insert(p);
                    }
                    Some(_) => {}
                    None => state.flags.unresolved_place = true,
                }
            }
        }

        // 返回派生（仅表条目非空）：destination 派生自代入后的来源 place。
        if !summary.ret_derives.is_empty() {
            let mut d = FxHashSet::default();
            for r in &summary.ret_derives {
                let k = r.local.as_usize();
                if k == 0 || k > args.len() {
                    continue;
                }
                let Some(ap) = args[k - 1].node.place() else { continue };
                let Some(combined) =
                    super::summary::append_projection(self.tcx, &ap, &r.projection)
                else {
                    state.flags.unresolved_place = true;
                    continue;
                };
                match resolve_place(self.tcx, &state.derivation, self.arg_count, &combined) {
                    ResolveOutcome::Places(s) => d.extend(s),
                    ResolveOutcome::ContainerOf(cd) => d.extend(cd),
                    ResolveOutcome::Unknown => state.flags.unresolved_place = true,
                }
            }
            if !d.is_empty() {
                state.derivation.insert(destination.local, d);
            }
        }
```

`query.rs` 的 `query_mutations` 在 MIR 分支前插入表查询（表优先）：

```rust
        // 表优先于 MIR（spec §"过程间查询"）。
        if let Some(entry) = super::table::lookup(self.tcx, def_id) {
            let result = Rc::new(super::summary::instantiate_templates(
                self.tcx, def_id, generic_args, &entry,
            ));
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }
```

- [ ] **Step 6: 运行测试确认通过**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_`
Expected: PASS。若某表项键不匹配（如 `Cell::set` 的 cleaned path 与预期不符），用临时 `rap_debug!` 在 `lookup` 入口打印实际 path 校准键值后固定。

- [ ] **Step 7: Commit**

```bash
cd /home/wizeaz/RAP && git add rapx/src/analysis/mutation rapx/tests/suites/analyze.rs
git commit -m "feat(analysis): hand-written std table with interior-mutability and index accessors

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 5: 过程间 MIR 展开 + Kleene 迭代 + 深度帽

**Files:**
- Modify: `rapx/src/analysis/mutation/query.rs`（完整版：in_progress/hit_in_progress/depth/semantically_same）
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Produces: 完整 `MutationQuery`（结构与 `api_contracts/query.rs` 的 `ContractQuery` 同构）。
- Consumes: Task 4 的 Call transfer（无需改动——`query_mutations` 内部升级自动生效）。

- [ ] **Step 1: 写失败测试**

```rust
#[test]
fn mutation_via_helper_summary() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::via_helper");
    assert_contain(block, "mutates: self.a");
}

#[test]
fn mutation_recursion_terminates() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "recursive");
    assert_contain(block, "mutates: *n");
    assert_contain(block, "recursion: true");
}

#[test]
fn mutation_divergent_recursion_depth_cap() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "divergent");
    assert_contain(block, "recursion: true");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_indirect_call_flagged() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "indirect_call_api");
    assert_contain(block, "indirect_call: true");
}

#[test]
fn mutation_unknown_callee_flagged() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "unknown_callee_api");
    assert_contain(block, "unknown_callee: true");
    assert_not_contain(block, "mutates:");
}
```

- [ ] **Step 2: 运行测试确认失败/问题**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_via_helper_summary`
Expected: `via_helper` 当前可能已 PASS（Task 4 的 query 已走 MIR 分支）——但 `recursive`/`divergent` 会**栈溢出或 hang**（无 Kleene/深度帽）；`unknown_callee_api` 无 flag。逐个确认。

- [ ] **Step 3: `query.rs` 完整版**

照 `api_contracts/query.rs` 的 `ContractQuery` 结构改写（缓存 + in_progress + hit_in_progress + depth + Kleene 迭代），差异：无 JSON 叶、表查询在 MIR 之前、`semantically_same` 直接比较三组件（无 provenance）：

```rust
//! Memoized interprocedural mutation query with Kleene-iteration recursion
//! handling (spec §"过程间查询、递归与 std 策略").

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgsRef, TyCtxt};

use super::summary::{Incompleteness, MutationSummary};
use crate::compat::{FxHashMap, FxHashSet};

/// Backstop for monomorphization-divergent recursion (f<T> -> f<Vec<T>>):
/// cache keys never repeat, so cycle detection cannot fire. Over the limit:
/// empty writes + recursion flag (under-approximation, per spec).
pub const MAX_QUERY_DEPTH: usize = 32;

pub(crate) struct MutationQuery<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    cache: RefCell<FxHashMap<(DefId, GenericArgsRef<'tcx>), Rc<MutationSummary<'tcx>>>>,
    in_progress: RefCell<FxHashSet<(DefId, GenericArgsRef<'tcx>)>>,
    hit_in_progress: Cell<bool>,
    depth: Cell<usize>,
}

impl<'tcx> MutationQuery<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            cache: RefCell::new(FxHashMap::default()),
            in_progress: RefCell::new(FxHashSet::default()),
            hit_in_progress: Cell::new(false),
            depth: Cell::new(0),
        }
    }

    pub(crate) fn query_mutations(
        &self,
        def_id: DefId,
        generic_args: GenericArgsRef<'tcx>,
    ) -> Rc<MutationSummary<'tcx>> {
        let key = (def_id, generic_args);
        if let Some(hit) = self.cache.borrow().get(&key) {
            if self.in_progress.borrow().contains(&key) {
                self.hit_in_progress.set(true);
            }
            return hit.clone();
        }
        if self.depth.get() >= MAX_QUERY_DEPTH {
            return Rc::new(MutationSummary {
                flags: Incompleteness {
                    recursion: true,
                    ..Default::default()
                },
                ..Default::default()
            });
        }

        // 表优先于 MIR（spec：表项行为确定，且兜住 intrinsic/无 MIR 函数）。
        if let Some(entry) = super::table::lookup(self.tcx, def_id) {
            let result = Rc::new(super::summary::instantiate_templates(
                self.tcx,
                def_id,
                generic_args,
                &entry,
            ));
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }

        if !self.tcx.is_mir_available(def_id) {
            let result = Rc::new(MutationSummary {
                flags: Incompleteness {
                    unknown_callee: true,
                    ..Default::default()
                },
                ..Default::default()
            });
            self.cache.borrow_mut().insert(key, result.clone());
            return result;
        }

        // Kleene 迭代（同 ContractQuery：从 ∅ 出发，单调递增收敛到最小不动点）。
        self.cache
            .borrow_mut()
            .insert(key, Rc::new(MutationSummary::default()));
        self.in_progress.borrow_mut().insert(key);
        self.depth.set(self.depth.get() + 1);
        let result = loop {
            let outer_hit = self.hit_in_progress.replace(false);
            let new = Rc::new(super::dataflow::run_body_dataflow(self, def_id, generic_args));
            let hit = self.hit_in_progress.get();
            self.hit_in_progress.set(outer_hit);
            let changed = self.cache.borrow().get(&key).unwrap() != &new;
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
}
```

（`MutationSummary`/`Incompleteness`/`Place` 均 derive `PartialEq`，`!=` 直接可做语义收敛判定——无 provenance 增长问题。）

注意：本 task 起，无 MIR 且未收录的 callee 由 query 层统一产生 `unknown_callee` 空 summary 并沿 flags 传播，dataflow 的 Call 分支无需任何额外标记逻辑。

- [ ] **Step 4: 运行测试确认通过**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_`
Expected: PASS（含递归终止与 flag 断言）

- [ ] **Step 5: Commit**

```bash
cd /home/wizeaz/RAP && git add rapx/src/analysis/mutation rapx/tests/suites/analyze.rs
git commit -m "feat(analysis): interprocedural mutation query with Kleene iteration and depth cap

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

### Task 6: 类型层级渲染（`arg0.a` → `S::a`）+ JSON fields

**Files:**
- Modify: `rapx/src/analysis/mutation/mod.rs`（field 链 walker + 渲染/JSON 填充 + 显示层吸收）
- Modify: `rapx/tests/analyze/mutation_simple/src/lib.rs`（新增 `whole_and_field` API）
- Test: `rapx/tests/suites/analyze.rs`

**Interfaces:**
- Produces: `MutationAnalyzer::field_chain(api, place) -> Vec<(String, String, usize)>`（`(ty_def_path, field_name, field_index)`）；`absorbed_writes(api, summary) -> Vec<Place>`；文本渲染 `mutates: self.a  (S::a)`。
- Consumes: `crate::helpers::name::get_cleaned_def_path_name`；`crate::analysis::alias::adt_from_ty`；`summary::peel_ptr`（Task 4 定义为 `pub(crate)`）。

walker 规则（spec §"两级渲染"）：从根 local 类型出发，遇 Ref/RawPtr/Box 剥层；Field 投影在 ADT 上记录 `(def_path, name, idx)` 并进入字段类型；**`core::cell::{Cell, RefCell, UnsafeCell}` 视为透明包裹——下降但不记录**；其他情况（tuple/非 ADT/Downcast）停止。文本 place 渲染同步跳过透明包裹 hop（`self.cell` 而非 `self.cell.value`）。

**显示层吸收**（spec §"可观察性过滤与输出渲染"：`*_1` 与 `(*_1).0` 同时存在时整体写吸收字段写）：渲染与 JSON 使用 `absorbed_writes`，丢弃那些存在同根严格前缀 place 的写；内部 typed 结果（`MutationSummary.writes`）保留完整集合，仅输出层吸收。

- [ ] **Step 1: 写失败测试**

```rust
#[test]
fn mutation_type_level_chain_text() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::direct_field_write");
    assert_contain(block, "mutates: self.a  (S::a)");
    // Cell 字段的 UnsafeCell 尾跳被折叠：不出现 self.cell.value
    let cell_block = mutation_block(&output, "S::cell_set");
    assert_contain(cell_block, "mutates: self.cell  (S::cell)");
    assert_not_contain(cell_block, ".value");
}

#[test]
fn mutation_json_fields() {
    let _ = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/mutation_simple").join("api_mutations.json"))
            .expect("read api_mutations.json fail");
    assert_contain(&json, "\"place\": \"self.a\"");
    assert_contain(&json, "\"field\": \"a\"");
    assert_contain(&json, "\"index\": 0");
}

#[test]
fn mutation_whole_write_absorbs_field_write() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    // `(*p).x = 1; *p = Inner{..}` 同时写 (*_1) 与 (*_1).0：
    // 显示层吸收后只出现整体写 *p，不出现 *p.x。
    let block = mutation_block(&output, "whole_and_field");
    assert_contain(block, "mutates: *p");
    assert_not_contain(block, "mutates: *p.x");
}
```

- [ ] **Step 2: 运行测试确认失败**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_type_level_chain_text mutation_json_fields`
Expected: FAIL（当前无 `(S::a)` 后缀，fields 为空数组）

- [ ] **Step 3: 实现 field 链 walker 并接入渲染/JSON**

`mod.rs` 增加：

```rust
    /// std 透明包裹（其内部 field hop 在显示与类型链中都折叠）。
    fn is_transparent_wrapper(tcx: TyCtxt<'tcx>, adt_did: DefId) -> bool {
        matches!(
            crate::helpers::name::get_cleaned_def_path_name(tcx, adt_did).as_str(),
            "core::cell::Cell" | "core::cell::RefCell" | "core::cell::UnsafeCell"
        )
    }

    /// 走 field 链：返回 (ty_def_path, field_name, field_index) 序列。
    /// 遇 Ref/RawPtr/Box 剥层；透明包裹下降不记录；其余停止。
    fn field_chain(
        &self,
        api: DefId,
        place: &rustc_middle::mir::Place<'tcx>,
    ) -> Vec<(String, String, usize)> {
        use rustc_middle::mir::PlaceElem;
        let body = self.tcx.optimized_mir(api);
        let mut ty = body.local_decls[place.local].ty;
        let mut out = Vec::new();
        for e in place.projection.iter() {
            match e {
                PlaceElem::Deref => match summary::peel_ptr(ty) {
                    Some(inner) => ty = inner,
                    None => break,
                },
                PlaceElem::Field(field, fty) => {
                    let Some((adt_did, _)) = crate::analysis::alias::adt_from_ty(ty) else {
                        break;
                    };
                    if Self::is_transparent_wrapper(self.tcx, adt_did) {
                        ty = *fty;
                        continue;
                    }
                    let adt = self.tcx.adt_def(adt_did);
                    let Some(fdef) = adt.all_fields().nth(field.index()) else { break };
                    out.push((
                        self.tcx.def_path_str(adt_did),
                        fdef.name.to_string(),
                        field.index(),
                    ));
                    ty = *fty;
                }
                _ => break,
            }
        }
        out
    }
```

显示层吸收辅助（`emit_text`/`emit_json` 改用它的结果，替代直接遍历 `summary.writes`）：

```rust
    /// 显示层吸收：丢弃存在同根严格前缀 place 的写（整体写吸收字段写）。
    /// typed 结果保留完整集合，仅输出层吸收。
    fn absorbed_writes(
        &self,
        summary: &MutationSummary<'tcx>,
    ) -> Vec<rustc_middle::mir::Place<'tcx>> {
        let mut out: Vec<rustc_middle::mir::Place<'tcx>> = Vec::new();
        for w in &summary.writes {
            let absorbed = summary.writes.iter().any(|p| {
                p.local == w.local
                    && p.projection.len() < w.projection.len()
                    && p.projection
                        .iter()
                        .zip(w.projection.iter())
                        .all(|(a, b)| a == b)
            });
            if !absorbed {
                out.push(*w);
            }
        }
        out.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
        out
    }
```

fixture 新增 API（加入 `rapx/tests/analyze/mutation_simple/src/lib.rs`，放在 `raw_ptr_write` 附近）：

```rust
/// Task 6: whole-pointee write absorbs the field write in display (`*p`, not `*p.x`).
pub unsafe fn whole_and_field(p: *mut Inner) {
    unsafe {
        (*p).x = 1;
        *p = Inner { x: 0 };
    }
}
```

`render_place` 的 Field 分支加透明包裹折叠（与 walker 同一判定）：

```rust
                PlaceElem::Field(field, fty) => {
                    if let rustc_middle::ty::TyKind::Adt(adt, _) = ty.kind() {
                        if Self::is_transparent_wrapper(self.tcx, adt.did()) {
                            ty = *fty;
                            continue;
                        }
                    }
                    ... // 原有渲染逻辑
                }
```

`emit_text` 的写行加类型链后缀：

```rust
            for w in &summary.writes {
                let place_text = self.render_place(*api, w);
                let chain = self.field_chain(*api, w);
                let suffix = if chain.is_empty() {
                    String::new()
                } else {
                    let parts: Vec<String> = chain
                        .iter()
                        .map(|(ty, field, _)| format!("{ty}::{field}"))
                        .collect();
                    format!("  ({})", parts.join(" -> "))
                };
                out.push_str(&format!("  mutates: {place_text}{suffix}\n"));
            }
```

（`emit_text`/`emit_json` 均改为遍历 `self.absorbed_writes(summary)` 而非直接遍历 `summary.writes`；`emit_json` 的 `fields` 改为 `self.field_chain(*api, p)` 映射为 `JsonField { ty, field, index }`。）

- [ ] **Step 4: 运行测试确认通过**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests mutation_`
Expected: PASS（全部 mutation 测试）

- [ ] **Step 5: 全量回归**

Run: `cd /home/wizeaz/RAP/rapx && cargo test --test tests`
Expected: PASS（确认未破坏 contract/alias 等既有套件；若 CI 有独立脚本按仓库惯例执行）

- [ ] **Step 6: Commit**

```bash
cd /home/wizeaz/RAP && git add rapx/src/analysis/mutation rapx/tests/suites/analyze.rs
git commit -m "feat(analysis): type-level field chain rendering for mutation report

Co-Authored-By: Claude Code <noreply@anthropic.com>"
```

---

## Self-Review 记录

- **Spec 覆盖**：核心 API（Task 1/5）、数据类型（Task 1/2）、forward dataflow + transfer rules（Task 2/3）、Call 代入（Task 4/5）、手工表 + trait fallback（Task 4）、Index 截断（Task 1 `append_projection` + Task 3 测试）、可观察性过滤（Task 2）、两级渲染（Task 2 参数视角 + Task 6 类型视角）、JSON（Task 1/6）、CLI（Task 1）、递归/深度帽（Task 5）、测试矩阵（各 task 对应行）——全覆盖。
- **明确排除项**（通用 ret 推导、`_0` 输出、堆二级 provenance）未混入任何 task。
- **类型一致性**：`MutationSummary{writes, ret_derives, flags}`、`resolve_place`/`ResolveOutcome`、`is_observable`、`append_projection`、`instantiate_templates`、`table::lookup` 的签名在 Task 1-6 间一致；`Incompleteness` 五字段（`recursion/indirect_call/unknown_callee/unresolved_place/unsupported_rvalue`）与 spec 一致（spec 的 `unsupported_rvalue` 在当前规则下不由具体规则设置，保留字段备用）。
