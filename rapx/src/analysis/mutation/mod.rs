//! Field-sensitive mutation analysis. See
//! docs/superpowers/specs/2026-10-13-mutation-analysis-design.md.

pub mod dataflow;
pub mod query;
pub mod summary;
pub mod table;

use std::path::PathBuf;
use std::rc::Rc;

use glob::Pattern;
use rustc_hash::FxHashSet;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::Place;
use rustc_middle::ty::{self, TyCtxt};
use serde::Serialize;

use crate::analysis::Analysis;
use crate::analysis::api_contracts::contract::{AddrKind, CNumExpr};
use crate::analysis::api_dependency::{self, ApiDependencyGraph, is_def_id_public};
use crate::verify::contract::types::NumericBinOp;

use query::MutationQuery;
use summary::{Incompleteness, MutationSummary, ValueSet};

pub struct MutationAnalyzer<'tcx> {
    tcx: TyCtxt<'tcx>,
    glob: Option<Pattern>,
    dump: Option<PathBuf>,
    mono: bool,
    query: MutationQuery<'tcx>,
    report: Vec<ApiReport<'tcx>>,
}

struct ApiReport<'tcx> {
    api: DefId,
    monos: Vec<MonoReport<'tcx>>,
}

struct MonoReport<'tcx> {
    args: ty::GenericArgsRef<'tcx>,
    summary: Rc<MutationSummary<'tcx>>,
}

impl<'tcx> Analysis for MutationAnalyzer<'tcx> {
    fn run(&mut self) {
        let graph = self.mono.then(|| {
            let config = api_dependency::Config {
                visit_config: api_dependency::VisitConfig {
                    include_unsafe: true,
                    include_unstable_api: true,
                    ..api_dependency::VisitConfig::default()
                },
                ..api_dependency::Config::default()
            };
            let mut graph = ApiDependencyGraph::new(self.tcx);
            graph.build(&config);
            graph
        });
        self.analyze(graph.as_ref());
        if self.dump.is_none() {
            self.emit_text();
        }
        self.emit_json();
    }
}

impl<'tcx> MutationAnalyzer<'tcx> {
    fn analyze(&mut self, graph: Option<&ApiDependencyGraph<'tcx>>) {
        for api in self.public_apis() {
            let instances = match graph {
                Some(graph) => graph.mono_args_for(api),
                None => vec![ty::GenericArgs::identity_for_item(self.tcx, api)],
            };
            let unresolved = instances.is_empty();
            let monos: Vec<_> = instances
                .into_iter()
                .filter_map(|args| {
                    let summary = self.query.query_mutations(api, args);
                    // Values include ret facts, so every API with a non-unit
                    // return is reported; flags alone are also worth reporting.
                    if summary.values.is_empty() && summary.flags == Incompleteness::default() {
                        None
                    } else {
                        Some(MonoReport { args, summary })
                    }
                })
                .collect();
            if !monos.is_empty() || unresolved {
                self.report.push(ApiReport { api, monos });
            }
        }
    }

    pub fn new(tcx: TyCtxt<'tcx>, glob: Option<String>, dump: Option<PathBuf>) -> Self {
        let glob = glob.map(|pattern| {
            Pattern::new(pattern.as_str())
                .unwrap_or_else(|err| panic!("invalid glob pattern `{pattern}`: {err}"))
        });
        Self {
            tcx,
            glob,
            dump,
            mono: false,
            query: MutationQuery::new(tcx),
            report: Vec::new(),
        }
    }

    pub fn with_mono(mut self, mono: bool) -> Self {
        self.mono = mono;
        self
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
                        && (matches!(ty.kind(), rustc_middle::ty::TyKind::Ref(..)) || ty.is_box());
                    if !elide {
                        s = format!("*{s}");
                    }
                    ty = match ty.kind() {
                        rustc_middle::ty::TyKind::Ref(_, inner, _)
                        | rustc_middle::ty::TyKind::RawPtr(inner, _) => *inner,
                        _ if ty.is_box() => ty.boxed_ty().unwrap(),
                        _ => return s, // 不应发生；保守返回已渲染前缀
                    };
                }
                PlaceElem::Field(field, fty) => {
                    // 指针包裹（Box / Unique / NonNull 等）的内部字段 hop 折叠：
                    // 不渲染 `.0`，避免输出 `*b.0` / `boxed::Box::0`
                    // （与 field_chain 同一判定）。
                    if summary::is_ptr_wrapper_ty(self.tcx, ty) {
                        ty = fty;
                        continue;
                    }
                    // std 透明包裹（Cell/RefCell/UnsafeCell）的 hop 折叠：不渲染
                    // `.value`，直接下降（与 field_chain 同一判定）。
                    if let rustc_middle::ty::TyKind::Adt(adt, _) = ty.kind() {
                        if summary::is_transparent_wrapper(self.tcx, adt.did()) {
                            ty = fty;
                            continue;
                        }
                    }
                    // 字段名：非 enum 的 ADT 取字段名，其余取序号。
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
                    ty = fty;
                }
                _ => {}
            }
        }
        s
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
                    // 指针包裹（Box / Unique / NonNull）内部字段 hop 折叠：不记录
                    // 类型层字段（避免 `boxed::Box::0`）。
                    if summary::is_ptr_wrapper_ty(self.tcx, ty) {
                        ty = fty;
                        continue;
                    }
                    let Some((adt_did, _)) = crate::analysis::alias::adt_from_ty(ty) else {
                        break;
                    };
                    if summary::is_transparent_wrapper(self.tcx, adt_did) {
                        ty = fty;
                        continue;
                    }
                    let adt = self.tcx.adt_def(adt_did);
                    let Some(fdef) = adt.all_fields().nth(field.index()) else {
                        break;
                    };
                    out.push((
                        self.tcx.def_path_str(adt_did),
                        fdef.name.to_string(),
                        field.index(),
                    ));
                    ty = fty;
                }
                _ => break,
            }
        }
        out
    }

    /// Type-level field-chain suffix, e.g. `  (S::a)` or `  (A::x -> B::y)`.
    fn chain_suffix(&self, api: DefId, place: &Place<'tcx>) -> String {
        let chain = self.field_chain(api, place);
        if chain.is_empty() {
            return String::new();
        }
        let parts: Vec<String> = chain
            .iter()
            .map(|(ty, field, _)| format!("{ty}::{field}"))
            .collect();
        format!("  ({})", parts.join(" -> "))
    }

    fn json_fields(&self, api: DefId, place: &Place<'tcx>) -> Vec<JsonField> {
        self.field_chain(api, place)
            .into_iter()
            .map(|(ty, field, index)| JsonField { ty, field, index })
            .collect()
    }

    /// Render a value relation: sorted, deduplicated `a | b | ...`.
    fn render_value(&self, api: DefId, vs: &ValueSet<'tcx>) -> String {
        let mut parts: Vec<String> = vs
            .candidates()
            .iter()
            .map(|e| self.render_expr(api, e))
            .collect();
        parts.sort();
        parts.dedup();
        parts.join(" | ")
    }

    /// Render a binary operand. The printer emits no precedence-aware
    /// parenthesization, so any nested `Binary` is wrapped: without this,
    /// `(self.a + 1) * 2` would render as `self.a + 1 * 2`. Atoms (places,
    /// constants, `Depend`, ...) stay unchanged.
    fn render_operand(&self, api: DefId, e: &CNumExpr<'tcx>) -> String {
        match e {
            CNumExpr::Binary { .. } => format!("({})", self.render_expr(api, e)),
            _ => self.render_expr(api, e),
        }
    }

    /// Render one value expression in parameter view (mirrors the contract
    /// renderer's surface syntax).
    fn render_expr(&self, api: DefId, e: &CNumExpr<'tcx>) -> String {
        match e {
            CNumExpr::Place(p) => self.render_place(api, p),
            CNumExpr::AddrOf { place, kind } => {
                let p = self.render_place(api, place);
                match kind {
                    AddrKind::Shared => format!("&{p}"),
                    AddrKind::Mut => format!("&mut {p}"),
                    AddrKind::RawConst => format!("&raw const {p}"),
                    AddrKind::RawMut => format!("&raw mut {p}"),
                }
            }
            CNumExpr::Depend(places) => {
                let parts: Vec<String> = places.iter().map(|p| self.render_place(api, p)).collect();
                format!("Depend([{}])", parts.join(", "))
            }
            CNumExpr::Const(n) => n.to_string(),
            CNumExpr::SizeOf(t) => format!("size_of({t})"),
            CNumExpr::AlignOf(t) => format!("align_of({t})"),
            CNumExpr::Len(inner) => format!("len({})", self.render_expr(api, inner)),
            CNumExpr::Binary { op, lhs, rhs } => format!(
                "{} {} {}",
                self.render_operand(api, lhs),
                bin_op_str(*op),
                self.render_operand(api, rhs)
            ),
            CNumExpr::InternalLocal => "?".to_string(),
        }
    }

    /// One rendered write line: `mutates: <place> = <value><suffix>` where
    /// the suffix is the type-level field chain, e.g. `  (S::a)` or
    /// `  (A::x -> B::y)`.
    fn mutation_line(&self, api: DefId, place: &Place<'tcx>, value: &ValueSet<'tcx>) -> String {
        format!(
            "mutates: {} = {}{}",
            self.render_place(api, place),
            self.render_value(api, value),
            self.chain_suffix(api, place)
        )
    }

    /// One rendered pointee line: `returns: ret -> <place><suffix>`.
    fn pointee_line(&self, api: DefId, place: &Place<'tcx>) -> String {
        format!(
            "returns: ret -> {}{}",
            self.render_place(api, place),
            self.chain_suffix(api, place)
        )
    }

    /// Field-chain suffix for a ret value line: normally the fact place's own
    /// chain. A whole-`ret` fact has no chain of its own, so it borrows the
    /// chain of its single distinct `AddrOf` target; with multiple distinct
    /// targets the suffix is ambiguous and omitted.
    fn ret_value_suffix(&self, api: DefId, place: &Place<'tcx>, value: &ValueSet<'tcx>) -> String {
        let suffix = self.chain_suffix(api, place);
        if !suffix.is_empty() || !place.projection.is_empty() {
            return suffix;
        }
        let mut targets: FxHashSet<Place<'tcx>> = FxHashSet::default();
        for e in value.candidates() {
            if let CNumExpr::AddrOf { place, .. } = e {
                targets.insert(place);
            }
        }
        if targets.len() == 1 {
            let target = targets.into_iter().next().expect("one target");
            self.chain_suffix(api, &target)
        } else {
            String::new()
        }
    }

    fn push_text(
        &self,
        out: &mut String,
        api: DefId,
        summary: &MutationSummary<'tcx>,
        indent: &str,
    ) {
        let flags = summary.flags;
        if flags != Incompleteness::default() {
            out.push_str(&format!("{indent}incomplete: {flags:?}\n"));
        }
        let mut writes: Vec<String> = absorbed_facts(
            summary
                .values
                .iter()
                .filter(|(p, _)| p.local.as_usize() >= 1),
        )
        .into_iter()
        .map(|(p, v)| self.mutation_line(api, p, v))
        .collect();
        writes.sort();
        writes.dedup();
        for w in writes {
            out.push_str(&format!("{indent}{w}\n"));
        }

        let mut rets = absorbed_facts(summary.ret_values());
        rets.sort_by_key(|(p, _)| self.render_place(api, p));
        let implied: FxHashSet<Place<'tcx>> = rets
            .iter()
            .flat_map(|(_, v)| v.candidates())
            .filter_map(|e| match e {
                CNumExpr::AddrOf { place, .. } => Some(place),
                _ => None,
            })
            .collect();
        for (p, v) in &rets {
            out.push_str(&format!(
                "{indent}returns: {} = {}{}\n",
                self.render_place(api, p),
                self.render_value(api, v),
                self.ret_value_suffix(api, p, v)
            ));
        }
        // Pointee lines only for ret-derives not implied by an AddrOf
        // candidate in a ret value fact.
        let mut pointees: Vec<Place<'tcx>> = summary
            .ret_derives
            .iter()
            .filter(|p| !implied.contains(p))
            .copied()
            .collect();
        pointees.sort_by_key(|p| self.render_place(api, p));
        for p in pointees {
            out.push_str(&format!("{indent}{}\n", self.pointee_line(api, &p)));
        }
    }

    fn emit_text(&self) {
        let mut out = String::from("Mutation Report:\n");
        for report in &self.report {
            out.push_str(&format!("API: {}:\n", self.tcx.def_path_str(report.api)));
            if self.mono {
                for mono in &report.monos {
                    out.push_str(&format!(
                        "  Mono: {}:\n",
                        self.tcx.def_path_str_with_args(report.api, mono.args)
                    ));
                    self.push_text(&mut out, report.api, &mono.summary, "    ");
                }
            } else if let Some(mono) = report.monos.first() {
                self.push_text(&mut out, report.api, &mono.summary, "  ");
            }
        }
        rap_info!("{out}");
    }

    fn json_api(
        &self,
        api: DefId,
        args: Option<ty::GenericArgsRef<'tcx>>,
        summary: &MutationSummary<'tcx>,
    ) -> JsonApi {
        JsonApi {
            api: args.map_or_else(
                || self.tcx.def_path_str(api),
                |args| self.tcx.def_path_str_with_args(api, args),
            ),
            flags: summary.flags,
            mutations: {
                let mut v: Vec<JsonMutation> = absorbed_facts(
                    summary
                        .values
                        .iter()
                        .filter(|(p, _)| p.local.as_usize() >= 1),
                )
                .into_iter()
                .map(|(p, vs)| JsonMutation {
                    place: self.render_place(api, p),
                    fields: self.json_fields(api, p),
                    value: self.render_value(api, vs),
                })
                .collect();
                v.sort_by(|a, b| {
                    (a.place.as_str(), a.value.as_str()).cmp(&(b.place.as_str(), b.value.as_str()))
                });
                v
            },
            returns: {
                let rets = absorbed_facts(summary.ret_values());
                let implied: FxHashSet<Place<'tcx>> = rets
                    .iter()
                    .flat_map(|(_, vs)| vs.candidates())
                    .filter_map(|e| match e {
                        CNumExpr::AddrOf { place, .. } => Some(place),
                        _ => None,
                    })
                    .collect();
                let mut v: Vec<JsonReturn> = Vec::new();
                for (p, vs) in &rets {
                    let mut pointees: Vec<JsonPointee> = vs
                        .candidates()
                        .into_iter()
                        .filter_map(|e| match e {
                            CNumExpr::AddrOf { place, .. } => Some(JsonPointee {
                                place: self.render_place(api, &place),
                                fields: self.json_fields(api, &place),
                            }),
                            _ => None,
                        })
                        .collect();
                    pointees.sort_by(|a, b| a.place.cmp(&b.place));
                    pointees.dedup_by(|a, b| a.place == b.place);
                    v.push(JsonReturn {
                        kind: "value",
                        place: self.render_place(api, p),
                        fields: self.json_fields(api, p),
                        value: Some(self.render_value(api, vs)),
                        pointees: (!pointees.is_empty()).then_some(pointees),
                        points_to: None,
                    });
                }
                v.sort_by(|a, b| a.place.cmp(&b.place));
                // Pointee entries for ret-derives not implied by any
                // value fact's AddrOf candidate.
                let mut pointees: Vec<Place<'tcx>> = summary
                    .ret_derives
                    .iter()
                    .filter(|p| !implied.contains(p))
                    .copied()
                    .collect();
                pointees.sort_by_key(|p| self.render_place(api, p));
                for p in pointees {
                    v.push(JsonReturn {
                        kind: "pointee",
                        place: "ret".to_string(),
                        fields: self.json_fields(api, &p),
                        value: None,
                        pointees: None,
                        points_to: Some(self.render_place(api, &p)),
                    });
                }
                v
            },
        }
    }

    fn emit_json(&self) {
        let Some(path) = &self.dump else { return };
        let json = if self.mono {
            serde_json::to_string_pretty(&JsonGroupedReport {
                apis: self
                    .report
                    .iter()
                    .map(|report| JsonGroupedApi {
                        api: self.tcx.def_path_str(report.api),
                        monos: report
                            .monos
                            .iter()
                            .map(|mono| self.json_api(report.api, Some(mono.args), &mono.summary))
                            .collect(),
                    })
                    .collect(),
            })
        } else {
            serde_json::to_string_pretty(&JsonReport {
                apis: self
                    .report
                    .iter()
                    .filter_map(|report| {
                        report
                            .monos
                            .first()
                            .map(|mono| self.json_api(report.api, None, &mono.summary))
                    })
                    .collect(),
            })
        }
        .expect("failed to serialize mutation report");
        std::fs::write(path, &json)
            .unwrap_or_else(|err| panic!("failed to write {}: {err}", path.display()));
        rap_info!("Mutation report dumped to {}", path.display());
    }
}

/// Display-level absorption: drop a fact when a precise strict-prefix parent
/// fact exists (a whole write absorbs field writes). An imprecise parent
/// (`Depend`/widened) does not absorb precise children, so field precision is
/// not lost. Typed results keep the full set; only output absorbs.
fn absorbed_facts<'a, 'tcx>(
    facts: impl Iterator<Item = (&'a Place<'tcx>, &'a ValueSet<'tcx>)>,
) -> Vec<(&'a Place<'tcx>, &'a ValueSet<'tcx>)> {
    let all: Vec<_> = facts.collect();
    all.iter()
        .copied()
        .filter(|(p, _)| {
            !all.iter().any(|(q, qv)| {
                q.local == p.local
                    && q.projection.len() < p.projection.len()
                    && q.projection
                        .iter()
                        .zip(p.projection.iter())
                        .all(|(a, b)| a == b)
                    && qv.is_precise()
            })
        })
        .collect()
}

#[derive(Serialize)]
struct JsonGroupedReport {
    apis: Vec<JsonGroupedApi>,
}

#[derive(Serialize)]
struct JsonGroupedApi {
    api: String,
    monos: Vec<JsonApi>,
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
    returns: Vec<JsonReturn>,
}

#[derive(Serialize)]
struct JsonMutation {
    place: String,
    fields: Vec<JsonField>,
    value: String,
}

#[derive(Serialize)]
struct JsonReturn {
    /// `"value"` (ret final value) or `"pointee"` (`ret_derives`).
    kind: &'static str,
    place: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    fields: Vec<JsonField>,
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pointees: Option<Vec<JsonPointee>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    points_to: Option<String>,
}

#[derive(Serialize)]
struct JsonPointee {
    place: String,
    fields: Vec<JsonField>,
}

#[derive(Serialize)]
struct JsonField {
    ty: String,
    field: String,
    index: usize,
}

fn bin_op_str(op: NumericBinOp) -> &'static str {
    match op {
        NumericBinOp::Add => "+",
        NumericBinOp::Sub => "-",
        NumericBinOp::Mul => "*",
        NumericBinOp::Div => "/",
        NumericBinOp::Rem => "%",
        NumericBinOp::Min => "min",
        NumericBinOp::Max => "max",
        NumericBinOp::BitAnd => "&",
        NumericBinOp::BitOr => "|",
        NumericBinOp::BitXor => "^",
        NumericBinOp::Shl => "<<",
        NumericBinOp::Shr => ">>",
    }
}
