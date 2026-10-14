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

    /// One rendered write line: `mutates: <place><suffix>` where suffix is the
    /// type-level field chain, e.g. `  (S::a)` or `  (A::x -> B::y)`.
    fn write_line(&self, api: DefId, place: &rustc_middle::mir::Place<'tcx>) -> String {
        let place_text = self.render_place(api, place);
        let chain = self.field_chain(api, place);
        let suffix = if chain.is_empty() {
            String::new()
        } else {
            let parts: Vec<String> = chain
                .iter()
                .map(|(ty, field, _)| format!("{ty}::{field}"))
                .collect();
            format!("  ({})", parts.join(" -> "))
        };
        format!("mutates: {place_text}{suffix}")
    }

    fn emit_text(&self) {
        let mut out = String::from("Mutation Report:\n");
        for (api, summary) in &self.report {
            out.push_str(&format!("API: {}:\n", self.tcx.def_path_str(*api)));
            let flags = summary.flags;
            if flags != Incompleteness::default() {
                out.push_str(&format!("  incomplete: {flags:?}\n"));
            }
            let mut writes: Vec<String> = self
                .absorbed_writes(summary)
                .iter()
                .map(|p| self.write_line(*api, p))
                .collect();
            writes.sort();
            writes.dedup();
            for w in writes {
                out.push_str(&format!("  {w}\n"));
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
                        let mut v: Vec<JsonMutation> = self
                            .absorbed_writes(summary)
                            .iter()
                            .map(|p| JsonMutation {
                                place: self.render_place(*api, p),
                                fields: self
                                    .field_chain(*api, p)
                                    .into_iter()
                                    .map(|(ty, field, index)| JsonField { ty, field, index })
                                    .collect(),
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
