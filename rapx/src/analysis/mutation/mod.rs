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
