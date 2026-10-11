//! API contract collection analysis.
//!
//! For every public API of the current crate, walk the call graph transitively
//! (expanding it on demand into any callee whose MIR is available, including
//! std internals), collect every reachable std/core/alloc function together
//! with one witnessing call path, and attach its `requires` contracts from the
//! bundled JSON database (see [`crate::verify::contract::json`]).
//!
//! Results are stored in typed form ([`ApiContractsReport`], holding `DefId`s
//! and [`Property`] values) for downstream consumers; rendering to text
//! (`rap_info!`) or JSON (`--dump`) happens only at output time, where
//! compound-expanded properties are deduplicated by their origin like the
//! verify report does.

use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use serde::Serialize;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

use glob::Pattern;

use crate::analysis::Analysis;
use crate::analysis::api_dependency::is_def_id_public;
use crate::analysis::callgraph::default::{CallGraph, CallGraphAnalyzer};
use crate::analysis::callgraph::visitor::CallGraphVisitor;
use crate::helpers::mir_utils::is_std_crate_def_id;
use crate::verify::contract::Property;
use crate::verify::contract::json::query_json_contracts;
use crate::verify::display::dedup_compound_props;

/// One reachable std/core/alloc callee: its contracts plus every recorded
/// call path (first-discovered path per callee during DFS).
#[derive(Debug)]
pub(crate) struct StdCalleeRecord<'tcx> {
    pub callee: DefId,
    pub call_paths: Vec<Vec<DefId>>,
    /// Raw contract properties. Compound-expanded members sharing one origin
    /// are kept as-is; deduplication is a display concern handled at output.
    pub contracts: Vec<Property<'tcx>>,
}

/// Contracts collected for a single public API.
#[derive(Debug)]
pub(crate) struct ApiRecord<'tcx> {
    pub api: DefId,
    pub std_callees: Vec<StdCalleeRecord<'tcx>>,
}

/// The full analysis result.
#[derive(Debug)]
pub(crate) struct ApiContractsReport<'tcx> {
    pub apis: Vec<ApiRecord<'tcx>>,
}

pub struct ApiContractsAnalyzer<'tcx> {
    tcx: TyCtxt<'tcx>,
    glob: Option<Pattern>,
    dump: Option<PathBuf>,
    graph: CallGraph<'tcx>,
    report: ApiContractsReport<'tcx>,
}

impl<'tcx> Analysis for ApiContractsAnalyzer<'tcx> {
    fn run(&mut self) {
        self.collect();
        // With --dump the report goes to the JSON file only.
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
        let mut callgraph = CallGraphAnalyzer::new(tcx);
        callgraph.start();
        let CallGraphAnalyzer { graph, .. } = callgraph;
        ApiContractsAnalyzer {
            tcx,
            glob,
            dump,
            graph,
            report: ApiContractsReport { apis: Vec::new() },
        }
    }

    /// The collected report in typed form, for downstream analyses.
    // NOTE: no in-crate consumer yet; this is the intended downstream surface
    // (e.g. fuzzing-oriented analyses) that needs typed `Property` data.
    #[allow(dead_code)]
    pub(crate) fn report(&self) -> &ApiContractsReport<'tcx> {
        &self.report
    }

    /// Consume the analyzer and return the collected report.
    #[allow(dead_code)]
    pub(crate) fn into_report(self) -> ApiContractsReport<'tcx> {
        self.report
    }

    /// Collect contracts for every public API matching the glob filter.
    fn collect(&mut self) {
        for api_def_id in self.public_apis() {
            let std_callees = self.collect_std_callees(api_def_id);
            if std_callees.is_empty() {
                continue;
            }
            self.report.apis.push(ApiRecord {
                api: api_def_id,
                std_callees,
            });
        }
    }

    /// Public functions of the current crate, sorted by path name for
    /// deterministic output.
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

    /// Iterative DFS from `root` over the call graph, expanding the graph
    /// on demand. Returns one record per reachable std callee, sorted by
    /// callee name.
    fn collect_std_callees(&mut self, root: DefId) -> Vec<StdCalleeRecord<'tcx>> {
        // callee DefId -> witnessing call paths (root ..= callee)
        let mut found: HashMap<DefId, Vec<Vec<DefId>>> = HashMap::new();
        let mut visited: HashSet<DefId> = HashSet::new();
        let mut stack: Vec<(DefId, Vec<DefId>)> = vec![(root, vec![root])];

        while let Some((node, path)) = stack.pop() {
            if !visited.insert(node) {
                continue;
            }
            if node != root && is_std_crate_def_id(self.tcx, node) {
                found.entry(node).or_default().push(path.clone());
            }
            self.expand(node);
            let Some(edges) = self.graph.fn_calls.get(&node) else {
                continue;
            };
            let callees: Vec<DefId> = edges.iter().map(|(callee, _)| *callee).collect();
            for callee in callees {
                if visited.contains(&callee) {
                    continue;
                }
                let mut next_path = path.clone();
                next_path.push(callee);
                stack.push((callee, next_path));
            }
        }

        let mut records: Vec<StdCalleeRecord<'tcx>> = found
            .into_iter()
            .map(|(def_id, paths)| StdCalleeRecord {
                callee: def_id,
                call_paths: paths,
                contracts: query_json_contracts(self.tcx, def_id),
            })
            .collect();
        records.sort_by_key(|r| self.tcx.def_path_str(r.callee));
        records
    }

    /// Extend the call graph with `def_id`'s outgoing edges if its MIR is
    /// available and it has not been visited yet.
    fn expand(&mut self, def_id: DefId) {
        if self.graph.functions.contains(&def_id) {
            return;
        }
        if !self.tcx.is_mir_available(def_id) {
            return;
        }
        let body = self.tcx.optimized_mir(def_id);
        let mut visitor = CallGraphVisitor::new(self.tcx, def_id, body, &mut self.graph);
        visitor.visit();
    }

    /// Render a callee's contracts for display: collapse compound-expanded
    /// properties sharing one origin, then render each as text.
    fn render_contracts(&self, record: &StdCalleeRecord<'tcx>) -> Vec<String> {
        dedup_compound_props(record.contracts.iter())
            .iter()
            .map(|prop| prop.display_for_report(self.tcx, None, Some(record.callee)))
            .collect()
    }

    fn fn_name(&self, def_id: DefId) -> String {
        self.tcx.def_path_str(def_id)
    }

    fn render_call_path(&self, path: &[DefId]) -> String {
        path.iter()
            .map(|id| self.fn_name(*id))
            .collect::<Vec<_>>()
            .join(" -> ")
    }

    fn emit_text(&self) {
        let mut out = String::from("API Contracts Report:\n");
        for api in &self.report.apis {
            out.push_str(&format!("API: {}:\n", self.fn_name(api.api)));
            for record in &api.std_callees {
                out.push_str(&format!("  callee: {}\n", self.fn_name(record.callee)));
                let contracts = self.render_contracts(record);
                if contracts.is_empty() {
                    out.push_str("    contracts: (none)\n");
                } else {
                    out.push_str("    contracts:\n");
                    for contract in contracts {
                        out.push_str(&format!("      - {contract}\n"));
                    }
                }
                out.push_str("    call paths:\n");
                for path in &record.call_paths {
                    out.push_str(&format!("      - {}\n", self.render_call_path(path)));
                }
            }
        }
        rap_info!("{out}");
    }

    fn emit_json(&self) {
        let Some(path) = &self.dump else {
            return;
        };
        let json = serde_json::to_string_pretty(&self.to_json_report())
            .expect("failed to serialize API contracts report");
        std::fs::write(path, &json)
            .unwrap_or_else(|err| panic!("failed to write {}: {err}", path.display()));
        rap_info!("API contracts report dumped to {}", path.display());
    }

    /// Build the serializable mirror of the report (string-rendered).
    fn to_json_report(&self) -> JsonReport {
        JsonReport {
            apis: self
                .report
                .apis
                .iter()
                .map(|api| JsonApiRecord {
                    api: self.fn_name(api.api),
                    std_callees: api
                        .std_callees
                        .iter()
                        .map(|record| JsonStdCalleeRecord {
                            callee: self.fn_name(record.callee),
                            call_paths: record
                                .call_paths
                                .iter()
                                .map(|path| {
                                    path.iter().map(|id| self.fn_name(*id)).collect::<Vec<_>>()
                                })
                                .collect(),
                            contracts: self.render_contracts(record),
                        })
                        .collect(),
                })
                .collect(),
        }
    }
}

/// Serializable mirror of [`ApiContractsReport`] for `--dump`.
#[derive(Serialize)]
struct JsonReport {
    apis: Vec<JsonApiRecord>,
}

#[derive(Serialize)]
struct JsonApiRecord {
    api: String,
    std_callees: Vec<JsonStdCalleeRecord>,
}

#[derive(Serialize)]
struct JsonStdCalleeRecord {
    callee: String,
    call_paths: Vec<Vec<String>>,
    contracts: Vec<String>,
}
