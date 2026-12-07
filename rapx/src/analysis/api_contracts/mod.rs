//! API contract inference via interprocedural backward dataflow on MIR.
//! See docs/superpowers/specs/2026-10-11-mir-dataflow-api-contracts-design.md.

pub mod contract;
pub mod dataflow;
pub mod query;
pub mod sanitize;

use std::path::PathBuf;
use std::rc::Rc;

use glob::Pattern;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, TyCtxt};
use serde::Serialize;

use crate::analysis::Analysis;
use crate::analysis::api_dependency::{self, ApiDependencyGraph, is_def_id_public};

use contract::{ApiContracts, Incompleteness, render_contract, render_place, render_provenance};
use query::ContractQuery;

pub struct ApiContractsAnalyzer<'tcx> {
    tcx: TyCtxt<'tcx>,
    glob: Option<Pattern>,
    dump: Option<PathBuf>,
    mono: bool,
    query: ContractQuery<'tcx>,
    report: Vec<ApiReport<'tcx>>,
    stats: Stats,
}

/// Dump statistics: contracts remaining after sanitize, and how many the
/// sanitize rules filtered (0 when sanitize is off).
#[derive(Clone, Copy, Default, Serialize)]
struct Stats {
    num_contract: usize,
    num_sanitize: usize,
}

/// Analyzer options that change what the dump contains.
#[derive(Clone, Copy, Serialize)]
struct Options<'a> {
    mono: bool,
    sanitize: bool,
    glob: Option<&'a str>,
}

struct ApiReport<'tcx> {
    api: DefId,
    monos: Vec<MonoReport<'tcx>>,
}

struct MonoReport<'tcx> {
    args: ty::GenericArgsRef<'tcx>,
    contracts: Rc<ApiContracts<'tcx>>,
}

impl<'tcx> Analysis for ApiContractsAnalyzer<'tcx> {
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

impl<'tcx> ApiContractsAnalyzer<'tcx> {
    fn analyze(&mut self, graph: Option<&ApiDependencyGraph<'tcx>>) {
        let track_stats = self.dump.is_some();
        // Counterfactual pass for the stats: rerun the same queries without
        // the sanitize rules to count what they filtered.
        let unfiltered = (track_stats && self.query.sanitize)
            .then(|| ContractQuery::new(self.tcx).with_sanitize(false));
        let mut found = 0;
        let mut retained = 0;
        for api in self.public_apis() {
            let instances = match graph {
                Some(graph) => graph.mono_args_for(api),
                None => vec![ty::GenericArgs::identity_for_item(self.tcx, api)],
            };
            let unresolved = instances.is_empty();
            let mut monos = Vec::new();
            for args in instances {
                let contracts = self.query.query_contracts(api, args);
                if track_stats {
                    let kept = self.render_api_contracts(api, &contracts).len();
                    retained += kept;
                    found += match &unfiltered {
                        Some(query) => self
                            .render_api_contracts(api, &query.query_contracts(api, args))
                            .len(),
                        None => kept,
                    };
                }
                // Skip only instances carrying no information at all: an
                // instance with incompleteness flags is still worth reporting.
                if contracts.contracts.is_empty() && contracts.flags == Incompleteness::default() {
                    continue;
                }
                monos.push(MonoReport { args, contracts });
            }
            if !monos.is_empty() || unresolved {
                self.report.push(ApiReport { api, monos });
            }
        }
        if track_stats {
            self.stats = Stats {
                num_contract: retained,
                num_sanitize: found.saturating_sub(retained),
            };
        }
    }

    pub fn new(tcx: TyCtxt<'tcx>, glob: Option<String>, dump: Option<PathBuf>) -> Self {
        let glob = glob.map(|pattern| {
            Pattern::new(&pattern)
                .unwrap_or_else(|err| panic!("invalid glob pattern `{pattern}`: {err}"))
        });
        Self {
            tcx,
            glob,
            dump,
            mono: false,
            query: ContractQuery::new(tcx),
            report: Vec::new(),
            stats: Stats::default(),
        }
    }

    pub fn with_mono(mut self, mono: bool) -> Self {
        self.mono = mono;
        self
    }

    pub fn with_sanitize(mut self, sanitize: bool) -> Self {
        self.query = ContractQuery::new(self.tcx).with_sanitize(sanitize);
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

    /// Render every distinct contract individually (no folding by compound
    /// origin): each primitive renders in its own form, origin attached as an
    /// annotation. Folding by origin would falsely imply the whole compound
    /// holds when only part of its expansion survived.
    ///
    /// Contracts identical in (text, origin) but differing only in provenance
    /// (e.g. Kleene-iteration variants on recursion) are merged, listing every
    /// provenance chain — no semantic content is folded away.
    fn render_api_contracts(
        &self,
        api: DefId,
        contracts: &ApiContracts<'tcx>,
    ) -> Vec<(String, Option<String>, Vec<String>, Vec<String>, bool)> {
        let names = self.param_names(api);
        let body = self.tcx.optimized_mir(api);
        let mut out: Vec<(String, Option<String>, Vec<String>, Vec<String>, bool)> = Vec::new();
        for c in &contracts.contracts {
            let text = render_contract(self.tcx, body, c, &names);
            let origin = c
                .origin
                .as_ref()
                .map(|o| format!("{}({})", o.name, o.args.join(", ")));
            let prov = render_provenance(self.tcx, &c.provenance);
            let mut depends: Vec<String> = c
                .depends
                .iter()
                .map(|p| render_place(self.tcx, body, p, &names))
                .collect();
            depends.sort();
            depends.dedup();
            let partial = c.kind.contains_internal_local();
            match out
                .iter_mut()
                .find(|(t, o, _, _, _)| *t == text && *o == origin)
            {
                Some((_, _, provs, existing_depends, _)) => {
                    if !provs.contains(&prov) {
                        provs.push(prov);
                    }
                    existing_depends.extend(depends);
                    existing_depends.sort();
                    existing_depends.dedup();
                }
                None => out.push((text, origin, vec![prov], depends, partial)),
            }
        }
        out
    }

    fn push_text(
        &self,
        out: &mut String,
        api: DefId,
        contracts: &ApiContracts<'tcx>,
        indent: &str,
    ) {
        let flags = contracts.flags;
        if flags != Default::default() {
            out.push_str(&format!("{indent}incomplete: {flags:?}\n"));
        }
        for (text, origin, provs, _, partial) in self.render_api_contracts(api, contracts) {
            match origin {
                Some(o) => out.push_str(&format!("{indent}contract: {text}  (from {o})")),
                None => out.push_str(&format!("{indent}contract: {text}")),
            }
            if partial {
                out.push_str("  (partial)");
            }
            out.push('\n');
            for prov in provs {
                out.push_str(&format!("{indent}  from: {prov}\n"));
            }
        }
    }

    fn emit_text(&self) {
        let mut out = String::from("API Contracts Report:\n");
        for report in &self.report {
            out.push_str(&format!("API: {}:\n", self.tcx.def_path_str(report.api)));
            if self.mono {
                for mono in &report.monos {
                    out.push_str(&format!(
                        "  Mono: {}:\n",
                        self.tcx.def_path_str_with_args(report.api, mono.args)
                    ));
                    self.push_text(&mut out, report.api, &mono.contracts, "    ");
                }
            } else if let Some(mono) = report.monos.first() {
                self.push_text(&mut out, report.api, &mono.contracts, "  ");
            }
        }
        rap_info!("{out}");
    }

    fn json_api(
        &self,
        api: DefId,
        args: Option<ty::GenericArgsRef<'tcx>>,
        contracts: &ApiContracts<'tcx>,
    ) -> JsonApi {
        JsonApi {
            api: args.map_or_else(
                || self.tcx.def_path_str(api),
                |args| self.tcx.def_path_str_with_args(api, args),
            ),
            flags: contracts.flags,
            contracts: self
                .render_api_contracts(api, contracts)
                .into_iter()
                .map(
                    |(contract, origin, provenances, depends, partial)| JsonContract {
                        contract,
                        origin,
                        provenances,
                        depends,
                        partial,
                    },
                )
                .collect(),
        }
    }

    fn emit_json(&self) {
        let Some(path) = &self.dump else {
            return;
        };
        let options = Options {
            mono: self.mono,
            sanitize: self.query.sanitize,
            glob: self.glob.as_ref().map(Pattern::as_str),
        };
        let json = if self.mono {
            serde_json::to_string_pretty(&JsonGroupedReport {
                stats: self.stats,
                options,
                apis: self
                    .report
                    .iter()
                    .map(|report| JsonGroupedApi {
                        api: self.tcx.def_path_str(report.api),
                        monos: report
                            .monos
                            .iter()
                            .map(|mono| self.json_api(report.api, Some(mono.args), &mono.contracts))
                            .collect(),
                    })
                    .collect(),
            })
        } else {
            serde_json::to_string_pretty(&JsonReport {
                stats: self.stats,
                options,
                apis: self
                    .report
                    .iter()
                    .filter_map(|report| {
                        report
                            .monos
                            .first()
                            .map(|mono| self.json_api(report.api, None, &mono.contracts))
                    })
                    .collect(),
            })
        }
        .expect("failed to serialize API contracts report");
        std::fs::write(path, &json)
            .unwrap_or_else(|err| panic!("failed to write {}: {err}", path.display()));
        rap_info!("API contracts report dumped to {}", path.display());
    }
}

#[derive(Serialize)]
struct JsonGroupedReport<'a> {
    stats: Stats,
    options: Options<'a>,
    apis: Vec<JsonGroupedApi>,
}

#[derive(Serialize)]
struct JsonGroupedApi {
    api: String,
    monos: Vec<JsonApi>,
}

#[derive(Serialize)]
struct JsonReport<'a> {
    stats: Stats,
    options: Options<'a>,
    apis: Vec<JsonApi>,
}

#[derive(Serialize)]
struct JsonApi {
    api: String,
    flags: Incompleteness,
    contracts: Vec<JsonContract>,
}

#[derive(Serialize)]
struct JsonContract {
    contract: String,
    /// The compound property this contract was expanded from, if any
    /// (display metadata; never used for folding).
    origin: Option<String>,
    /// Every call path through which this contract was witnessed
    /// (recursion can produce several variants of one contract).
    provenances: Vec<String>,
    /// Input-argument places that may affect this contract, with fields and
    /// dereferences preserved.
    depends: Vec<String>,
    /// Contains `InternalLocal`: informational, not a checkable precondition.
    partial: bool,
}
