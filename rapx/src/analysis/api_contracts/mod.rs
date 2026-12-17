//! API contract inference via interprocedural backward dataflow on MIR.
//! See docs/superpowers/specs/2026-10-11-mir-dataflow-api-contracts-design.md.

pub mod contract;
pub mod dataflow;
pub(crate) mod expr;
pub mod query;
pub mod sanitize;

use std::collections::BTreeSet;
use std::path::PathBuf;

use glob::Pattern;
use indexmap::{IndexMap, IndexSet};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, TyCtxt};
use serde::Serialize;

use crate::analysis::Analysis;
use crate::analysis::api_dependency::{self, ApiDependencyGraph, is_def_id_public};

use contract::{
    ApiContracts, Incompleteness, kind_dependencies, render_contract, render_place,
    render_provenance,
};
use query::ContractQuery;

pub struct ApiContractsAnalyzer<'tcx> {
    tcx: TyCtxt<'tcx>,
    glob: Option<Pattern>,
    dump: Option<PathBuf>,
    mono: bool,
    query: ContractQuery<'tcx>,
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

#[derive(Serialize)]
struct Report<'a> {
    stats: Stats,
    options: Options<'a>,
    apis: Vec<ApiReport>,
}

#[derive(Serialize)]
#[serde(untagged)]
enum ApiReport {
    Plain(InstanceReport),
    Group {
        api: String,
        monos: Vec<InstanceReport>,
    },
}

#[derive(Serialize)]
struct InstanceReport {
    api: String,
    flags: Incompleteness,
    contracts: Vec<ContractReport>,
}

#[derive(Serialize)]
struct ContractReport {
    contract: String,
    origin: Option<String>,
    provenances: Vec<String>,
    depends: BTreeSet<String>,
    partial: bool,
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
        let report = self.analyze(graph.as_ref());
        if let Some(path) = &self.dump {
            let json = serde_json::to_string_pretty(&report)
                .expect("failed to serialize API contracts report");
            std::fs::write(path, json)
                .unwrap_or_else(|err| panic!("failed to write {}: {err}", path.display()));
            rap_info!("API contracts report dumped to {}", path.display());
        } else {
            report.emit_text();
        }
    }
}

impl<'tcx> ApiContractsAnalyzer<'tcx> {
    fn analyze(&self, graph: Option<&ApiDependencyGraph<'tcx>>) -> Report<'_> {
        let mut apis = Vec::new();
        // Counterfactual pass for the stats: rerun the same queries without
        // the sanitize rules to count what they filtered.
        let unfiltered = (self.dump.is_some() && self.query.sanitize)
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
                if let Some(query) = &unfiltered {
                    found += self
                        .render_api_contracts(api, &query.query_contracts(api, args))
                        .len();
                }
                // 没有候选但带有不完整标志的实例仍然需要报告。
                if contracts.is_empty() && contracts.flags() == Incompleteness::default() {
                    continue;
                }
                let rendered = self.render_api_contracts(api, &contracts);
                retained += rendered.len();
                let instance = InstanceReport {
                    api: if self.mono {
                        self.tcx.def_path_str_with_args(api, args)
                    } else {
                        self.tcx.def_path_str(api)
                    },
                    flags: contracts.flags(),
                    contracts: rendered,
                };
                if self.mono {
                    monos.push(instance);
                } else {
                    apis.push(ApiReport::Plain(instance));
                }
            }
            if self.mono && (!monos.is_empty() || unresolved) {
                apis.push(ApiReport::Group {
                    api: self.tcx.def_path_str(api),
                    monos,
                });
            }
        }
        Report {
            stats: Stats {
                num_contract: retained,
                num_sanitize: found.saturating_sub(retained),
            },
            options: Options {
                mono: self.mono,
                sanitize: self.query.sanitize,
                glob: self.glob.as_ref().map(Pattern::as_str),
            },
            apis,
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

    // 相同文本和来源共用一个报告项，保留所有路径的首次出现顺序及依赖并集。
    fn render_api_contracts(
        &self,
        api: DefId,
        contracts: &ApiContracts<'tcx>,
    ) -> Vec<ContractReport> {
        if contracts.is_empty() {
            return Vec::new();
        }
        let names = crate::helpers::name::parse_signature(self.tcx, api).0;
        let body = self.tcx.optimized_mir(api);
        let mut groups = IndexMap::new();
        for (kind, evidence) in contracts.iter() {
            let text = render_contract(self.tcx, body, kind, &names);
            let depends = kind_dependencies(kind);
            let is_partial = kind.contains_unknown();
            for evidence in evidence {
                let origin = evidence
                    .origin
                    .as_ref()
                    .map(|o| format!("{}({})", o.name, o.args.join(", ")));
                let (paths, deps, partial) = groups
                    .entry((text.clone(), origin))
                    .or_insert_with(|| (IndexSet::new(), BTreeSet::new(), false));
                paths.insert(render_provenance(self.tcx, &evidence.provenance));
                deps.extend(
                    depends
                        .iter()
                        .map(|p| render_place(self.tcx, body, p, &names)),
                );
                *partial |= is_partial;
            }
        }
        groups
            .into_iter()
            .map(
                |((contract, origin), (paths, depends, partial))| ContractReport {
                    contract,
                    origin,
                    provenances: paths.into_iter().collect(),
                    depends,
                    partial,
                },
            )
            .collect()
    }
}

impl Report<'_> {
    fn emit_text(&self) {
        let mut out = String::from("API Contracts Report:\n");
        for api in &self.apis {
            match api {
                ApiReport::Plain(instance) => instance.push_text(&mut out, "API", ""),
                ApiReport::Group { api, monos } => {
                    out.push_str(&format!("API: {api}:\n"));
                    for instance in monos {
                        instance.push_text(&mut out, "Mono", "  ");
                    }
                }
            }
        }
        rap_info!("{out}");
    }
}

impl InstanceReport {
    fn push_text(&self, out: &mut String, label: &str, indent: &str) {
        out.push_str(&format!("{indent}{label}: {}:\n", self.api));
        let indent = format!("{indent}  ");
        if self.flags != Default::default() {
            out.push_str(&format!("{indent}incomplete: {:?}\n", self.flags));
        }
        for c in &self.contracts {
            out.push_str(&format!("{indent}contract: {}", c.contract));
            if let Some(o) = &c.origin {
                out.push_str(&format!("  (from {o})"));
            }
            if c.partial {
                out.push_str("  (partial)");
            }
            out.push('\n');
            for prov in &c.provenances {
                out.push_str(&format!("{indent}  from: {prov}\n"));
            }
        }
    }
}
