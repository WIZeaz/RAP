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
use rustc_middle::ty::{self, TyCtxt};
use serde::Serialize;

use crate::analysis::Analysis;
use crate::analysis::api_dependency::is_def_id_public;

use contract::{ApiContracts, Incompleteness, render_contract, render_place, render_provenance};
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
            // Skip only APIs carrying no information at all: an API with no
            // contracts but incompleteness flags is still worth reporting
            // ("we know nothing, and the analysis was incomplete").
            if contracts.contracts.is_empty() && contracts.flags == Incompleteness::default() {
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
    pub(crate) fn query_contracts(
        &self,
        def_id: DefId,
        generic_args: ty::GenericArgsRef<'tcx>,
    ) -> Rc<ApiContracts<'tcx>> {
        self.query.query_contracts(def_id, generic_args)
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

    fn emit_text(&self) {
        let mut out = String::from("API Contracts Report:\n");
        for (api, contracts) in &self.report {
            out.push_str(&format!("API: {}:\n", self.tcx.def_path_str(*api)));
            let flags = contracts.flags;
            if flags != Default::default() {
                out.push_str(&format!("  incomplete: {flags:?}\n"));
            }
            for (text, origin, provs, _, partial) in self.render_api_contracts(*api, contracts) {
                match origin {
                    Some(o) => out.push_str(&format!("  contract: {text}  (from {o})")),
                    None => out.push_str(&format!("  contract: {text}")),
                }
                if partial {
                    out.push_str("  (partial)");
                }
                out.push('\n');
                for prov in provs {
                    out.push_str(&format!("    from: {prov}\n"));
                }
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
                    flags: contracts.flags,
                    contracts: self
                        .render_api_contracts(*api, contracts)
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
