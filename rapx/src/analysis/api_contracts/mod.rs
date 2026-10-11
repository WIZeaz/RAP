//! API contract inference via interprocedural backward dataflow on MIR.
//! See docs/superpowers/specs/2026-10-11-mir-dataflow-api-contracts-design.md.

#[allow(dead_code)]
pub mod contract;
#[allow(dead_code)]
pub mod dataflow;
#[allow(dead_code)]
pub mod query;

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
