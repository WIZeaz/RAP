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
