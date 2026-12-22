//! Enumerate API interactions, then match each one against the callee's contracts.
use super::context::Var;
use super::context_builder::{ContextBuilder, MutSource};
use super::mri::{ApiInteraction, ApiKey, CallId, Mri, MriSet};
use crate::analysis::api_contracts::contract::Contract;
use rustc_hash::FxHashMap;
use rustc_middle::mir::Place;
use std::cell::LazyCell;

pub(crate) struct ContractArg {
    pub var: Var,
    pub pending_borrows: usize,
}

pub(crate) fn calc_contract_score(mri_count: usize) -> f32 {
    1.0 + mri_count as f32
}

pub(crate) fn get_mris<'a, 'tcx: 'a>(
    builder: &ContextBuilder<'tcx, '_>,
    callee: ApiKey<'tcx>,
    args: &[ContractArg],
    contracts: impl IntoIterator<Item = &'a Contract<'tcx>>,
) -> MriSet<'tcx> {
    // Compute dependencies only after the first interaction, once per candidate.
    let dependencies = LazyCell::new(|| {
        contracts
            .into_iter()
            .map(|c| (c, c.params().collect::<Vec<_>>()))
            .collect::<Vec<_>>()
    });
    let mut sources_by_place = FxHashMap::default();
    let mut is_modified_by = |place: Place<'tcx>, source: MutSource| {
        let sources = sources_by_place.entry(place).or_insert_with(|| {
            // A matching relation pair guarantees a real argument at this position.
            let arg = &args[place.local.as_usize() - 1];
            builder
                .resolve_mutation_target(arg.var, &place.projection[..], arg.pending_borrows)
                .map(|(target, path)| builder.effective_sources(target, &path))
                .unwrap_or_default()
        });
        sources.contains(&source)
    };

    let mut mris = MriSet::default();
    for (call_id, interaction) in builder.interactions(callee, args) {
        mris.extend(interaction.get_mris(call_id, &dependencies, &mut is_modified_by));
    }
    mris
}

impl<'tcx> ApiInteraction<'tcx> {
    /// Check the particular occurrence f_k before deduplicating by (I, c).
    fn get_mris(
        &self,
        call_id: CallId,
        dependencies: &[(&Contract<'tcx>, Vec<Place<'tcx>>)],
        mut is_modified_by: impl FnMut(Place<'tcx>, MutSource) -> bool,
    ) -> impl Iterator<Item = Mri<'tcx>> {
        dependencies
            .iter()
            .filter_map(move |&(contract, ref places)| {
                let affected = self.relation.iter().any(|pair| {
                    let source = MutSource {
                        call_id,
                        param: pair.i,
                    };
                    places.iter().any(|&place| {
                        place.local.as_usize() == pair.j && is_modified_by(place, source)
                    })
                });
                affected.then(|| Mri {
                    interaction: self.clone(),
                    contract: contract.clone(),
                })
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mri_multiplier_keeps_base_for_zero_and_grows_linearly() {
        assert_eq!(calc_contract_score(0), 1.0);
        assert_eq!(calc_contract_score(1), 2.0);
        assert_eq!(calc_contract_score(2), 3.0);
        assert_eq!(calc_contract_score(3), 4.0);
    }
}
