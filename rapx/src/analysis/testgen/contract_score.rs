use rustc_abi::FieldIdx;
use rustc_hash::FxHashSet;
use rustc_middle::mir::Place;

use super::context::Var;
use super::context_builder::ContextBuilder;
use crate::analysis::api_contracts::contract::ApiContracts;

pub(crate) struct ContractArg {
    pub var: Var,
    pub pending_borrows: usize,
}

pub(crate) fn paths_overlap(depends: &[FieldIdx], mutated: &[FieldIdx]) -> bool {
    depends.starts_with(mutated) || mutated.starts_with(depends)
}

pub(crate) fn contract_weight_multiplier(match_count: usize) -> f32 {
    // 1.0 + (1.0 + match_count as f32).log2()
    1.0 + match_count as f32
}

pub(crate) fn apply_contract_weight(base_weight: f32, match_count: usize) -> f32 {
    (base_weight * contract_weight_multiplier(match_count)).clamp(0.0, 1000.0)
}

pub(crate) fn contract_match_count<'tcx, 'a>(
    builder: &ContextBuilder<'tcx, 'a>,
    contracts: &ApiContracts<'tcx>,
    args: &[ContractArg],
) -> usize {
    let depends: FxHashSet<Place<'tcx>> = contracts
        .contracts
        .iter()
        .flat_map(|contract| contract.depends())
        .collect();
    depends
        .into_iter()
        .filter(|place| {
            let Some(arg_no) = place.local.as_usize().checked_sub(1) else {
                return false;
            };
            let Some(arg) = args.get(arg_no) else {
                return false;
            };
            if arg.var.is_dummy() {
                return false;
            }
            builder
                .resolve_mutation_target(arg.var, &place.projection[..], arg.pending_borrows)
                .is_some_and(|(target, path)| {
                    builder
                        .mutation_of(target)
                        .is_some_and(|mutation| mutation.overlaps(&path))
                })
        })
        .count()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn path(indices: &[usize]) -> Vec<FieldIdx> {
        indices.iter().copied().map(FieldIdx::from_usize).collect()
    }

    #[test]
    fn whole_and_field_paths_overlap() {
        assert!(paths_overlap(&path(&[]), &path(&[0])));
        assert!(paths_overlap(&path(&[0]), &path(&[])));
    }

    #[test]
    fn ancestor_and_descendant_paths_overlap() {
        assert!(paths_overlap(&path(&[0]), &path(&[0, 1])));
        assert!(paths_overlap(&path(&[0, 1]), &path(&[0])));
    }

    #[test]
    fn sibling_paths_do_not_overlap() {
        assert!(!paths_overlap(&path(&[0]), &path(&[1])));
    }

    #[test]
    fn contract_weight_multiplier_is_logarithmic() {
        assert_eq!(contract_weight_multiplier(0), 1.0);
        assert_eq!(contract_weight_multiplier(1), 2.0);
        assert!((contract_weight_multiplier(2) - 2.584_962_4).abs() < 1e-6);

        let first_increment = contract_weight_multiplier(1) - contract_weight_multiplier(0);
        let second_increment = contract_weight_multiplier(2) - contract_weight_multiplier(1);
        let third_increment = contract_weight_multiplier(3) - contract_weight_multiplier(2);
        assert!(second_increment < first_increment);
        assert!(third_increment < second_increment);
    }

    #[test]
    fn contract_weight_preserves_base_and_clamps() {
        assert_eq!(apply_contract_weight(3.0, 0), 3.0);
        assert_eq!(apply_contract_weight(3.0, 1), 6.0);
        assert_eq!(apply_contract_weight(1000.0, 1), 1000.0);
    }
}
