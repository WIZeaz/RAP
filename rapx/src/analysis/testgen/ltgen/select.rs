use crate::analysis::api_contracts::contract::CNumExpr;
use crate::analysis::api_dependency::DepNode;
use crate::analysis::api_dependency::graph::{TransformKind, TyWrapper};
use crate::analysis::testgen::context::{ApiCall, DUMMY_INPUT_VAR, Var};
use crate::analysis::testgen::context_builder::{ContextBuilder, VarState, is_ty_moved_on_call};
use crate::analysis::testgen::contract_score::{
    ContractArg, apply_contract_weight, contract_match_count, contract_weight_multiplier,
};
use crate::analysis::testgen::ltgen::LtGen;
use crate::analysis::testgen::utils;
use itertools::Itertools;
use petgraph::graph::NodeIndex;
use petgraph::visit::EdgeRef;
use rand::distr::weighted::WeightedIndex;
use rand::{self, Rng};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_type_ir::TypeVisitable;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallAction<'tcx> {
    pub node: DepNode<'tcx>,
    pub fn_did: DefId,
    pub generic_args: ty::GenericArgsRef<'tcx>,
    pub providers: Vec<Provider>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Provider {
    pub var: Var,
    pub transforms: Vec<TransformKind>,
}

// fn get_sensitive_fields_from_expr<'tcx>(expr: CNumExpr<'tcx>) -> Vec

impl std::fmt::Display for Provider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for transform in &self.transforms {
            match transform {
                TransformKind::Ref(mutability) => {
                    write!(f, "&{}", mutability.prefix_str())?;
                }
                _ => {
                    unimplemented!("")
                }
            }
        }
        write!(f, "{}", self.var)?;
        Ok(())
    }
}

impl<'tcx> CallAction<'tcx> {
    pub fn node(&self) -> DepNode<'tcx> {
        self.node
    }
    pub fn pretty_str(&self, tcx: TyCtxt<'tcx>) -> String {
        format!(
            "{}({})",
            tcx.def_path_str_with_args(self.fn_did, self.generic_args),
            self.providers
                .iter()
                .map(|provider| format!("{}", provider))
                .join(", ")
        )
    }
}

/// A candidate call together with the two scores the selector needs:
/// `weight` for the fallback weighted sampling, `delta_c` for the priority
/// queue (uncovered contract mutation-use relations it would trigger).
struct ScoredAction<'tcx> {
    action: CallAction<'tcx>,
    weight: f32,
    delta_c: usize,
}

fn dedup_preserving_order<T: PartialEq>(items: Vec<T>) -> Vec<T> {
    let mut unique = Vec::with_capacity(items.len());
    for item in items {
        if !unique.contains(&item) {
            unique.push(item);
        }
    }
    unique
}

fn sample_accepted_provider<T, R: Rng>(
    providers: &[T],
    rng: &mut R,
    mut accept: impl FnMut(&T) -> bool,
) -> Option<usize> {
    let mut candidates = (0..providers.len()).collect_vec();
    while !candidates.is_empty() {
        let idx = rng.random_range(0..candidates.len());
        let provider = candidates.swap_remove(idx);
        if accept(&providers[provider]) {
            return Some(provider);
        }
    }
    None
}

fn count_uncovered_contract_relations<T>(
    relations: impl IntoIterator<Item = (T, bool)>,
    mut is_covered: impl FnMut(&T) -> bool,
) -> usize {
    relations
        .into_iter()
        .filter(|(relation, with_contract)| *with_contract && !is_covered(relation))
        .count()
}

fn sample_new_coverage_action<R: Rng>(delta_c: &[usize], rng: &mut R) -> Option<usize> {
    let queue = delta_c
        .iter()
        .enumerate()
        .filter_map(|(idx, &delta)| (delta > 0).then_some(idx))
        .collect_vec();
    if queue.is_empty() {
        return None;
    }
    let weights = queue.iter().map(|&idx| delta_c[idx]).collect_vec();
    let dist = WeightedIndex::new(weights).unwrap();
    Some(queue[rng.sample(dist)])
}

fn top_k_idx_by_weight(candidates: &[ScoredAction], top_k: usize) -> Vec<usize> {
    let mut res = (0..candidates.len()).collect_vec();
    res.sort_by(|lhs, rhs| {
        candidates[*lhs]
            .weight
            .partial_cmp(&candidates[*rhs].weight)
            .unwrap()
            .reverse()
    });
    res[..top_k.min(res.len())].to_vec()
}

// if there is a 'static lifetime, and 'static is not used in &'static str,
// we regard this API to include complex static constraints
fn is_ty_include_static<'tcx>(ty: Ty<'tcx>, tcx: TyCtxt<'tcx>) -> bool {
    struct Visitor {
        res: bool,
    }
    impl<'tcx> ty::TypeVisitor<TyCtxt<'tcx>> for Visitor {
        fn visit_region(&mut self, r: ty::Region) -> Self::Result {
            if r.is_static() {
                self.res = true;
            }
        }
    }
    let mut visitor = Visitor { res: false };
    ty.visit_with(&mut visitor);
    visitor.res
}

fn is_static_str<'tcx>(ty: Ty<'tcx>) -> bool {
    if let ty::Ref(region, inner_ty, ty::Mutability::Not) = ty.kind() {
        if region.is_static() && inner_ty.is_str() {
            return true;
        }
    }
    false
}

impl<'tcx, 'a, R: Rng> LtGen<'tcx, 'a, R> {
    fn borrow_from(&self, var: Var, builder: &ContextBuilder<'tcx, 'a>) -> (Vec<Var>, Vec<Var>) {
        let src_rid = builder.rid_of(var);
        let mut mut_borrowed = Vec::new();
        let mut borrowed = Vec::new();
        builder
            .region_graph()
            .for_each_var_from(src_rid, &mut |v| match builder.var_state(v) {
                VarState::Borrowed(ty::Mutability::Mut, _) => mut_borrowed.push(v),
                VarState::Borrowed(ty::Mutability::Not, _) => borrowed.push(v),
                _ => {}
            });

        (borrowed, mut_borrowed)
    }

    fn sample_eligable_calls(
        &self,
        list_of_providers: &[Vec<Provider>],
        is_ty_move: &[bool],
        builder: &ContextBuilder<'tcx, 'a>,
    ) -> Option<Vec<Provider>> {
        let mut moved_vars = Vec::with_capacity(16);
        let mut mut_borrowed_vars = Vec::with_capacity(16);
        let mut borrowed_vars = Vec::with_capacity(16);
        let mut args = Vec::with_capacity(8);

        let mut select_provider = |providers: &[Provider], is_move| -> bool {
            if providers.is_empty() {
                rap_trace!("no possible providers");
                return false;
            }

            let selected =
                sample_accepted_provider(providers, &mut *self.rng.borrow_mut(), |provider| {
                    let var = provider.var;

                    // if provider is from input, there is no chance to fail
                    if var.is_from_input() {
                        return true;
                    }

                    // if the provider is moved before, or we cannot acquire
                    // the ownership of this var, we cannot use this provider
                    if moved_vars.contains(&var) || !builder.test_move_var(var) {
                        return false;
                    }

                    let (mut borrowed, mut mut_borrowed) = self.borrow_from(var, builder);

                    // If the API call try to borrow the var itself, we have to make sure we
                    // can acquire the ownership of this var.
                    if let Some(TransformKind::Ref(mutability)) = provider.transforms.first() {
                        if !builder.test_borrow_var(var, *mutability) {
                            return false;
                        }
                        if mutability.is_mut() {
                            mut_borrowed.push(var);
                        } else {
                            borrowed.push(var);
                        }
                    }

                    // a potential immut borrowed var cannot be moved or mut borrowed
                    if borrowed
                        .iter()
                        .any(|v| moved_vars.contains(v) || mut_borrowed_vars.contains(v))
                        // a potential mut borrowed var cannot be moved, borrowed or mut borrowed
                        || mut_borrowed.iter().any(|v| {
                            moved_vars.contains(v)
                                || borrowed_vars.contains(v)
                                || mut_borrowed_vars.contains(v)
                        })
                    {
                        return false;
                    }

                    if is_move {
                        moved_vars.push(var);
                    }
                    mut_borrowed_vars.extend(mut_borrowed);
                    borrowed_vars.extend(borrowed);
                    true
                });

            if let Some(idx) = selected {
                args.push(providers[idx].clone());
                true
            } else {
                false
            }
        };

        for (providers, is_move) in list_of_providers.iter().zip(is_ty_move) {
            if !select_provider(&providers, *is_move) {
                return None;
            }
        }

        Some(args)
    }

    fn search_possible_tys_and_transforms(
        &self,
        current: NodeIndex,
        transform: &mut [TransformKind],
        visited_ty: &mut HashSet<TyWrapper<'tcx>>,
        last_steps: usize,
        f: &mut impl FnMut(Ty<'tcx>, &[TransformKind], usize),
    ) {
        let Some(ty) = self.api_graph.get_node_from_index(current).as_ty() else {
            unreachable!("transform edge should only exist between two type nodes");
        };

        // if ty is already visited, return immediately
        if !visited_ty.insert(ty) {
            return;
        }

        // for a new discovered type, invoke callback
        f(ty.ty(), transform, last_steps);

        if last_steps == 0 {
            return;
        }

        for edge_ref in self
            .api_graph
            .inner_graph()
            .edges_directed(current, petgraph::Incoming)
        {
            let edge = edge_ref.weight();
            if let Some(kind) = edge.as_transform_kind() {
                transform[last_steps - 1] = kind;
                self.search_possible_tys_and_transforms(
                    edge_ref.source(),
                    transform,
                    visited_ty,
                    last_steps - 1,
                    f,
                );
            }
        }
    }

    fn providers_for(&self, ty: Ty<'tcx>, builder: &ContextBuilder<'tcx, '_>) -> Vec<Provider> {
        let num_steps = 3;
        let mut transform_buffer = vec![TransformKind::Unwrap; num_steps];
        let mut visited_ty = HashSet::new();
        let mut res = Vec::new();

        // a simple 'static workaround, we only accept 'static str as a valid provider
        if is_static_str(ty) {
            return vec![Provider {
                var: DUMMY_INPUT_VAR,
                transforms: vec![],
            }];
        }

        if is_ty_include_static(ty, self.tcx) {
            return vec![];
        }

        let Some(index) = self.api_graph.get_index_by_ty(ty) else {
            return res;
        };
        self.search_possible_tys_and_transforms(
            index,
            &mut transform_buffer,
            &mut visited_ty,
            num_steps,
            &mut |ty, transforms, steps| {
                let vars = builder.vars_with_ty(ty);
                let tt = transforms[steps..].to_vec();
                res.extend(vars.into_iter().map(|var| Provider {
                    var: var,
                    transforms: tt.clone(),
                }));
            },
        );
        res
    }

    fn sample_k_eligable_actions(
        &self,
        node: DepNode<'tcx>,
        fn_did: DefId,
        generic_args: ty::GenericArgsRef<'tcx>,
        builder: &ContextBuilder<'tcx, 'a>,
    ) -> Vec<CallAction<'tcx>> {
        let tcx = self.tcx;
        let num_samples = self.config.num_samples;

        let fn_sig = utils::fn_sig_with_generic_args(fn_did, generic_args, tcx);

        rap_trace!(
            "sample eligible api: {}",
            tcx.def_path_str_with_args(fn_did, generic_args)
        );

        let mut res = Vec::with_capacity(num_samples);
        let mut list_of_providers = Vec::with_capacity(16);
        let mut is_ty_move = Vec::with_capacity(16);
        for &input_ty in fn_sig.inputs() {
            rap_trace!("input_ty = {input_ty}");
            let providers = self.providers_for(input_ty, builder);
            list_of_providers.push(providers);
            is_ty_move.push(is_ty_moved_on_call(input_ty, tcx));
        }
        rap_trace!("list_of_providers: {:?}", list_of_providers);
        for _ in 0..num_samples {
            if let Some(providers) =
                self.sample_eligable_calls(&list_of_providers, &is_ty_move, builder)
            {
                res.push(CallAction {
                    node,
                    fn_did,
                    generic_args,
                    providers,
                });
            }
        }

        dedup_preserving_order(res)
    }

    /// search all possible next actions, and calculate their weights.
    ///
    /// # Weight Algorithm
    /// `global_penalty = 1 / (1 + total_reach_of(api))`;
    /// `arg_score = 1 + sum(steps(args))`;
    /// `contract_multiplier = 1 + log2(1 + matched_depends)`;
    ///
    /// `weight = global_penalty * arg_score * contract_multiplier`
    ///
    /// When `disable_contract` is set, the multiplier is forced to 1 (match
    /// counts are still computed and logged).
    fn scored_candidates(
        &self,
        builder: &ContextBuilder<'tcx, 'a>,
        uniform_dist: bool,
    ) -> Vec<ScoredAction<'tcx>> {
        let mut candidates = Vec::new();

        for idx in 0..self.api_graph.num_api() {
            let node = self.api_graph.api_node_at(idx);

            if let DepNode::Api(fn_did, generic_args) = node {
                // we currently skip the API with the complex static constraint

                let num_of_reach = self.global.num_reach(node);
                let global_penalty = 1.0 / (1.0 + num_of_reach as f32);
                let current_actions =
                    self.sample_k_eligable_actions(node, fn_did, &generic_args, &builder);
                let contracts = self.contract_query.query_contracts(fn_did, &generic_args);

                let current_actions = current_actions
                    .into_iter()
                    .map(|action| {
                    let delta_c = if self.config.disable_contract {
                        0
                    } else {
                        // Pending Ref transforms point back to these same use roots.
                        let call = ApiCall {
                            fn_did: action.fn_did,
                            generic_args: action.generic_args,
                            args: action
                                .providers
                                .iter()
                                .map(|provider| provider.var)
                                .collect(),
                        };
                        let relations = builder.mutation_use_relations(&call, &contracts);
                        count_uncovered_contract_relations(
                            relations
                                .into_iter()
                                .map(|relation| (relation, relation.with_contract)),
                            |relation| self.global.is_mutation_use_with_contract_covered(relation),
                        )
                    };
                    let weight = if uniform_dist {
                        1.0
                    } else {
                        // calculate score for each action
                        // The arg_score is initialized to 1.0, and then we add the steps for each provider.
                        let arg_score = action.providers.iter().fold(1.0, |acc, provider| {
                            acc + builder.step_of(provider.var) as f32
                        });

                        // FIXME: depth_of sometimes return LARGE_ENOUGH
                        // let _api_score = self
                        //     .depth_of(action.node)
                        //     .expect(&format!("visit unexpected node: {:?}", action.node))
                        //     as f32;

                        let contract_args = action
                            .providers
                            .iter()
                            .map(|provider| ContractArg {
                                var: provider.var,
                                pending_borrows: provider
                                    .transforms
                                    .iter()
                                    .filter(|transform| matches!(transform, TransformKind::Ref(_)))
                                    .count(),
                            })
                            .collect_vec();
                        let match_count = contract_match_count(builder, &contracts, &contract_args);
                        let base_weight = global_penalty * arg_score;
                        let scored_matches = if self.config.disable_contract {
                            0
                        } else {
                            match_count
                        };
                        let multiplier = contract_weight_multiplier(scored_matches);
                        let weight = apply_contract_weight(base_weight, scored_matches);

                        rap_trace!(
                            "weight of {}: base={:.2}, matches={}, multiplier={:.2}, weight={:.2}",
                            action.pretty_str(self.tcx),
                            base_weight,
                            match_count,
                            multiplier,
                            weight
                        );

                        weight
                    };

                    rap_trace!(
                        "{}: {}: delta_C={}",
                        self.tcx.def_path_str_with_args(fn_did, generic_args),
                        action.pretty_str(self.tcx),
                        delta_c
                    );

                    ScoredAction {
                        action,
                        weight,
                        delta_c,
                    }
                })
                .collect_vec();

                candidates.extend(current_actions);
            }
        }
        candidates
    }

    pub fn next_call_action(
        &mut self,
        builder: &mut ContextBuilder<'tcx, 'a>,
    ) -> Option<CallAction<'tcx>> {
        rap_debug!(
            "live vars: {}",
            builder
                .available_vars()
                .map(|var| format!("{var}: {:?}", builder.cx().type_of(var)))
                .join(", ")
        );

        rap_debug!(
            "varstate: {}",
            builder
                .cx()
                .vars()
                .map(|var| { format!("{} -> {}", var, builder.var_state(var)) })
                .join(", ")
        );

        let uniform_dist = utils::is_env_var_exist("TESTGEN_DISABLE_WEIGHT");
        let candidates = self.scored_candidates(builder, uniform_dist);

        rap_debug!("# eligible actions = {}", candidates.len());

        // No action can do
        if candidates.is_empty() {
            return None;
        }

        let delta_cs = candidates
            .iter()
            .map(|candidate| candidate.delta_c)
            .collect_vec();
        if let Some(idx) = sample_new_coverage_action(&delta_cs, &mut *self.rng.borrow_mut()) {
            let candidate = &candidates[idx];
            rap_debug!(
                "[priority] select API call: {}, delta_C={}",
                candidate.action.pretty_str(self.tcx),
                candidate.delta_c
            );
            self.global.num_hit_q += 1;
            return Some(candidate.action.clone());
        }

        // rap_debug!("raw weights = {:?}", weights);

        // Softmax
        // weights.iter_mut().for_each(|weight| *weight = weight.exp());

        rap_trace!(
            "actions, weights: {}",
            candidates
                .iter()
                .map(|candidate| {
                    format!(
                        "{}: {:.2}",
                        candidate.action.pretty_str(self.tcx),
                        candidate.weight
                    )
                })
                .collect::<Vec<_>>()
                .join(", ")
        );

        let top_k = top_k_idx_by_weight(&candidates, self.config.top_k);
        let weights_top_k = top_k
            .iter()
            .map(|&idx| candidates[idx].weight)
            .collect_vec();

        rap_trace!(
            "(top_k) actions, weights: {}",
            top_k
                .iter()
                .map(|&idx| {
                    let candidate = &candidates[idx];
                    format!(
                        "{}: {:.2}",
                        candidate.action.pretty_str(self.tcx),
                        candidate.weight
                    )
                })
                .collect::<Vec<_>>()
                .join(", ")
        );

        let dist = WeightedIndex::new(&weights_top_k).unwrap();
        let idx = self.rng.borrow_mut().sample(dist);

        self.global.num_miss_q += 1;
        Some(candidates[top_k[idx]].action.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Provider, count_uncovered_contract_relations, dedup_preserving_order,
        sample_accepted_provider, sample_new_coverage_action,
    };
    use crate::analysis::api_dependency::graph::TransformKind;
    use crate::analysis::testgen::context::Var;
    use rustc_middle::ty;

    fn provider(mutability: ty::Mutability) -> Provider {
        Provider {
            var: Var(1, false),
            transforms: vec![TransformKind::Ref(mutability)],
        }
    }

    #[test]
    fn dedup_preserves_first_unique_provider_sets() {
        let borrowed = provider(ty::Mutability::Not);
        let mut_borrowed = provider(ty::Mutability::Mut);
        let actions = vec![
            vec![borrowed.clone()],
            vec![borrowed.clone()],
            vec![mut_borrowed.clone()],
        ];

        assert_eq!(
            dedup_preserving_order(actions),
            vec![vec![borrowed], vec![mut_borrowed]]
        );
    }

    #[test]
    fn rejected_providers_are_not_sampled_twice() {
        let providers = [0, 1, 2];
        let mut visited = Vec::new();

        let selected = sample_accepted_provider(&providers, &mut rand::rng(), |provider| {
            visited.push(*provider);
            false
        });

        assert_eq!(selected, None);
        visited.sort_unstable();
        assert_eq!(visited, vec![0, 1, 2]);
    }

    #[test]
    fn delta_c_ignores_covered_and_non_contract_relations() {
        let relations = [(1, true), (2, true), (3, false), (4, true)];
        let covered = |relation: &i32| *relation == 1;

        assert_eq!(count_uncovered_contract_relations(relations, covered), 2);
    }

    #[test]
    fn q_only_samples_actions_with_new_contract_coverage() {
        let rng = &mut rand::rng();

        assert_eq!(sample_new_coverage_action(&[0, 2, 0], rng), Some(1));
        assert_eq!(sample_new_coverage_action(&[0, 0], rng), None);
    }
}
