mod select;

use super::context_builder::{ContextBuilder, MutationUseRelation};
use crate::analysis::alias::FnAliasMap;
use crate::analysis::api_contracts::query::ContractQuery;
use crate::analysis::api_dependency::{
    ApiDependencyGraph, DepNode,
    graph::{TransformKind, TyWrapper},
};
use crate::analysis::mutation::query::MutationQuery;
use crate::analysis::testgen::context::{ApiCall, DUMMY_INPUT_VAR};
use crate::analysis::testgen::driver;
use crate::analysis::testgen::utils::{self};
use itertools::Itertools;
use rand::rngs::ThreadRng;
use rand::{self, Rng};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Ty, TyCtxt, TyKind};
use serde::Deserialize;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::ops::{AddAssign, MulAssign};

#[derive(Copy, Clone, Debug, Default, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Strategy {
    Standard,
    Uniform,
    #[default]
    Contract,
}

pub struct LtGenBuilder<'tcx, 'a, R: Rng> {
    tcx: TyCtxt<'tcx>,
    rng: R,
    max_complexity: usize,
    max_iteration: usize,
    alias_map: &'a FnAliasMap,
    mutation_query: &'a MutationQuery<'tcx>,
    contract_query: &'a ContractQuery<'tcx>,
    api_graph: ApiDependencyGraph<'tcx>,
    strategy: Strategy,
}

impl<'tcx, 'a> LtGenBuilder<'tcx, 'a, ThreadRng> {
    pub fn new(
        tcx: TyCtxt<'tcx>,
        alias_map: &'a FnAliasMap,
        mutation_query: &'a MutationQuery<'tcx>,
        contract_query: &'a ContractQuery<'tcx>,
        api_graph: ApiDependencyGraph<'tcx>,
    ) -> LtGenBuilder<'tcx, 'a, ThreadRng> {
        LtGenBuilder {
            tcx,
            rng: rand::rng(),
            max_complexity: 20,
            max_iteration: 1000,
            alias_map,
            mutation_query,
            contract_query,
            api_graph: api_graph,
            strategy: Strategy::default(),
        }
    }
}

impl<'tcx, 'a, R: Rng> LtGenBuilder<'tcx, 'a, R> {
    pub fn build(self) -> LtGen<'tcx, 'a, R> {
        LtGen::new(
            self.tcx,
            self.alias_map,
            self.mutation_query,
            self.contract_query,
            self.rng,
            self.max_complexity,
            self.max_iteration,
            self.api_graph,
            self.strategy,
        )
    }

    pub fn max_iteration(mut self, max_iteration: usize) -> Self {
        self.max_iteration = max_iteration;
        self
    }

    pub fn max_complexity(mut self, max_complexity: usize) -> Self {
        self.max_complexity = max_complexity;
        self
    }

    pub fn rng(mut self, rng: R) -> Self {
        self.rng = rng;
        self
    }

    pub fn strategy(mut self, strategy: Strategy) -> Self {
        self.strategy = strategy;
        self
    }
}

pub struct Config {
    max_complexity: usize,
    max_iteration: usize,
    num_samples: usize,
    top_k: usize,
    alpha: f64, // drop decay factor
    initial_drop_prob: f64,
    strategy: Strategy,
}

fn get_initial_drop_prob() -> f64 {
    if utils::is_env_var_exist("TESTGEN_DISABLE_INJECT") {
        0.0
    } else {
        1.0
    }
}

pub struct GlobalState<'tcx> {
    // covered_api: HashSet<DefId>,
    num_hit_q: usize,
    num_miss_q: usize,
    reach_map: HashMap<DepNode<'tcx>, usize>,
    drop_prob: HashMap<DepNode<'tcx>, f64>,
    num_estimated: usize,
    num_total: usize,
    /// Triggered mutation-use relations across all runs.
    mutation_uses: HashSet<MutationUseRelation<'tcx>>,
    /// The subset of `mutation_uses` where `g`'s contract mentions arg `j`.
    mutation_uses_with_contract: HashSet<MutationUseRelation<'tcx>>,
    /// Relations the API graph could possibly build (see
    /// [`estimate_mutation_use`]).
    num_total_mutation_use: usize,
    num_total_mutation_use_with_contract: usize,
}

impl<'tcx> GlobalState<'tcx> {
    pub fn new(api_graph: &ApiDependencyGraph<'tcx>) -> Self {
        let (estimated, total) = api_graph.estimate_coverage();
        Self {
            // covered_api: HashSet::new(),
            num_hit_q: 0,
            num_miss_q: 0,
            reach_map: HashMap::new(),
            drop_prob: HashMap::new(),
            num_estimated: estimated,
            num_total: total,
            mutation_uses: HashSet::new(),
            mutation_uses_with_contract: HashSet::new(),
            num_total_mutation_use: 0,
            num_total_mutation_use_with_contract: 0,
        }
    }

    pub fn covered_apis(&self) -> impl Iterator<Item = (DefId, ty::GenericArgsRef<'tcx>)> + '_ {
        self.reach_map
            .iter()
            .filter_map(|(node, count)| match node {
                DepNode::Api(did, args) if *count > 0 => Some((*did, *args)),
                _ => None,
            })
    }

    pub fn num_hit_q(&self) -> usize {
        self.num_hit_q
    }

    pub fn num_miss_q(&self) -> usize {
        self.num_miss_q
    }

    pub fn num_global_covered_api(&self) -> usize {
        self.covered_apis().count()
    }

    pub fn num_estimate_covered_api(&self) -> usize {
        self.num_estimated
    }

    pub fn num_total_api(&self) -> usize {
        self.num_total
    }

    pub fn record_mutation_use(&mut self, relation: MutationUseRelation<'tcx>) {
        if relation.with_contract {
            self.mutation_uses_with_contract.insert(relation);
        }
        self.mutation_uses.insert(relation);
    }

    fn is_mutation_use_with_contract_covered(&self, relation: &MutationUseRelation<'tcx>) -> bool {
        self.mutation_uses_with_contract.contains(relation)
    }

    pub fn num_mutation_use(&self) -> usize {
        self.mutation_uses.len()
    }

    pub fn num_mutation_use_with_contract(&self) -> usize {
        self.mutation_uses_with_contract.len()
    }

    pub fn num_total_mutation_use(&self) -> usize {
        self.num_total_mutation_use
    }

    pub fn num_total_mutation_use_with_contract(&self) -> usize {
        self.num_total_mutation_use_with_contract
    }

    pub fn reach(&mut self, node: DepNode<'tcx>) {
        self.reach_map.entry(node).or_default().add_assign(1);
    }

    pub fn num_reach(&self, node: DepNode<'tcx>) -> usize {
        self.reach_map.get(&node).copied().unwrap_or_default()
    }
}

pub struct LtGen<'tcx, 'a, R: Rng> {
    tcx: TyCtxt<'tcx>,
    rng: RefCell<R>,
    config: Config,
    alias_map: &'a FnAliasMap,
    mutation_query: &'a MutationQuery<'tcx>,
    contract_query: &'a ContractQuery<'tcx>,
    api_graph: ApiDependencyGraph<'tcx>,
    depth_map: HashMap<DepNode<'tcx>, usize>,
    global: GlobalState<'tcx>,
}

impl<'tcx, 'a, R: Rng> LtGen<'tcx, 'a, R> {
    fn new(
        tcx: TyCtxt<'tcx>,
        alias_map: &'a FnAliasMap,
        mutation_query: &'a MutationQuery<'tcx>,
        contract_query: &'a ContractQuery<'tcx>,
        rng: R,
        max_complexity: usize,
        max_iteration: usize,
        api_graph: ApiDependencyGraph<'tcx>,
        strategy: Strategy,
    ) -> Self {
        let config = Config {
            max_complexity,
            max_iteration,
            num_samples: 5,
            top_k: 20,
            alpha: 0.9,
            initial_drop_prob: get_initial_drop_prob(),
            strategy,
        };
        let mut global = GlobalState::new(&api_graph);
        let (num_total_mutation_use, num_total_mutation_use_with_contract) =
            estimate_mutation_use(tcx, &api_graph, mutation_query, contract_query);
        global.num_total_mutation_use = num_total_mutation_use;
        global.num_total_mutation_use_with_contract = num_total_mutation_use_with_contract;
        rap_info!(
            "estimated mutation-use relations={} (contract-related={})",
            num_total_mutation_use,
            num_total_mutation_use_with_contract
        );
        let depth_map = api_graph.depth_map();

        LtGen {
            tcx,
            rng: RefCell::new(rng),
            config,
            alias_map,
            mutation_query,
            contract_query,
            api_graph,
            depth_map,
            global,
        }
    }

    pub fn state(&self) -> &GlobalState<'tcx> {
        &self.global
    }

    fn cx_complexity(&self, builder: &ContextBuilder<'tcx, 'a>) -> usize {
        builder.cx().num_apicall()
    }

    fn depth_of(&self, node: DepNode<'tcx>) -> Option<usize> {
        self.depth_map.get(&node).copied()
    }

    pub fn log_depth_map(&self) {
        rap_debug!("depth map = {:?}", self.depth_map);
    }

    pub fn generate(&mut self) -> ContextBuilder<'tcx, 'a> {
        let mut builder = ContextBuilder::new(self.tcx, self.alias_map, self.mutation_query);
        let mut count = 0;
        let mut num_drop_inject = 0;
        let mut current_reach = HashSet::new();
        loop {
            count += 1;
            rap_info!("<<<<< Iter {} >>>>>", count);

            if count > self.config.max_iteration {
                rap_info!("max iteration reached, generation terminate");
                break;
            }

            if self.cx_complexity(&builder) > self.config.max_complexity {
                rap_info!("complexity limit reached, generation terminate");
                break;
            }

            // 1. generate next call action
            let Some(action) = self.next_call_action(&mut builder) else {
                rap_info!("no eligable action, generation terminate");
                break;
            };

            builder.comment_current_state();

            rap_debug!(
                "[next] select API call: {}({})",
                self.tcx
                    .def_path_str_with_args(action.fn_did, self.tcx.mk_args(action.generic_args)),
                action
                    .providers
                    .iter()
                    .map(|provider| format!("{}", provider))
                    .join(", ")
            );

            let mut call = ApiCall {
                fn_did: action.fn_did,
                generic_args: action.generic_args,
                args: Vec::new(),
            };
            // 2. build stmts for this call action
            // first build transform stmts for vars
            for provider in action.providers.iter() {
                let mut var = provider.var;
                rap_trace!("var = {}, transforms = {:?}", var, provider.transforms);
                if var == DUMMY_INPUT_VAR {
                    rap_trace!("skip DUMMY INPUT");
                    call.args.push(var);
                    continue;
                }
                for transform in provider.transforms.iter() {
                    match transform {
                        TransformKind::Ref(mutability) => {
                            var = builder.borrow_var(var, *mutability)
                        }
                        _ => {
                            unimplemented!();
                        }
                    }
                }
                call.args.push(var);
            }
            // Mutation-use relations triggered by this insertion: memory an
            // earlier call wrote through one of its parameters is passed here.
            // Computed before `add_call_stmt` so the call cannot consume its
            // own writes.
            let contracts = self
                .contract_query
                .query_contracts(call.fn_did, call.generic_args);
            for relation in builder.mutation_use_relations(&call, &contracts) {
                self.global.record_mutation_use(relation);
            }
            let place = builder.add_call_stmt(call);

            // 3. update global state
            self.global.reach(action.node());
            current_reach.insert(action.node());

            // 4. test drop injection
            if !driver::disable_alias() {
                let drop_prob = self
                    .global
                    .drop_prob
                    .entry(action.node())
                    .or_insert(self.config.initial_drop_prob);

                rap_info!("test drop prob: {:.2}", drop_prob);
                if !self.rng.borrow_mut().random_bool(*drop_prob) {
                    rap_info!("skip drop injection");
                } else if builder.try_inject_drop() {
                    num_drop_inject += 1;
                    drop_prob.mul_assign(self.config.alpha);
                    rap_info!(
                        "successfully inject drop, drop_prob update to {}",
                        drop_prob
                    );
                }
            }

            // 5. try add exploit stmt
            if builder.try_add_exploit_stmt_for(place) {
                rap_info!("add exploit stmt for {place}");
            }

            // 5. log statistics
            let current = current_reach.len();
            let global = self.global.num_global_covered_api();
            let total = self.global.num_total_api();
            let estimate = self.global.num_estimated;
            rap_info!(
                "num_stmt={}, complexity={}, num_drop_inject={}, covered_api(current/global/estimate/total)={}/{}/{}/{}",
                builder.cx().num_stmt(),
                self.cx_complexity(&builder),
                num_drop_inject,
                current,
                global,
                estimate,
                total,
            );

            rap_info!(
                "coverage={:.3}/{:.3}/{:.3} (current/global/estimated_max)",
                current as f32 / total as f32,
                global as f32 / total as f32,
                estimate as f32 / total as f32
            );
            let mutation_use = self.global.num_mutation_use();
            let total_mutation_use = self.global.num_total_mutation_use();
            let contract_mutation_use = self.global.num_mutation_use_with_contract();
            let total_contract_mutation_use = self.global.num_total_mutation_use_with_contract();
            rap_info!(
                "mutation-use coverage={:.3} ({}/{}), contract mutation-use coverage={:.3} ({}/{})",
                coverage_ratio(mutation_use, total_mutation_use),
                mutation_use,
                total_mutation_use,
                coverage_ratio(contract_mutation_use, total_contract_mutation_use),
                contract_mutation_use,
                total_contract_mutation_use
            );
        }
        builder.comment_current_state();
        builder.finally_exploit_vars();
        builder.comment_current_state();
        builder
    }

    pub fn uncovered_apis(&self) -> Vec<(DefId, ty::GenericArgsRef<'tcx>)> {
        let mut res = vec![];
        for idx in 0..self.api_graph.num_api() {
            let api_node = self.api_graph.api_node_at(idx);
            if self
                .global
                .reach_map
                .get(&api_node)
                .copied()
                .unwrap_or_default()
                == 0
            {
                res.push(api_node.expect_api());
            }
        }
        res
    }

    pub fn statistic_str(&self) -> String {
        let mut s = String::new();
        s.push_str(&format!("# APIs = {}\n", self.api_graph.num_api()));
        s.push_str(&format!(
            "# covered APIs = {}\n",
            self.global.covered_apis().count()
        ));
        s.push_str("covered APIs:\n");
        s.push_str(
            &self
                .global
                .covered_apis()
                .map(|did| format!("{:?}", did))
                .join(", "),
        );
        s.push_str("\nuncovered APIs:\n");
        s.push_str(
            &self
                .uncovered_apis()
                .iter()
                .map(|(did, args)| self.tcx.def_path_str_with_args(*did, args))
                .join(", "),
        );

        s
    }
}

/// Count mutation-use relations the API graph can possibly build, and the
/// subset whose consumer argument appears in its contract.
///
/// Producers mirror the runtime tracker: a non-unit return value is written by
/// the call (`i = 0`); a written parameter gives a caller variable of the
/// parameter type or, for references, of its pointee type (a variable holding
/// the reference itself). Consumers are non-unit arguments; a value flows into
/// an argument if the argument type is the value type or a reference to it.
fn estimate_mutation_use<'tcx>(
    tcx: TyCtxt<'tcx>,
    graph: &ApiDependencyGraph<'tcx>,
    mutation_query: &MutationQuery<'tcx>,
    contract_query: &ContractQuery<'tcx>,
) -> (usize, usize) {
    type Producer<'tcx> = (DefId, ty::GenericArgsRef<'tcx>, usize, Ty<'tcx>);
    type Consumer<'tcx> = (DefId, ty::GenericArgsRef<'tcx>, usize, Ty<'tcx>, bool);
    let mut producers: Vec<Producer<'tcx>> = Vec::new();
    let mut consumers: Vec<Consumer<'tcx>> = Vec::new();

    for idx in 0..graph.num_api() {
        let (did, args) = graph.api_node_at(idx).expect_api();
        let sig = utils::fn_sig_with_generic_args(did, args, tcx);

        let output = sig.output();
        if !output.is_unit() {
            producers.push((did, args, 0, output));
        }

        let mut written: Vec<usize> = mutation_query
            .query_mutations(did, args)
            .writes()
            .map(|place| place.local.as_usize())
            .collect();
        written.sort_unstable();
        written.dedup();
        for i in written {
            let Some(param_ty) = sig.inputs().get(i - 1).copied() else {
                continue;
            };
            producers.push((did, args, i, param_ty));
            if let TyKind::Ref(_, inner, _) = param_ty.kind() {
                producers.push((did, args, i, *inner));
            }
        }

        let contract_args: HashSet<usize> = contract_query
            .query_contracts(did, args)
            .contracts
            .iter()
            .flat_map(|contract| contract.depends())
            .filter_map(|place| place.local.as_usize().checked_sub(1))
            .collect();
        for (n, param_ty) in sig.inputs().iter().enumerate() {
            if !param_ty.is_unit() {
                consumers.push((did, args, n + 1, *param_ty, contract_args.contains(&n)));
            }
        }
    }

    let mut all: HashSet<MutationUseRelation<'tcx>> = HashSet::new();
    let mut with_contract: HashSet<MutationUseRelation<'tcx>> = HashSet::new();
    for &(f, f_args, i, value_ty) in &producers {
        for &(g, g_args, j, arg_ty, in_contract) in &consumers {
            if !type_can_provide(arg_ty, value_ty) {
                continue;
            }
            let relation = MutationUseRelation::new(tcx, f, f_args, g, g_args, i, j, in_contract);
            if in_contract {
                with_contract.insert(relation);
            }
            all.insert(relation);
        }
    }
    (all.len(), with_contract.len())
}

/// Can a variable of type `value_ty` (or a reference to it) be passed to a
/// parameter of type `arg_ty`? Mirrors the provider search: at most 3 `&`/`&mut`
/// layers.
fn coverage_ratio(covered: usize, total: usize) -> f32 {
    if total == 0 {
        0.0
    } else {
        covered as f32 / total as f32
    }
}

fn type_can_provide<'tcx>(arg_ty: Ty<'tcx>, value_ty: Ty<'tcx>) -> bool {
    const MAX_REF_DEPTH: usize = 3;
    let value_ty = TyWrapper::from(value_ty);
    let mut ty = arg_ty;
    for _ in 0..=MAX_REF_DEPTH {
        if TyWrapper::from(ty) == value_ty {
            return true;
        }
        match ty.kind() {
            TyKind::Ref(_, inner, _) => ty = *inner,
            _ => return false,
        }
    }
    false
}
