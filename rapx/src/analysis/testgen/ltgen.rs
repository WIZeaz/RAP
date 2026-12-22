#[cfg(test)]
mod mri_tests;
mod select;

use super::context_builder::ContextBuilder;
use crate::analysis::api_contracts::query::ContractQuery;
use crate::analysis::api_dependency::{ApiDependencyGraph, DepNode, graph::TransformKind};
use crate::analysis::testgen::context::{ApiCall, DUMMY_INPUT_VAR};
use crate::analysis::testgen::driver;
use crate::analysis::testgen::mri::{Mri, MriSet};
use crate::analysis::testgen::utils::{self};
use indexmap::IndexSet;
use itertools::Itertools;
use rand::rngs::ThreadRng;
use rand::{self, Rng};
use rustc_hash::{FxBuildHasher, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, TyCtxt};
use serde::Deserialize;
use std::cell::RefCell;
use std::collections::HashMap;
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
    contract_query: &'a ContractQuery<'tcx>,
    api_graph: ApiDependencyGraph<'tcx>,
    strategy: Strategy,
}

impl<'tcx, 'a> LtGenBuilder<'tcx, 'a, ThreadRng> {
    pub fn new(
        tcx: TyCtxt<'tcx>,
        contract_query: &'a ContractQuery<'tcx>,
        api_graph: ApiDependencyGraph<'tcx>,
    ) -> LtGenBuilder<'tcx, 'a, ThreadRng> {
        LtGenBuilder {
            tcx,
            rng: rand::rng(),
            max_complexity: 20,
            max_iteration: 1000,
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

/// Coverage collected at each call's original prefix, before checking the program.
#[derive(Default)]
pub(super) struct ProgramCoverage<'tcx> {
    apis: FxHashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    // Stable indices into the append-only selected_mris set avoid copying contracts.
    mri_ids: FxHashSet<usize>,
}

pub struct GlobalState<'tcx> {
    num_hit_q: usize,
    num_miss_q: usize,
    reach_map: HashMap<DepNode<'tcx>, usize>,
    drop_prob: HashMap<DepNode<'tcx>, f64>,
    num_estimated: usize,
    num_total: usize,
    /// Selection sees every call immediately, including calls in programs that fail to compile.
    selected_mris: IndexSet<Mri<'tcx>, FxBuildHasher>,
    /// Reported coverage is the union over programs that passed cargo check.
    compiled: ProgramCoverage<'tcx>,
    num_covered_contracts: usize,
}

impl<'tcx> GlobalState<'tcx> {
    pub fn new(api_graph: &ApiDependencyGraph<'tcx>) -> Self {
        let (estimated, total) = api_graph.estimate_coverage();
        Self {
            num_hit_q: 0,
            num_miss_q: 0,
            reach_map: HashMap::new(),
            drop_prob: HashMap::new(),
            num_estimated: estimated,
            num_total: total,
            selected_mris: IndexSet::default(),
            compiled: ProgramCoverage::default(),
            num_covered_contracts: 0,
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

    fn delta_mri(&self, mris: &MriSet<'tcx>) -> usize {
        mris.iter()
            .filter(|mri| !self.selected_mris.contains(*mri))
            .count()
    }

    fn record_call(
        &mut self,
        program: &mut ProgramCoverage<'tcx>,
        node: DepNode<'tcx>,
        mris: MriSet<'tcx>,
    ) {
        self.reach_map.entry(node).or_default().add_assign(1);
        program.apis.insert(node.expect_api());
        for mri in mris {
            // An MRI first seen in a failed program can still be covered later.
            let (id, _) = self.selected_mris.insert_full(mri);
            program.mri_ids.insert(id);
        }
    }

    fn record_compiled(
        &mut self,
        program: ProgramCoverage<'tcx>,
        contract_count: impl Fn(DefId, ty::GenericArgsRef<'tcx>) -> usize,
    ) {
        // Each monomorphized API has a fixed set of distinct contracts.
        let new_apis = program
            .apis
            .into_iter()
            .filter(|api| self.compiled.apis.insert(*api));
        self.num_covered_contracts += count_covered_contracts(new_apis, contract_count);
        self.compiled.mri_ids.extend(program.mri_ids);
    }

    pub fn num_covered_contracts(&self) -> usize {
        self.num_covered_contracts
    }

    pub fn num_covered_mris(&self) -> usize {
        self.compiled.mri_ids.len()
    }

    pub fn num_reach(&self, node: DepNode<'tcx>) -> usize {
        self.reach_map.get(&node).copied().unwrap_or_default()
    }
}

pub struct LtGen<'tcx, 'a, R: Rng> {
    tcx: TyCtxt<'tcx>,
    rng: RefCell<R>,
    config: Config,
    contract_query: &'a ContractQuery<'tcx>,
    api_graph: ApiDependencyGraph<'tcx>,
    depth_map: HashMap<DepNode<'tcx>, usize>,
    global: GlobalState<'tcx>,
}

impl<'tcx, 'a, R: Rng> LtGen<'tcx, 'a, R> {
    fn new(
        tcx: TyCtxt<'tcx>,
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
        let global = GlobalState::new(&api_graph);
        let depth_map = api_graph.depth_map();

        LtGen {
            tcx,
            rng: RefCell::new(rng),
            config,
            contract_query,
            api_graph,
            depth_map,
            global,
        }
    }

    pub fn state(&self) -> &GlobalState<'tcx> {
        &self.global
    }

    fn cx_complexity(&self, builder: &ContextBuilder<'tcx, '_>) -> usize {
        builder.cx().num_apicall()
    }

    fn depth_of(&self, node: DepNode<'tcx>) -> Option<usize> {
        self.depth_map.get(&node).copied()
    }

    pub fn log_depth_map(&self) {
        rap_debug!("depth map = {:?}", self.depth_map);
    }

    pub(super) fn generate(
        &mut self,
        builder: &mut ContextBuilder<'tcx, '_>,
    ) -> ProgramCoverage<'tcx> {
        let mut count = 0;
        let mut num_drop_inject = 0;
        let mut program = ProgramCoverage::default();
        loop {
            count += 1;
            rap_info!("<<<<< Iter {} >>>>>", count);

            if count > self.config.max_iteration {
                rap_info!("max iteration reached, generation terminate");
                break;
            }

            if complexity_limit_reached(self.cx_complexity(builder), self.config.max_complexity) {
                rap_info!("complexity limit reached, generation terminate");
                break;
            }

            // 1. generate next call action
            let Some(action) = self.next_call_action(builder) else {
                rap_info!("no eligable action, generation terminate");
                break;
            };

            // Recompute just the selected set against the same program prefix.
            // All strategies report coverage, only Contract uses it for selection.
            let mris = self.get_mris(builder, &action);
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
            let place = builder.add_call_stmt(call);

            // 3. update global state
            self.global.record_call(&mut program, action.node(), mris);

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
            let current = program.apis.len();
            let global = self.global.num_global_covered_api();
            let total = self.global.num_total_api();
            let estimate = self.global.num_estimated;
            rap_info!(
                "num_stmt={}, complexity={}, num_drop_inject={}, covered_api(current/global/estimate/total)={}/{}/{}/{}",
                builder.cx().num_stmt(),
                self.cx_complexity(builder),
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
        }
        builder.comment_current_state();
        builder.finally_exploit_vars();
        builder.comment_current_state();
        program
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

    pub(super) fn record_compiled(&mut self, program: ProgramCoverage<'tcx>) {
        self.global.record_compiled(program, |did, args| {
            self.contract_query
                .query_contracts(did, args)
                .contracts()
                .count()
        });
    }

    pub fn statistic_str(&self) -> String {
        let mut s = String::new();
        s.push_str(&format!("# APIs = {}\n", self.api_graph.num_api()));
        s.push_str(&format!(
            "# covered APIs = {}\n",
            self.global.covered_apis().count()
        ));
        s.push_str(&format!(
            "# covered contracts = {}\n",
            self.global.num_covered_contracts()
        ));
        s.push_str(&format!(
            "# covered MRIs = {}\n",
            self.global.num_covered_mris()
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

fn complexity_limit_reached(complexity: usize, limit: usize) -> bool {
    complexity >= limit
}

fn count_covered_contracts<A>(
    covered: impl Iterator<Item = (DefId, A)>,
    contract_count: impl Fn(DefId, A) -> usize,
) -> usize {
    covered.map(|(did, args)| contract_count(did, args)).sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_hir::def_id::LOCAL_CRATE;

    #[test]
    fn stop_before_sampling_at_complexity_limit() {
        assert!(!complexity_limit_reached(19, 20));
        assert!(complexity_limit_reached(20, 20));
        assert!(complexity_limit_reached(0, 0));
    }

    #[test]
    fn covered_contracts_count_each_mono_api() {
        let f = LOCAL_CRATE.as_def_id();
        let covered = [(f, "u8"), (f, "u16")].into_iter();
        let count = count_covered_contracts(covered, |_, args| match args {
            "u8" => 2,
            "u16" => 4,
            _ => unreachable!(),
        });
        assert_eq!(count, 6);
    }
}
