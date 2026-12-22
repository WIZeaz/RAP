//! Deterministic, script-driven context generation.
//!
//! Enabled by the `RAPX_TESTGEN_SCRIPT` env var; bypasses the random LtGen
//! loop so integration tests can drive `ContextBuilder` through an exact call
//! sequence and observe the resulting metadata (e.g. mutation records).
//!
//! Grammar (`;`-separated statements):
//!   `let vN = fname(a, b)` — call `fname`, bind its return var to `vN`
//!   `fname(a, b)`          — same, without binding the return var
//! An argument is either a previously bound `vK` or `_` (auto-generated
//! input). A bound var passed where the callee takes a reference is borrowed
//! with the parameter's mutability, mirroring what LtGen's selection does.

use std::collections::HashMap;

use anyhow::{Context as _, Result, bail};
use itertools::Itertools;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::{GenericArgs, TyCtxt, TyKind};

use crate::analysis::alias::FnAliasMap;
use crate::analysis::api_contracts::query::ContractQuery;
use crate::analysis::testgen::context::{ApiCall, DUMMY_INPUT_VAR, StmtKind, Var};
use crate::analysis::testgen::context_builder::ContextBuilder;
use crate::analysis::testgen::contract_score::{ContractArg, calc_contract_score, get_mris};
use crate::analysis::testgen::mri::{ApiKey, MriSet};
use crate::analysis::testgen::utils;
use crate::analysis::write::WriteAnalysis;

pub fn run(tcx: TyCtxt<'_>, script: &str) -> Result<()> {
    let alias_map = FnAliasMap::default();
    // Queries memoize on first use; script mode stays fully lazy.
    let contract_query = ContractQuery::new(tcx);
    let mut write_analysis = WriteAnalysis::new(tcx);
    let mut builder = ContextBuilder::new(tcx, &alias_map, &mut write_analysis);
    let mut bindings: HashMap<String, Var> = HashMap::new();
    let mut covered = MriSet::default();

    for entry in script.split(';') {
        let entry = entry.trim();
        if entry.is_empty() {
            continue;
        }
        exec_entry(
            tcx,
            &mut builder,
            &contract_query,
            &mut bindings,
            &mut covered,
            entry,
        )?;
    }

    builder.dump_mutation_info();
    for stmt in builder.cx().stmts() {
        if let StmtKind::Comment(text) = stmt.kind() {
            rap_info!("[stmt-comment] {text}");
        }
    }
    Ok(())
}

fn exec_entry<'tcx>(
    tcx: TyCtxt<'tcx>,
    builder: &mut ContextBuilder<'tcx, '_>,
    contract_query: &ContractQuery<'tcx>,
    bindings: &mut HashMap<String, Var>,
    covered: &mut MriSet<'tcx>,
    entry: &str,
) -> Result<()> {
    let (binding, call_text) = match entry.split_once('=') {
        Some((lhs, rhs)) => {
            let name = lhs
                .trim()
                .strip_prefix("let ")
                .with_context(|| format!("invalid binding `{lhs}` in script entry `{entry}`"))?;
            (Some(name.trim().to_owned()), rhs.trim())
        }
        None => (None, entry),
    };

    let (fname, args_text) = call_text
        .split_once('(')
        .with_context(|| format!("invalid call syntax `{call_text}`"))?;
    let args_text = args_text
        .strip_suffix(')')
        .with_context(|| format!("invalid call syntax `{call_text}`"))?;
    let fn_did = find_fn(tcx, fname.trim())?;
    let generic_args = GenericArgs::identity_for_item(tcx, fn_did);
    let fn_sig = utils::fn_sig_with_generic_args(fn_did, generic_args, tcx);

    let mut contract_args = Vec::new();
    if !args_text.trim().is_empty() {
        for (idx, arg_text) in args_text.split(',').enumerate() {
            let arg_text = arg_text.trim();
            if arg_text == "_" {
                contract_args.push(ContractArg {
                    var: DUMMY_INPUT_VAR,
                    pending_borrows: 0,
                });
                continue;
            }
            let var = *bindings
                .get(arg_text)
                .with_context(|| format!("unbound variable `{arg_text}`"))?;
            contract_args.push(ContractArg {
                var,
                pending_borrows: usize::from(fn_sig.inputs()[idx].is_ref()),
            });
        }
    }

    let contracts = contract_query.query_contracts(fn_did, generic_args);
    let mris = get_mris(
        builder,
        ApiKey::new(tcx, fn_did, generic_args),
        &contract_args,
        contracts.contracts(),
    );
    let matches = mris.len();
    let multiplier = calc_contract_score(matches);
    rap_info!("[contract-score] {entry}: matches={matches}, multiplier={multiplier:.6}");
    let delta = mris.difference(covered).count();
    for mri in &mris {
        let i = &mri.interaction;
        let pairs = i
            .relation
            .iter()
            .map(|p| format!("{}->{}", p.i, p.j))
            .join(",");
        rap_info!(
            "[mri] {entry}: {} [{pairs}] {:?}",
            tcx.def_path_str(i.f.def_id),
            mri.contract
        );
    }
    covered.extend(mris);
    rap_info!(
        "[mri-coverage] {entry}: count={matches}, delta={delta}, covered={}",
        covered.len()
    );

    let args = contract_args
        .iter()
        .enumerate()
        .map(|(idx, arg)| match fn_sig.inputs()[idx].kind() {
            TyKind::Ref(_, _, mutability) if !arg.var.is_dummy() => {
                builder.borrow_var(arg.var, *mutability)
            }
            _ => arg.var,
        })
        .collect();
    let call = ApiCall {
        fn_did,
        generic_args,
        args,
    };
    let ret_var = builder.add_call_stmt(call);
    if let Some(name) = binding {
        bindings.insert(name, ret_var);
    }
    Ok(())
}

/// Resolve a function in the local crate by its simple item name.
fn find_fn(tcx: TyCtxt<'_>, name: &str) -> Result<DefId> {
    let mut matches = tcx.mir_keys(()).iter().filter_map(|local_def_id| {
        let def_id = local_def_id.to_def_id();
        if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            return None;
        }
        (tcx.item_name(def_id).as_str() == name).then_some(def_id)
    });
    let Some(def_id) = matches.next() else {
        bail!("no function named `{name}` in the local crate");
    };
    if matches.next().is_some() {
        bail!("ambiguous function name `{name}`");
    }
    Ok(def_id)
}
