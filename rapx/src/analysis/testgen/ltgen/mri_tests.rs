//! Section 4.7 example with fixed contract inputs and real call/mutation records.
use super::*;
use crate::analysis::alias::FnAliasMap;
use crate::analysis::api_contracts::contract::{CNumericPredicate, Contract};
use crate::analysis::api_contracts::expr::Expr;
use crate::analysis::testgen::contract_score::{ContractArg, calc_contract_score, get_mris};
use crate::analysis::testgen::mri::ApiKey;
use crate::analysis::write::WriteAnalysis;
use crate::verify::contract::types::RelOp;
use rustc_abi::FieldIdx;
use rustc_driver::{Callbacks, Compilation};
use rustc_interface::{Config, interface::Compiler};
use rustc_middle::mir::{Local, Place, PlaceElem};
use rustc_middle::ty::TyKind;
use rustc_session::config::Input;
use rustc_span::FileName;

#[test]
fn buffer_example_counts_interactions_per_contract() {
    struct Check;
    impl Callbacks for Check {
        fn config(&mut self, config: &mut Config) {
            let input = r#"
                type Buffer = (*mut i32, usize);
                pub fn from() -> Buffer { (0 as *mut i32, 0) }
                pub fn truncate(b: &mut Buffer) { b.1 = 1; }
                pub fn as_slice_mut(_: &mut Buffer) {}
                pub fn update(x: &mut Buffer, y: &Buffer) { x.1 = y.1; }
                pub fn inspect(_: &Buffer, _: &Buffer) {}
                pub fn read<T>(_: &Buffer) {}
            "#;
            config.input = Input::Str {
                name: FileName::anon_source_code(input),
                input: input.into(),
            };
        }

        fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
            check_buffer(tcx);
            Compilation::Stop
        }
    }
    let sysroot = std::process::Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .unwrap();
    rustc_driver::run_compiler(
        &[
            "rustc".into(),
            "--crate-type=lib".into(),
            "--sysroot".into(),
            String::from_utf8(sysroot.stdout).unwrap().trim().into(),
            "buffer.rs".into(),
        ],
        &mut Check,
    );
}

fn check_buffer<'tcx>(tcx: TyCtxt<'tcx>) {
    let lookup = |name: &str| {
        tcx.mir_keys(())
            .iter()
            .map(|id| id.to_def_id())
            .find(|&id| tcx.def_path_str(id) == name)
            .unwrap()
    };
    let from = lookup("from");
    let truncate = lookup("truncate");
    let g = ApiKey::new(tcx, lookup("as_slice_mut"), ty::GenericArgs::empty());
    let buffer = utils::fn_sig_with_identities(from, tcx).output();
    let TyKind::Tuple(fields) = buffer.kind() else {
        unreachable!()
    };
    let field = |i| {
        Expr::read(
            tcx,
            Place::from(Local::from_usize(1)).project_deeper(
                &[
                    PlaceElem::Deref,
                    PlaceElem::Field(FieldIdx::from_usize(i), fields[i]),
                ],
                tcx,
            ),
        )
    };
    let ptr = field(0);
    let len = field(1);
    let ty = tcx.types.i32;
    let contracts = [
        Contract::Align {
            ptr: ptr.clone(),
            ty,
        },
        Contract::Init {
            ptr,
            ty,
            len: len.clone(),
        },
        Contract::ValidNum {
            target: None,
            predicates: vec![CNumericPredicate {
                lhs: len,
                op: RelOp::Le,
                rhs: Expr::Literal((isize::MAX / 4) as u128),
            }],
        },
    ];
    let aliases = FnAliasMap::default();
    let mut write_analysis = WriteAnalysis::new(tcx);
    let mut global = GlobalState::new(&ApiDependencyGraph::new(tcx));
    for with_truncate in [false, true] {
        let mut builder = ContextBuilder::new(tcx, &aliases, &mut write_analysis);
        if with_truncate {
            // The same API now occurs at a different statement index.
            builder.add_comment_stmt("second program".into());
        }
        let buf = builder.add_call_stmt(ApiCall::new(from, vec![], tcx));
        assert_eq!(builder.root_of(buf), Some(buf));
        assert_eq!(builder.root_of(DUMMY_INPUT_VAR), None);
        let args = [ContractArg {
            var: buf,
            pending_borrows: 1,
        }];
        if with_truncate {
            let r = builder.borrow_var(buf, ty::Mutability::Mut);
            builder.add_call_stmt(ApiCall::new(truncate, vec![r], tcx));
            // Replace the active borrower before querying the old call.
            let new_ref = builder.borrow_var(buf, ty::Mutability::Mut);
            let nested = builder.borrow_var(new_ref, ty::Mutability::Not);
            assert_eq!(builder.root_of(r), Some(buf));
            assert_eq!(builder.root_of(nested), Some(buf));
        }
        let mris = get_mris(&builder, g, &args, &contracts);
        let dummy = [ContractArg {
            var: DUMMY_INPUT_VAR,
            pending_borrows: 0,
        }];
        let unused = std::iter::once_with(|| panic!("unrelated calls must skip contract matching"));
        assert!(get_mris(&builder, g, &dummy, unused).is_empty());
        assert!(get_mris(&builder, g, &args, &[]).is_empty());
        let borrowed = [ContractArg {
            var: builder.borrow_var(buf, ty::Mutability::Mut),
            pending_borrows: 0,
        }];
        assert_eq!(get_mris(&builder, g, &borrowed, &contracts), mris);
        let matches = |producer, contract: &Contract<'tcx>| {
            mris.iter()
                .any(|m| m.interaction.f.def_id == producer && &m.contract == contract)
        };
        assert!(matches(from, &contracts[0]));
        assert!(matches(from, &contracts[1]));
        if with_truncate {
            assert!(!matches(from, &contracts[2]));
            assert!(matches(truncate, &contracts[1]));
            assert!(matches(truncate, &contracts[2]));
            assert_eq!(mris.len(), 4);
            assert_eq!(global.delta_mri(&mris), 2);
            assert_eq!(calc_contract_score(mris.len()), 5.0);
        } else {
            assert!(matches(from, &contracts[2]));
            assert_eq!(mris.len(), 3);
            assert_eq!(global.delta_mri(&mris), 3);
            assert_eq!(calc_contract_score(mris.len()), 4.0);
        }
        let node = DepNode::Api(g.def_id, g.generic_args);
        if !with_truncate {
            // A rejected program guides selection but contributes no reported coverage.
            let mut rejected = ProgramCoverage::default();
            global.record_call(&mut rejected, node, mris.clone());
            assert_eq!(global.delta_mri(&mris), 0);
            assert_eq!(global.num_covered_contracts(), 0);
            assert_eq!(global.num_covered_mris(), 0);
        }
        let mut program = ProgramCoverage::default();
        global.record_call(&mut program, node, mris);
        global.record_compiled(program, |_, _| contracts.len());
        assert_eq!(global.num_covered_contracts(), 3);
        assert_eq!(global.num_covered_mris(), if with_truncate { 5 } else { 3 });
        assert_eq!(
            global.delta_mri(&get_mris(&builder, g, &args, &contracts)),
            0
        );
    }
    // Distinct instances count separately even with identical contracts and no MRI.
    let read = lookup("read");
    for (ty, expected) in [(tcx.types.u8, 6), (tcx.types.u16, 9), (tcx.types.u8, 9)] {
        let mut program = ProgramCoverage::default();
        let node = DepNode::Api(read, tcx.mk_args(&[ty.into()]));
        for _ in 0..2 {
            global.record_call(&mut program, node, MriSet::default());
        }
        global.record_compiled(program, |_, _| contracts.len());
        assert_eq!(global.num_covered_contracts(), expected);
        assert_eq!(global.num_covered_mris(), 5);
    }

    // Only the first argument's length is needed by this candidate.
    let inspect = lookup("inspect");
    let update = lookup("update");
    let g = ApiKey::new(tcx, inspect, ty::GenericArgs::empty());
    let mut builder = ContextBuilder::new(tcx, &aliases, &mut write_analysis);
    let x = builder.add_call_stmt(ApiCall::new(from, vec![], tcx));
    let y = builder.add_call_stmt(ApiCall::new(from, vec![], tcx));
    let z = builder.add_call_stmt(ApiCall::new(from, vec![], tcx));
    let args = [x, y].map(|var| ContractArg {
        var,
        pending_borrows: 1,
    });
    let read = [y, x].map(|var| builder.borrow_var(var, ty::Mutability::Not));
    builder.add_call_stmt(ApiCall::new(inspect, read.to_vec(), tcx));
    for other in [z, y, y] {
        let dest = builder.borrow_var(x, ty::Mutability::Mut);
        let src = builder.borrow_var(other, ty::Mutability::Not);
        builder.add_call_stmt(ApiCall::new(update, vec![dest, src], tcx));
    }

    // Exclude from() for z, include the read-only inspection and all three writes.
    let interactions: Vec<_> = builder.interactions(g, &args).collect();
    assert_eq!(interactions.len(), 6);
    let mut ordered = Vec::new();
    for (id, interaction) in &interactions {
        let (call, _) = builder.call_at(*id);
        assert_eq!(call.fn_did, interaction.f.def_id);
        let pairs: Vec<_> = interaction.relation.iter().map(|p| (p.i, p.j)).collect();
        ordered.push((call.fn_did, pairs));
    }
    assert_eq!(
        ordered,
        vec![
            (from, vec![(0, 1)]),
            (from, vec![(0, 2)]),
            (inspect, vec![(1, 2), (2, 1)]),
            (update, vec![(1, 1)]),
            (update, vec![(1, 1), (2, 2)]),
            (update, vec![(1, 1), (2, 2)]),
        ]
    );
    // Only the last update still supplies x.1. Deduplicating the identical
    // interactions before matching would skip that call.
    assert_ne!(interactions[4].0, interactions[5].0);
    assert_eq!(interactions[4].1, interactions[5].1);
    let mris = get_mris(&builder, g, &args, [&contracts[2]]);
    assert_eq!(mris.len(), 1);
    assert_eq!(mris.iter().next().unwrap().interaction, interactions[5].1);
}
