//! Field-sensitive mutation tracking for generated contexts.
//!
//! For every variable we record, per field path, the most recent mutation
//! source: which API last wrote that memory, and through which argument (or
//! the return value). Facts come from the mutation analysis summaries
//! (`crate::analysis::mutation`): a call `v = f(x)` records `Ret(f)` on the
//! whole of `v`, and every place in `f`'s write summary is mapped back to the
//! caller variable actually holding the written memory.

use std::collections::HashMap;

use itertools::Itertools;
use rustc_abi::FieldIdx;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::PlaceElem;

use super::ContextBuilder;
use crate::analysis::testgen::context::{ApiCall, Var};
use crate::analysis::testgen::context_builder::var_state::VarState;

/// Path from a variable's root to one of its (nested) fields.
/// Empty path = the variable as a whole.
pub type FieldPath = Vec<FieldIdx>;

/// The most recent mutation source of one field path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MutSource {
    /// The variable is the return value of this API (`v = f(..)`).
    Ret(DefId),
    /// The memory was written through the `arg_no`-th argument (1-based).
    Arg(DefId, usize),
}

/// Field-sensitive mutation record of one variable.
///
/// Invariant: no recorded path is a prefix of another — a write to a parent
/// path absorbs the records below it (see `record_write`). The reverse does
/// not hold: a write to a child path leaves the parent's record in place, so
/// a parent entry may describe an earlier *whole-field* write whose children
/// were partially overwritten since.
#[derive(Clone, Debug, Default)]
pub struct MutationInfo {
    map: HashMap<FieldPath, MutSource>,
}

impl MutationInfo {
    /// Look up the most recent mutation source of exactly `path`.
    /// Part of the consumer-facing query interface (no in-crate caller yet).
    #[allow(dead_code)]
    pub fn get(&self, path: &[FieldIdx]) -> Option<MutSource> {
        self.map.get(path).copied()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&FieldPath, &MutSource)> {
        self.map.iter()
    }

    /// Record `src` as the most recent write covering exactly `path`.
    /// Drops every record at or below `path` (the parent write overwrites
    /// the memory they describe).
    fn record_write(&mut self, path: FieldPath, src: MutSource) {
        self.map.retain(|p, _| !p.starts_with(&path));
        self.map.insert(path, src);
    }
}

impl<'tcx, 'a> ContextBuilder<'tcx, 'a> {
    /// Consumer-facing query interface (no in-crate caller yet).
    #[allow(dead_code)]
    pub fn mutation_of(&self, var: Var) -> Option<&MutationInfo> {
        self.mutation.get(&var)
    }

    /// Record the mutations performed by a call statement: the return value
    /// counts as a mutation of `ret_var` (source `Ret`), and every place in
    /// the callee's mutation summary is mapped back to the caller variable
    /// holding the written memory.
    pub(crate) fn record_call_mutation(&mut self, call: &ApiCall<'tcx>, ret_var: Var) {
        if !ret_var.is_dummy() {
            self.record_write(ret_var, Vec::new(), MutSource::Ret(call.fn_did));
        }

        let summary = self
            .mutation_query
            .query_mutations(call.fn_did, call.generic_args);
        for write in &summary.writes {
            let arg_no = write.local.as_usize();
            // Local 0 is the return place, covered by the `Ret` record above.
            if arg_no == 0 || arg_no > call.args.len() {
                continue;
            }
            let mut target = call.args[arg_no - 1];
            if target.is_dummy() {
                continue;
            }
            let mut path: FieldPath = Vec::new();
            for elem in write.projection.iter() {
                match elem {
                    PlaceElem::Deref => {
                        // Follow the borrow chain to the variable actually
                        // holding the pointee memory. If the arg is not a
                        // borrow we produced (e.g. a fuzz-input reference),
                        // fall back to recording on the arg itself.
                        if let Some(lender) = self.lender_of(target) {
                            target = lender;
                        }
                    }
                    PlaceElem::Field(field, _) => path.push(field),
                    // Index-family projections are already truncated in the
                    // summary; anything else stops the field path here.
                    _ => break,
                }
            }
            self.record_write(target, path, MutSource::Arg(call.fn_did, arg_no));
        }
    }

    /// Find the variable borrowed by `borrower`, if `borrower` was produced by
    /// one of our `borrow_var` calls. (`VarState::Borrowed` is stored on the
    /// lender, so this scans the state map; the var count is small.)
    fn lender_of(&self, borrower: Var) -> Option<Var> {
        self.state.iter().find_map(|(var, state)| match state {
            VarState::Borrowed(_, b) if *b == borrower => Some(*var),
            _ => None,
        })
    }

    fn record_write(&mut self, var: Var, path: FieldPath, src: MutSource) {
        self.mutation
            .entry(var)
            .or_default()
            .record_write(path, src);
    }

    /// Deterministically dump every variable's mutation records, one
    /// `[mutation-info]` line per variable. Used by the script mode and by
    /// integration tests.
    pub fn dump_mutation_info(&self) {
        let mut vars: Vec<Var> = self.mutation.keys().copied().collect();
        vars.sort_by_key(|var| var.index());
        for var in vars {
            let info = &self.mutation[&var];
            let body = info
                .iter()
                .sorted_by(|(a, _), (b, _)| a.cmp(b))
                .map(|(path, src)| format!("{} => {}", self.fmt_path(path), self.fmt_source(src)))
                .join(", ");
            rap_info!("[mutation-info] {var}: {body}");
        }
    }

    fn fmt_path(&self, path: &FieldPath) -> String {
        format!("[{}]", path.iter().map(|f| f.index()).join(","))
    }

    fn fmt_source(&self, src: &MutSource) -> String {
        match src {
            MutSource::Ret(did) => format!("{}@ret", self.tcx.def_path_str(*did)),
            MutSource::Arg(did, arg_no) => {
                format!("{}@arg{}", self.tcx.def_path_str(*did), arg_no)
            }
        }
    }
}
