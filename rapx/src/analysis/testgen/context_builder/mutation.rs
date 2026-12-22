//! Field-sensitive mutation tracking for generated contexts.
//!
//! For every variable we record, per field path, the most recent mutation
//! source: which API last wrote that memory, and through which argument (or
//! the return value). A call `v = f(x)` records parameter 0 on all of `v`.
//! Each may-write in `f`'s WriteAnalysis summary is mapped back to the
//! caller variable holding the written memory.

use std::collections::HashMap;

use itertools::Itertools;
use rustc_abi::FieldIdx;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_middle::mir::PlaceElem;
use rustc_middle::ty::{Ty, TyCtxt, TyKind};

use super::ContextBuilder;
use crate::analysis::testgen::context::{ApiCall, Var};
use crate::analysis::testgen::mri::CallId;
use crate::analysis::write::Projection;
use crate::helpers::mir_utils::field_ty;

/// Path from a variable's root to one of its (nested) fields.
/// Empty path = the variable as a whole.
pub type FieldPath = Vec<FieldIdx>;

/// The most recent mutation source of one field path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct MutSource {
    pub call_id: CallId,
    /// 0 denotes the return value, inputs are 1-based.
    pub param: usize,
}

/// Field-sensitive mutation record of one variable.
///
/// A parent write replaces older descendants, but a child write leaves its
/// parent in place. Both paths can also be written by the same statement.
#[derive(Clone, Debug, Default)]
pub struct MutationInfo {
    map: HashMap<FieldPath, MutSource>,
}

impl MutationInfo {
    /// Look up the most recent mutation source of exactly `path`.
    pub fn get(&self, path: &[FieldIdx]) -> Option<MutSource> {
        self.map.get(path).copied()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&FieldPath, &MutSource)> {
        self.map.iter()
    }

    /// The closest written ancestor supplies the parts of the query that
    /// have not been overwritten. A sibling never contributes to this query.
    fn effective_sources(
        &self,
        path: &[FieldIdx],
        field_count: impl Fn(&[FieldIdx]) -> Option<usize>,
    ) -> FxHashSet<MutSource> {
        let inherited = (0..=path.len()).rev().find_map(|n| self.get(&path[..n]));
        let mut sources = FxHashSet::default();
        self.collect_sources(path, inherited, &field_count, &mut sources);
        sources
    }

    fn collect_sources(
        &self,
        path: &[FieldIdx],
        inherited: Option<MutSource>,
        field_count: &impl Fn(&[FieldIdx]) -> Option<usize>,
        sources: &mut FxHashSet<MutSource>,
    ) {
        // Visit only children with recorded writes. If all fields have a
        // write below them, each child decides whether any inherited part remains.
        let children: FxHashSet<_> = self
            .map
            .keys()
            .filter(|p| p.len() > path.len() && p.starts_with(path))
            .map(|p| &p[..=path.len()])
            .collect();
        if let Some(source) = inherited
            && (children.is_empty() || field_count(path) != Some(children.len()))
        {
            sources.insert(source);
        }
        for child in children {
            self.collect_sources(child, self.get(child).or(inherited), field_count, sources);
        }
    }

    /// Record `src` as the most recent write covering exactly `path`.
    /// Drops every record at or below `path` (the parent write overwrites
    /// the memory they describe).
    fn record_write(&mut self, path: FieldPath, src: MutSource) {
        self.map.retain(|p, _| !p.starts_with(&path));
        self.map.insert(path, src);
    }
}

fn record_statement_writes(
    mutation: &mut HashMap<Var, MutationInfo>,
    records: &mut Vec<(Var, FieldPath, MutSource)>,
) {
    // Apply parents first so they invalidate only descendants from older statements.
    records.sort_by(|(va, pa, _), (vb, pb, _)| {
        (va.index(), pa.len(), pa).cmp(&(vb.index(), pb.len(), pb))
    });
    // Distinct indexed paths can resolve to the same enclosing field.
    records.dedup();
    for (var, path, src) in records.iter() {
        mutation
            .entry(*var)
            .or_default()
            .record_write(path.clone(), *src);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_statement_keeps_both_parent_and_child_writes() {
        let var = Var(1, false);
        let src = MutSource {
            call_id: CallId(0),
            param: 1,
        };
        let f = FieldIdx::from_usize(0);
        let g = FieldIdx::from_usize(1);
        let mut writes = vec![(var, vec![f, g], src), (var, vec![f], src)];
        let mut mutation = HashMap::new();
        record_statement_writes(&mut mutation, &mut writes);
        assert!(mutation[&var].get(&[f]).is_some());
        assert!(mutation[&var].get(&[f, g]).is_some());
    }

    #[test]
    fn newer_child_shadows_only_its_own_subtree() {
        let mut info = MutationInfo::default();
        let initial = MutSource {
            call_id: CallId(0),
            param: 0,
        };
        let parent = MutSource {
            call_id: CallId(2),
            param: 1,
        };
        let child = MutSource {
            call_id: CallId(4),
            param: 1,
        };
        let a = FieldIdx::from_usize(0);
        let b = FieldIdx::from_usize(1);
        info.record_write(vec![], initial);
        info.record_write(vec![a], parent);
        info.record_write(vec![a, b], child);
        let sources = |p: &[FieldIdx]| info.effective_sources(p, |_| Some(2));
        assert_eq!(sources(&[a, b]), [child].into_iter().collect());
        assert_eq!(sources(&[a, b, a]), [child].into_iter().collect());
        assert_eq!(sources(&[a, a]), [parent].into_iter().collect());
        assert_eq!(sources(&[b]), [initial].into_iter().collect());
        assert_eq!(sources(&[a]), [parent, child].into_iter().collect());
        assert_eq!(sources(&[]), [initial, parent, child].into_iter().collect());
    }

    #[test]
    fn separate_writes_can_cover_an_entire_aggregate() {
        let mut info = MutationInfo::default();
        let initial = MutSource {
            call_id: CallId(0),
            param: 0,
        };
        let first = MutSource {
            call_id: CallId(2),
            param: 1,
        };
        let last = MutSource {
            call_id: CallId(4),
            param: 1,
        };
        let a = FieldIdx::from_usize(0);
        let b = FieldIdx::from_usize(1);
        info.record_write(vec![], initial);
        info.record_write(vec![a, a], first);
        info.record_write(vec![b], last);
        assert!(info.effective_sources(&[], |_| Some(2)).contains(&initial));
        info.record_write(vec![a, b], last);
        assert_eq!(
            info.effective_sources(&[], |_| Some(2)),
            [first, last].into_iter().collect()
        );
        info.record_write(vec![], last);
        assert_eq!(
            info.effective_sources(&[a], |_| Some(2)),
            [last].into_iter().collect()
        );
    }

    #[test]
    fn sibling_without_ancestor_has_no_source() {
        let mut info = MutationInfo::default();
        info.record_write(
            vec![FieldIdx::from_usize(0)],
            MutSource {
                call_id: CallId(1),
                param: 1,
            },
        );
        assert!(
            info.effective_sources(&[FieldIdx::from_usize(1)], |_| None)
                .is_empty()
        );
    }
}

impl<'tcx, 'a> ContextBuilder<'tcx, 'a> {
    pub(crate) fn effective_sources(&self, var: Var, path: &[FieldIdx]) -> FxHashSet<MutSource> {
        let Some(info) = self.mutation.get(&var) else {
            return FxHashSet::default();
        };
        info.effective_sources(path, |prefix| {
            let mut ty = self.cx.type_of(var);
            for &field in prefix {
                ty = self.field_name_and_ty(ty, field)?.1;
            }
            while let Some(inner) = ty.builtin_deref(true) {
                ty = inner;
            }
            aggregate_field_count(ty)
        })
    }

    /// Contract dependencies are MIR places. Resolve them using the same
    /// field and dereference rules as the API's may-write paths.
    pub(crate) fn resolve_mutation_target(
        &self,
        target: Var,
        projection: &[PlaceElem<'tcx>],
        pending_borrows: usize,
    ) -> Option<(Var, FieldPath)> {
        let steps = projection.iter().map_while(|elem| match elem {
            PlaceElem::Deref => Some(Projection::Deref),
            PlaceElem::Field(field, _) => Some(Projection::Field(*field)),
            _ => None,
        });
        self.resolve_target(target, steps, pending_borrows)
    }

    fn resolve_target(
        &self,
        mut target: Var,
        projection: impl Iterator<Item = Projection>,
        mut pending_borrows: usize,
    ) -> Option<(Var, FieldPath)> {
        let mut path = Vec::new();
        for elem in projection {
            match elem {
                Projection::Deref => {
                    if pending_borrows > 0 {
                        pending_borrows -= 1;
                    } else if let Some(&lender) = self.borrow_parent.get(&target) {
                        target = lender;
                    }
                }
                Projection::Field(field) => path.push(field),
                // The coverage model tracks the enclosing container only.
                Projection::IndexAny | Projection::Downcast(_) => break,
            }
        }
        (pending_borrows == 0).then_some((target, path))
    }

    /// Record the mutations performed by a call statement: the return value
    /// counts as a mutation of `ret_var` (parameter 0), and every place in
    /// the callee's may-write set is mapped back to the caller variable
    /// holding the written memory.
    ///
    /// Returns the records just written, sorted by (var, depth, path), for the
    /// per-call debug comment.
    pub(crate) fn record_call_mutation(
        &mut self,
        call_id: CallId,
        call: &ApiCall<'tcx>,
        ret_var: Var,
    ) -> Vec<(Var, FieldPath, MutSource)> {
        let mut records = Vec::new();
        if !ret_var.is_dummy() {
            let src = MutSource { call_id, param: 0 };
            records.push((ret_var, Vec::new(), src));
        }

        let summary = self
            .write_analysis
            .query_writes(call.fn_did, call.generic_args);
        let mut by_arg = FxHashMap::<usize, Vec<&[Projection]>>::default();
        for write in summary.writes() {
            by_arg
                .entry(write.local.as_usize())
                .or_default()
                .push(&write.projection);
        }
        for (param, mut paths) in by_arg {
            let Some(&target) = param.checked_sub(1).and_then(|i| call.args.get(i)) else {
                continue;
            };
            if target.is_dummy() {
                continue;
            }
            collapse_covered_writes(self.tcx, self.cx.type_of(target), &mut paths);
            for steps in paths {
                if let Some((var, path)) = self.resolve_target(target, steps.iter().copied(), 0) {
                    records.push((var, path, MutSource { call_id, param }));
                }
            }
        }
        record_statement_writes(&mut self.mutation, &mut records);
        records
    }

    /// One-line rendering of freshly recorded mutations, appended as a comment
    /// after each call statement for debugging.
    pub(crate) fn fmt_mutation_records(&self, records: &[(Var, FieldPath, MutSource)]) -> String {
        if records.is_empty() {
            return "mutation: none".to_owned();
        }
        let body = records
            .iter()
            .map(|(var, path, src)| {
                format!(
                    "{} => {}",
                    format!("{}{}", var, self.fmt_path(*var, path)),
                    self.fmt_source(src)
                )
            })
            .join(", ");
        format!("mutation: {body}")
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
                .map(|(path, src)| {
                    format!("{} => {}", self.fmt_path(var, path), self.fmt_source(src))
                })
                .join(", ");
            rap_info!("[mutation-info] {var}: {body}");
        }
    }

    fn fmt_path(&self, var: Var, path: &FieldPath) -> String {
        let mut ty = Some(self.cx.type_of(var));
        let segs: Vec<String> = path
            .iter()
            .map(|field| {
                if let Some(t) = ty {
                    match self.field_name_and_ty(t, *field) {
                        Some((name, fty)) => {
                            ty = Some(fty);
                            return name;
                        }
                        // Unresolvable: render this and all deeper segments
                        // as raw indices.
                        None => ty = None,
                    }
                }
                format!("{}", field.index())
            })
            .collect();

        format!("[{}]", segs.join(", "))
    }

    /// Resolve one field projection to (name, field type). Pointer layers are
    /// peeled first: a stored path may silently cross a Deref (we don't record
    /// derefs), e.g. when the arg wasn't a tracked borrow and the path applies
    /// to its pointee. Tuples have no names, so the index is the name.
    fn field_name_and_ty(&self, ty: Ty<'tcx>, field: FieldIdx) -> Option<(String, Ty<'tcx>)> {
        let mut ty = ty;
        while let Some(inner) = ty.builtin_deref(true) {
            ty = inner;
        }
        match ty.kind() {
            TyKind::Adt(adt, args) if !adt.is_enum() => {
                let fdef = adt.non_enum_variant().fields.get(field)?;
                Some((fdef.name.to_string(), field_ty(self.tcx, fdef, args)))
            }
            TyKind::Tuple(tys) => {
                Some((field.index().to_string(), tys.get(field.index()).copied()?))
            }
            _ => None,
        }
    }

    fn fmt_source(&self, src: &MutSource) -> String {
        let (call, _) = self.call_at(src.call_id);
        let name = self.tcx.def_path_str(call.fn_did);
        match src.param {
            0 => format!("{name}@ret"),
            i => format!("{name}@arg{i}"),
        }
    }
}

/// A single call writing all fields of a pointee supersedes its old root.
fn collapse_covered_writes<'tcx>(
    tcx: TyCtxt<'tcx>,
    arg_ty: Ty<'tcx>,
    paths: &mut Vec<&[Projection]>,
) {
    let Some(pointee) = arg_ty.builtin_deref(true) else {
        return;
    };
    let Some(suffixes) = paths
        .iter()
        .map(|p| p.strip_prefix(&[Projection::Deref]))
        .collect::<Option<Vec<_>>>()
    else {
        return;
    };
    if covers_whole(tcx, pointee, &suffixes) {
        paths.clear();
        paths.push(&[Projection::Deref]);
    }
}

/// Access paths carry field indices only. Recover nested field types from
/// the concrete argument, and never infer full coverage through an index,
/// an enum variant, or another dereference.
fn covers_whole<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, paths: &[&[Projection]]) -> bool {
    if paths.iter().any(|p| p.is_empty()) {
        return true;
    }
    let Some(count) = aggregate_field_count(ty) else {
        return false;
    };
    (0..count).all(|i| {
        let field = FieldIdx::from_usize(i);
        let sub: Vec<_> = paths
            .iter()
            .filter_map(|p| p.strip_prefix(&[Projection::Field(field)]))
            .collect();
        if sub.is_empty() {
            return false;
        }
        let field_ty = match ty.kind() {
            TyKind::Adt(adt, args) => field_ty(tcx, &adt.non_enum_variant().fields[field], args),
            TyKind::Tuple(fields) => fields[i],
            _ => return false,
        };
        covers_whole(tcx, field_ty, &sub)
    })
}

fn aggregate_field_count(ty: Ty<'_>) -> Option<usize> {
    match ty.kind() {
        TyKind::Tuple(ts) => Some(ts.len()),
        TyKind::Adt(adt, _) if adt.is_struct() => Some(adt.non_enum_variant().fields.len()),
        _ => None,
    }
}
