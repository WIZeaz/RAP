//! Field-sensitive mutation tracking for generated contexts.
//!
//! For every variable we record, per field path, the most recent mutation
//! source: which API last wrote that memory, and through which argument (or
//! the return value). Facts come from the mutation analysis summaries
//! (`crate::analysis::mutation`): a call `v = f(x)` records `Ret(f)` on the
//! whole of `v`, and every place in `f`'s write summary is mapped back to the
//! caller variable actually holding the written memory.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use itertools::Itertools;
use rustc_abi::FieldIdx;
use rustc_hash::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Place, PlaceElem};
use rustc_middle::ty::{
    GenericArg, GenericArgKind, GenericArgsRef, Region, Ty, TyCtxt, TyKind, fold_regions,
};

use super::ContextBuilder;
use crate::analysis::api_contracts::contract::ApiContracts;
use crate::analysis::testgen::context::{ApiCall, Var};
use crate::analysis::testgen::context_builder::var_state::VarState;
use crate::analysis::testgen::contract_score::paths_overlap;

/// Path from a variable's root to one of its (nested) fields.
/// Empty path = the variable as a whole.
pub type FieldPath = Vec<FieldIdx>;

/// The most recent mutation source of one field path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MutSource<'tcx> {
    /// The variable is the return value of this API (`v = f(..)`).
    Ret(DefId, GenericArgsRef<'tcx>),
    /// The memory was written through the `arg_no`-th argument (1-based).
    Arg(DefId, GenericArgsRef<'tcx>, usize),
}

/// A triggered mutation-use relation `(f, g, i, j)`: `f` wrote its `i`-th
/// parameter (0 = return value) and that memory is `g`'s `j`-th argument
/// (1-based). Generic args are stored region-canonicalized (see
/// [`canonicalize_args`]), so instantiations differing only in lifetimes dedup.
#[derive(Clone, Copy, Debug)]
pub struct MutationUseRelation<'tcx> {
    pub f: DefId,
    pub f_args: GenericArgsRef<'tcx>,
    pub g: DefId,
    pub g_args: GenericArgsRef<'tcx>,
    pub i: usize,
    pub j: usize,
    /// `g`'s contract mentions its `j`-th argument. Not part of the identity:
    /// it is derived from `(g, g_args, j)`.
    pub with_contract: bool,
}

impl<'tcx> MutationUseRelation<'tcx> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        tcx: TyCtxt<'tcx>,
        f: DefId,
        f_args: GenericArgsRef<'tcx>,
        g: DefId,
        g_args: GenericArgsRef<'tcx>,
        i: usize,
        j: usize,
        with_contract: bool,
    ) -> Self {
        Self {
            f,
            f_args: canonicalize_args(tcx, f_args),
            g,
            g_args: canonicalize_args(tcx, g_args),
            i,
            j,
            with_contract,
        }
    }
}

impl PartialEq for MutationUseRelation<'_> {
    fn eq(&self, other: &Self) -> bool {
        (self.f, self.f_args, self.g, self.g_args, self.i, self.j)
            == (
                other.f,
                other.f_args,
                other.g,
                other.g_args,
                other.i,
                other.j,
            )
    }
}

impl Eq for MutationUseRelation<'_> {}

impl Hash for MutationUseRelation<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.f.hash(state);
        self.f_args.hash(state);
        self.g.hash(state);
        self.g_args.hash(state);
        self.i.hash(state);
        self.j.hash(state);
    }
}

/// Collapse every non-`'static` region to `'_`, keeping `'static` distinct.
fn canonicalize_args<'tcx>(tcx: TyCtxt<'tcx>, args: GenericArgsRef<'tcx>) -> GenericArgsRef<'tcx> {
    let canonicalize = |region| canonicalize_region(tcx, region);
    let args: Vec<GenericArg<'tcx>> = args
        .iter()
        .map(|arg| match arg.kind() {
            GenericArgKind::Lifetime(region) => canonicalize(region).into(),
            GenericArgKind::Type(ty) => fold_regions(tcx, ty, |r, _| canonicalize(r)).into(),
            GenericArgKind::Const(_) => arg,
        })
        .collect();
    tcx.mk_args(&args)
}

fn canonicalize_region<'tcx>(tcx: TyCtxt<'tcx>, region: Region<'tcx>) -> Region<'tcx> {
    if region.is_static() {
        region
    } else {
        tcx.lifetimes.re_erased
    }
}

/// Field-sensitive mutation record of one variable.
///
/// Invariant: no recorded path is a prefix of another — a write to a parent
/// path absorbs the records below it (see `record_write`). The reverse does
/// not hold: a write to a child path leaves the parent's record in place, so
/// a parent entry may describe an earlier *whole-field* write whose children
/// were partially overwritten since.
#[derive(Clone, Debug, Default)]
pub struct MutationInfo<'tcx> {
    map: HashMap<FieldPath, MutSource<'tcx>>,
}

impl<'tcx> MutationInfo<'tcx> {
    /// Look up the most recent mutation source of exactly `path`.
    /// Part of the consumer-facing query interface (no in-crate caller yet).
    #[allow(dead_code)]
    pub fn get(&self, path: &[FieldIdx]) -> Option<MutSource<'tcx>> {
        self.map.get(path).copied()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&FieldPath, &MutSource<'tcx>)> {
        self.map.iter()
    }

    pub(crate) fn overlaps(&self, path: &[FieldIdx]) -> bool {
        self.map.keys().any(|mutated| paths_overlap(path, mutated))
    }

    /// Record `src` as the most recent write covering exactly `path`.
    /// Drops every record at or below `path` (the parent write overwrites
    /// the memory they describe).
    fn record_write(&mut self, path: FieldPath, src: MutSource<'tcx>) {
        self.map.retain(|p, _| !p.starts_with(&path));
        self.map.insert(path, src);
    }
}

impl<'tcx, 'a> ContextBuilder<'tcx, 'a> {
    pub fn mutation_of(&self, var: Var) -> Option<&MutationInfo<'tcx>> {
        self.mutation.get(&var)
    }

    /// Map a callee place to the caller variable and field path holding that
    /// memory. Pending borrows are transforms not materialized yet during
    /// candidate scoring; an actual call passes zero.
    pub(crate) fn resolve_mutation_target(
        &self,
        mut target: Var,
        projection: &[PlaceElem<'tcx>],
        mut pending_borrows: usize,
    ) -> Option<(Var, FieldPath)> {
        let mut path = Vec::new();
        for elem in projection {
            match elem {
                PlaceElem::Deref => {
                    if pending_borrows > 0 {
                        pending_borrows -= 1;
                    } else if let Some(lender) = self.lender_of(target) {
                        target = lender;
                    }
                }
                PlaceElem::Field(field, _) => path.push(*field),
                // Index-family projections are already truncated in the
                // summary; anything else stops the field path here.
                _ => break,
            }
        }
        (pending_borrows == 0).then_some((target, path))
    }

    /// Record the mutations performed by a call statement: the return value
    /// counts as a mutation of `ret_var` (source `Ret`), and every place in
    /// the callee's mutation summary is mapped back to the caller variable
    /// holding the written memory.
    ///
    /// Returns the records just written, sorted by (var, path), for the
    /// per-call debug comment.
    pub(crate) fn record_call_mutation(
        &mut self,
        call: &ApiCall<'tcx>,
        ret_var: Var,
    ) -> Vec<(Var, FieldPath, MutSource<'tcx>)> {
        let mut records = Vec::new();
        if !ret_var.is_dummy() {
            let src = MutSource::Ret(call.fn_did, call.generic_args);
            self.record_write(ret_var, Vec::new(), src);
            records.push((ret_var, Vec::new(), src));
        }

        let summary = self
            .mutation_query
            .query_mutations(call.fn_did, call.generic_args);
        // Aggregate literals decompose into per-field facts. If the write
        // set covers every field of the pointee, it is a whole value write:
        // collapse it so it absorbs ancestor records (e.g. a stale `Ret`).
        let writes: Vec<Place<'tcx>> = summary.writes().copied().collect();
        for write in collapse_covered_writes(self.tcx, call, &writes) {
            let arg_no = write.local.as_usize();
            // Local 0 is the return place, covered by the `Ret` record above.
            if arg_no == 0 || arg_no > call.args.len() {
                continue;
            }
            let target = call.args[arg_no - 1];
            if target.is_dummy() {
                continue;
            }
            let Some((target, path)) =
                self.resolve_mutation_target(target, &write.projection[..], 0)
            else {
                continue;
            };
            let src = MutSource::Arg(call.fn_did, call.generic_args, arg_no);
            self.record_write(target, path.clone(), src);
            records.push((target, path, src));
        }
        // `summary.writes` is a hash set; sort for a deterministic comment.
        records.sort_by(|(va, pa, _), (vb, pb, _)| (va.index(), pa).cmp(&(vb.index(), pb)));
        records
    }

    /// Mutation-use relations triggered by inserting `call`: argument `j`
    /// (1-based) carries memory that an earlier call `f` wrote through
    /// parameter `i` (0 = return value). References are followed to their
    /// lender, so `g(&mut x)` counts when an earlier call mutated `x`. The
    /// flag reports whether the callee's contract mentions argument `j`.
    ///
    /// Must be called before `record_call_mutation`, which would otherwise
    /// let the call consume its own writes.
    ///
    /// shortcut: only direct args and borrows are followed, not aliasing
    /// through aggregate fields; upgrade if mutation tracking learns aggregates.
    pub(crate) fn mutation_use_relations(
        &self,
        call: &ApiCall<'tcx>,
        contracts: &ApiContracts<'tcx>,
    ) -> Vec<MutationUseRelation<'tcx>> {
        let contract_args: FxHashSet<usize> = contracts
            .contracts
            .iter()
            .flat_map(|contract| contract.depends())
            .filter_map(|place| place.local.as_usize().checked_sub(1))
            .collect();
        let mut out = Vec::new();
        for (idx, arg) in call.args.iter().copied().enumerate() {
            if arg.is_dummy() {
                continue;
            }
            let j = idx + 1;
            let in_contract = contract_args.contains(&idx);
            for var in self.use_roots(arg) {
                let Some(info) = self.mutation_of(var) else {
                    continue;
                };
                for (_, src) in info.iter() {
                    let (f, f_args, i) = match src {
                        MutSource::Ret(f, args) => (*f, *args, 0),
                        MutSource::Arg(f, args, arg_no) => (*f, *args, *arg_no),
                    };
                    out.push(MutationUseRelation::new(
                        self.tcx,
                        f,
                        f_args,
                        call.fn_did,
                        call.generic_args,
                        i,
                        j,
                        in_contract,
                    ));
                }
            }
        }
        // DefId has no Ord; dedup via set and sort by rendered path for stable
        // logs.
        let mut out: Vec<_> = out
            .into_iter()
            .collect::<FxHashSet<_>>()
            .into_iter()
            .collect();
        out.sort_unstable_by_key(|rel| {
            (
                self.tcx.def_path_str(rel.f),
                self.tcx.def_path_str_with_args(rel.g, rel.g_args),
                rel.i,
                rel.j,
            )
        });
        out
    }

    /// The variable plus every lender it is (transitively) a reference into.
    fn use_roots(&self, var: Var) -> Vec<Var> {
        let mut roots = vec![var];
        let mut cur = var;
        while let Some(lender) = self.lender_of(cur) {
            roots.push(lender);
            cur = lender;
        }
        roots
    }

    /// One-line rendering of freshly recorded mutations, appended as a comment
    /// after each call statement for debugging.
    pub(crate) fn fmt_mutation_records(
        &self,
        records: &[(Var, FieldPath, MutSource<'tcx>)],
    ) -> String {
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

    /// Find the variable borrowed by `borrower`, if `borrower` was produced by
    /// one of our `borrow_var` calls. (`VarState::Borrowed` is stored on the
    /// lender, so this scans the state map; the var count is small.)
    fn lender_of(&self, borrower: Var) -> Option<Var> {
        self.state.iter().find_map(|(var, state)| match state {
            VarState::Borrowed(_, b) if *b == borrower => Some(*var),
            _ => None,
        })
    }

    fn record_write(&mut self, var: Var, path: FieldPath, src: MutSource<'tcx>) {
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
        use rustc_middle::ty::TyKind;
        let mut ty = ty;
        while let Some(inner) = crate::analysis::mutation::summary::peel_ptr(ty) {
            ty = inner;
        }
        match ty.kind() {
            TyKind::Adt(adt, args) if !adt.is_enum() => {
                let fdef = adt.non_enum_variant().fields.get(field)?;
                Some((
                    fdef.name.to_string(),
                    crate::helpers::mir_utils::field_ty(self.tcx, fdef, args),
                ))
            }
            TyKind::Tuple(tys) => {
                Some((field.index().to_string(), tys.get(field.index()).copied()?))
            }
            _ => None,
        }
    }

    fn fmt_source(&self, src: &MutSource<'tcx>) -> String {
        match src {
            MutSource::Ret(did, _) => format!("{}@ret", self.tcx.def_path_str(*did)),
            MutSource::Arg(did, _, arg_no) => {
                format!("{}@arg{}", self.tcx.def_path_str(*did), arg_no)
            }
        }
    }
}

/// Collapse groups of field writes that collectively cover the whole pointee
/// into one write of the deref root (`(*_k)`).
///
/// The mutation summary is field-sensitive: `*s = S { a, b }` yields
/// `(*_1).0` and `(*_1).1`. For this consumer's field-path model that is a
/// whole-value write, and it must absorb records at ancestor paths (a stale
/// `Ret` fact), so reconstruct the root write when coverage is provable.
fn collapse_covered_writes<'tcx>(
    tcx: TyCtxt<'tcx>,
    call: &ApiCall<'tcx>,
    writes: &[Place<'tcx>],
) -> Vec<Place<'tcx>> {
    let sig = call.fn_sig(tcx);
    let inputs = sig.inputs();
    let mut out: Vec<Place<'tcx>> = Vec::new();
    let mut collapsed: FxHashSet<Place<'tcx>> = FxHashSet::default();
    for w in writes {
        let Some(d) = w
            .projection
            .iter()
            .position(|e| matches!(e, PlaceElem::Deref))
        else {
            out.push(*w);
            continue;
        };
        let root = Place {
            local: w.local,
            projection: tcx.mk_place_elems(&w.projection[..=d]),
        };
        if collapsed.contains(&root) {
            continue;
        }
        let Some(pointee) = w
            .local
            .as_usize()
            .checked_sub(1)
            .and_then(|i| inputs.get(i))
            .and_then(|ty| crate::analysis::mutation::summary::peel_ptr(*ty))
        else {
            out.push(*w);
            continue;
        };
        let suffixes: Vec<&[PlaceElem<'tcx>]> = writes
            .iter()
            .filter(|x| {
                x.local == root.local
                    && x.projection.len() >= root.projection.len()
                    && x.projection
                        .iter()
                        .zip(root.projection.iter())
                        .all(|(a, b)| a == b)
            })
            .map(|x| &x.projection[root.projection.len()..])
            .collect();
        if covers_whole(pointee, &suffixes) {
            out.push(root);
            collapsed.insert(root);
        } else {
            out.push(*w);
        }
    }
    out
}

/// Do these projections (relative to a value of type `ty`) collectively write
/// the whole value? Conservative: false whenever this cannot be proven (e.g.
/// generic or non-ADT types, enums, unions).
fn covers_whole<'tcx>(ty: Ty<'tcx>, projections: &[&[PlaceElem<'tcx>]]) -> bool {
    if projections.iter().any(|p| p.is_empty()) {
        return true;
    }
    let field_count = match ty.kind() {
        TyKind::Tuple(ts) => ts.len(),
        TyKind::Adt(adt, _) if !adt.is_union() && !adt.is_enum() => {
            adt.non_enum_variant().fields.len()
        }
        _ => return false,
    };
    (0..field_count).all(|i| {
        let mut sub: Vec<&[PlaceElem<'tcx>]> = Vec::new();
        let mut field_ty: Option<Ty<'tcx>> = None;
        for p in projections {
            if let Some((PlaceElem::Field(f, fty), rest)) = p.split_first() {
                if f.index() == i {
                    sub.push(rest);
                    field_ty = Some(*fty);
                }
            }
        }
        match field_ty {
            Some(fty) => covers_whole(fty, &sub),
            None => false,
        }
    })
}
