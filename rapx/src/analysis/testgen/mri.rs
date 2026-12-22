//! Identity of a mutate-require interaction across generated programs.

use crate::analysis::api_contracts::contract::Contract;
use rustc_hash::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgKind, GenericArgsRef, Region, TyCtxt, fold_regions};

/// Index of a Call statement in one Context, including intervening non-call statements.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) struct CallId(pub usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) struct ApiKey<'tcx> {
    pub def_id: DefId,
    pub generic_args: GenericArgsRef<'tcx>,
}

impl<'tcx> ApiKey<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, def_id: DefId, args: GenericArgsRef<'tcx>) -> Self {
        // Keep 'static distinct while ignoring other lifetime differences.
        let canonicalize = |r: Region<'tcx>| {
            if r.is_static() {
                r
            } else {
                tcx.lifetimes.re_erased
            }
        };
        let args: Vec<_> = args
            .iter()
            .map(|arg| match arg.kind() {
                GenericArgKind::Lifetime(r) => canonicalize(r).into(),
                GenericArgKind::Type(ty) => fold_regions(tcx, ty, |r, _| canonicalize(r)).into(),
                GenericArgKind::Const(_) => arg,
            })
            .collect();
        Self {
            def_id,
            generic_args: tcx.mk_args(&args),
        }
    }
}

/// Inputs start at 1. Only the producer can supply its return value (i = 0).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct ParamPair {
    pub i: usize,
    pub j: usize,
}

/// Nonempty set of all shared-root pairs, including pairs unrelated to a contract.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct DataRelation(Vec<ParamPair>);

impl DataRelation {
    pub fn new(mut pairs: Vec<ParamPair>) -> Option<Self> {
        if pairs.is_empty() {
            return None;
        }
        pairs.sort_unstable();
        pairs.dedup();
        Some(Self(pairs))
    }

    pub fn iter(&self) -> impl Iterator<Item = ParamPair> + '_ {
        self.0.iter().copied()
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct ApiInteraction<'tcx> {
    pub f: ApiKey<'tcx>,
    pub g: ApiKey<'tcx>,
    pub relation: DataRelation,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct Mri<'tcx> {
    pub interaction: ApiInteraction<'tcx>,
    pub contract: Contract<'tcx>,
}

pub(crate) type MriSet<'tcx> = FxHashSet<Mri<'tcx>>;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_shared_roots_means_no_relation() {
        assert_eq!(DataRelation::new(vec![]), None);
    }

    #[test]
    fn relation_is_a_set_but_retains_each_parameter_pair() {
        let a = ParamPair { i: 1, j: 1 };
        let b = ParamPair { i: 2, j: 2 };
        let relation = DataRelation::new(vec![b, a, a]);
        assert_eq!(relation, DataRelation::new(vec![a, b]));
        assert_ne!(relation, DataRelation::new(vec![a]));
        assert!(relation.unwrap().iter().eq([a, b]));
    }
}
