//! Mutation summary types and place utilities (spec §"数据类型").

use rustc_hash::FxHashSet;
use rustc_middle::mir::{Place, PlaceElem};
use rustc_middle::ty::TyCtxt;
use serde::Serialize;

/// Cap on projection-chain length after substitution: bounds the place
/// universe so loop-carried derivation cannot diverge.
pub(crate) const MAX_PROJ_LEN: usize = 8;

/// Coverage annotations (NOT an error type): `writes` always holds; flags only
/// record known gaps. Kept as a struct (not Result) because the dataflow join
/// and call-chain propagation are component-wise unions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub(crate) struct Incompleteness {
    pub recursion: bool,
    pub indirect_call: bool,
    pub unknown_callee: bool,
    pub unresolved_place: bool,
    pub unsupported_rvalue: bool,
}

impl Incompleteness {
    pub(crate) fn or_assign(&mut self, other: &Self) {
        self.recursion |= other.recursion;
        self.indirect_call |= other.indirect_call;
        self.unknown_callee |= other.unknown_callee;
        self.unresolved_place |= other.unresolved_place;
        self.unsupported_rvalue |= other.unsupported_rvalue;
    }
}

/// Mutation summary of one function instance (the memoization unit).
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct MutationSummary<'tcx> {
    /// Signature-rooted places that may be written (observable writes only).
    pub writes: FxHashSet<Place<'tcx>>,
    /// Argument-rooted places the return value may point into. ONLY populated
    /// from the hand-written table (interior-mutability accessors); MIR
    /// analysis never produces ret derivations in v1.
    pub ret_derives: FxHashSet<Place<'tcx>>,
    pub flags: Incompleteness,
}

impl MutationSummary<'_> {
    /// No known gaps. Consumers (e.g. a fuzzer) may use this to pick a trust level.
    #[allow(dead_code)]
    pub fn is_complete(&self) -> bool {
        self.flags == Incompleteness::default()
    }
}

/// A write is caller-observable iff it is rooted at a parameter local and its
/// projection goes through at least one Deref (writes to by-value params' own
/// memory are callee-local and never reported).
pub(crate) fn is_observable(place: &Place<'_>, arg_count: usize) -> bool {
    let idx = place.local.as_usize();
    idx >= 1
        && idx <= arg_count
        && place
            .projection
            .iter()
            .any(|e| matches!(e, PlaceElem::Deref))
}

/// Index-family projections are handled by truncation (spec §Index 近似):
/// `(*_1).0[i]` resolves to `(*_1).0`.
pub(crate) fn is_index_elem<'tcx>(e: &PlaceElem<'tcx>) -> bool {
    matches!(
        e,
        PlaceElem::Index(_)
            | PlaceElem::ConstantIndex { .. }
            | PlaceElem::Subslice { .. }
    )
}

/// Append `tail` to `place`'s projection, truncating at the first Index-family
/// element and enforcing MAX_PROJ_LEN. None = chain too long.
pub(crate) fn append_projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    place: &Place<'tcx>,
    tail: &[PlaceElem<'tcx>],
) -> Option<Place<'tcx>> {
    let mut elems: Vec<PlaceElem<'tcx>> = place.projection.to_vec();
    for e in tail {
        if is_index_elem(e) {
            break;
        }
        elems.push(*e);
    }
    if elems.len() > MAX_PROJ_LEN {
        return None;
    }
    Some(Place {
        local: place.local,
        projection: tcx.mk_place_elems(&elems),
    })
}
