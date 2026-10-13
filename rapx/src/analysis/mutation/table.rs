//! Hand-written summaries for std interior-mutability types, write
//! primitives, and index accessors (spec §"手工表"). Table entries take
//! precedence over MIR analysis.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

/// A template place: start from parameter `base` (0-indexed), optionally
/// deref once, then follow `fields`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PlaceTemplate {
    pub base: usize,
    pub deref: bool,
    pub fields: &'static [u32],
}

/// Hand-written summary template for one known function.
#[derive(Clone, Debug, Default)]
pub(crate) struct TableEntry {
    pub writes: Vec<PlaceTemplate>,
    pub ret_derives: Vec<PlaceTemplate>,
}

/// Look up a callee in the table. None = analyze its MIR instead.
pub(crate) fn lookup(tcx: TyCtxt<'_>, def_id: DefId) -> Option<TableEntry> {
    let _ = (tcx, def_id);
    None
}
