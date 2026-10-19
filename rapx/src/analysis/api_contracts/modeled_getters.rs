//! Whitelisted std getters treated as *modeled*: contract analysis assumes
//! they have no preconditions and must not dive into their MIR (internal calls
//! would only pollute incompleteness flags).
//!
//! Their value relations are no longer read from a hand-written expression
//! table: call-result transfer queries mutation analysis, whose summaries are
//! precise for these forwarders (including pointer-wrapper transmutes).

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use crate::helpers::mir_utils::is_std_crate_def_id;

/// Whitelisted (type-name fragment, method name) getter pairs. Matched
/// against `def_path_str` loosely (contains + ends_with) because the rendered
/// path varies with generics (`std::vec::Vec::<T, A>::len`).
const MODELED: &[(&str, &str)] = &[
    ("NonNull", "as_ptr"),
    ("Vec", "as_ptr"),
    ("Vec", "len"),
];

/// Is `def_id` one of the modeled getters?
pub(crate) fn is_modeled_getter<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> bool {
    if !is_std_crate_def_id(tcx, def_id) {
        return false;
    }
    let path = tcx.def_path_str(def_id);
    MODELED
        .iter()
        .any(|(ty_name, method)| path.contains(ty_name) && path.ends_with(method))
}
