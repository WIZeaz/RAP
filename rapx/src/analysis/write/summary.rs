use crate::compat::FxHashMap;
use serde::Serialize;
use std::collections::BTreeSet;

use super::{AccessPath, FieldPath, Projection};

pub type PathSet = BTreeSet<AccessPath>;
pub(super) type RefMap = FxHashMap<AccessPath, Targets>;
const MAX_TARGETS: usize = 16;

/// Independent coverage flags, combined with logical OR at joins and calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct WriteGaps {
    pub unknown_callee: bool,
    pub indirect_call: bool,
    pub raw_pointer: bool,
    pub interior_mutability: bool,
    pub unresolved_ref: bool,
    pub cross_call_rebinding: bool,
    pub truncated: bool,
}

impl WriteGaps {
    pub fn merge(&mut self, rhs: Self) -> bool {
        let old = *self;
        self.unknown_callee |= rhs.unknown_callee;
        self.indirect_call |= rhs.indirect_call;
        self.raw_pointer |= rhs.raw_pointer;
        self.interior_mutability |= rhs.interior_mutability;
        self.unresolved_ref |= rhs.unresolved_ref;
        self.cross_call_rebinding |= rhs.cross_call_rebinding;
        self.truncated |= rhs.truncated;
        *self != old
    }
}

/// Unknown can coexist with known targets after joining branches.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Targets {
    pub known: PathSet,
    pub unknown: bool,
}

impl Targets {
    pub(super) fn one(path: AccessPath) -> Self {
        Self {
            known: PathSet::from([path]),
            unknown: false,
        }
    }

    pub(super) fn unknown() -> Self {
        Self {
            known: PathSet::new(),
            unknown: true,
        }
    }

    pub(super) fn merge(&mut self, rhs: &Self, gaps: &mut WriteGaps) {
        self.unknown |= rhs.unknown;
        self.known.extend(rhs.known.iter().cloned());
        // Keep a deterministic subset regardless of predecessor order.
        while self.known.len() > MAX_TARGETS {
            self.known.pop_last();
            self.unknown = true;
            gaps.truncated = true;
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WriteSummary {
    /// Explicit roots from MIR stores, modeled calls and signatures without MIR.
    /// Descendants are queried lazily via `may_write(path)`.
    pub may_write: PathSet,
    /// The return slot (possibly a field of _0) maps to input pointees.
    pub ret_refs: FxHashMap<AccessPath, Targets>,
    pub gaps: WriteGaps,
}

impl WriteSummary {
    /// Test a full path relative to the function's inputs. A store to an
    /// aggregate covers its fields, variants and elements, but replacing a
    /// reference does not write through it. Check only prefixes after the
    /// last dereference, retaining explicit child writes in the stored set.
    pub fn may_write(&self, path: &AccessPath) -> bool {
        let mut prefix = path.clone();
        loop {
            if self.may_write.contains(&prefix) {
                return true;
            }
            match prefix.projection.pop() {
                Some(Projection::Deref) | None => return false,
                _ => {}
            }
        }
    }

    /// Stored roots, including writes on paths that never return.
    pub fn writes(&self) -> impl Iterator<Item = &AccessPath> {
        self.may_write.iter()
    }

    /// Field chains only. An empty chain may also denote an indexed element.
    pub fn written_fields(&self) -> BTreeSet<FieldPath> {
        self.writes().map(AccessPath::fields).collect()
    }

    pub fn is_partial(&self) -> bool {
        self.gaps != WriteGaps::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Projection::*;
    use rustc_abi::{FieldIdx, VariantIdx};
    use rustc_middle::mir::Local;

    #[test]
    fn lazy_coverage_respects_projection_and_deref_boundaries() {
        let x = Field(FieldIdx::ZERO);
        let y = Field(FieldIdx::from_usize(1));
        let variant = Downcast(VariantIdx::ZERO);
        let path = |arg, p: &[Projection]| AccessPath {
            local: Local::from_usize(arg),
            projection: p.to_vec(),
        };
        let root = path(1, &[Deref, x]);
        let mut summary = WriteSummary::default();
        summary.may_write.insert(root.clone());
        assert!(summary.may_write(&root));
        assert!(summary.may_write(&path(1, &[Deref, x, IndexAny, variant, y])));
        assert!(!summary.may_write(&path(1, &[Deref])));
        assert!(!summary.may_write(&path(1, &[Deref, y])));
        assert!(!summary.may_write(&path(2, &[Deref, x])));
        assert!(!summary.may_write(&path(1, &[Deref, x, Deref, y])));
        assert_eq!(summary.writes().count(), 1);
        summary.may_write.insert(path(1, &[Deref, x, Deref]));
        assert!(summary.may_write(&path(1, &[Deref, x, Deref, y])));
    }
}
