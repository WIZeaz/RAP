//! Paths are relative to the input state of one MIR body. Dereferences are
//! meaningful in summaries, even when the consumer only displays field names.
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_middle::mir::{Local, Place, PlaceElem};
use std::fmt;

use super::summary::WriteGaps;

pub(super) const MAX_PATH: usize = 12;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Projection {
    Deref,
    Field(FieldIdx),
    Downcast(VariantIdx),
    IndexAny,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AccessPath {
    pub local: Local,
    pub projection: Vec<Projection>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FieldPath {
    pub local: Local,
    pub fields: Vec<FieldIdx>,
}

impl AccessPath {
    pub(super) fn new(local: Local) -> Self {
        Self {
            local,
            projection: vec![],
        }
    }

    pub(super) fn from_place(p: Place<'_>, gaps: &mut WriteGaps) -> Option<Self> {
        let mut path = Self::new(p.local);
        for e in p.projection.iter() {
            path.projection.push(match e {
                PlaceElem::Deref => Projection::Deref,
                PlaceElem::Field(f, _) => Projection::Field(f),
                PlaceElem::Downcast(_, v) => Projection::Downcast(v),
                PlaceElem::Index(_) | PlaceElem::ConstantIndex { .. } => Projection::IndexAny,
                PlaceElem::Subslice { .. } => continue,
                _ => {
                    gaps.unresolved_ref = true;
                    return None;
                }
            });
        }
        Some(path)
    }

    pub(super) fn append(&self, suffix: &[Projection], gaps: &mut WriteGaps) -> Option<Self> {
        if self.projection.len() + suffix.len() > MAX_PATH {
            gaps.truncated = true;
            return None;
        }
        let mut p = self.clone();
        p.projection.extend_from_slice(suffix);
        Some(p)
    }

    pub(super) fn is_input(&self, args: usize) -> bool {
        (1..=args).contains(&self.local.as_usize())
    }

    // Only input *references* can introduce a surviving Deref during resolution.
    pub(super) fn external(&self, args: usize) -> bool {
        self.is_input(args) && self.projection.contains(&Projection::Deref)
    }

    pub fn fields(&self) -> FieldPath {
        FieldPath {
            local: self.local,
            fields: self
                .projection
                .iter()
                .filter_map(|p| match p {
                    Projection::Field(f) => Some(*f),
                    _ => None,
                })
                .collect(),
        }
    }
}

impl fmt::Display for AccessPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for p in self.projection.iter().rev() {
            if *p == Projection::Deref {
                write!(f, "(*")?;
            }
        }
        write!(f, "{:?}", self.local)?;
        for p in &self.projection {
            match p {
                Projection::Deref => write!(f, ")")?,
                Projection::Field(i) => write!(f, ".{}", i.as_usize())?,
                Projection::IndexAny => write!(f, "[*]")?,
                Projection::Downcast(v) => write!(f, "<variant{}>", v.as_usize())?,
            }
        }
        Ok(())
    }
}
