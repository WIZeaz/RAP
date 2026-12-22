//! Field-sensitive writes to memory reachable from input references.
//!
//! Reuse a [`WriteAnalysis`] across root queries. Pass the function's generic
//! arguments to [`WriteAnalysis::query_writes`], or supply the caller's typing
//! environment with [`WriteAnalysis::query_writes_in`] for a nested instance.
//! [`WriteSummary::writes`] lists the roots of the may-write relation, including
//! mutable pointees inferred from resolved functions without MIR. Query
//! [`WriteSummary::may_write()`] for a specific path, including a descendant
//! of a stored root. [`WriteSummary::written_fields`] projects just the roots.
//! A partial summary still contains useful writes. An empty result does not
//! rule out effects outside this analysis's scope.
mod dataflow;
mod models;
mod path;
mod query;
mod report;
mod summary;
mod types;

pub use path::{AccessPath, FieldPath, Projection};
pub use query::{QueryKey, WriteAnalysis};
pub use report::WriteAnalyzer;
pub use summary::{PathSet, Targets, WriteGaps, WriteSummary};
