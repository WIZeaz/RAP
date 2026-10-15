//! Fixture for `cargo rapx analyze contract`: **mutual recursion**.
//!
//! `a` calls `b`, `b` calls `a` and also reaches a contract leaf
//! (`core::ptr::write`). Before the convergence-comparison fix, querying `a`
//! hung the Kleene iteration: while `b` iterated, `a`'s cache entry stayed at
//! the bare `∅` placeholder (carrying no `recursion` flag), so `b`'s fresh
//! result never acquired the flag that its own cached copy carried — the
//! comparison saw a permanent difference and never converged.
//!
//! Direct recursion (`f -> f`) never exhibited this: the callee reads its own
//! flagged cache entry, so both sides of the comparison agree by round 2.

/// Cycle entry: `a -> b -> a -> ...`
pub unsafe fn a(p: *mut u8) {
    unsafe { b(p) }
}

/// Cycle partner: `b -> a -> ...` plus a direct contract leaf (`ptr::write`).
pub unsafe fn b(p: *mut u8) {
    unsafe { a(p) };
    unsafe { core::ptr::write(p, 0) };
}
