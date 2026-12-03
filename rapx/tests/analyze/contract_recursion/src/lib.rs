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

pub unsafe fn a(p: *mut u8, q: *mut u16, again: bool) {
    unsafe { core::ptr::write(q, 0) };
    if again {
        unsafe { b(p, q, again) };
    }
}

pub unsafe fn b(p: *mut u8, q: *mut u16, again: bool) {
    unsafe { core::ptr::write(p, 0) };
    if again {
        unsafe { a(p, q, again) };
    }
}

#[inline(never)]
fn increment(n: usize) -> usize {
    n + 1
}

pub unsafe fn loop_length<'a>(p: *const u8, mut len: usize, mut rounds: u8) -> &'a [u8] {
    while rounds > 0 {
        len = increment(len);
        rounds -= 1;
    }
    unsafe { core::slice::from_raw_parts(p, len) }
}

macro_rules! depth_chain {
    ($($from:ident => $to:ident),+ $(,)?) => {
        $(unsafe fn $from(p: *mut u8) { unsafe { $to(p) }; })+
    };
}

// The full-report query starts at a_depth_cutoff and truncates before ptr::write.
depth_chain!(
    depth01 => depth02, depth02 => depth03, depth03 => depth04,
    depth04 => depth05, depth05 => depth06, depth06 => depth07,
    depth07 => depth08, depth08 => depth09, depth09 => depth10,
    depth10 => depth11, depth11 => depth12, depth12 => depth13,
    depth13 => depth14, depth14 => depth15, depth15 => depth16,
    depth16 => depth17, depth17 => depth18, depth18 => depth19,
    depth19 => depth20, depth20 => depth21, depth21 => depth22,
    depth22 => depth23, depth23 => depth24, depth24 => depth25,
    depth25 => depth26, depth26 => depth27, depth27 => depth28,
    depth28 => depth29, depth29 => depth30, depth30 => depth31,
);

unsafe fn depth31(p: *mut u8) {
    unsafe { core::ptr::write(p, 0) };
}

pub unsafe fn a_depth_cutoff(p: *mut u8) {
    unsafe { depth01(p) };
}

pub unsafe fn z_depth_shallow(p: *mut u8) {
    unsafe { depth31(p) };
}
