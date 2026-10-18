//! Regression fixture: nested generic recursion must normalize types in the
//! ROOT caller's typing env, not the nested callee's own env.
//!
//! `t.into_iter().for_each(..)` recurses into `std::iter::Iterator::for_each`
//! with `Self := <T as IntoIterator>::IntoIter` — an alias over the root
//! function's type parameter `T`. Normalizing that alias inside `for_each`'s
//! own param env (where `T` is not even in scope) used to ICE with
//! "Failed to normalize" in `normalize_erasing_regions`.
//!
//! The crate-level `deny(missing_debug_implementations)` additionally guards
//! that RAPx's injected synthetic items (`SSAstmt`/`ESSAstmt`) never trip
//! user lints: they used to fail this crate with spanless errors.

#![deny(missing_debug_implementations)]

fn return_ptr_after<I>(_it: I, p: *mut u8) -> *mut u8 {
    p
}

pub unsafe fn consume_and_write<T: IntoIterator<Item = bool>>(
    t: T,
    t2: T,
    p: *mut u8,
) {
    t.into_iter().for_each(|_b| {});
    let q = return_ptr_after(t2.into_iter(), p);
    unsafe { core::ptr::write(q, 0) };
}

