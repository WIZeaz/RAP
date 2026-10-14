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

pub unsafe fn consume_and_write<T: IntoIterator<Item = bool>>(t: T, p: *mut u8) {
    t.into_iter().for_each(|_b| {});
    unsafe { core::ptr::write(p, 0) };
}

