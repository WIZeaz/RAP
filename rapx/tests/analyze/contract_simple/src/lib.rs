//! Fixture for `cargo rapx analyze contract`.
//!
//! Two public APIs both reach `core::slice::raw::from_raw_parts`:
//! `make_slice` directly, and `make_slice_via_helper` through a private
//! intermediate function (to exercise call-path recording).
//!
//! Additional APIs exercise copy-chain reduction, constant arguments,
//! recursion termination, and generic identity substitution.

pub unsafe fn make_slice<'a>(data: *const u8, len: usize) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(data, len) }
}

pub unsafe fn make_slice_via_helper<'a>(data: *const u8, len: usize) -> &'a [u8] {
    unsafe { slice_helper(data, len) }
}

unsafe fn slice_helper<'a>(data: *const u8, len: usize) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(data, len) }
}

/// Copy-chain reduction: the contract must reduce through `let q = p`
/// back to the parameter.
pub unsafe fn write_via_copy(p: *mut u8, v: u8) {
    let q = p;
    unsafe { core::ptr::write(q, v) }
}

/// Constant actual argument: the length must be kept as a constant.
pub unsafe fn slice_const_len(data: *const u8) -> &'static [u8] {
    unsafe { core::slice::from_raw_parts(data, 8) }
}

/// Direct recursion: Kleene iteration must terminate and still surface the
/// leaf's contracts on the parameters.
pub unsafe fn rec_slice(data: *const u8, len: usize) -> &'static [u8] {
    if len == 0 {
        unsafe { core::slice::from_raw_parts(data, len) }
    } else {
        unsafe { rec_slice(data, len - 1) }
    }
}

/// Generic API: type arguments in contracts stay in terms of `T`
/// (identity substs at the entry).
pub unsafe fn read_generic<T: Copy>(p: *const T) -> T {
    unsafe { core::ptr::read(p) }
}
