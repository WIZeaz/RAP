//! Fixture for `cargo rapx analyze contract`.
//!
//! Two public APIs both reach `core::slice::raw::from_raw_parts`:
//! `make_slice` directly, and `make_slice_via_helper` through a private
//! intermediate function (to exercise call-path recording).

pub unsafe fn make_slice<'a>(data: *const u8, len: usize) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(data, len) }
}

pub unsafe fn make_slice_via_helper<'a>(data: *const u8, len: usize) -> &'a [u8] {
    unsafe { slice_helper(data, len) }
}

unsafe fn slice_helper<'a>(data: *const u8, len: usize) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(data, len) }
}
