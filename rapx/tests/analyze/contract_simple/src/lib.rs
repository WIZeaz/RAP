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

fn identity_ptr(x: *mut u8) -> *mut u8 {
    x
}

/// Call-destination overwrite: `p` is overwritten by the call; the contract
/// from `ptr::write(p, 0)` applies to the post-call value and must NOT flow
/// onto the parameter.
pub unsafe fn overwrite_param(mut p: *mut u8) {
    p = identity_ptr(p);
    unsafe { core::ptr::write(p, 0) };
}

pub struct Pair {
    pub a: u8,
    pub b: u8,
}

/// Partial write: the contract on `(*p).a` from ptr::write must not survive
/// backward past `(*p).a = x` (it constrains the overwritten value).
pub unsafe fn partial_write(p: *mut Pair, x: u8) {
    unsafe {
        (*p).a = x;
        core::ptr::write(&raw mut (*p).a, 0);
    }
}

/// Call penetration: `NonNull::as_ptr` is a whitelisted getter; the contracts
/// must flow through the call onto the parameter's field (rendered like
/// `ptr.0`), with no incompleteness flags.
pub unsafe fn bar_nonnull(ptr: std::ptr::NonNull<i32>) -> &'static [i32] {
    unsafe { std::slice::from_raw_parts(ptr.as_ptr(), 3) }
}

/// Call penetration of two whitelisted getters on a reference receiver.
pub unsafe fn bar_vec(v: &Vec<i32>) -> &'static [i32] {
    unsafe { std::slice::from_raw_parts(v.as_ptr(), v.len()) }
}

/// Partial write: contracts on the overwritten field degrade to `?`; the
/// independent len operand survives as a partial contract.
pub unsafe fn internalized_after_field_write(p: *mut Pair, len: usize) {
    unsafe {
        (*p).a = 0;
        core::slice::from_raw_parts(&raw const (*p).a, len);
    }
}

/// Unsupported rvalue: the place holding the result cannot be reduced; it
/// degrades to `?` while the len operand survives.
pub unsafe fn internalized_after_int_arith(q: *const u8, len: usize) {
    let p = (q as usize + 1) as *const u8;
    unsafe {
        core::slice::from_raw_parts(p, len);
    }
}

pub fn pick_ptr(a: *mut u8, b: *mut u8, c: bool) -> *mut u8 {
    if c { a } else { b }
}

pub unsafe fn use_pick(a: *mut u8, b: *mut u8, c: bool) {
    let q = pick_ptr(a, b, c);
    unsafe { core::ptr::write(q, 0) };
}

/// Permuted operands make a whole-contract `instantiate_args` observably
/// wrong: caller `len` is Local(2) and collides with callee arg 2.
pub unsafe fn use_pick_len<'a>(
    a: *mut u8,
    len: usize,
    b: *mut u8,
    c: bool,
) -> &'a [u8] {
    let q = pick_ptr(b, a, c);
    unsafe { core::slice::from_raw_parts(q, len) }
}
