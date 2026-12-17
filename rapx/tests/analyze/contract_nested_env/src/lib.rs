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

pub unsafe fn consume_and_write<T: IntoIterator<Item = bool>>(t: T, t2: T, p: *mut u8) {
    t.into_iter().for_each(|_b| {});
    let q = return_ptr_after(t2.into_iter(), p);
    unsafe { core::ptr::write(q, 0) };
}

// Nested MUTATION queries: analyzing `inner3` queries `inner4`, which queries
// `leaf2` with `<I as Iterator>::Item` in the callee args. Each hop must keep
// the ROOT caller's typing env; deriving the nested env would ICE.
fn leaf2<I: Iterator, X>(_it: I, _x: Option<X>, p: *mut u8) -> *mut u8 {
    p
}

fn inner4<I: Iterator>(it: I, p: *mut u8) -> *mut u8 {
    leaf2::<I, <I as Iterator>::Item>(it, None, p)
}

fn inner3<I: Iterator>(it: I, p: *mut u8) -> *mut u8 {
    inner4::<I>(it, p)
}

pub unsafe fn root2<T: IntoIterator<Item = bool>>(t: T, p: *mut u8) {
    let q = inner3::<<T as IntoIterator>::IntoIter>(t.into_iter(), p);
    unsafe { core::ptr::write(q, 0) };
}

unsafe fn read_first<T: Copy, U>(p: *const T, _unused: *const U) -> T {
    unsafe { core::ptr::read(p) }
}

pub unsafe fn permuted_type_args<A, B: Copy>(p: *const B, unused: *const A) -> B {
    unsafe { read_first::<B, A>(p, unused) }
}

unsafe fn projection_leaf<T: Iterator>(p: *const T::Item) -> T::Item {
    unsafe { core::ptr::read(p) }
}

pub unsafe fn projection_u16<T: Iterator<Item = u16>>(p: *const u16) -> u16 {
    unsafe { projection_leaf::<T>(p) }
}

pub unsafe fn projection_u32<T: Iterator<Item = u32>>(p: *const u32) -> u32 {
    unsafe { projection_leaf::<T>(p) }
}

pub trait ContractDispatch<T> {
    unsafe fn forward(p: *const T, q: *const T) -> *const T;
}

#[derive(Debug)]
pub struct Dispatch;

impl<T: Copy> ContractDispatch<T> for Dispatch {
    unsafe fn forward(p: *const T, q: *const T) -> *const T {
        let _value = unsafe { core::ptr::read(p) };
        q
    }
}

pub unsafe fn concrete_dispatch(p: *const u16, q: *const u16) -> u16 {
    let r = unsafe { <Dispatch as ContractDispatch<u16>>::forward(p, q) };
    unsafe { core::ptr::read(r) }
}

pub unsafe fn unresolved_dispatch<D: ContractDispatch<u16>>(p: *const u16) -> *const u16 {
    unsafe { D::forward(p, p) }
}

fn field_slice<T>(s: (&[T],)) -> &[T] {
    unsafe { core::slice::from_raw_parts(s.0.as_ptr(), s.0.len()) }
}

pub fn nested_slice(s: (&[u16],)) -> &[u16] {
    field_slice(s)
}

pub unsafe fn array_element<T: Copy, const N: usize>(a: &[T; N]) -> T {
    unsafe { core::ptr::read(a as *const [T; N] as *const T) }
}

fn left(n: usize, a: usize, b: usize) -> usize {
    (n + a) * b
}

fn right(n: usize, a: usize, b: usize) -> usize {
    n + a * b
}

pub unsafe fn grouped_length<'a>(
    p: *const u8,
    n: usize,
    a: usize,
    b: usize,
    first: bool,
) -> &'a [u8] {
    let len = if first { left(n, a, b) } else { right(n, a, b) };
    unsafe { core::slice::from_raw_parts(p, len) }
}

pub unsafe fn destructured((p,): (*const u8,), (q,): (*const u8,)) -> (u8, u8) {
    unsafe { (core::ptr::read(p), core::ptr::read(q)) }
}

#[derive(Debug)]
pub struct Nest<T> {
    pub next: T,
}

type Four<T> = Nest<Nest<Nest<Nest<T>>>>;

unsafe fn deep_slice<'a>(p: *const u8, s: Four<Nest<usize>>) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(p, s.next.next.next.next.next) }
}

pub unsafe fn deep_actual<'a>(p: *const u8, s: Four<Four<Nest<usize>>>) -> &'a [u8] {
    unsafe { deep_slice(p, s.next.next.next.next) }
}
