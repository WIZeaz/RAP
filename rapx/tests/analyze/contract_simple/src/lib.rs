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

/// Partial write: ptr::write's address and allocation requirements survive
/// backward past `(*p).a = x`; no old initialized contents are required.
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

fn forward_nonnull(ptr: std::ptr::NonNull<i32>) -> *const i32 {
    ptr.as_ptr()
}

/// Final type-invariant sanitize: return transfer through the local forwarder
/// leaves a `NonNull`-typed place, without an `as_ptr` call in this body.
pub unsafe fn bar_nonnull_forwarded(ptr: std::ptr::NonNull<i32>) -> &'static [i32] {
    let p = forward_nonnull(ptr);
    unsafe { std::slice::from_raw_parts(p, 3) }
}

/// Call penetration of two whitelisted getters on a reference receiver.
pub unsafe fn bar_vec(v: &Vec<i32>) -> &'static [i32] {
    unsafe { std::slice::from_raw_parts(v.as_ptr(), v.len()) }
}

pub struct NonNull<T> {
    ptr: *const T,
}

impl<T> NonNull<T> {
    pub fn as_ptr(&self) -> *const T {
        self.ptr
    }
}

pub unsafe fn local_nonnull<'a>(n: &'a NonNull<u8>) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(n.as_ptr(), 1) }
}

/// Partial write: arbitrary-length initialization degrades to `?`; the
/// independent len operand and precise address/range conditions survive.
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
pub unsafe fn use_pick_len<'a>(a: *mut u8, len: usize, b: *mut u8, c: bool) -> &'a [u8] {
    let q = pick_ptr(b, a, c);
    unsafe { core::slice::from_raw_parts(q, len) }
}

pub struct Node {
    pub val: u8,
    pub ptr: *mut u8,
}

pub fn node_val_ref(n: &mut Node) -> *mut u8 {
    &mut n.val
}

pub unsafe fn use_node_val_ref(n: &mut Node) {
    let p = node_val_ref(n);
    unsafe { core::ptr::write(p, 0) };
}

pub fn node_ptr(n: &mut Node) -> *mut u8 {
    n.ptr
}

pub unsafe fn use_node_ptr(n: &mut Node) {
    let p = node_ptr(n);
    unsafe { core::ptr::write(p, 0) };
}

pub struct PointerPair {
    pub a: *mut u8,
    pub b: u8,
}

pub fn id_pair(s: PointerPair) -> PointerPair {
    s
}

pub unsafe fn use_id_pair(s: PointerPair) {
    let q = id_pair(s);
    unsafe { core::ptr::write(q.a, 0u8) };
}

pub fn inc_len(n: usize) -> usize {
    n + 1
}

pub unsafe fn use_inc<'a>(p: *const u8, n: usize) -> &'a [u8] {
    let m = inc_len(n);
    unsafe { core::slice::from_raw_parts(p, m) }
}

pub struct Wrap<T> {
    pub p: *const T,
}

pub fn wrap_pair<T>(p: *const T) -> Wrap<T> {
    Wrap { p }
}

pub unsafe fn use_wrap<'a, T>(p: *const T, len: usize) -> &'a [T] {
    let w = wrap_pair(p);
    unsafe { core::slice::from_raw_parts(w.p, len) }
}

pub fn offset_len_ptr(q: *const u8) -> *const u8 {
    q.wrapping_add(1)
}

pub unsafe fn use_offset_ptr<'a>(q: *const u8, len: usize) -> &'a [u8] {
    let p = offset_len_ptr(q);
    unsafe { core::slice::from_raw_parts(p, len) }
}

fn identity_const_ptr(p: *const u8) -> *const u8 {
    p
}

/// Once the outer unknown return internalizes the pointer expression, the
/// dependency-only temporary must still transfer through this precise call.
pub unsafe fn use_precise_then_unknown<'a>(q: *const u8, len: usize) -> &'a [u8] {
    let p = identity_const_ptr(q);
    let r = offset_len_ptr(p);
    unsafe { core::slice::from_raw_parts(r, len) }
}

/// Dependency-only temporaries must also survive a second unknown return.
pub unsafe fn use_unknown_then_unknown<'a>(q: *const u8, len: usize) -> &'a [u8] {
    let p = offset_len_ptr(q);
    let r = offset_len_ptr(p);
    unsafe { core::slice::from_raw_parts(r, len) }
}

/// The unsupported-rvalue kill must keep the degraded contract: its other
/// operand is still a caller temp, later resolved by the `inc_len` call.
pub unsafe fn kill_keeps_temp_operand<'a>(p: *const u8, len: usize) -> &'a [u8] {
    let m = inc_len(len);
    let mut p2 = p;
    p2 = (p2 as usize + 8) as *const u8;
    unsafe { core::slice::from_raw_parts(p2, m) }
}

/// Imprecise length relation: only the length operand degrades to `?`.
pub fn opaque_len(n: usize) -> usize {
    (n > 3) as usize
}

pub unsafe fn use_opaque_len<'a>(p: *const u8, n: usize) -> &'a [u8] {
    let m = opaque_len(n);
    unsafe { core::slice::from_raw_parts(p, m) }
}

/// The same destination value fills ptr and len; both occurrences must use
/// the same candidate.
pub unsafe fn use_same_place<'a>(a: *mut u8, b: *mut u8, c: bool) -> &'a [u8] {
    let q = pick_ptr(b, a, c);
    unsafe { core::slice::from_raw_parts(q, q as usize) }
}

/// Unsupported indexed operands still contribute both their supported base
/// prefix and the index local to a degraded contract's dependencies.
pub unsafe fn use_indexed_len<'a>(p: *const u8, data: &[usize; 4], idx: usize) -> &'a [u8] {
    let len = data[idx];
    unsafe { core::slice::from_raw_parts(p, len) }
}

#[allow(improper_ctypes)]
unsafe extern "C" {
    fn opaque_pair(s: Pair) -> usize;
}

/// A whole-aggregate dependency survives a write to one field: the unknown
/// call may still read every untouched field.
pub unsafe fn use_partial_parent<'a>(p: *const u8, mut s: Pair) -> &'a [u8] {
    s.a = 1;
    let len = unsafe { opaque_pair(s) };
    unsafe { core::slice::from_raw_parts(p, len) }
}

pub struct Nest<T> {
    pub next: T,
}

pub struct DeepValue {
    pub value: usize,
}

pub type Deep4 = Nest<Nest<Nest<Nest<DeepValue>>>>;
pub type Deep8 = Nest<Nest<Nest<Nest<Deep4>>>>;

unsafe fn deep_unknown_len<'a>(p: *const u8, d: &Deep4) -> &'a [u8] {
    let len = opaque_len(d.next.next.next.next.value);
    unsafe { core::slice::from_raw_parts(p, len) }
}

/// Dependency-only projection composition hits MAX_PROJ_LEN here. The kind
/// survives on `p`, so the dependency must degrade to the caller-side base
/// rather than being dropped by `filter_map`.
pub unsafe fn use_deep_projection<'a>(p: *const u8, d: &Deep8) -> &'a [u8] {
    unsafe { deep_unknown_len(p, &d.next.next.next.next) }
}

unsafe fn opaque_len_callee<'a>(p: *const u8, n: usize) -> &'a [u8] {
    let len = opaque_len(n);
    unsafe { core::slice::from_raw_parts(p, len) }
}

/// The formal length is dependency-only in the partial callee contract. An
/// indexed actual cannot enter `CNumExpr`, but its base and index must still
/// survive as caller dependencies.
pub unsafe fn use_indexed_actual<'a>(p: *const u8, data: &[usize; 4], idx: usize) -> &'a [u8] {
    unsafe { opaque_len_callee(p, data[idx]) }
}

unsafe fn deep_unknown_len_owned<'a>(p: *const u8, d: Deep4) -> &'a [u8] {
    let len = opaque_len(d.next.next.next.next.value);
    unsafe { core::slice::from_raw_parts(p, len) }
}

/// A by-value field actual stays a projected call operand, so dependency
/// instantiation itself exceeds the projection cap (without a borrow temp).
pub unsafe fn use_deep_actual<'a>(p: *const u8, d: Deep8) -> &'a [u8] {
    unsafe { deep_unknown_len_owned(p, d.next.next.next.next) }
}

pub unsafe fn use_matrix_len<'a>(
    p: *const u8,
    data: &[[usize; 3]; 2],
    i: usize,
    j: usize,
) -> &'a [u8] {
    let len = data[i][j];
    unsafe { core::slice::from_raw_parts(p, len) }
}

pub unsafe fn use_matrix_actual<'a>(
    p: *const u8,
    data: &[[usize; 3]; 2],
    i: usize,
    j: usize,
) -> &'a [u8] {
    unsafe { opaque_len_callee(p, data[i][j]) }
}

pub unsafe fn ref_cast_slice<'a>(r: &'a u8) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(r as *const u8, 1) }
}

pub unsafe fn ref_mut_cast_slice<'a>(r: &'a mut u8) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(r as *mut u8 as *const u8, 1) }
}

pub unsafe fn ref_raw_slice<'a>(r: &'a u8) -> &'a [u8] {
    let p = &raw const *r;
    unsafe { core::slice::from_raw_parts(p, 1) }
}

pub struct HoldsRef<'a> {
    pub f: &'a u8,
}

pub unsafe fn ref_field_slice<'a>(s: &'a HoldsRef<'a>) -> &'a [u8] {
    let p = &raw const *s.f;
    unsafe { core::slice::from_raw_parts(p, 1) }
}

pub unsafe fn ref_cast_len_two<'a>(r: &'a u8) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(r as *const u8, 2) }
}

#[repr(align(64))]
pub struct AlignedZst;

pub unsafe fn ref_align_mismatch<'a>(r: &'a u8) -> &'a [AlignedZst] {
    unsafe { core::slice::from_raw_parts(r as *const u8 as *const AlignedZst, 1) }
}

#[repr(packed)]
pub struct PackedU64 {
    pub f: u64,
}

pub unsafe fn packed_field_addr<'a>(s: &'a PackedU64) -> &'a [u64] {
    let p = &raw const (*s).f;
    unsafe { core::slice::from_raw_parts(p, 1) }
}

#[repr(packed)]
pub struct PackedRef<'a> {
    pub f: &'a u64,
}

pub unsafe fn packed_ref_field_addr<'a>(s: &PackedRef<'a>) -> &'a u64 {
    unsafe { core::ptr::read(&raw const (*s).f) }
}

fn ref_read_generic<T>(r: &T) -> T {
    unsafe { core::ptr::read(r as *const T) }
}

pub fn ref_nested_generic(r: &u8) -> u8 {
    ref_read_generic(r)
}

pub unsafe fn array_ref_slice<'a>(a: &'a [u8; 3]) -> &'a [u8] {
    let p = a as *const [u8; 3] as *const u8;
    unsafe { core::slice::from_raw_parts(p, 2) }
}

pub unsafe fn array_ref_too_long<'a>(a: &'a [u8; 3]) -> &'a [u8] {
    let p = a as *const [u8; 3] as *const u8;
    unsafe { core::slice::from_raw_parts(p, 4) }
}

pub unsafe fn slice_ref_exact<'a>(s: &'a [u8]) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(s.as_ptr(), s.len()) }
}

pub unsafe fn slice_ref_too_long<'a>(s: &'a [u8]) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(s.as_ptr(), s.len() + 1) }
}

pub unsafe fn slice_ref_one<'a>(s: &'a [u8]) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(s.as_ptr(), 1) }
}

/// Dependency-only information crossing `slice::len`: the opaque length
/// degrades to `?`, but its dependency must reduce onto the slice `s`
/// rather than being dropped with the length temp.
pub unsafe fn slice_len_depend<'a>(s: &'a [u8], p: *const u8) -> &'a [u8] {
    let m = opaque_len(s.len());
    unsafe { core::slice::from_raw_parts(p, m) }
}

/// `slice::len` reduction on a NON-reference pointer: only the length
/// expression becomes `len(s)`; the raw pointer's own contracts are not
/// reference-guaranteed and must stay.
pub unsafe fn slice_len_raw_ptr<'a>(s: &'a [u8], p: *const u8) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(p, s.len()) }
}

fn generic_vec_ptr<T>(v: &Vec<T>) -> *const T {
    v.as_ptr()
}

/// A one-parameter wrapper must not leak Vec's allocator parameter from its
/// nested mutation summary into the caller's type frame.
pub unsafe fn use_generic_vec_ptr(v: &Vec<u64>) {
    let p = generic_vec_ptr(v);
    unsafe { core::ptr::read(p) };
}

pub struct ByteString(pub *const u8);

impl AsRef<[u8]> for ByteString {
    fn as_ref(&self) -> &[u8] {
        let p = self.0;
        unsafe { core::slice::from_raw_parts(p, 1) }
    }
}

/// The blanket `AsRef` impl combines a generic MIR receiver with projections
/// instantiated from ByteString; sanitize must use one consistent type frame.
pub fn nested_mut_as_ref(s: &mut &mut ByteString) {
    let _ = <&mut &mut ByteString as AsRef<[u8]>>::as_ref(&s);
}

pub unsafe fn property_copy(out: *mut u32, count: usize, input: *const u32) {
    unsafe { copy_helper(input, out, count) }
}

unsafe fn copy_helper<T>(src: *const T, dst: *mut T, n: usize) {
    unsafe { std::ptr::copy_nonoverlapping(src, dst, n) }
}

pub unsafe fn property_disjoint(data: &mut [u8], indices: [usize; 2]) -> [&mut u8; 2] {
    unsafe { data.get_disjoint_unchecked_mut(indices) }
}

pub unsafe fn property_typed<T: Copy>(src: *const T) -> (T, T) {
    unsafe { (std::ptr::read(src), std::mem::zeroed::<T>()) }
}

pub unsafe fn property_string(len: usize, data: *mut u8, cap: usize) -> String {
    unsafe { string_helper(data, len, cap) }
}

unsafe fn string_helper(ptr: *mut u8, n: usize, cap: usize) -> String {
    unsafe { String::from_raw_parts(ptr, n, cap) }
}

pub unsafe fn property_cstr(bytes: &[u8]) -> &std::ffi::CStr {
    unsafe { cstr_helper(bytes) }
}

unsafe fn cstr_helper(data: &[u8]) -> &std::ffi::CStr {
    unsafe { std::ffi::CStr::from_bytes_with_nul_unchecked(data) }
}

pub unsafe fn property_cstr_ptr(ptr: *const std::ffi::c_char) -> &'static std::ffi::CStr {
    unsafe { std::ffi::CStr::from_ptr(ptr) }
}

pub unsafe fn property_unwrap(value: Option<u8>, result: Result<u8, u16>) -> (u8, u16) {
    unsafe { unwrap_helper(result, value) }
}

unsafe fn unwrap_helper(result: Result<u8, u16>, value: Option<u8>) -> (u8, u16) {
    unsafe { (value.unwrap_unchecked(), result.unwrap_err_unchecked()) }
}
