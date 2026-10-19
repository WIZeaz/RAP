//! Fixture for `cargo rapx analyze mutation`.
//!
//! `core_intrinsics` is needed by `intrinsic_atomic_store_api` (direct intrinsic
//! call coverage); the crate is always driven by the nightly toolchain.
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::cell::{Cell, RefCell, UnsafeCell};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct Inner {
    pub x: i32,
}

pub struct Pair {
    pub x: i32,
    pub y: i32,
}

pub struct S {
    a: i32,
    b: i32,
    cell: Cell<i32>,
    refcell: RefCell<i32>,
    buf: [i32; 4],
    vec: Vec<i32>,
    rc: Rc<i32>,
    refcell_inner: RefCell<Inner>,
    boxed: Box<i32>,
    u: UnsafeCell<i32>,
}

impl S {
    /// Task 2: direct write through &mut self.
    pub fn direct_field_write(&mut self) {
        self.a = 1;
    }

    /// By-value param writes are callee-local (`mutates:` absent); the
    /// returned value is reported field-wise (`returns: ret.a = 1`).
    pub fn by_value_param(mut x: S) -> S {
        x.a = 1;
        x
    }

    /// Constructor writes to `_0` are ret facts (`returns:`), not parameter
    /// writes (`mutates:`).
    pub fn new() -> S {
        S {
            a: 0,
            b: 0,
            cell: Cell::new(0),
            refcell: RefCell::new(0),
            buf: [0; 4],
            vec: Vec::new(),
            rc: Rc::new(0),
            refcell_inner: RefCell::new(Inner { x: 0 }),
            boxed: Box::new(0),
            u: UnsafeCell::new(0),
        }
    }

    /// Task 3: reborrow chain.
    pub fn reborrow_chain(&mut self) {
        let q = &mut self.a;
        *q = 1;
    }

    /// Task 3: reassignment kills the old derivation; only b reported.
    ///
    /// The first assignment is dead by construction (that is the point of the
    /// test), so silence the otherwise-noisy `unused_assignments` warning.
    #[allow(unused_assignments)]
    pub fn reassign_kills(&mut self) {
        let mut q = &mut self.a;
        q = &mut self.b;
        *q = 1;
    }

    /// Task 3/6: index write on array field truncates to the field.
    pub fn index_write_array(&mut self, i: usize) {
        self.buf[i] = 1;
    }

    /// Task 4: Cell::set via table.
    pub fn cell_set(&self) {
        self.cell.set(1);
    }

    /// Task 4: RefCell::borrow_mut + DerefMut chain via table.
    pub fn refcell_write(&self) {
        *self.refcell.borrow_mut() = 1;
    }

    /// Task 4: Cell::as_ptr ret_derives via table.
    pub fn cell_as_ptr_write(&self) {
        unsafe { *self.cell.as_ptr() = 1 };
    }

    /// Task 4: Rc::make_mut ret_derives via table.
    pub fn rc_make_mut(&mut self) {
        *Rc::make_mut(&mut self.rc) = 1;
    }

    /// Task 4: Vec index via IndexMut trait fallback + write through result.
    pub fn index_write_vec(&mut self, i: usize) {
        self.vec[i] = 1;
    }

    /// Task 4 (fix round): value-chain must land on the wrapped Inner, so the
    /// field write names `self.refcell_inner.x` (not RefCell's `borrow` field).
    pub fn refcell_partial(&self) {
        self.refcell_inner.borrow_mut().x = 1;
    }

    /// Fix round 2: `Cell::get` returns a by-value copy, not a pointer alias.
    /// The copy's storage must not be misattributed to `self.cell` (which would
    /// happen if `Cell::get` were given `UnsafeCell::get`'s ret-derive).
    pub fn cell_get_copy(&self) {
        let mut c = self.cell.get();
        bump(&mut c);
    }

    /// Task 5: callee summary propagation through MIR analysis.
    pub fn via_helper(&mut self) {
        write_field(&mut self.a);
    }

    /// C1: write through `Box` content of a field. MIR lowers the deref to
    /// `load (box.0: Unique<i32>)` + `BoxDerefTransmute` cast.
    pub fn boxed_field_write(&mut self) {
        *self.boxed = 1;
    }

    /// I1: write through `[T]::get_unchecked_mut` (table ret-derive), the
    /// returned pointer targets `*self.buf`.
    pub fn slice_get_unchecked_mut_write(&mut self, i: usize) {
        *unsafe { self.buf.get_unchecked_mut(i) } = 1;
    }

    /// I1: if-let payload write through `[T]::get_mut` (Option container rule).
    pub fn vec_get_mut_iflet(&mut self, i: usize) {
        if let Some(r) = self.vec.get_mut(i) {
            *r = 1;
        }
    }

    /// I1: `Vec::get_unchecked_mut` ret-derives `*arg0` (the Vec itself).
    pub fn vec_get_unchecked_mut_write(&mut self, i: usize) {
        *unsafe { self.vec.get_unchecked_mut(i) } = 1;
    }

    /// I2: private accessor returning `&mut i32` (out of the hand-written
    /// table) — writing through the result must be a flagged miss.
    fn field_ref(&mut self) -> &mut i32 {
        &mut self.b
    }

    /// I2: write through an out-of-table pointer-returning callee.
    pub fn write_via_accessor(&mut self) {
        *self.field_ref() = 1;
    }

    /// Regression: gated `UnsafeCell::get` table branch (ret-derive R_VALUE0).
    pub fn unsafecell_get_write(&self) {
        unsafe { *self.u.get() = 1 };
    }

    /// Relations: field-to-field assignment.
    pub fn set_from(&mut self, src: &Pair) {
        self.a = src.x;
    }

    /// Relations: read-modify-write.
    pub fn inc(&mut self, k: i32) {
        self.a = self.a + k;
    }

    /// Relations: shift is supported.
    pub fn shl(&mut self, k: i32) {
        self.a = self.a << k;
    }

    /// Relations: multi-path candidate union.
    pub fn choose(&mut self, c: bool, src: &Pair) {
        if c {
            self.a = src.x
        } else {
            self.a = src.y
        }
    }

    /// Non-SSA: parameter rebinding must resolve to the new pointee.
    ///
    /// The initial value is dead by construction (that is the point of the
    /// test), so silence the otherwise-noisy `unused_assignments` warning.
    #[allow(unused_assignments)]
    pub fn rebind_param<'a>(&mut self, mut p: &'a mut i32, q: &'a mut i32) {
        p = q;
        *p = 1;
    }

    /// Precise address-of ret value; pointee is implied by AddrOf.
    pub fn field_ptr(&mut self) -> &mut i32 {
        &mut self.a
    }

    /// One path writes, the other leaves the entry value: identity candidate.
    pub fn maybe_write(&mut self, c: bool) {
        if c {
            self.a = 1;
        }
    }

    /// ret facts: aggregate construction.
    pub fn make_pair(&self) -> Pair {
        Pair { x: self.a, y: 0 }
    }

    /// ret + write in one API: reports both `mutates:` and `returns:`.
    pub fn set_and_return(&mut self, v: i32) -> i32 {
        self.a = v;
        v
    }

    /// Fix round 1: address-of must resolve a reborrow chain to a signature
    /// place (`&mut self.a`), not collapse to `Depend([])`.
    pub fn field_ptr_after_write(&mut self) -> &mut i32 {
        self.a = 0;
        &mut self.a
    }

    /// Task 5: raw pointer address-of ret value; MIR uses `Rvalue::RawPtr`.
    pub fn raw_field_ptr(&mut self) -> *mut i32 {
        &mut self.a
    }

    /// Relations: a wrapper returning a guard inherits the callee's
    /// `ret_derives`; `*ret` (the guard's Deref target) reaches `self.refcell`.
    pub fn borrow_guard(&self) -> std::cell::RefMut<'_, i32> {
        self.refcell.borrow_mut()
    }

    /// Relations: writing through the wrapper's guard lands on `self.refcell`.
    pub fn write_via_guard(&self) {
        *self.borrow_guard() = 1;
    }

    /// Relations: nested binary operands keep precedence parentheses.
    pub fn nested_arith(&mut self) {
        self.a = (self.a + 1) * 2;
    }
}

/// Task 5: unsupported unary op -> `Depend` of the operand.
pub fn not_api(p: &mut u32, q: &u32) {
    *p = !*q;
}

/// Task 5: loop-carried expression -> widened -> `Depend`.
pub fn loop_accum(p: &mut u32, k: u32) {
    for _ in 0..k {
        *p = *p + 1;
    }
}

extern "C" {
    fn opaque(x: u32) -> u32;
}

/// Task 5: unknown callee return -> `Depend` with argument deps.
pub unsafe fn unknown_ret(p: &mut u32, q: u32) {
    unsafe { *p = opaque(q) };
}

/// Task 5: indirect call destination -> `Depend` and flag.
pub fn indirect_ret(p: &mut u32, f: fn(u32) -> u32, q: u32) {
    *p = f(q);
}

/// Fix round 1 (Critical 1): assigning a pointer copies the pointer value,
/// never its pointee.
pub unsafe fn store_ptr_after_write(out: &mut *mut i32, p: *mut i32) {
    unsafe { *p = 7 };
    *out = p;
}

/// Fix round 1 (Critical 1): returning a raw pointer after a pointee write
/// must not fabricate a `(*ret)` fact.
pub unsafe fn raw_id_after_write(p: *mut i32) -> *mut i32 {
    unsafe { *p = 7 };
    p
}

/// Fix round 1 (Critical 3): aggregate-return fields cross a call and a
/// pointer store field-wise.
pub fn make_pair_args(a: i32, b: i32) -> Pair {
    Pair { x: a, y: b }
}

pub fn store_pair(out: &mut Pair, a: i32, b: i32) {
    let p = make_pair_args(a, b);
    *out = p;
}

/// Whole-ret fact.
pub fn identity(x: u32) -> u32 {
    x
}

fn write_field(p: &mut i32) {
    *p = 1;
}

/// Writes through a `&mut i32` local (used to probe false aliasing).
fn bump(p: &mut i32) {
    *p = 1;
}

/// Task 2: whole-pointee write through a raw pointer param.
pub unsafe fn raw_ptr_write(p: *mut i32) {
    unsafe { *p = 1 };
}

/// Task 6: whole-pointee write absorbs the field write in display (`*p`, not `*p.x`).
pub unsafe fn whole_and_field(p: *mut Inner) {
    unsafe {
        (*p).x = 1;
        *p = Inner { x: 0 };
    }
}

/// Task 3: copy of a raw-pointer param.
pub unsafe fn ptr_param_copy(p: *mut i32) {
    let q = p;
    unsafe { *q = 1 };
}

/// Task 5: direct recursion must terminate and still report the write.
pub fn recursive(n: &mut i32, depth: usize) {
    if depth > 0 {
        *n = depth as i32;
        recursive(n, depth - 1);
    }
}

/// Task 5: monomorphization-divergent recursion hits the depth cap.
pub fn divergent<T>(x: &mut T, depth: usize) {
    if depth > 0 {
        let mut v: Vec<T> = Vec::new();
        divergent(&mut v, depth - 1);
        let _ = &mut *x;
    }
}

/// Task 5: indirect call (function pointer) -> flag only.
pub fn indirect_call_api(p: &mut i32, f: fn(&mut i32)) {
    f(p);
}

extern "C" {
    fn ffi_write(p: *mut i32);
}

/// Task 5: no-MIR, no-table callee -> unknown_callee flag only.
pub unsafe fn unknown_callee_api(p: *mut i32) {
    unsafe { ffi_write(p) };
}

/// Fix round 1: mutual recursion (2-cycle) must terminate under Kleene
/// iteration; both functions report the write and the recursion flag.
pub fn m_a(x: &mut i32) {
    m_b(x)
}

pub fn m_b(x: &mut i32) {
    m_a(x);
    *x = 1;
}

/// C1: write through `Box` content of a `&mut Box<i32>` param (`**b = 1`).
pub fn box_content_write(b: &mut Box<i32>) {
    **b = 1;
}

/// C2: `AtomicUsize::store` via the hand-written table (writes `*a`).
pub fn atomic_store_api(a: &AtomicUsize) {
    a.store(1, Ordering::Relaxed);
}

/// C2: `AtomicUsize::swap` via the hand-written table (writes `*a`).
pub fn atomic_swap_api(a: &AtomicUsize) {
    a.swap(2, Ordering::Relaxed);
}

/// C2: atomic swap with a variable argument; the stored value depends on it.
pub fn atomic_swap_var(a: &AtomicUsize, v: usize) {
    a.swap(v, Ordering::Relaxed);
}

/// C2: direct intrinsic call (not covered by the table, intrinsics' MIR is an
/// effect-free stub) — must be reported with `unknown_callee`, no writes.
pub fn intrinsic_atomic_store_api(p: *mut i32) {
    unsafe {
        std::intrinsics::atomic_store::<i32, { std::intrinsics::AtomicOrdering::Relaxed }, false>(
            p, 1,
        )
    };
}

/// Table row: raw slice constructors. The returned reference points into
/// `*ptr`; both the data pointer and the length influence the result.
pub fn from_raw_parts_api<'a>(ptr: *const u8, len: usize) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(ptr, len) }
}

pub fn from_raw_parts_mut_api<'a>(ptr: *mut u8, len: usize) -> &'a mut [u8] {
    unsafe { std::slice::from_raw_parts_mut(ptr, len) }
}

/// Pointer-wrapper transmute (`NonNull<T>` -> `*const T`) is
/// address-preserving and must stay a precise value relation.
pub fn nn_as_ptr(n: std::ptr::NonNull<u32>) -> *const u32 {
    n.as_ptr()
}

/// `Vec::as_ptr` unwraps `Unique`/`NonNull` through pointer transmutes.
pub fn vec_as_ptr(v: &Vec<u32>) -> *const u32 {
    v.as_ptr()
}

/// Control: `Vec::len` has no transmute and was already precise.
pub fn vec_len(v: &Vec<u32>) -> usize {
    v.len()
}
