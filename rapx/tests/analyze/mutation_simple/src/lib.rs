//! Fixture for `cargo rapx analyze mutation`.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

pub struct Inner {
    pub x: i32,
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
}

impl S {
    /// Task 2: direct write through &mut self.
    pub fn direct_field_write(&mut self) {
        self.a = 1;
    }

    /// Task 2: by-value param writes are callee-local, not reported.
    pub fn by_value_param(mut x: S) -> S {
        x.a = 1;
        x
    }

    /// Task 2: constructor writes to _0 are not reported.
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
        }
    }

    /// Task 3: reborrow chain.
    pub fn reborrow_chain(&mut self) {
        let q = &mut self.a;
        *q = 1;
    }

    /// Task 3: reassignment kills the old derivation; only b reported.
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
