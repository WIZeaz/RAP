//! Analysis inputs only; do not execute raw memory accesses.

pub unsafe fn input_read(p: *const u8) -> u8 {
    unsafe { core::ptr::read(p) }
}

unsafe fn via(p: *const u8) -> u8 {
    unsafe { input_read(p) }
}

pub unsafe fn diamond(p: *const u8, first: bool) -> u8 {
    let _ = unsafe { core::slice::from_raw_parts(p, 1) };
    if first {
        unsafe { input_read(p) }
    } else {
        unsafe { via(p) }
    }
}

unsafe fn prefix(p: *const u8, n: usize) {
    let _ = unsafe { core::slice::from_raw_parts(p, n) };
}

fn opaque(n: usize) -> usize {
    (n > 3) as usize
}

pub unsafe fn hidden_lengths(
    p: *const u8,
    q: *const u8,
    a: usize,
    b: usize,
    c: usize,
    first: bool,
) {
    // Both arms reach the same call site and print `?`; q is an independent control.
    let n = if first { a } else { b };
    unsafe {
        prefix(p, opaque(n));
        prefix(q, opaque(c));
    }
}

// Phase B probes: a value copy is not a copy of the storage address.
pub unsafe fn take_local(x: u32) -> u32 {
    unsafe { core::ptr::read(&raw const x) }
}

pub unsafe fn take_copy(y: u32) -> u32 {
    let x = y;
    unsafe { core::ptr::read(&raw const x) }
}

pub unsafe fn local_with_length(n: usize) {
    let x = 1u8;
    unsafe { prefix(&raw const x, n) }
}

pub unsafe fn copied_pointer(y: *const u8) -> (u8, u8) {
    let x = y;
    unsafe { (input_read(x), input_read(&raw const *x)) }
}

pub unsafe fn write_field(p: *mut (u8, u8), value: u8) -> u8 {
    unsafe {
        (*p).0 = value;
        input_read(&raw const (*p).0)
    }
}

pub unsafe fn maybe_alias(p: *const u8, q: *mut u8, value: u8) -> u8 {
    unsafe {
        *q = value;
        core::ptr::read(p)
    }
}

static mut SLOT: u32 = 0;
static BUF: [u8; 4] = [1, 2, 3, 4];
static WIDE: [u16; 2] = [11, 22];

pub unsafe fn direct_load() -> u32 {
    unsafe { SLOT }
}

pub unsafe fn direct_store(x: u32) {
    unsafe { SLOT = x }
}

pub unsafe fn static_read() -> u32 {
    unsafe { core::ptr::read(&raw const SLOT) }
}

pub unsafe fn static_write(x: u32) {
    unsafe { core::ptr::write(&raw mut SLOT, x) }
}

pub unsafe fn fixed_prefix(n: usize) {
    unsafe { prefix(&raw const BUF as *const u8, n) }
}

pub unsafe fn static_offset(n: usize) {
    unsafe { prefix(&raw const BUF[1], n) }
}

pub unsafe fn wide_read() -> u16 {
    unsafe { core::ptr::read(&raw const WIDE[1]) }
}

pub unsafe fn fixed_number() -> u32 {
    unsafe { core::ptr::read(0x1000usize as *const u32) }
}

pub fn plain_number() -> usize {
    0x1000
}
