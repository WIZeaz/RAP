//! Fixture for monomorphic contract and mutation analysis.

pub trait Supported: Copy {}

impl Supported for u8 {}

pub unsafe fn read_generic<T: Supported>(buf: *const u8, hint: &T) -> T {
    unsafe { core::ptr::read(buf) };
    *hint
}

pub fn write_generic<T: Supported>(slot: &mut T, value: T) {
    *slot = value;
}
