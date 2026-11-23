//! Fixture for monomorphic contract and mutation analysis.

pub trait Supported: Copy {}

impl Supported for u8 {}

pub unsafe fn read_generic<T: Supported>(p: &T) -> T {
    unsafe { core::ptr::read(p) }
}

pub fn write_generic<T: Supported>(slot: &mut T, value: T) {
    *slot = value;
}
