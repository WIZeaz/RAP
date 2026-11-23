pub unsafe fn read_generic<T: Copy>(p: &T) -> T {
    unsafe { core::ptr::read(p) }
}

pub fn write_generic<T>(slot: &mut T, value: T) {
    *slot = value;
}
