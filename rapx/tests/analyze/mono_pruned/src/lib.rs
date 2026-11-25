pub unsafe fn read_generic<T: Copy>(buf: *const u8, hint: &T) -> T {
    unsafe { core::ptr::read(buf) };
    *hint
}

pub fn write_generic<T>(slot: &mut T, value: T) {
    *slot = value;
}
