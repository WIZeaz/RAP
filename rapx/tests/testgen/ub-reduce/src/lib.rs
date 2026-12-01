pub fn trigger() {
    let ptr = std::hint::black_box(std::ptr::null::<u8>());
    let _value = unsafe { ptr.read() };
}
