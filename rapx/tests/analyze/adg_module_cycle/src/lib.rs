pub mod outer {
    pub use self as alias;

    pub fn target(value: &mut u8) {
        *value = value.wrapping_add(1);
    }
}
