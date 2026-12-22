// Private fields force generated programs to call make() before borrowing an S.
pub struct S {
    a: u8,
    b: u8,
}

pub fn make() -> S {
    S { a: 0, b: 0 }
}

pub fn set_a(s: &mut S) {
    s.a = 1;
}

pub fn need_a(s: &S) {
    let _ = unsafe { core::ptr::read(&raw const s.a) };
}

pub unsafe fn need_both(s: &S) {
    let _ = unsafe { core::ptr::read(&raw const s.a) };
    let _ = unsafe { core::ptr::read(&raw const s.b) };
}

pub unsafe fn need_whole(s: S) {
    let _ = unsafe { core::ptr::read(&raw const s) };
}

pub unsafe fn need_second_a(_first: &S, second: &S) {
    let _ = unsafe { core::ptr::read(&raw const second.a) };
}
