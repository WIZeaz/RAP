pub struct S {
    pub a: i32,
    pub b: i32,
}

pub fn make() -> S {
    S { a: 0, b: 0 }
}

pub fn set_a(s: &mut S) {
    s.a = 1;
}

pub fn set_b(s: &mut S) {
    s.b = 2;
}

pub fn read_a(s: &S) -> i32 {
    s.a
}

pub fn set_whole(s: &mut S) {
    *s = S { a: 9, b: 9 };
}
