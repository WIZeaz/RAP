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

pub struct Outer<T> {
    pub pair: T,
    pub cells: [S; 2],
}

pub fn make_outer() -> Outer<S> {
    Outer {
        pair: make(),
        cells: [make(), make()],
    }
}

pub fn set_nested(_: &S, out: &mut Outer<S>) {
    set_b(&mut out.pair);
}

pub fn set_elements(out: &mut Outer<S>) {
    set_a(&mut out.cells[0]);
    set_b(&mut out.cells[1]);
}

pub fn set_parts(out: &mut Outer<S>) {
    set_a(&mut out.pair);
    set_b(&mut out.pair);
    out.cells = [make(), make()];
}
