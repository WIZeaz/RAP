//! Regression inputs for the independent write analysis.
#![allow(unused_assignments)]
pub struct Pair {
    pub x: i32,
    pub y: i32,
}
pub struct Outer {
    pub pair: Pair,
    pub buf: Vec<Pair>,
}
pub struct Wrapper<'a> {
    pub slot: &'a mut Pair,
    pub count: usize,
}

fn set(p: &mut i32) {
    *p = 1;
}
pub fn get(p: &mut Pair) -> &mut i32 {
    &mut p.x
}
pub fn nested(s: &mut Outer) {
    set(get(&mut s.pair));
}
pub fn parent(s: &mut Pair, v: Pair) {
    *s = v;
    s.x = 1;
}
pub fn branches(s: &mut Pair, c: bool) {
    if c {
        s.x = 1
    } else {
        s.y = 1
    }
}
pub fn restored(s: &mut Pair) {
    let old = s.x;
    s.x = 1;
    s.x = old;
}
pub fn owned(mut s: Pair) {
    set(&mut s.x);
}
pub fn owned_vec(mut v: Vec<Pair>) {
    v[0].x = 1;
}
pub fn wrapper(mut w: Wrapper<'_>) {
    w.count = 1;
    w.slot.x = 2;
}
pub fn via_wrapper(s: &mut Outer) {
    wrapper(Wrapper {
        slot: &mut s.pair,
        count: 0,
    });
}
pub fn rebind<'a>(w: &mut Wrapper<'a>, q: &'a mut Pair) {
    w.slot = q;
    w.slot.x = 1;
}
pub fn maybe_rebind<'a>(w: &mut Wrapper<'a>, q: &'a mut Pair, c: bool) {
    if c {
        w.slot = q;
    }
    w.slot.x = 1;
}
pub fn double<'a>(p: &mut &'a mut Pair, q: &'a mut Pair) {
    *p = q;
    (**p).x = 1;
}
pub fn double_whole(p: &mut &mut Pair, v: Pair) {
    **p = v;
}
pub fn unknown_slot(w: &mut Wrapper<'_>, f: fn(&mut Wrapper<'_>)) {
    f(w);
    w.slot.x = 1;
}
fn redirect<'a>(w: &mut Wrapper<'a>, q: &'a mut Pair) {
    w.slot = q;
}
pub fn after_redirect<'a>(w: &mut Wrapper<'a>, q: &'a mut Pair) {
    redirect(w, q);
    w.slot.y = 5;
}
pub fn choose(s: &mut Pair, c: bool) {
    let r = if c { &mut s.x } else { &mut s.y };
    *r = 1;
}
pub fn last(s: &mut Pair) {
    let mut r = &mut s.x;
    r = &mut s.y;
    *r = 1;
}
pub fn looped(s: &mut Pair, mut n: u32) {
    let mut r = &mut s.x;
    while n > 0 {
        r = &mut s.y;
        n -= 1;
    }
    *r = 2;
}

// Use while loops to exercise MIR back edges independently of iterator models.
pub fn nested_loop_fields(s: &mut Outer, mut rows: u32, cols: u32) {
    while rows > 0 {
        s.pair.x = 1;
        let mut left = cols;
        while left > 0 {
            s.pair.y = 2;
            left -= 1;
        }
        rows -= 1;
    }
}

pub fn nested_loop_inner_rebind(s: &mut Pair, mut rows: u32, cols: u32) {
    let mut r = &mut s.x;
    while rows > 0 {
        let mut left = cols;
        while left > 0 {
            r = &mut s.y;
            left -= 1;
        }
        // The inner loop can run zero times, preserving the original binding.
        *r = 1;
        rows -= 1;
    }
}

pub fn nested_loop_outer_rebind(s: &mut Pair, mut rows: u32, cols: u32) {
    let mut r = &mut s.x;
    while rows > 0 {
        let mut left = cols;
        while left > 0 {
            *r = 1;
            left -= 1;
        }
        r = &mut s.y;
        rows -= 1;
    }
}

pub fn nested_loop_rotate(s: &mut Pair, other: &mut Pair, mut rows: u32, cols: u32) {
    let (mut a, mut b, mut c) = (&mut s.x, &mut s.y, &mut other.x);
    while rows > 0 {
        let mut left = cols;
        while left > 0 {
            // other.x reaches this store only after two outer back edges.
            *a = 1;
            left -= 1;
        }
        (a, b, c) = (b, c, a);
        rows -= 1;
    }
}

pub fn nested_loop_exits(s: &mut Pair, other: &mut Pair, mut rows: u32, cols: u32) {
    let mut r = &mut s.x;
    'outer: while rows > 0 {
        rows -= 1;
        let mut left = cols;
        while left > 0 {
            left -= 1;
            if left == 0 {
                r = &mut s.y;
                break 'outer;
            }
            if left == 1 {
                r = &mut other.y;
                continue 'outer;
            }
        }
    }
    *r = 1;
}

pub fn nested_loop_call(s: &mut Outer, mut rows: u32, cols: u32) {
    while rows > 0 {
        let mut left = cols;
        while left > 0 {
            set(get(&mut s.pair));
            left -= 1;
        }
        rows -= 1;
    }
}

pub fn nested_loop_vec(grid: &mut Vec<Vec<Pair>>) {
    let mut i = 0;
    while i < grid.len() {
        let mut j = 0;
        while j < grid[i].len() {
            grid[i][j].y = 1;
            j += 1;
        }
        i += 1;
    }
}

pub fn nested_loop_local(s: &mut Pair, mut rows: u32, cols: u32) {
    let mut local = Pair { x: 0, y: 0 };
    while rows > 0 {
        let mut r = &mut s.x;
        let mut left = cols;
        while left > 0 {
            let value = *r;
            r = &mut local.y;
            *r = value;
            left -= 1;
        }
        rows -= 1;
    }
}

pub fn vec_write(s: &mut Outer, i: usize) {
    s.buf[i].x = 42;
}
pub fn vec_borrow(s: &mut Outer) {
    let _r = &mut s.buf[1];
}
pub fn vec_get(s: &mut Outer, i: usize) {
    if let Some(p) = s.buf.get_mut(i) {
        p.y = 2;
    }
}
pub fn vec_slice(s: &mut Outer) {
    slice(&mut s.buf);
}
pub fn as_mut_slice(s: &mut Outer) {
    s.buf.as_mut_slice()[1].x = 1;
}
pub fn array_slice(s: &mut [Pair; 4]) {
    slice(s);
}
pub fn slice(s: &mut [Pair]) {
    s[0].x = 1;
}
pub fn subslice(s: &mut [Pair]) {
    s[1..][0].x = 1;
}
pub fn slice_pattern(s: &mut [Pair]) {
    if let [a, tail @ ..] = s {
        a.x = 1;
        tail[0].y = 1;
    }
}
pub fn returned_pair(s: &mut Pair) -> (&mut i32, &mut i32) {
    (&mut s.x, &mut s.y)
}
pub fn projected_return(s: &mut Pair) {
    *returned_pair(s).1 = 1;
}
pub fn array_refs(a: &mut i32, b: &mut i32, i: usize) {
    let arr = [a, b];
    *arr[i] = 1;
}
pub fn replace_array<'a>(w: &mut [&'a mut Pair; 2], a: &'a mut Pair, b: &'a mut Pair, i: usize) {
    *w = [a, b];
    w[i].x = 1;
}
pub fn replace_element<'a>(w: &mut [&'a mut Pair; 2], a: &'a mut Pair, i: usize) {
    w[0] = a;
    w[i].x = 1;
}
pub fn known_unknown(p: &mut Pair, f: fn(&mut i32)) {
    p.x = 1;
    f(&mut p.y);
}
pub fn cell(p: &mut Pair, c: &std::cell::Cell<i32>) {
    p.x = 1;
    c.set(3);
}
pub fn atomic(a: &std::sync::atomic::AtomicUsize) {
    a.store(1, std::sync::atomic::Ordering::Relaxed);
}
pub fn lock(m: &std::sync::Mutex<i32>) {
    *m.lock().unwrap() = 1;
}
pub unsafe fn raw(p: *mut i32) {
    unsafe {
        *p = 1;
    }
}
pub unsafe fn raw_method(p: *mut i32) {
    unsafe {
        p.write(1);
    }
}
extern "C" {
    fn ffi(p: &mut i32);
}
pub unsafe fn foreign(p: &mut Pair) {
    p.x = 1;
    unsafe {
        ffi(&mut p.y);
    }
}

// These declarations have signatures but no MIR. The fixture is only checked.
extern "Rust" {
    fn opaque_pair(p: &mut Pair);
    fn opaque_owned(w: Wrapper<'_>);
    fn opaque_borrowed(w: &mut Wrapper<'_>);
    fn opaque_shared(w: &Wrapper<'_>, p: &&mut Pair, v: Pair);
    fn opaque_double(p: &mut &mut Pair, q: &mut &Pair);
    fn opaque_elements(ps: &mut [&mut Pair]);
    fn opaque_raw(p: *mut Pair);
    fn opaque_chain(node: &mut Node<'_>);
}

pub fn missing_pair(s: &mut Outer) {
    unsafe { opaque_pair(&mut s.pair) }
}

pub fn missing_element(s: &mut Outer, i: usize) {
    unsafe { opaque_pair(&mut s.buf[i]) }
}

pub fn missing_owned(w: Wrapper<'_>) {
    unsafe { opaque_owned(w) }
}

pub fn missing_borrowed(w: &mut Wrapper<'_>) {
    unsafe { opaque_borrowed(w) }
}

pub fn missing_rebound<'a>(w: &mut Wrapper<'a>, q: &'a mut Pair) {
    w.slot = q;
    unsafe { opaque_borrowed(w) }
}

pub fn missing_branch<'a>(w: &mut Wrapper<'a>, q: &'a mut Pair, cond: bool) {
    if cond {
        w.slot = q;
    }
    unsafe { opaque_borrowed(w) }
}

pub fn missing_shared(w: &Wrapper<'_>, p: &&mut Pair, v: Pair) {
    unsafe { opaque_shared(w, p, v) }
}

pub fn missing_double(p: &mut &mut Pair, q: &mut &Pair) {
    unsafe { opaque_double(p, q) }
}

pub fn missing_elements(ps: &mut [&mut Pair]) {
    unsafe { opaque_elements(ps) }
}

pub fn missing_raw(p: *mut Pair) {
    unsafe { opaque_raw(p) }
}

pub struct Node<'a> {
    pub next: Option<&'a mut Node<'a>>,
}

pub fn missing_recursive(node: &mut Node<'_>) {
    unsafe { opaque_chain(node) }
}

pub fn missing_local(mut p: Pair) {
    unsafe { opaque_pair(&mut p) }
}

pub fn missing_local_ref(q: &mut Pair) {
    let mut w = Wrapper { slot: q, count: 0 };
    unsafe { opaque_borrowed(&mut w) }
}

fn forward(w: &mut Wrapper<'_>) {
    unsafe { ffi(&mut w.slot.x) }
}

pub fn missing_forward(w: &mut Wrapper<'_>) {
    forward(w);
    // A transitive gap in forward must not invalidate w.slot.
    w.slot.y = 2;
}

pub fn external_update(p: &mut (i32, i32)) {
    write_dep::update(p);
}

pub fn std_identity(s: &mut Pair) -> &mut i32 {
    std::convert::identity(&mut s.x)
}

pub trait Dynamic {
    fn update(&mut self, p: &mut Pair);
}

pub fn dynamic_call(d: &mut dyn Dynamic, p: &mut Pair) {
    d.update(p);
}

pub trait Assoc {
    type Value;
}
impl Assoc for &mut Pair {
    type Value = Self;
}
pub struct Holder<T: Assoc> {
    slot: T::Value,
}
extern "Rust" {
    fn opaque_holder(h: Holder<&mut Pair>);
}
pub fn missing_associated(h: Holder<&mut Pair>) {
    unsafe { opaque_holder(h) }
}
pub fn replace_associated<'a>(s: &mut Holder<&'a mut Pair>, v: Holder<&'a mut Pair>) {
    *s = v;
    s.slot.x = 1;
}

pub fn spin(p: &mut Pair) -> ! {
    p.x = 1;
    loop {
        std::hint::spin_loop()
    }
}
pub fn rec_a(s: &mut Pair, c: bool) {
    if c {
        rec_b(s, false)
    } else {
        s.x = 1
    }
}
pub fn rec_b(s: &mut Pair, c: bool) {
    if c {
        rec_a(s, false)
    } else {
        s.y = 1
    }
}

trait Change {
    fn modify(s: &mut Pair);
}
struct X;
struct Y;
impl Change for X {
    fn modify(s: &mut Pair) {
        s.x = 1;
    }
}
impl Change for Y {
    fn modify(s: &mut Pair) {
        s.y = 1;
    }
}
fn generic<T: Change>(s: &mut Pair) {
    T::modify(s);
}
pub fn change_x(s: &mut Pair) {
    generic::<X>(s);
}
pub fn change_y(s: &mut Pair) {
    generic::<Y>(s);
}

impl std::ops::Index<usize> for Pair {
    type Output = i32;
    fn index(&self, _: usize) -> &i32 {
        &self.x
    }
}
impl std::ops::IndexMut<usize> for Pair {
    fn index_mut(&mut self, _: usize) -> &mut i32 {
        self.y = 2;
        &mut self.x
    }
}
pub fn custom_index(p: &mut Pair) {
    p[0] = 3;
}

pub fn unknown_branch(s: &mut Pair, c: bool, f: fn(&mut Pair) -> &mut i32) {
    let r = if c { f(s) } else { &mut s.x };
    *r = 1;
}

pub fn replace_wrapper<'a>(w: &mut Wrapper<'a>, v: Wrapper<'a>) {
    *w = v;
    w.slot.x = 3;
}

pub fn diverging_instances<T>(p: &mut Pair, b: bool) {
    p.x = 1;
    if b {
        diverging_instances::<Vec<T>>(p, false);
    }
}

pub enum Either {
    Left(Pair),
    Right(Pair),
}

pub fn variants(e: &mut Either) {
    match e {
        Either::Left(p) => p.x = 1,
        Either::Right(p) => p.x = 2,
    }
}
