// The test toggles MIR encoding for this dependency, keeping the API identical.
#[inline(never)]
pub fn update(p: &mut (i32, i32)) {
    p.1 = 1;
}
