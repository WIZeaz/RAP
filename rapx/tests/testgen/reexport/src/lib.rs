mod a {
    pub fn foo() {}
    pub fn bar() {}
    pub trait Foo {
        fn foo();
    }
    impl Foo for crate::A {
        fn foo() {}
    }

    // B is public, but this trait has no public path.
    pub trait Hidden {
        fn hidden();
    }
    impl Hidden for crate::B {
        fn hidden() {}
    }
}

mod b {
    pub struct B;
    pub trait OnlyB {
        fn visible();
    }
    impl OnlyB for B {
        fn visible() {}
    }

    pub fn foob<T: OnlyB>() {}
}
struct A;

pub use a::Foo as _; // A::foo is visitable
pub use a::bar; // bar is visitable
pub use a::foo as _; // foo can not be visited
// foob::<B>
pub use b::*;

#[cfg(test)]
mod test {
    use super::*;
    #[test]
    fn test_visibility() {
        A::foo();
        B::visible();
        foob::<B>();
    }
}
