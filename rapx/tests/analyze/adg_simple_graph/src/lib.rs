#![feature(staged_api)]
#![unstable(feature = "allocator_api", issue = "none")]

#[derive(PartialEq, Eq)]
#[stable(feature = "adg_simple_graph_stable", since = "1.0.0")]
#[allow(dead_code)]
pub struct Item(u32);

#[stable(feature = "adg_simple_graph_stable", since = "1.0.0")]
pub fn foo() -> Item {
    Item(0)
}

#[stable(feature = "adg_simple_graph_stable", since = "1.0.0")]
pub fn bar(_item: Item) -> Vec<u32> {
    vec![0]
}

#[unstable(feature = "allocator_api", issue = "none")]
pub fn vec_arg(_vec: Vec<i32>) -> String {
    "hi".to_string()
}

#[unstable(feature = "derive_eq_internals", issue = "none")]
pub fn unstable_api() {}
