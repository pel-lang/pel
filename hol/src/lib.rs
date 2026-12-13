#![forbid(unsafe_code)]
#![cfg_attr(doctest, doc = include_str!("../tests/forge.md"))]

pub mod compute;
pub mod term;
pub mod thm;
pub mod trace;

pub type Res<T> = Result<T, String>;

thread_local! {
    static LIVE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub fn node_bytes() -> usize {
    LIVE.with(std::cell::Cell::get)
}

fn allocate<T>(value: T) -> std::rc::Rc<T> {
    LIVE.with(|n| n.set(n.get() + std::mem::size_of::<T>()));
    std::rc::Rc::new(value)
}

fn release<T>() {
    LIVE.with(|n| n.set(n.get() - std::mem::size_of::<T>()));
}
