#![forbid(unsafe_code)]

pub mod check;
pub mod core;
pub mod expand;
pub mod interface;
pub mod logic;
pub mod package;
pub mod semantics;
pub mod sexpr;
pub mod sha256;

pub type Res<T> = Result<T, String>;
