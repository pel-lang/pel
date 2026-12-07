#![forbid(unsafe_code)]
#![cfg_attr(doctest, doc = include_str!("../tests/forge.md"))]

pub mod compute;
pub mod term;
pub mod thm;
pub mod trace;

pub type Res<T> = Result<T, String>;
