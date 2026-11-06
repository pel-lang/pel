#![forbid(unsafe_code)]

pub mod term;
pub mod thm;
pub mod trace;

pub type Res<T> = Result<T, String>;
