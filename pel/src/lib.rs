#![forbid(unsafe_code)]

pub mod alias;
pub mod approve;
pub mod carry;
pub mod opt;
pub mod caller;
pub mod contract;
pub mod direct;
pub mod elab;
pub mod exe;
pub mod flat;
pub mod freedom;
mod flow;
mod ir;
pub mod label;
pub mod lower;
pub mod modular;
pub mod oblige;
mod owner;
pub mod project;
pub mod reflectgen;
pub mod sepgen;
pub mod poly;
pub mod spectype;
mod steer;
pub mod syntax;
pub mod tags;
pub mod value;
mod vocab;

pub type Res<T> = Result<T, String>;
