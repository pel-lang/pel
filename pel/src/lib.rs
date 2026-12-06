#![forbid(unsafe_code)]

pub mod alias;
pub mod approve;
pub mod carry;
pub mod opt;
pub mod caller;
pub mod contract;
pub mod direct;
pub mod elab;
pub mod emit;
pub mod evcall;
pub mod exe;
pub mod flat;
pub mod lower;
pub mod modular;
pub mod oblige;
pub mod project;
pub mod prove;
pub mod simplex;
pub mod spectype;
pub mod syntax;
pub mod tags;

pub use pel_kernel::Res;
