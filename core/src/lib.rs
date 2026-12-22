pub mod arm;
mod contract;
mod evaluate;
pub mod evidence;
pub mod fold;
pub mod model;
pub mod module;
pub mod parse;
pub mod prefix;
mod witness;

pub fn declaration(src: &str) -> Result<model::Declaration, String> {
    model::declare(&parse::declaration(src)?)
}

pub fn reference(src: &str) -> Result<model::Model, String> {
    model::elaborate(&parse::parse(src)?)
}
