pub mod arm;
mod contract;
mod evaluate;
pub mod evidence;
pub mod model;
pub mod parse;
pub mod prefix;
mod witness;

pub fn reference(src: &str) -> Result<model::Model, String> {
    model::elaborate(&parse::parse(src)?)
}
