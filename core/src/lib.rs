pub mod arm;
mod contract;
mod evaluate;
pub mod evidence;
pub mod flow;
pub mod fold;
pub mod model;
pub mod module;
pub mod parse;
pub mod prefix;
mod witness;

pub fn declaration(src: &str) -> Result<model::Declaration, String> {
    model::declare(&parse::declaration(src)?)
}

pub enum Route {
    Tree(Box<model::Model>),
    Graph(Box<flow::Unit>),
}

pub fn route(src: &str) -> Result<Route, String> {
    let tree = reference(src).and_then(|m| {
        m.contract()?;
        arm::compile(&m)?;
        Ok(m)
    });
    match tree {
        Ok(m) => Ok(Route::Tree(Box::new(m))),
        Err(e) => flow::compile(src)
            .map(|unit| Route::Graph(Box::new(unit)))
            .map_err(|found| if annotated(src) { found } else { e }),
    }
}

pub fn reference(src: &str) -> Result<model::Model, String> {
    model::elaborate(&parse::parse(src)?)
}

fn annotated(src: &str) -> bool {
    parse::parse(src).is_ok_and(|f| !f.specs.is_empty() || f.invariants())
}
