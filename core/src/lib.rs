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
    let function = parse::declaration(src)?;
    function.signature.exported()?;
    if !function.others.is_empty() {
        return Err("an interface returns one value".into());
    }
    model::declare(&function)
}

pub use flow::Goal;

pub enum Route {
    Tree(Box<model::Model>),
    Graph(Box<flow::Unit>),
}

pub const OPEN: &str = "no proof is available yet for system calls with a stack bound";

pub fn route(src: &str, goal: Goal) -> Result<Route, String> {
    let tree = reference(src).and_then(|m| {
        m.contract()?;
        arm::compile(&m)?;
        Ok(m)
    });
    let mixed = tree.as_ref().is_ok_and(|m| m.mixed());
    if tree.is_ok() && goal != Goal::Scalar && (mixed || flow::scans(src)) {
        if let Ok(unit) = flow::compile(src, goal) {
            return Ok(Route::Graph(Box::new(unit)));
        }
    }
    match tree {
        Ok(m) => Ok(Route::Tree(Box::new(m))),
        Err(e) => flow::compile(src, goal)
            .map(|unit| Route::Graph(Box::new(unit)))
            .map_err(|found| {
                if e.contains("a control graph") {
                    found
                } else {
                    e
                }
            }),
    }
}

pub fn reference(src: &str) -> Result<model::Model, String> {
    let function = parse::parse(src)?;
    function.bare().signature.exported()?;
    model::elaborate(&function)
}
