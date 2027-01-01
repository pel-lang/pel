pub mod arm;
mod contract;
mod evaluate;
pub mod evidence;
pub mod flow;
pub mod fold;
#[path = "../../prover/src/heap.rs"]
pub mod heap;
pub mod model;
pub mod module;
pub mod narrow;
pub mod parse;
pub mod prefix;
mod shade;
pub mod stack;
pub mod stacked;
pub mod switch;
mod witness;

pub fn declaration(src: &str) -> Result<model::Declaration, String> {
    let function = parse::interface(src)?;
    function.signature.exported(function.effects)?;
    if !function.others.is_empty() {
        return Err("an interface returns one value".into());
    }
    model::declare(&function)
}

pub fn page(contract: &str, source: Option<&str>) -> Result<(String, Option<String>), String> {
    let function = parse::declaration(contract)?;
    if function.effects {
        return Err("a contract file cannot say what a program does with 'io' yet: give the recipient the source, 'pel verify' takes it as the claim".into());
    }
    function.signature.exported(false)?;
    let made = source.map(contract::page::Made::of).transpose()?;
    if made
        .as_ref()
        .is_some_and(|made| made.pair == function.others.is_empty())
    {
        return Err("the source and the contract have different numbers of results".into());
    }
    contract::page::Page::of(&function)?.write(made.as_ref())
}

pub fn window_policy(contract: &str) -> Result<String, String> {
    let function = flow::adopt::window_declaration(contract)?;
    contract::page::Page::of(&function)?.window()
}

pub use flow::Goal;

pub const VECTORS: &str =
    "no proof is available yet for vectors, compile this program without a proof";

pub const SHADED: &str = "no proof is available yet for ghost parameters beside numbers narrower than usize or more than eight argument words";

pub const THREADS: &str =
    "no proof is available yet for together, compile this program without a proof";

pub const SLOW: u64 = 33;

pub const WORDS: &str = "no proof is available yet for more than eight argument words with narrow numbers among them, take them as usize";

pub enum Route {
    Tree(Box<model::Model>),
    Graph(Box<flow::Unit>),
}

pub const OPEN: &str = "no proof is available yet for system calls with a stack bound";

pub fn behavior(src: &str) -> Result<flow::Behavior, String> {
    let mut selected = flow::behavior(src)?;
    let function = parse::parse(src)?;
    let narrow = narrow::Narrow::of(&function)?;
    if let Some(args) = stacked::Stacked::of(&function) {
        if narrow.is_some() {
            return Err(WORDS.into());
        }
        let args = args.protected(&function);
        selected.reference = args.reference(&selected.reference, None);
        selected.demands = args.demands(&selected.demands);
    } else if let Some(narrow) = narrow {
        selected.reference = narrow.reference(&selected.reference);
        selected.demands = narrow.demands(&selected.demands);
    }
    Ok(selected)
}

pub fn route(src: &str, goal: Goal) -> Result<Route, String> {
    let function = parse::parse(src)?;
    let requested = goal;
    let goal = goal.split().0;
    heap::at(function.line);
    let narrow = narrow::Narrow::of(&function)?;
    let stacked = stacked::Stacked::of(&function);
    let drafted = matches!(goal, Goal::Image | Goal::Scalar | Goal::Checked);
    if stacked.is_some() && narrow.is_some() && !drafted {
        return Err(WORDS.into());
    }
    let shade = shade::Shade::of(&function);
    if shade.is_some() && (narrow.is_some() || stacked.is_some()) && !drafted {
        return Err(SHADED.into());
    }
    let mapped = !function.pages.is_empty() || function.helpers.iter().any(|f| !f.pages.is_empty());
    let route = if mapped {
        Route::Graph(Box::new(flow::compile(src, requested)?))
    } else {
        choose(src, &function, goal)?
    };
    let mut unit = match route {
        Route::Graph(unit) => *unit,
        tree => return Ok(tree),
    };
    if let Some(shade) = shade.filter(|_| !drafted) {
        if !unit.candidate.is_empty() && flow::compile(src, Goal::Image)?.image != unit.image {
            return Err("the machine code would depend on a ghost parameter".into());
        }
        unit = shade.unit(unit)?;
    }
    if let Some(stacked) = stacked {
        let stacked = match goal {
            Goal::Execution => stacked.protected(&function),
            _ => stacked,
        };
        unit = stacked.unit(unit)?;
    }
    if let Some(narrow) = narrow {
        unit = narrow.unit(unit)?;
    }
    let places = parse::place::Places::of(src);
    unit.origins = places.table(&unit.origins, '\t', 1);
    unit.reasons = places.table(&unit.reasons, '\u{1f}', 1);
    unit.facts = places.table(&unit.facts, '\t', 0);
    unit.found = places.table(&unit.found, '\t', 0);
    Ok(Route::Graph(Box::new(unit)))
}

fn choose(src: &str, function: &parse::Function, goal: Goal) -> Result<Route, String> {
    if goal == Goal::Execution || goal.records() {
        let mut unit = flow::compile(src, goal)?;
        match choose(src, function, Goal::Image)? {
            Route::Tree(_) if goal.records() => {
                return Err("an event proof needs ordinary system calls".into())
            }
            Route::Tree(model) => flow::prove_tree(src, &model, &mut unit)?,
            Route::Graph(ordinary) if unit.image != ordinary.image => {
                return Err("the execution proof needs the ordinary compiled image".into());
            }
            Route::Graph(_) => {}
        }
        goal.launch(&mut unit);
        return Ok(Route::Graph(Box::new(unit)));
    }
    if matches!(goal, Goal::Checked | Goal::Needed)
        || flow::adopt::given().is_some()
        || goal != Goal::Scalar && flow::iterates(function)
    {
        return flow::compile(src, goal).map(|unit| Route::Graph(Box::new(unit)));
    }
    let tree = reference(src).and_then(|m| {
        m.contract()?;
        arm::compile(&m)?;
        Ok(m)
    });
    let mixed = tree.as_ref().is_ok_and(|m| m.mixed());
    if tree.is_ok() && goal != Goal::Scalar && (mixed || flow::scans(function)) {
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
    let function = parse::traversal(src)?;
    let signature = function.bare().signature;
    if signature.shaded() {
        return Err("ghost parameters need a control graph".into());
    }
    if signature.buffers.iter().any(|b| b.known) {
        return Err("a slice with its length in the type needs a control graph".into());
    }
    signature.called(function.effects)?;
    if signature.stacked() > 0 {
        return Err("more than eight argument words need a control graph".into());
    }
    model::elaborate(&function)
}
