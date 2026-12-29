use crate::flow;
use crate::parse::{head, module, Function};
use crate::{arm, narrow::Narrow, route, stacked::Stacked, Goal, Route};

pub struct Plan {
    pub name: String,
    pub bytes: u64,
    pub inferred: bool,
    pub selected: String,
    pub library: String,
    pub image: Vec<u8>,
    pub facts: String,
}

fn compile(src: &str) -> Result<(Vec<u8>, String), String> {
    match route(src, Goal::Image)? {
        Route::Graph(unit) => Ok((unit.image, unit.facts)),
        Route::Tree(_) => {
            let code = crate::module::Program::parse(src, &[])?.compile()?;
            Ok((arm::bytes(&code), String::new()))
        }
    }
}

fn measure(src: &str, entry: &Function) -> Result<(Vec<u8>, u64), String> {
    for part in entry.helpers.iter().chain([entry]) {
        let reason = if part.decreases.is_some() {
            "stack inference needs an acyclic call graph"
        } else if part.team.is_some() {
            "together needs an explicit stack bound"
        } else if !part.pages.is_empty() {
            "pages needs an explicit stack bound"
        } else {
            continue;
        };
        return Err(format!(
            "line {}: {}: {reason}, state a stack bound on '{}'",
            part.line, part.name, entry.name
        ));
    }
    let (mut unit, bytes) = flow::measured(src)?;
    if let Some(stacked) = Stacked::of(entry) {
        unit = stacked.unit(unit)?;
    }
    if let Some(narrow) = Narrow::of(entry)? {
        unit = narrow.unit(unit)?;
    }
    Ok((unit.image, bytes))
}

pub fn infer(src: &str) -> Result<Plan, String> {
    if flow::adopt::given().is_some() {
        return Err("only Pel's own code can request stack inference".into());
    }
    let told = head::told(src, false)?;
    let entry = told.function;
    let own = told.heads.iter().find(|head| head.name == entry.name);
    let (start, insert) = own.ok_or("expected a selected function")?.offsets(src)?;
    let mut selected = src.to_string();
    let mut bytes = entry.signature.stack.unwrap_or(0);
    let (image, facts) = match compile(src) {
        Err(original) if entry.signature.stack.is_none() => {
            let (planned, needed) = measure(src, &entry)?;
            if needed == 0 {
                return Err(original);
            }
            selected.insert_str(insert, &format!(" stack {needed}"));
            let (image, facts) = compile(&selected)?;
            if image != planned {
                return Err("declaring the inferred bound changed the machine image".into());
            }
            bytes = needed;
            (image, facts)
        }
        ordinary => ordinary?,
    };
    let name = entry.name;
    let mut library = selected.clone();
    library.insert_str(start, "pub ");
    if module::select(&library, &name, &[])? != selected {
        return Err("exporting the entry changed the selected source".into());
    }
    Ok(Plan {
        name,
        bytes,
        inferred: selected != src,
        selected,
        library,
        image,
        facts,
    })
}
