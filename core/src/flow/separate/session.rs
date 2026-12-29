use super::super::{drive, proof, Helpers};
use super::{Bodies, Goal, Plan, Region, Unit};
use crate::parse::{self, place::Places, Function};
use std::cell::RefCell;

pub struct Session<'a> {
    system: &'a str,
    names: &'a [String],
    goal: Goal,
    helpers: RefCell<Helpers>,
    bodies: Bodies,
}

pub struct Image {
    pub rebuilt: usize,
    pub total: usize,
    pub body: Vec<u8>,
    pub facts: String,
    pub regions: Vec<Region>,
}

fn arranged(
    src: &str,
    main: Function,
    goal: Goal,
    plan: Plan,
    helpers: &RefCell<Helpers>,
) -> Result<(Unit, Vec<Region>), String> {
    crate::heap::at(main.line);
    let ordinary = plan.bodies.is_empty();
    let stacked = crate::stacked::Stacked::of(&main);
    let narrow = crate::narrow::Narrow::of(&main)?;
    let probe = proof::Probe {
        src,
        separate: &plan,
        typed: &Default::default(),
        limit: ordinary.then_some(usize::MAX),
        grown: None,
        purse: usize::MAX,
        fine: false,
        memo: &Default::default(),
        bare: &Default::default(),
        reuse: Some(helpers),
    };
    let unit = drive::arranged(main, goal, (false, true), &probe)?;
    let (mut unit, regions) = plan.finish(unit, stacked, narrow)?;
    if ordinary {
        unit.facts = Places::of(src).table(&unit.facts, '\t', 0);
    }
    Ok((unit, regions))
}

pub(super) fn ordinary(
    src: &str,
    main: Function,
    goal: Goal,
    helpers: Option<&RefCell<Helpers>>,
) -> Result<crate::Route, String> {
    if let Some(helpers) = helpers {
        if !main.helpers.is_empty() {
            if let Ok((unit, _)) = arranged(src, main, goal, Plan::default(), helpers) {
                return Ok(crate::Route::Graph(Box::new(unit)));
            }
        }
        helpers.take();
    }
    crate::route(src, goal)
}

impl<'a> Session<'a> {
    pub fn new(system: &'a str, names: &'a [String]) -> Result<Self, String> {
        Ok(Self {
            system,
            names,
            goal: Goal::Image.for_system(system)?,
            helpers: RefCell::default(),
            bodies: Bodies::default(),
        })
    }

    pub fn compile(&mut self, src: &str) -> Result<Image, String> {
        self.parsed(src, parse::parse(src)?)
    }

    pub fn preview(&mut self, src: &str) -> Option<Vec<(&str, &str)>> {
        self.bodies.project(src);
        self.names
            .iter()
            .filter(|n| !n.starts_with('@'))
            .map(|name| Some((name.as_str(), self.bodies.selected(name)?)))
            .collect()
    }

    pub(in crate::flow) fn parsed(&mut self, src: &str, main: Function) -> Result<Image, String> {
        let count = main.helpers.len() + 1;
        let (unit, regions) = if self.names.is_empty() {
            match ordinary(src, main, self.goal, Some(&self.helpers))? {
                crate::Route::Graph(unit) => (*unit, Vec::new()),
                crate::Route::Tree(_) => {
                    let code = crate::module::Program::parse(src, &[])?.compile()?;
                    return Ok(Image {
                        rebuilt: count,
                        total: count,
                        body: crate::arm::bytes(&code),
                        facts: String::new(),
                        regions: Vec::new(),
                    });
                }
            }
        } else {
            let plan = Plan::select(src, &main, self.goal, self.names, Some(&mut self.bodies))?;
            match arranged(src, main, self.goal, plan, &self.helpers) {
                Ok(made) => made,
                Err(_) => {
                    self.helpers.take();
                    super::program(src, self.system, self.names)?
                }
            }
        };
        let (used, saved) = self.helpers.borrow().metrics();
        let total = if saved > 0 { saved + 1 } else { count };
        Ok(Image {
            rebuilt: total - used,
            total,
            body: unit.image,
            facts: Places::of(src).table(&unit.facts, '\t', 0),
            regions,
        })
    }
}
