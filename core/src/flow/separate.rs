use super::emit::Code;
use super::{drive, Goal, Helpers, Part, Unit};
use crate::arm::{self, input, Insn, Reg, FRAME, SLOT};
use crate::model::{Width, INPUTS, REGISTERS};
use crate::parse::{self, Function};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

mod session;
pub use session::{Image, Session};

#[derive(Clone, Default)]
pub(super) struct Plan {
    bodies: BTreeMap<String, Body>,
    inventory: Option<RefCell<Vec<Region>>>,
    spans: std::collections::BTreeSet<String>,
    pub(super) request: Option<std::sync::Arc<super::placement::Request>>,
    observed: BTreeMap<String, RefCell<Option<Placement>>>,
    nested: BTreeMap<String, RefCell<Option<Placement>>>,
    calls: RefCell<BTreeMap<String, Vec<Call>>>,
}

#[derive(Clone)]
struct Placement {
    offset: usize,
    bytes: Vec<u8>,
}

#[derive(Default)]
struct Bodies {
    saved: BTreeMap<String, Saved>,
    origins: parse::module::Isolates,
    current: Option<(String, BTreeMap<String, String>)>,
}

impl Bodies {
    fn project(&mut self, src: &str) {
        if self.current.as_ref().is_some_and(|(text, _)| text == src) {
            return;
        }
        self.current = self.origins.apply(src).map(|parts| (src.to_owned(), parts));
    }

    fn selected(&self, name: &str) -> Option<&str> {
        self.current.as_ref()?.1.get(name).map(String::as_str)
    }
}

#[derive(Default)]
struct Saved {
    result: Option<(String, Body)>,
    helpers: RefCell<Helpers>,
}

#[derive(Clone, PartialEq)]
pub(super) struct Body {
    entry: Vec<Insn>,
    touched: std::collections::BTreeSet<Reg>,
    bytes: Vec<u8>,
    stack: u64,
    at: Cell<Option<usize>>,
}

#[derive(Clone)]
pub struct Call {
    pub caller: String,
    pub offset: usize,
    pub stack: usize,
    pub keep: bool,
}

#[derive(Clone)]
pub struct Region {
    pub name: String,
    pub offset: usize,
    pub size: usize,
    pub calls: Vec<Call>,
}

fn adapter(words: usize, keep: bool) -> (Vec<Insn>, u16) {
    let extra = words.saturating_sub(REGISTERS);
    if extra == 0 && !keep {
        return (Vec::new(), 0);
    }
    let room = (8 * (extra + 1 + usize::from(keep))).next_multiple_of(16) as u16;
    let saved = FRAME + extra as Reg;
    let mut entry = vec![Insn::Lower(room), Insn::Stash(saved, 30)];
    if keep {
        entry.push(Insn::Stash(saved + 1, 15));
    }
    for k in 0..extra {
        let mut r = input(REGISTERS + k);
        if r >= SLOT {
            entry.push(Insn::Recall(15, r));
            r = 15;
        }
        entry.push(Insn::Stash(FRAME + k as Reg, r));
    }
    entry.push(Insn::Call(if keep { 20 } else { 16 }));
    if keep {
        entry.push(Insn::Recall(15, saved + 1));
    }
    entry.extend([Insn::Recall(30, saved), Insn::Raise(room), Insn::Ret]);
    (entry, room)
}

impl Body {
    fn new(
        selected: &str,
        name: &str,
        goal: Goal,
        names: &[String],
        helpers: Option<&RefCell<Helpers>>,
    ) -> Result<Self, String> {
        let function = parse::parse(selected)?;
        let signature = &function.bare().signature;
        if function.name != name
            || function.system.is_some()
            || function.team.is_some()
            || function.decreases.is_some()
            || signature.crew().is_some()
        {
            return Err(format!("'{name}' needs an ordinary, non-recursive entry"));
        }
        if let Some(other) = function.helpers.iter().find(|f| names.contains(&f.name)) {
            return Err(format!(
                "'{name}' calls another selected function '{}'",
                other.name
            ));
        }
        signature.called(function.effects)?;
        let words = signature.slots();
        if words > INPUTS {
            return Err(format!("'{name}' uses more than {INPUTS} argument words"));
        }
        let (bytes, mut touched) = match session::ordinary(selected, function, goal, helpers)? {
            crate::Route::Graph(unit) => (unit.image, unit.touched),
            crate::Route::Tree(_) => {
                let body = crate::module::Program::parse(selected, &[])?.compile()?;
                (
                    arm::bytes(&body),
                    body.iter().flat_map(|op| op.written()).collect(),
                )
            }
        };
        touched.extend((REGISTERS..words).map(input));
        touched.retain(|r| *r < FRAME && !(16..SLOT).contains(r));
        touched.extend(
            touched
                .iter()
                .filter_map(|&r| super::emit::lost(r))
                .collect::<Vec<_>>(),
        );
        let (entry, room) = adapter(words, touched.remove(&15) || words > crate::model::DIRECT);
        let stack = signature
            .stack
            .unwrap_or(0)
            .checked_add(u64::from(room))
            .ok_or_else(|| format!("'{name}' needs too much stack space"))?;
        touched.extend(0..15);
        if bytes.is_empty() || !bytes.len().is_multiple_of(4) {
            return Err(format!("'{name}' needs a whole number of instructions"));
        }
        Ok(Self {
            entry,
            bytes,
            stack,
            touched,
            at: Cell::new(None),
        })
    }

    pub(super) fn attach(&self, part: &mut Part) -> Result<(), String> {
        super::adopt::leaf(part, &self.bytes)?;
        part.code.touched.clone_from(&self.touched);
        part.code.depth.base = self.stack;
        Ok(())
    }

    pub(super) fn code(&self) -> Code {
        let mut code = Code::again(&[]);
        code.touched.clone_from(&self.touched);
        code.flat.clone_from(&self.entry);
        let words = self.bytes.as_chunks::<4>().0.iter();
        code.flat
            .extend(words.map(|w| Insn::Word(u32::from_le_bytes(*w))));
        code.size = code.flat.len() * 4;
        code.depth.base = self.stack;
        code
    }
}

impl Plan {
    pub(super) fn same(&self, name: &str, previous: &Self) -> bool {
        self.bodies.get(name) == previous.bodies.get(name)
            && self.nested.contains_key(name) == previous.nested.contains_key(name)
    }

    pub(super) fn has_entry(&self, name: &str) -> bool {
        self.bodies.contains_key(name) || self.nested.contains_key(name)
    }

    pub(super) fn body(&self, f: &Function) -> Option<&Body> {
        self.bodies.get(&f.name)
    }

    pub(super) fn retain_calls(&self, parts: &mut [Part]) -> Result<(), String> {
        if self.bodies.is_empty() && self.nested.is_empty() {
            return Ok(());
        }
        let mut used = vec![false; parts.len()];
        let mut work = vec![parts.len() - 1];
        while let Some(index) = work.pop() {
            if std::mem::replace(&mut used[index], true) {
                continue;
            }
            let part = &parts[index];
            if !part.code.flat.is_empty() {
                continue;
            }
            for step in part.list() {
                if let Insn::Call(next) = step {
                    if next as usize >= parts.len() {
                        return Err("unresolved function in program".into());
                    }
                    work.push(next as usize);
                }
            }
        }
        for (part, live) in parts.iter_mut().zip(used) {
            if !live {
                if self.has_entry(&part.law.name) {
                    return Err(format!("no reachable call to '{}'", part.law.name));
                }
                part.code.size = 0;
                part.code.flat.clear();
                part.code.placed.clear();
                part.code.segments.clear();
            }
        }
        Ok(())
    }

    pub(super) fn place(&self, parts: &[Part]) -> Result<(), String> {
        if let Some(all) = &self.inventory {
            all.replace(super::placement::inventory(parts)?);
            return Ok(());
        }
        let mut targets = BTreeMap::new();
        for (index, part) in parts.iter().enumerate() {
            if let Some(body) = self.bodies.get(&part.law.name) {
                body.at.set(Some(part.code.base + 4 * body.entry.len()));
                let stack = part.law.signature.slots().saturating_sub(REGISTERS);
                let keep = body.entry.iter().any(|op| matches!(op, Insn::Stash(_, 15)));
                targets.insert(part.code.base, (&part.law.name, stack, keep));
            }
            let nested = self.nested.get(&part.law.name);
            if nested.is_some() {
                targets.insert(part.code.base, (&part.law.name, 0, false));
            }
            if let Some(place) = nested.or_else(|| self.observed.get(&part.law.name)) {
                if part.code.own > 0 {
                    place.replace(Some(Placement {
                        offset: part.code.base,
                        bytes: if self.spans.contains(&part.law.name) {
                            super::placement::extent(parts, index)?
                        } else {
                            arm::bytes(&part.list().collect::<Vec<_>>())
                        },
                    }));
                }
            }
        }
        if targets.is_empty() {
            return Ok(());
        }
        let mut calls = self.calls.borrow_mut();
        calls.clear();
        for part in parts.iter().rev().filter(|p| p.code.flat.is_empty()) {
            for (i, op) in part.list().enumerate() {
                if let Insn::Call(to) = op {
                    let offset = part.code.base + i * 4;
                    if let Some(&(name, stack, keep)) = targets.get(&(offset + to as usize)) {
                        calls.entry(name.clone()).or_default().push(Call {
                            caller: part.law.name.clone(),
                            offset,
                            stack,
                            keep,
                        });
                    }
                }
            }
        }
        Ok(())
    }
}

pub fn program(src: &str, target: &str, names: &[String]) -> Result<(Unit, Vec<Region>), String> {
    let goal = Goal::Image.for_system(target)?;
    let main = parse::parse(src)?;
    let plan = Plan::select(src, &main, goal, names, None)?;
    let unit = drive::separate(src, goal, &plan)?;
    plan.finish(
        unit,
        crate::stacked::Stacked::of(&main),
        crate::narrow::Narrow::of(&main)?,
    )
}

pub fn joined(
    src: &str,
    target: &str,
    names: &[String],
    declaration: Option<&str>,
) -> Result<(Unit, Vec<Region>), String> {
    let main = parse::parse(src)?;
    let goal = Goal::Image.for_system(target)?;
    for f in main.helpers.iter().chain([&main]) {
        let args = &f.signature;
        if f.effects
            || !matches!(f.results().as_slice(), [Width::Word | Width::Bool])
            || !args.returned.is_empty()
            || !args.words.is_empty()
            || !args.beside.all.is_empty()
            || args.has_writes()
            || args
                .buffers
                .iter()
                .any(|b| b.ghost || b.crew || b.fixed.is_some() || b.known || b.shade())
            || args.slots() > REGISTERS
            || args
                .scalars
                .iter()
                .any(|s| s.shade() || s.width != Width::Word)
            || f.decreases.is_some()
            || !f.tables.is_empty()
            || !f.locals.is_empty()
            || f.system.is_some()
            || f.team.is_some()
            || !f.pages.is_empty()
        {
            return Err(format!(
                "'{}' needs word or read-only slice arguments in registers, one word or boolean result and a non-recursive body",
                f.name
            ));
        }
    }
    let plan = Plan::library(src, &main, goal, names)?;
    let unit = if let Some(text) = declaration {
        let declared = parse::parse(text)?;
        let original = main.helpers.iter().chain([&main]);
        let requested = declared.helpers.iter().chain([&declared]);
        if main.helpers.len() != declared.helpers.len()
            || original.zip(requested).any(|(f, g)| {
                f.name != g.name || f.signature != g.signature || f.results() != g.results()
            })
        {
            return Err("the declared functions differ from the selected signatures".into());
        }
        drive::separate(text, Goal::Apart, &plan)?
    } else {
        drive::separate(src, goal, &plan)?
    };
    plan.finish(unit, None, None)
}

impl Plan {
    fn library(src: &str, main: &Function, goal: Goal, names: &[String]) -> Result<Self, String> {
        let mut leaves = Vec::new();
        let mut nested = BTreeMap::new();
        for name in names {
            let f = main
                .helpers
                .iter()
                .find(|h| h.name == *name)
                .ok_or_else(|| format!("'{name}' is not a callee of '{}'", main.name))?;
            if f.inline {
                return Err(format!("'{name}' is marked inline"));
            }
            let mut calls = Vec::new();
            super::inline::called(&f.body, &mut calls);
            if calls.is_empty() {
                leaves.push(name.clone());
            } else if nested.insert(name.clone(), RefCell::default()).is_some() {
                return Err(format!("'{name}' was selected more than once"));
            }
        }
        let mut plan = Self::select(src, main, goal, &leaves, None)?;
        plan.nested = nested;
        for f in &main.helpers {
            if !plan.has_entry(&f.name) {
                return Err(format!("select '{}' as an isolated helper", f.name));
            }
            if plan.body(f).is_some_and(|body| !body.entry.is_empty()) {
                return Err(format!(
                    "'{}' needs a direct call without an adapter",
                    f.name
                ));
            }
        }
        Ok(plan)
    }

    fn select(
        src: &str,
        main: &Function,
        goal: Goal,
        names: &[String],
        mut saved: Option<&mut Bodies>,
    ) -> Result<Self, String> {
        if matches!(names, [name] if name == "@*") {
            return Ok(Self {
                inventory: Some(RefCell::default()),
                ..Self::default()
            });
        }
        let mut plan = Plan::default();
        let entries = std::cell::OnceCell::new();
        let mut origins = parse::module::Isolates::default();
        if let Some(cache) = saved.as_mut() {
            cache.project(src);
        }
        for requested in names {
            let observed = requested.strip_prefix('@');
            let name = observed.unwrap_or(requested);
            let name = match observed.and_then(|s| s.strip_suffix('+')) {
                Some(name) => {
                    plan.spans.insert(name.to_owned());
                    name
                }
                None => name,
            };
            if name == main.name || !main.helpers.iter().any(|h| h.name == name) {
                return Err(format!("'{name}' is not a callee of '{}'", main.name));
            }
            if plan.has_entry(name) || plan.observed.contains_key(name) {
                return Err(format!("'{name}' was selected more than once"));
            }
            if observed.is_some() {
                plan.observed.insert(name.to_owned(), RefCell::default());
                continue;
            }
            let selected = match saved.as_ref().and_then(|cache| cache.selected(name)) {
                Some(text) => text.to_owned(),
                None => {
                    let entries = entries.get_or_init(|| parse::module::Entries::new(src, &[]));
                    let entries = entries.as_ref().map_err(Clone::clone)?;
                    if saved.is_some() {
                        origins.record(entries, name)?
                    } else {
                        entries.body(name)?
                    }
                }
            };
            let slot = saved
                .as_mut()
                .map(|b| b.saved.entry(name.to_owned()).or_default());
            let old = slot.as_ref().and_then(|s| s.result.as_ref());
            let body = match old.filter(|(text, _)| text == &selected) {
                Some((_, body)) => body.clone(),
                None => {
                    let helpers = slot.as_ref().map(|s| &s.helpers);
                    let body = Body::new(&selected, name, goal, names, helpers)?;
                    if let Some(slot) = slot {
                        slot.result = Some((selected, body.clone()));
                    }
                    body
                }
            };
            plan.bodies.insert(name.to_owned(), body);
        }
        if let Some(cache) = saved.filter(|b| b.current.is_none()) {
            cache.origins = origins;
        }
        Ok(plan)
    }

    fn finish(
        self,
        mut unit: Unit,
        stacked: Option<crate::stacked::Stacked>,
        narrow: Option<crate::narrow::Narrow>,
    ) -> Result<(Unit, Vec<Region>), String> {
        let size = unit.image.len();
        if let Some(stacked) = stacked {
            unit = stacked.unit(unit)?;
        }
        if let Some(narrow) = narrow {
            unit = narrow.unit(unit)?;
        }
        let shift = unit.image.len() - size;
        if let Some(inventory) = self.inventory {
            let mut ranges = inventory.into_inner();
            for region in &mut ranges {
                region.offset += shift;
                if region.offset + region.size > unit.image.len() {
                    return Err(format!("'{}' extends past the program", region.name));
                }
            }
            return Ok((unit, ranges));
        }
        let mut regions = Vec::new();
        let mut placed = self.calls.into_inner();
        let compiled = self.bodies.into_iter().map(|(name, body)| {
            let place = body.at.get().map(|offset| Placement {
                offset,
                bytes: body.bytes,
            });
            (name, place)
        });
        let observed = self
            .observed
            .into_iter()
            .chain(self.nested)
            .map(|(name, slot)| (name, slot.into_inner()));
        for (name, slot) in compiled.chain(observed) {
            let place = slot.ok_or_else(|| format!("no retained body for '{name}'"))?;
            let offset = place.offset + shift;
            let size = place.bytes.len();
            if size == 0 || unit.image.get(offset..offset + size) != Some(place.bytes.as_slice()) {
                return Err(format!("the bytes of '{name}' changed during layout"));
            }
            let mut calls = placed.remove(&name).unwrap_or_default();
            for call in &mut calls {
                call.offset += shift;
            }
            regions.push(Region {
                name,
                offset,
                size,
                calls,
            });
        }
        regions.sort_by_key(|r| r.offset);
        Ok((unit, regions))
    }
}
