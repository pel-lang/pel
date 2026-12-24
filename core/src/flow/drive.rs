use super::*;

#[derive(Clone)]
pub(super) struct Part {
    pub(super) flow: Flow,
    pub(super) law: Declaration,
    pub(super) inner: Option<Declaration>,
    pub(super) code: emit::Code,
    pub(super) system: Option<crate::parse::System>,
    pub(super) spent: bool,
}

impl Part {
    fn release(&mut self) {
        let flow = &mut self.flow;
        flow.nodes = Vec::new();
        flow.ids = linear::Quick::default();
        flow.free = Vec::new();
        flow.blocks = Vec::new();
        flow.globals = Vec::new();
        flow.duties = Vec::new();
        flow.specs = Vec::new();
        flow.lemmas = Vec::new();
        flow.memory = std::cell::RefCell::default();
        flow.lists = Vec::new();
        flow.wide = BTreeSet::new();
        flow.places = BTreeMap::new();
        flow.spots = BTreeMap::new();
        flow.joints = BTreeMap::new();
        flow.quads = BTreeMap::new();
        flow.whole = BTreeMap::new();
        flow.plain = false;
        self.law.library = crate::model::Library::default();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goal {
    Image,
    Scalar,
    Checked,
    Outline,
    Proof,
    Apart,
}

const EXCEEDED: &str = "bytes of stack, but the bound is";

pub fn compile(src: &str, goal: Goal) -> Result<Unit, String> {
    let memo = &cache::Memo::default();
    let (mut typed, mut limit) = (BTreeSet::new(), usize::MAX);
    let mut found = compact(src, goal, &typed, Some(limit), memo)?;
    for _ in 0..ROUNDS {
        if !found.partial {
            return Ok(found);
        }
        limit = found.unsolved;
        let mut wider = typed.clone();
        wider.extend(found.failed);
        found = match compact(src, goal, &wider, Some(limit), memo) {
            Ok(next) if !next.partial || next.unsolved < limit => next,
            _ => break,
        };
        typed = wider;
    }
    compact(src, goal, &typed, None, memo)
}

fn compact(
    src: &str,
    goal: Goal,
    typed: &BTreeSet<String>,
    limit: Option<usize>,
    memo: &cache::Memo,
) -> Result<Unit, String> {
    let probe = proof::Probe { typed, limit, memo };
    match settle(src, goal, true, &probe) {
        Err(e) if e.contains(EXCEEDED) => {
            let told = |again: String| match again.contains(emit::PRESSURE) {
                true => e,
                false => again,
            };
            settle(src, goal, false, &probe).map_err(told)
        }
        found => found,
    }
}

fn settle(src: &str, goal: Goal, deep: bool, probe: &proof::Probe) -> Result<Unit, String> {
    let plan = |tight| arrange(src, goal, (tight, deep), probe);
    match plan(false) {
        Err(e) if e.contains(emit::PRESSURE) => plan(true).map_err(|again| {
            if again.contains(emit::PRESSURE) {
                e
            } else {
                again
            }
        }),
        found => found,
    }
}

fn typed(lemma: &crate::parse::Lemma) -> crate::parse::Lemma {
    use crate::parse::{Claim, Condition, Expr, Kind};
    let mut lemma = lemma.clone();
    for (name, kind) in &lemma.params {
        if *kind != Kind::Slice(crate::model::Unit::BYTE) {
            continue;
        }
        let at = "octet".to_string();
        let index = Box::new(Expr::Name(at.clone()));
        let byte = Expr::At(name.clone(), index, crate::model::Part::Element);
        let claim = Claim {
            range: Some((at, Expr::Num(0), Expr::Length(name.clone()))),
            guards: Vec::new(),
            goal: Condition(byte, Cmp::Le, Expr::Num(255)),
        };
        lemma.requires.push((lemma.line, claim));
    }
    lemma
}

fn arrange(
    src: &str,
    goal: Goal,
    (tight, deep): (bool, bool),
    probe: &proof::Probe,
) -> Result<Unit, String> {
    let mut function = crate::parse::parse(src)?;
    let drafted = matches!(goal, Goal::Image | Goal::Scalar | Goal::Checked);
    let skipped = match drafted {
        true => function.lit(),
        false => Vec::new(),
    };
    let bare = function.bare().signature;
    bare.called(function.effects)?;
    wipe::check(&bare, function.effects)?;
    if function.helpers.iter().any(|f| f.signature.cleared) {
        return Err("only a public function can be cleared".into());
    }
    if !function.effects && function.helpers.iter().any(|f| f.team.is_some()) {
        return Err("together needs a selected function 'with io'".into());
    }
    let words = match function.effects {
        true => 0,
        false => bare.stacked(),
    };
    inline::expand(&mut function)?;
    prefix::expand(&mut function);
    if function.helpers.iter().all(|f| f.system.is_none()) && function.signature.words.is_empty() {
        function.effects = false;
        function.helpers.iter_mut().for_each(|f| f.effects = false);
    }
    if !probe.typed.is_empty() {
        let helpers = function.helpers.iter_mut().map(|f| &mut f.lemmas);
        for lemmas in helpers.chain([&mut function.lemmas]) {
            let mut known = Vec::new();
            for (i, lemma) in lemmas.iter_mut().enumerate() {
                let above = known
                    .iter()
                    .any(|&j| lemma.steps.iter().any(|s| s.calls(j)));
                if above || probe.typed.contains(&format!("lemma_{}", lemma.name)) {
                    *lemma = typed(lemma).into();
                    known.push(i);
                }
            }
        }
    }
    let function = function;
    if function.others.len() > 1 {
        return Err("a public function returns at most two values".into());
    }
    let checked = goal == Goal::Checked;
    let mut rows = checks::Rows::default();
    rows.untested(&skipped);
    let mut parts = Vec::<Part>::new();
    let mut chains = Vec::<BTreeSet<usize>>::new();
    let mut stage = build::Stage::default();
    let all = function.helpers.iter().chain([&function]);
    for (index, part) in all.enumerate() {
        let private = index < function.helpers.len();
        let mut law = if drafted && private {
            crate::model::outline(part)?
        } else {
            crate::model::declare(part)?
        };
        if private {
            law.library.demand = None;
        }
        if law.reduction.is_some() {
            return Err("the control graph does not support folds yet".into());
        }
        lane::passes(part)?;
        if !private && !part.tables.is_empty() {
            crate::model::declare(&part.bare())?;
        }
        let recursive = part.decreases.is_some();
        if recursive && !private {
            return Err("only a private function can be recursive".into());
        }
        if !part.locals.is_empty() && function.signature.stack.is_none() {
            return Err("a local array needs a stack bound on the selected function".into());
        }
        if part.team.is_some() && function.signature.stack.is_none() {
            return Err("together needs a stack bound on the selected function".into());
        }
        if recursive && function.signature.stack.is_none() {
            return Err("a recursive function needs a stack bound on the selected function".into());
        }
        if let Some(system) = &part.system {
            let flow = build::contract(part, true)?;
            let code = system::code(system);
            chains.push(BTreeSet::new());
            parts.push(Part {
                flow,
                law,
                inner: None,
                code,
                system: Some(system.clone()),
                spent: true,
            });
            continue;
        }
        let known = index + usize::from(recursive);
        let spent = parts.iter().map(|p| p.spent).collect::<Vec<_>>();
        let brief = (private, checked);
        let mut flow = build(
            part,
            &function.helpers[..known],
            private,
            &spent,
            brief,
            &mut stage,
        )?;
        flow.plain = flow.modelled();
        if !drafted && flow.laned() && !flow.plain {
            return Err(format!("{}: {}", part.name, crate::VECTORS));
        }
        flow.strips = strips(part, &function.helpers);
        let used = flow.passes(flow.order[0], None);
        flow.infer();
        if let Some(team) = &part.team {
            let depths = parts.iter().map(|p| p.code.depth).collect::<Vec<_>>();
            let named = |e: String| format!("{}: {e}", part.name);
            let inner = flow
                .depth(&depths, index, 0, (None, 0))
                .map_err(named)?
                .base;
            let code = together::code(part, team, &function.helpers, inner)?;
            parts.push(Part {
                flow,
                law,
                inner: None,
                code,
                system: None,
                spent: used,
            });
            if let Some(part) = parts.last_mut().filter(|_| drafted) {
                part.release();
            }
            continue;
        }
        let tall = function.signature.stack.is_some();
        if checked {
            let hidden = part.tables.len();
            flow.arm((!private).then_some(hidden), &mut rows);
        } else if !part.effects && open(part) && flow.accelerate() {
            flow.infer();
        }
        let calls = flow.blocks.iter().any(|b| matches!(b.end, End::Call(..)));
        let codes = parts.iter().map(|p| &p.code).collect::<Vec<_>>();
        let mode = emit::Mode {
            private,
            roomy: tall || checked,
            recursive,
            upper: tight && private && calls,
            deep,
        };
        let found = flow.emit(&codes, mode);
        let direct = flow.blocks.iter().filter_map(|b| match b.end {
            End::Call(i, ..) => Some(i),
            _ => None,
        });
        let mut below = BTreeSet::new();
        for i in direct {
            below.insert(i);
            below.extend(chains.get(i).into_iter().flatten().copied());
        }
        let named = |e: String| match e.ends_with(emit::PRESSURE) {
            true => format!(
                "{}: {e}{}",
                part.name,
                crowd(&function, &parts, &chains, &below)
            ),
            false => format!("{}: {e}", part.name),
        };
        let mut code = found.map_err(named)?;
        let mut held = code.segments.values().flat_map(|s| s.entry.keys());
        if !drafted && held.any(|x| flow.wide.contains(x)) {
            return Err(format!("{}: {}", part.name, crate::VECTORS));
        }
        let depths = codes.iter().map(|c| c.depth).collect::<Vec<_>>();
        let above = wipe::room(&part.signature);
        code.depth = flow
            .depth(&depths, index, code.frame, (part.signature.stack, above))
            .map_err(named)?;
        let inner = (!part.locals.is_empty()).then(|| {
            let mut inner = law.clone();
            for (name, unit, count) in &part.locals {
                inner.signature.add_local(name.clone(), *unit, *count);
            }
            inner
        });
        chains.push(below);
        parts.push(Part {
            flow,
            law,
            inner,
            code,
            system: None,
            spent: used,
        });
        if let Some(part) = parts.last_mut().filter(|_| drafted && private) {
            part.release();
        }
    }
    let needed = parts.last().map_or(0, |p| p.code.depth.base);
    if needed > 0 && function.signature.stack.is_none() && !checked {
        return Err(format!(
            "'{}' needs a stack bound of {needed} bytes",
            function.name
        ));
    }
    let last = parts.len() - 1;
    let mut data = data::Data::new(&function, &parts[last].flow, checked)?;
    data.place(&mut parts)?;
    if drafted {
        let mut unit = proof::unproven(&parts, &data);
        if checked {
            let places = crate::parse::place::Places::of(src);
            let list = data.list(&parts);
            rows.add(&mut unit.image, &list, &places);
            unit.checks = rows.text(&places);
        }
        return Ok(unit);
    }
    proof::crew::check(&parts)?;
    let calls = parts.iter().any(|p| p.system.is_some());
    for part in parts.iter_mut().filter(|p| calls && p.system.is_none()) {
        for (&k, segment) in &mut part.code.segments {
            let state = part.flow.blocks[k].state.iter().enumerate();
            let state = state.map(|(j, &x)| (x, crate::arm::FUEL + j as crate::arm::Reg));
            segment.entry.extend(state);
        }
    }
    proof::unit(
        &mut parts,
        &data,
        &function,
        words,
        (goal != Goal::Outline, goal == Goal::Apart),
        probe,
    )
}

fn crowd(
    function: &crate::parse::Function,
    parts: &[Part],
    chains: &[BTreeSet<usize>],
    below: &BTreeSet<usize>,
) -> String {
    let mut held = BTreeSet::new();
    let mut shares = Vec::new();
    for &i in below {
        let mut own = parts.get(i).map_or_else(BTreeSet::new, |p| p.code.places());
        for &j in &chains[i] {
            own.retain(|r| !parts[j].code.places().contains(r));
        }
        held.extend(own.iter().copied());
        if !own.is_empty() {
            shares.push((own.len(), function.helpers[i].name.as_str()));
        }
    }
    shares.sort_unstable_by(|a, b| b.cmp(a));
    let shares = shares
        .iter()
        .take(6)
        .map(|(n, name)| format!("'{name}' {n}"));
    let shares = shares.collect::<Vec<_>>().join(", ");
    match held.len() {
        0 => String::new(),
        n => format!(
            ". The functions called from here hold {n} of {} places: {shares}",
            emit::PLACES
        ),
    }
}

fn open(function: &crate::parse::Function) -> bool {
    let mut ends = function.ensures.iter().map(|(_, c)| c);
    ends.all(|c| !c.searches() || c.sought().is_some())
}

pub(crate) fn scans(src: &str) -> bool {
    let Ok(function) = crate::parse::parse(src) else {
        return false;
    };
    if function.signature.stack.is_some() || !open(&function) {
        return false;
    }
    let known = function.helpers.len();
    build(
        &function,
        &function.helpers[..known],
        false,
        &[],
        (false, false),
        &mut build::Stage::default(),
    )
    .is_ok_and(|mut flow| {
        flow.infer();
        flow.accelerate()
    })
}

pub(crate) fn library(function: &crate::parse::Function) -> Result<crate::model::Library, String> {
    let example = function.example()?;
    let given = function.requires.iter().all(|(_, c)| c.plain().is_some());
    let plain_ends = !function.ensures.iter().any(|(_, c)| c.specified());
    let within = function.helpers.iter().all(|f| f.system.is_none());
    if given && plain_ends && within && function.others.is_empty() {
        return Ok(crate::model::Library {
            example,
            ..Default::default()
        });
    }
    let mut flow = build::contract(function, false)?;
    let claims = std::mem::take(&mut flow.ensures);
    let lines = flow.blocks[0].stated.iter().map(|x| x.0).collect();
    let stated = flow.blocks[0].stated.iter();
    let needs = stated.map(|(_, c)| c.clone()).collect::<Vec<_>>();
    Ok(crate::model::Library {
        example,
        lines,
        definitions: flow.library(),
        functions: flow
            .specs
            .iter()
            .map(|d| (d.name.clone(), d.formals().join(" ")))
            .collect(),
        clauses: claims
            .iter()
            .map(|claim| flow.announce(claim, &plain))
            .collect(),
        needs: needs
            .iter()
            .map(|claim| flow.announce(claim, &plain))
            .collect(),
        demand: (!needs.is_empty()).then(|| sample::Demand::new(flow.clone(), needs)),
    })
}

pub fn sizes(src: &str) -> Result<Vec<Option<u64>>, String> {
    use crate::model::Cmp;
    use crate::parse::{constant, Expr};
    let function = crate::parse::parse(src)?.bare();
    let rooms = function.signature.real().skip(1);
    let size = |name: &str| {
        function.requires.iter().find_map(|(_, claim)| {
            let whole = claim.range.is_none() && claim.guards.is_empty();
            let (count, length) = match (&claim.goal.0, &claim.goal.2) {
                (Expr::Length(x), n) | (n, Expr::Length(x)) => (n, x),
                _ => return None,
            };
            let fixed = whole && claim.goal.1 == Cmp::Eq && length == name;
            fixed.then(|| constant::value(count).ok())?
        })
    };
    Ok(rooms.map(|b| size(&b.name)).collect())
}

pub fn fits(src: &str, rooms: &[u64]) -> Result<(), String> {
    let function = crate::parse::parse(src)?;
    let flow = build::contract(&function.bare(), false)?;
    let given = |r: usize| match r {
        crate::model::WORDS.. => Some(0),
        2.. if r % 2 == 1 => rooms.get(r / 2 - 1).copied(),
        _ => None,
    };
    let look = |gap: &sample::Gap| match *gap {
        sample::Gap::Argument(r) => given(r),
        sample::Gap::Byte(region, _) => given(region.length()).map(|_| 0),
        _ => None,
    };
    for (line, claim) in flow.duties.clone() {
        let demand = sample::Demand::new(flow.clone(), vec![claim]);
        let why = match demand.holds(&look) {
            Ok(()) => continue,
            Err(sample::Gap::Invalid) => "does not hold for these rooms",
            Err(_) => "depends on the arguments, which the start code does not check",
        };
        return Err(format!("line {line}: the 'requires' {why}"));
    }
    Ok(())
}

impl Flow {
    fn depth(
        &self,
        callees: &[emit::Depth],
        own: usize,
        frame: u16,
        (bound, above): (Option<u64>, u64),
    ) -> Result<emit::Depth, String> {
        let frame = u64::from(frame);
        let mut inner = 0;
        for &k in &self.order {
            let End::Call(index, ..) = self.blocks[k].end else {
                continue;
            };
            if index == own {
                continue;
            }
            let depth = callees[index];
            let height = self.blocks[k].height.and_then(|x| self.number(x));
            inner = inner.max(match (depth.unit, height, bound) {
                (0, ..) => depth.base,
                (unit, Some(n), _) => {
                    let all = unit.checked_mul(n).and_then(|n| n.checked_add(depth.base));
                    all.ok_or("the stack exceeds the address space")?
                }
                (_, None, Some(_)) => depth.base,
                _ => return Err("the depth of a call varies, so state a stack bound here".into()),
            });
        }
        let base = frame + inner;
        let unit = if self.measure.is_some() { frame } else { 0 };
        match bound {
            None => Ok(emit::Depth { unit, base }),
            Some(_) if unit > 0 => {
                Err("the measure of a recursive function bounds its stack already".into())
            }
            Some(n) if base + above > n && self.checks.is_empty() => {
                Err(format!("needs {} {EXCEEDED} {n}", base + above))
            }
            Some(n) => Ok(emit::Depth {
                unit,
                base: base.max(n.saturating_sub(above)),
            }),
        }
    }
}
