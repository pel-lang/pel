use super::*;
use crate::model::Width;
use crate::parse::Expr;

#[derive(Clone)]
pub(super) struct Part {
    pub(super) flow: Flow,
    pub(super) law: Declaration,
    pub(super) inner: Option<Declaration>,
    pub(super) code: emit::Code,
    pub(super) system: Option<crate::parse::System>,
    pub(super) spent: bool,
    pub(super) calm: bool,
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
        flow.arithmetic_steps = BTreeMap::new();
        flow.lane_steps = BTreeMap::new();
        self.law.library = crate::model::Library::default();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goal {
    Image,
    Scalar,
    Checked,
    Needed,
    Outline,
    Proof,
    Execution,
    Events,
    Process(LinuxEntry),
    Prefixes(Option<LinuxEntry>),
    Apart,
    Feedback,
    Program(crate::parse::Kernel, RunChecks),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunChecks {
    None,
    All,
    Needed,
}

impl Goal {
    pub(crate) fn records(self) -> bool {
        matches!(self, Self::Events | Self::Process(_) | Self::Prefixes(_))
    }

    pub(crate) fn prefixes(self) -> bool {
        matches!(self, Self::Prefixes(_))
    }

    pub fn for_system(self, system: &str) -> Result<Self, String> {
        let target = match system {
            "linux" => crate::parse::Kernel::Linux,
            "macos" => crate::parse::Kernel::Macos,
            _ => return Err(format!("unknown target system '{system}'")),
        };
        let checks = match self {
            Goal::Image => RunChecks::None,
            Goal::Checked => RunChecks::All,
            Goal::Needed => RunChecks::Needed,
            _ => return Err("a target system is for building programs".into()),
        };
        Ok(Self::Program(target, checks))
    }

    pub(crate) fn split(self) -> (Self, Option<crate::parse::Kernel>) {
        let Self::Program(target, checks) = self else {
            return (self, None);
        };
        let goal = match checks {
            RunChecks::None => Self::Image,
            RunChecks::All => Self::Checked,
            RunChecks::Needed => Self::Needed,
        };
        (goal, Some(target))
    }
}

const EXCEEDED: &str = "bytes of stack, but the bound is";

const BRIEF: usize = 50_000_000;

pub fn constants(src: &str) -> Result<Vec<(String, Vec<u8>)>, String> {
    let function = crate::parse::parse(src)?;
    let flow = build::contract(&function, false)?;
    let data = super::data::Data::new(&function, &flow, false)?;
    let named = data.blocks.iter().filter(|b| b.beside.is_some());
    Ok(named.map(|b| (b.name.clone(), b.held())).collect())
}

const EDIT: usize = 1_000_000;

#[derive(Default)]
pub struct Feedback {
    edits: cache::Edits,
    helpers: std::cell::RefCell<Helpers>,
    previous: Option<(String, String)>,
}

impl Feedback {
    pub fn search(&mut self, src: String) -> Result<String, String> {
        if let Some((_, text)) = self.previous.as_ref().filter(|(last, _)| last == &src) {
            return Ok(format!("unchanged\n{text}"));
        }
        let places = crate::parse::place::Places::of(&src);
        let run = |fine| {
            self.edits.run(fine, |memo| {
                compact(
                    &src,
                    Goal::Feedback,
                    &BTreeSet::new(),
                    Some(usize::MAX),
                    (None, Some(EDIT), fine),
                    memo,
                    (&separate::Plan::default(), Some(&self.helpers)),
                )
            })
        };
        let found = refined(run);
        if crate::heap::gave() {
            self.edits = cache::Edits::default();
            self.helpers = std::cell::RefCell::default();
        }
        let found = found.map_err(|e| places.told(&e))?;
        let text = places.table(&found.left, '\t', 0);
        let (helpers, all) = self.helpers.borrow().metrics();
        let searches = self.edits.metrics();
        let reply = format!("{helpers}/{all} helpers, {searches} reused\n{text}");
        if !crate::heap::gave() {
            self.previous = Some((src, text));
        }
        Ok(reply)
    }
}

pub fn placed(src: &str, actual: Vec<u8>) -> Result<Unit, String> {
    let plan = placement::Request::plan(src, actual)?;
    prepared(src, Goal::Execution, &plan)
}

pub fn compile(src: &str, goal: Goal) -> Result<Unit, String> {
    prepared(src, goal, &separate::Plan::default())
}

fn prepared(src: &str, goal: Goal, plan: &separate::Plan) -> Result<Unit, String> {
    let selected = match goal {
        Goal::Execution => Some(super::behavior(src)?),
        Goal::Events => Some(super::events(src)?),
        Goal::Process(entry) => Some(super::process(src, entry)?),
        Goal::Prefixes(entry) => Some(super::prefixes(src, entry)?),
        _ => None,
    };
    let unit = refined(|fine| compiled(src, goal, fine, plan))?;
    if let Some(selected) = selected {
        if selected.reference != unit.reference || selected.demands != unit.demands {
            return Err(
                "the optimized graph needs a separate proof against the selected execution".into(),
            );
        }
    }
    Ok(unit)
}

fn refined<T>(mut run: impl FnMut(bool) -> Result<T, String>) -> Result<T, String> {
    let made = run(false);
    let outside = |e: &String| e.contains(super::carry::OUTSIDE);
    match made.as_ref().err().filter(|e| outside(e)) {
        None => made,
        Some(_) => run(true).or_else(|e| if outside(&e) { Err(e) } else { made }),
    }
}

fn compiled(src: &str, goal: Goal, fine: bool, plan: &separate::Plan) -> Result<Unit, String> {
    let memo = &cache::Memo::default();
    if goal == Goal::Feedback {
        return attempted(src, goal, (None, Some(EDIT), fine), memo, plan);
    }
    if !matches!(
        goal,
        Goal::Proof
            | Goal::Apart
            | Goal::Execution
            | Goal::Events
            | Goal::Process(_)
            | Goal::Prefixes(_)
    ) {
        return attempted(src, goal, (None, None, fine), memo, plan);
    }
    let brief = Some(BRIEF);
    let mut first = attempted(src, goal, (None, brief, fine), memo, plan)?;
    if first.lacking.is_empty() {
        return Ok(first);
    }
    (first.candidate, first.files) = (String::new(), Vec::new());
    if !fine && first.finer {
        let next = attempted(src, goal, (None, brief, true), memo, plan);
        if let Some(next) = next
            .ok()
            .filter(|next| next.lacking.is_empty() && next.image == first.image)
        {
            return Ok(next);
        }
    }
    suspect(src, &first, None);
    let effort = crate::switch::number("PEL_FIND");
    let mut asked = grow::Asked::new(&first, effort);
    let same = |next: &Unit| next.image == first.image;
    let closer = |next: &Unit| same(next) && next.lacking.len() < first.lacking.len();
    let near = attempted(src, goal, (Some(&asked), brief, fine), memo, plan);
    let near = near.ok().filter(closer);
    let left = near.as_ref().map(|next| next.lacking.len());
    if let Some(next) = near.filter(|_| left == Some(0)) {
        return Ok(next);
    }
    suspect(src, &first, asked.hopeless());
    let haste = super::facts::Licence::Haste.open();
    if haste && super::facts::scalar(|| fails(src, goal, &first, fine)) {
        return Ok(first);
    }
    let long = left.map(|_| attempted(src, goal, (Some(&asked), None, fine), memo, plan));
    let long = long.and_then(Result::ok).filter(same);
    if let Some(mut found) = long {
        found.reasons = asked.noted(&found.reasons);
        return Ok(found);
    }
    let mut found = attempted(src, goal, (None, None, fine), memo, plan)?;
    if found.lacking.is_empty() {
        return Ok(found);
    }
    if found.lacking != first.lacking {
        asked = grow::Asked::new(&found, effort);
    }
    asked.vain = true;
    if let Ok(next) = attempted(src, goal, (Some(&asked), None, fine), memo, plan) {
        if next.lacking.len() < found.lacking.len() && next.image == found.image {
            found = next;
        }
    }
    found.reasons = asked.noted(&found.reasons);
    Ok(found)
}

fn fails(src: &str, goal: Goal, first: &Unit, fine: bool) -> bool {
    let plan = &separate::Plan::default();
    let memo = &cache::Memo::default();
    let Ok(plain) = attempted(src, Goal::Image, (None, None, fine), memo, plan) else {
        return false;
    };
    if plain.image == first.image {
        return false;
    }
    let brief = Some(BRIEF);
    let Ok(plain) = attempted(src, goal, (None, brief, fine), memo, plan) else {
        return false;
    };
    if !lacks(&plain) || memo.tired() {
        return false;
    }
    let asked = grow::Asked::new(&plain, crate::switch::number("PEL_FIND"));
    let next = attempted(src, goal, (Some(&asked), brief, fine), memo, plan);
    next.is_ok_and(|next| lacks(&next)) && !memo.tired()
}

fn lacks(found: &Unit) -> bool {
    let lemma = |n: usize| {
        let own = format!("{n}\t");
        let row = found.origins.lines().find(|r| r.starts_with(&own));
        row.is_some_and(|r| r.split('\t').nth(2) == Some("Lemma"))
    };
    found.lacking.iter().any(|(n, _)| !lemma(*n))
}

fn suspect(src: &str, found: &Unit, hard: Option<usize>) {
    let first = found.lacking.iter().find(|(n, _)| hard == Some(*n));
    let row = first.or(found.lacking.first());
    if let Some((n, text)) = row.filter(|_| crate::switch::early()) {
        announce(src, &found.origins, *n, text);
    }
}

pub(super) fn announce(src: &str, origins: &str, goal: usize, text: &str) {
    let own = format!("{goal}\t");
    let Some(origin) = origins.lines().find(|r| r.starts_with(&own)) else {
        return;
    };
    let cells = origin.split('\t').collect::<Vec<_>>();
    let places = crate::parse::place::Places::of(src);
    let line = cells[1].parse().map(|n| places.line(n));
    let line = line.map_or_else(|_| cells[1].to_string(), |n| n.to_string());
    eprintln!(
        "\u{1d}{line}\t{}\t{}",
        places.told(cells[2]),
        places.told(text)
    );
}

type Asked<'a> = (Option<&'a grow::Asked>, Option<usize>, bool);

fn attempted(
    src: &str,
    goal: Goal,
    grown: Asked,
    memo: &cache::Memo,
    plan: &separate::Plan,
) -> Result<Unit, String> {
    let (mut typed, mut limit) = (BTreeSet::new(), usize::MAX);
    let mut found = compact(src, goal, &typed, Some(limit), grown, memo, (plan, None))?;
    for _ in 0..ROUNDS {
        if !found.partial {
            return Ok(found);
        }
        limit = found.unsolved;
        let mut wider = typed.clone();
        wider.extend(found.failed);
        found = match compact(src, goal, &wider, Some(limit), grown, memo, (plan, None)) {
            Ok(next) if !next.partial || next.unsolved < limit => next,
            _ => break,
        };
        typed = wider;
    }
    compact(src, goal, &typed, None, grown, memo, (plan, None))
}

pub(super) fn separate(src: &str, goal: Goal, plan: &separate::Plan) -> Result<Unit, String> {
    compact(
        src,
        goal,
        &BTreeSet::new(),
        None,
        (None, None, false),
        &cache::Memo::default(),
        (plan, None),
    )
}

fn compact(
    src: &str,
    goal: Goal,
    typed: &BTreeSet<String>,
    limit: Option<usize>,
    grown: Asked,
    memo: &cache::Memo,
    (separate, reuse): (&separate::Plan, Option<&std::cell::RefCell<Helpers>>),
) -> Result<Unit, String> {
    let bare = std::cell::RefCell::default();
    let (grown, purse, fine) = grown;
    let probe = proof::Probe {
        separate,
        typed,
        limit,
        grown,
        purse: purse.unwrap_or(usize::MAX),
        fine,
        memo,
        src,
        bare: &bare,
        reuse,
    };
    layout(goal, &probe, false).map(|(unit, _)| unit)
}

pub(crate) fn measured(src: &str) -> Result<(Unit, u64), String> {
    refined(|fine| {
        let probe = proof::Probe {
            src,
            separate: &Default::default(),
            typed: &Default::default(),
            limit: None,
            grown: None,
            purse: usize::MAX,
            fine,
            memo: &Default::default(),
            bare: &Default::default(),
            reuse: None,
        };
        layout(Goal::Image, &probe, true)
    })
}

fn layout(goal: Goal, probe: &proof::Probe, measure: bool) -> Result<(Unit, u64), String> {
    let src = probe.src;
    let settle = |deep| {
        let plan = |tight| loop {
            let before = probe.bare.borrow().len();
            let made = allocate(
                if adopt::window().is_some() && adopt::alone() {
                    adopt::declaration(src)?
                } else {
                    crate::parse::observed(src, goal.prefixes())?
                },
                goal,
                (tight, deep),
                probe,
                measure,
            );
            if made.is_ok() || probe.bare.borrow().len() == before {
                return made;
            }
        };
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
    };
    match settle(true) {
        Err(e) if e.contains(EXCEEDED) => {
            let told = |again: String| match again.contains(emit::PRESSURE) {
                true => e,
                false => again,
            };
            settle(false).map_err(told)
        }
        found => found,
    }
}

fn startable(function: &crate::parse::Function) -> Result<(), String> {
    let mut open = Vec::new();
    for (k, spec) in function.specs.iter().enumerate() {
        let inner = |j: &usize| super::spec::recursive(&spec.body, *j);
        if !spec.rules.is_empty() || open.iter().any(inner) {
            open.push(k);
        }
    }
    for (line, claim) in &function.requires {
        let ends = claim.range.iter().flat_map(|(_, a, b)| [a, b]);
        let tests = claim.guards.iter().chain([&claim.goal]);
        let mut all = tests.flat_map(|c| [&c.0, &c.2]).chain(ends);
        let own = all.find_map(|e| open.iter().find(|k| super::spec::calls(e, **k)));
        if let Some(&k) = own {
            let name = &function.specs[k].name;
            return Err(format!("line {line}: '{name}' is given by rules, a public 'requires' cannot ask for it yet"));
        }
    }
    Ok(())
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

pub(super) fn arranged(
    function: crate::parse::Function,
    goal: Goal,
    mode: (bool, bool),
    probe: &proof::Probe,
) -> Result<Unit, String> {
    allocate(function, goal, mode, probe, false).map(|(unit, _)| unit)
}

fn allocate(
    mut function: crate::parse::Function,
    goal: Goal,
    (tight, deep): (bool, bool),
    probe: &proof::Probe,
    measure: bool,
) -> Result<(Unit, u64), String> {
    let src = probe.src;
    let (goal, target) = goal.split();
    if probe.fine {
        let own = std::iter::once(&mut function.specs);
        let all = own.chain(function.helpers.iter_mut().map(|f| &mut f.specs));
        for spec in all.flatten() {
            std::sync::Arc::make_mut(spec).fine = true;
        }
    }
    let drafted = matches!(
        goal,
        Goal::Image | Goal::Scalar | Goal::Checked | Goal::Needed
    );
    let kernel = pages::target(&function, drafted, target)?;
    adopt::turned(&mut function);
    let own = &function.signature;
    let shaded = own.buffers.iter().any(|b| b.shade()) || own.scalars.iter().any(|s| s.shade());
    let skipped = match drafted {
        true => function.lit(),
        false => Vec::new(),
    };
    startable(&function)?;
    let bare = function.bare().signature;
    bare.called(function.effects)?;
    wipe::check(&bare, function.effects)?;
    if function.helpers.iter().any(|f| f.signature.cleared) {
        return Err("only a public function can be cleared".into());
    }
    if !function.effects && function.helpers.iter().any(|f| f.team.is_some()) {
        return Err("together needs a selected function 'with io'".into());
    }
    let words = if adopt::window().is_some() {
        0
    } else {
        bare.stacked()
    };
    let mut facts = inline::expand(&mut function, probe.separate)?;
    prefix::expand(&mut function);
    if kernel.is_none()
        && function.helpers.iter().all(|f| f.system.is_none())
        && function.signature.words.is_empty()
    {
        function.effects = false;
        function.helpers.iter_mut().for_each(|f| f.effects = false);
    }
    let grown = match probe.grown {
        Some(asked) => asked.put(&mut function, probe)?,
        None => String::new(),
    };
    if even::wanted() {
        for f in &mut function.helpers {
            let often = even::tiny(f);
            even::soften(&even::Narrow::of(f), &mut f.body, often);
        }
        even::soften(&even::Narrow::of(&function), &mut function.body, false);
        for f in function.helpers.iter().chain([&function]) {
            even::told(&f.body, &mut facts);
        }
    }
    if !probe.typed.is_empty() {
        let helpers = function.helpers.iter_mut().map(|f| &mut f.lemmas);
        for lemmas in helpers.chain([&mut function.lemmas]) {
            let mut known = Vec::new();
            for (i, lemma) in lemmas.iter_mut().enumerate() {
                let above = known
                    .iter()
                    .any(|&j| lemma.steps.iter().any(|s| s.calls(j)));
                if lemma.rule.is_none()
                    && (above || probe.typed.contains(&format!("lemma_{}", lemma.name)))
                {
                    *lemma = typed(lemma).into();
                    known.push(i);
                }
            }
        }
    }
    frame::policy(&function, drafted && adopt::given().is_none())?;
    if function.others.len() > 1 && function.signature.cleared {
        return Err("a cleared function returns at most two values".into());
    }
    let checked = matches!(goal, Goal::Checked | Goal::Needed);
    let early = match goal {
        Goal::Needed => early(&function)?,
        _ => Early::default(),
    };
    let mut rows = checks::Rows::default();
    rows.untested(&skipped);
    let mut left = Vec::new();
    let mut parts = Vec::<Part>::new();
    let mut chains = Vec::<BTreeSet<usize>>::new();
    let mut stage = build::Stage::default();
    let mut woven = BTreeSet::new();
    let mut opened = Vec::<turn::Summary>::new();
    let mut reuse = reuse::start(probe, &mut function, goal, (kernel, tight, deep, shaded));
    let function = function;
    let tall = function.signature.stack.is_some() || measure;
    let mut stages = reuse
        .as_mut()
        .map(|cache| cache.stages.take().unwrap_or_default());
    if let Some(held) = &mut stages {
        for stage in held.iter_mut() {
            stage.keep_prefix = goal == Goal::Image;
        }
        held[1].watch_text = goal == Goal::Image;
    }
    let resident = matches!(goal, Goal::Image | Goal::Feedback) && stages.is_some();
    let focus = (reuse.is_some() && goal == Goal::Feedback).then(|| {
        super::only::index(&function)
            .ok()
            .flatten()
            .unwrap_or(function.helpers.len())
    });
    let mut offsets = Vec::new();
    let all = function.helpers.iter().chain([&function]);
    for (index, part) in all.enumerate() {
        if let Some(cache) = &mut reuse {
            cache.before(index, &parts, &opened, &chains, &woven);
            offsets.push(facts.len());
            if let Some(saved) = cache.get(index) {
                parts.push(saved.part(focus.is_some_and(|k| k != index)));
                opened.push(saved.summary.clone());
                chains.push(saved.chain.clone());
                if saved.woven {
                    woven.insert(index);
                }
                facts.push_str(&saved.facts);
                continue;
            }
        }
        let private = index < function.helpers.len();
        let stage = match &mut stages {
            Some(held) => {
                let [public, helpers] = &mut **held;
                if private {
                    helpers
                } else {
                    if goal == Goal::Image {
                        public.share_definitions(helpers, part);
                    }
                    public
                }
            }
            None => &mut stage,
        };
        let mut declare = |f: &crate::parse::Function| {
            if resident {
                crate::model::declare_with(f, || prepared_library(f, stage))
            } else {
                crate::model::declare(f)
            }
        };
        let mut law = if drafted && private {
            crate::model::outline(part)?
        } else {
            declare(part)?
        };
        if private {
            law.library.demand = None;
        }
        if law.reduction.is_some() {
            return Err("the control graph does not support folds yet".into());
        }
        lane::passes(part)?;
        if !private && !part.tables.is_empty() {
            declare(&part.bare())?;
        }
        let recursive = part.decreases.is_some();
        if recursive && !private {
            return Err("only a private function can be recursive".into());
        }
        if !part.locals.is_empty() && !tall {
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
            opened.push(None);
            parts.push(Part {
                flow,
                law,
                inner: None,
                code,
                system: Some(system.clone()),
                spent: !goal.records() || goal.prefixes(),
                calm: false,
            });
            continue;
        }
        let known = index + usize::from(recursive);
        let spent = parts.iter().map(|p| p.spent).collect::<Vec<_>>();
        let brief = (private, checked);
        let isolated = probe.separate.body(part);
        let declaration = isolated.filter(|_| !drafted).map(|_| {
            let mut declaration = part.clone();
            adopt::signature_only(&mut declaration);
            declaration
        });
        let mut flow = build(
            declaration.as_ref().unwrap_or(part),
            &function.helpers[..known],
            private,
            &spent,
            brief,
            stage,
        )?;
        if !drafted && law.library.example.is_empty() {
            for block in &flow.blocks {
                let End::Call(index, args, _) = &block.end else {
                    continue;
                };
                let Some(callee) = parts.get(*index) else {
                    continue;
                };
                if args.len() == callee.law.signature.slots() {
                    law.suggest(&callee.law, |slot| match flow.node(*args.get(slot)?) {
                        Node::Arg(actual) => Some(actual),
                        _ => None,
                    });
                }
            }
        }
        flow.strips = strips(part, &function.helpers);
        flow.shaded = shaded;
        opened.push(
            match blocks::wanted() && !part.effects && part.team.is_none() && flow.sums_up() {
                true => flow.clone().summary(8, &opened),
                false => None,
            },
        );
        let used = (!goal.records() || goal.prefixes()) && flow.passes(flow.order[0], None);
        flow.infer();
        if let Some(team) = &part.team {
            let depths = parts.iter().map(|p| p.code.depth).collect::<Vec<_>>();
            let named = |e: String| format!("line {}: {}: {e}", part.line, part.name);
            let inner = flow
                .depth(&depths, index, 0, (None, 0))
                .map_err(named)?
                .base;
            let code = together::code(part, team, &function.helpers, inner)?;
            if checked {
                for (line, _) in &part.ensures {
                    rows.unchecked(*line, "postcondition");
                }
            }
            parts.push(Part {
                flow,
                law,
                inner: None,
                code,
                system: None,
                spent: used,
                calm: false,
            });
            if let Some(part) = parts.last_mut().filter(|_| drafted) {
                part.release();
            }
            continue;
        }
        if checked {
            for lemma in &part.lemmas {
                if lemma.line > 0 {
                    rows.unchecked(lemma.line, "lemma");
                }
            }
            for &k in &flow.order {
                let End::Call(i, _, to) = flow.blocks[k].end else {
                    continue;
                };
                let known = flow.blocks[k].height.and_then(|x| flow.number(x));
                if i != index && parts[i].code.depth.unit > 0 && known.is_none() {
                    rows.unchecked(flow.blocks[to].line, "stack");
                }
            }
            let hidden = entry(&function, index);
            let done = match early.open.get(&index) {
                Some(open) => flow.sieve(&law.signature, open, &early.loose),
                None => BTreeSet::new(),
            };
            let armed = flow.arm(hidden, &done, &mut rows);
            let gaps = armed.left.iter().enumerate();
            let gaps = gaps.map(|(i, left)| flow.lacking(left, i < armed.entry));
            left.push((part.name.clone(), gaps.collect()));
        } else if !part.effects && blocks::wanted() && flow.loops() {
            let bare = probe.bare.borrow().contains(&part.name);
            let mut with = flow.clone();
            with.single = probe.grown.map_or_else(BTreeMap::new, |g| g.single.clone());
            let made = !bare && with.weave(&opened);
            let mut told = std::mem::take(&mut with.licences);
            if made {
                flow = with;
            }
            if bare {
                let line = part.line;
                told.push(format!("{line}\tone by one\tthe registers are needed by '{}' and the functions around it\n", part.name));
            }
            if made {
                woven.insert(index);
                flow.infer();
            } else if open(part) && flow.accelerate() {
                let more = std::mem::take(&mut flow.licences);
                let line = |row: &String| row.split('\t').next().map(str::to_string);
                told.retain(|row| !more.iter().any(|other| line(other) == line(row)));
                told.extend(more);
                flow.infer();
            }
            facts.extend(told);
        } else if !part.effects && open(part) && flow.accelerate() {
            facts.extend(std::mem::take(&mut flow.licences));
            flow.infer();
        }
        if probe.separate.has_entry(&part.name) {
            opened[index] = None;
        }
        if let Some(body) = isolated.filter(|_| drafted) {
            let code = body.code();
            chains.push(BTreeSet::new());
            let mut selected = Part {
                flow,
                law,
                inner: None,
                code,
                system: None,
                spent: used,
                calm: false,
            };
            selected.release();
            parts.push(selected);
            continue;
        }
        let calls = flow.blocks.iter().any(|b| matches!(b.end, End::Call(..)));
        let codes = parts.iter().map(|p| &p.code).collect::<Vec<_>>();
        let helper = private || probe.separate.request.as_ref().is_some_and(|r| r.helper());
        let mode = emit::Mode {
            private: helper,
            roomy: tall || checked || adopt::given().is_some(),
            recursive,
            upper: tight && helper && calls,
            deep,
        };
        let found = match flow.emit(&codes, mode) {
            Err(e) if adopt::given().is_some() && emit::crowded(&e) => Ok(flow.unplaced()),
            found => found,
        };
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
            true => {
                let own = format!("line {}", part.line);
                let (place, text) = e.split_once(": ").unwrap_or((&own, &e));
                let all = crowd(&function, &parts, &chains, &below);
                format!("{place}: {}: {text}{all}", part.name)
            }
            false => proof::gap(src, part.line, format!("{}: {e}", part.name)),
        };
        if found.as_ref().is_err_and(|e| emit::crowded(e)) {
            let taken = |&&i: &&usize| parts.get(i).map_or(usize::MAX, |p| p.code.places().len());
            let near = woven.iter().filter(|&&i| i == index || below.contains(&i));
            if let Some(&i) = near.max_by_key(taken) {
                let name = parts.get(i).map_or(&part.name, |p| &p.law.name);
                probe.bare.borrow_mut().insert(name.clone());
            }
        }
        let mut code = found.map_err(named)?;
        if !flow.arithmetic_steps.is_empty() {
            facts.extend(std::mem::take(&mut flow.licences));
        }
        let depths = codes.iter().map(|c| c.depth).collect::<Vec<_>>();
        let above = wipe::room(&part.signature);
        let frame = u64::from(code.frame);
        if let Some(kernel) = kernel.filter(|_| !part.pages.is_empty()) {
            flow.resources.wrap(&mut code, part, kernel)?;
        }
        code.depth = flow
            .depth(&depths, index, frame, (part.signature.stack, above))
            .map_err(named)?;
        let bound = part.signature.stack;
        if checked && part.signature.cleared {
            rows.unchecked(part.body.first().map_or(0, |l| l.0), "cleared");
        }
        if checked && bound.is_some_and(|n| code.depth.base > n) {
            rows.unchecked(part.body.first().map_or(0, |l| l.0), "stack");
        }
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
            calm: false,
        });
        if let Some(body) = isolated {
            body.attach(&mut parts[index])?;
        }
        if let Some(part) = parts.last_mut().filter(|_| drafted && private) {
            part.release();
        }
    }
    if let Some(cache) = &mut reuse {
        cache.stages = stages;
        cache.retain_helpers(
            &function.helpers,
            &parts,
            &opened,
            &chains,
            &woven,
            (&facts, &offsets),
        );
    }
    let needed = parts.last().map_or(0, |p| p.code.depth.base);
    if needed > 0 && !tall && !checked && adopt::given().is_none() {
        return Err(format!(
            "'{}' needs a stack bound of {needed} bytes",
            function.name
        ));
    }
    if let Some(bytes) = adopt::given().filter(|_| !drafted) {
        let [part] = &mut parts[..] else {
            return Err("only a function without calls is compared with other code".into());
        };
        let said = |e: &Expr| matches!(e, Expr::Name(own) if own.starts_with("result"));
        let free = !function.ensures.iter().any(|(_, c)| c.any(said));
        let free = free && function.results() == [Width::Word] || adopt::alone();
        adopt::adopt(part, bytes, free, &function)?;
        super::order::intervals(&mut part.flow, &function)?;
    }
    let last = parts.len() - 1;
    let mut data = data::Data::new(&function, &parts[last].flow, checked)?;
    probe.separate.retain_calls(&mut parts)?;
    data.place(&mut parts)?;
    if let Some(request) = &probe.separate.request {
        request.arrange(&mut data, &mut parts)?;
    }
    probe.separate.place(&parts)?;
    if drafted {
        let mut unit = proof::unproven(&parts, &data);
        if checked {
            let places = crate::parse::place::Places::of(src);
            let list = data.list(&parts);
            rows.add(&mut unit.image, &list, &places);
            unit.checks = rows.text(&places);
            unit.left = left::report(&left, early.tests, &places);
        }
        unit.facts = facts;
        return Ok((unit, needed));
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
    let mut declarations = match goal {
        Goal::Proof
        | Goal::Apart
        | Goal::Execution
        | Goal::Events
        | Goal::Process(_)
        | Goal::Prefixes(_)
            if function.system.is_none() =>
        {
            stage.declarations()
        }
        _ => None,
    };
    let mut unit = proof::unit(
        &mut parts,
        &data,
        &function,
        declarations.as_mut(),
        words,
        goal,
        probe,
    )?;
    if goal == Goal::Feedback {
        if let Some(mut cache) = reuse {
            cache.restore(parts);
        }
        return Ok((unit, needed));
    }
    let texts = unit.files.iter().map(|f| f.text.as_str());
    let texts = texts.chain([unit.candidate.as_str()]).collect::<Vec<_>>();
    unit.found = grown + &super::keep::told(&function, &texts);
    unit.found += &super::climb::told(&function.name, &texts, (&unit.origins, &unit.reasons));
    unit.facts = facts;
    Ok((unit, needed))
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

fn entry(function: &crate::parse::Function, index: usize) -> Option<usize> {
    let part = function.helpers.get(index).unwrap_or(function);
    let mut teams = function.helpers.iter().filter_map(|f| f.team.as_ref());
    let outside = index == function.helpers.len() || teams.any(|t| t.piece == part.name);
    outside.then_some(part.tables.len())
}

#[derive(Default)]
struct Early {
    open: BTreeMap<usize, sieve::Places>,
    loose: sieve::Loose,
    tests: usize,
}

fn early(function: &crate::parse::Function) -> Result<Early, String> {
    let (mut out, mut spent) = (Early::default(), Vec::new());
    let mut stage = build::Stage::default();
    let last = function.helpers.len();
    for (index, part) in function.helpers.iter().chain([function]).enumerate() {
        if part.system.is_some() {
            spent.push(true);
            continue;
        }
        let known = index + usize::from(part.decreases.is_some());
        let private = index < last;
        let helpers = &function.helpers[..known];
        let mut flow = build(part, helpers, private, &spent, (private, true), &mut stage)?;
        spent.push(flow.passes(flow.order[0], None));
        if part.team.is_some() {
            let own = (0..part.ensures.len()).map(|j| sieve::Clause::Ensures(index, j));
            out.loose.extend(own);
            continue;
        }
        let hidden = entry(function, index);
        let mut rows = checks::Rows::default();
        let armed = flow.arm(hidden, &BTreeSet::new(), &mut rows);
        out.tests += rows.tests;
        flow.loosen(&armed.open, &armed.given, &mut out.loose);
        out.open.insert(index, armed.open);
    }
    Ok(out)
}

fn open(function: &crate::parse::Function) -> bool {
    function.reduction.is_none()
        && function
            .ensures
            .iter()
            .all(|(_, c)| !c.searches() || c.sought().is_some())
}

pub(crate) fn iterates(function: &crate::parse::Function) -> bool {
    fn inside(body: &[crate::parse::Line]) -> bool {
        use crate::parse::Stmt;
        body.iter().any(|line| match &line.1 {
            Stmt::For(..) | Stmt::While(..) | Stmt::Loop(..) => true,
            Stmt::If(_, yes, no) => inside(yes) || inside(no),
            _ => false,
        })
    }

    inside(&function.body) && open(function)
}

pub(crate) fn scans(function: &crate::parse::Function) -> bool {
    if function.signature.stack.is_some() || !open(function) {
        return false;
    }
    let known = function.helpers.len();
    build(
        function,
        &function.helpers[..known],
        false,
        &[],
        (false, false),
        &mut build::Stage::default(),
    )
    .is_ok_and(|mut flow| {
        flow.infer();
        flow.has_finite_map()
            || !flow.dispatch_exits.is_empty()
            || blocks::wanted() && flow.weave(&[])
            || flow.accelerate()
    })
}

pub(crate) fn library(function: &crate::parse::Function) -> Result<crate::model::Library, String> {
    prepared_library(function, &mut build::Stage::default())
}

fn prepared_library(
    function: &crate::parse::Function,
    stage: &mut build::Stage,
) -> Result<crate::model::Library, String> {
    let example = function.example()?;
    if function.plain_contract() {
        return Ok(crate::model::Library {
            example,
            ..Default::default()
        });
    }
    let mut flow = build::prepared(function, false, stage)?;
    let claims = std::mem::take(&mut flow.ensures);
    let lines = flow.blocks[0].stated.iter().map(|x| x.0).collect();
    let stated = flow.blocks[0].stated.iter();
    let needs = stated.map(|(_, c)| c.clone()).collect::<Vec<_>>();
    Ok(crate::model::Library {
        example,
        candidates: Vec::new(),
        lines,
        definitions: flow.library(),
        functions: flow
            .specs
            .iter()
            .filter(|d| !d.equates() && !d.locates())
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
    Ok(super::Entry::parse(src, None)?.sizes())
}

pub(super) fn size_hints(function: &crate::parse::Function, fixed: bool) -> Vec<Option<u64>> {
    use crate::model::Cmp;
    use crate::parse::{constant, Expr};
    let rooms = function.signature.real().skip(usize::from(!fixed));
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
    rooms.map(|b| size(&b.name)).collect()
}

pub fn fits(src: &str, rooms: &[u64]) -> Result<(), String> {
    super::Entry::parse(src, None)?.fits(rooms)
}

pub(super) fn fits_contract(flow: &Flow, rooms: &[u64], fixed: bool) -> Result<(), String> {
    if fixed && !matches!(rooms, [1..=0xffff_ffff]) {
        return Err("expected one room of 1 to 4294967295 bytes".into());
    }
    let given = |r: usize| match r {
        0 if fixed => Some(0x1000_0000),
        1 if fixed => Some(rooms[0]),
        _ if fixed && !(crate::model::WORDS..crate::model::WORDS + flow.words).contains(&r) => None,
        crate::model::WORDS.. => Some(0),
        2.. if r % 2 == 1 => rooms.get(r / 2 - 1).copied(),
        _ => None,
    };
    let look = |gap: &sample::Gap| match *gap {
        sample::Gap::Argument(r) => given(r),
        sample::Gap::Byte(region, _) => given(flow.size(region).slot).map(|_| 0),
        _ => None,
    };
    for (line, claim) in flow.duties.clone() {
        let blank = super::span::Span::new(flow, &given, fixed).claim(&claim);
        let demand = sample::Demand::new(flow.clone(), vec![claim]);
        let why = match (blank, demand.holds(&look)) {
            (Some(true), _) | (_, Ok(())) => continue,
            (Some(false), _) => "does not hold for these rooms".into(),
            (_, Err(sample::Gap::Invalid)) => {
                "does not hold for these rooms, or takes too long to decide".into()
            }
            (_, Err(sample::Gap::Long(n))) => format!(
                "is a 'forall' over {n} elements; above {} it must hold for a zero at every index",
                sample::MOST
            ),
            _ if fixed => "is not established by the fixed room".into(),
            _ => "depends on the arguments, which the start code does not check".into(),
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
        frame: u64,
        (bound, above): (Option<u64>, u64),
    ) -> Result<emit::Depth, String> {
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
        let base = frame
            .checked_add(inner)
            .ok_or("the stack exceeds the address space")?;
        let total = base
            .checked_add(above)
            .ok_or("the stack exceeds the address space")?;
        let unit = if self.measure.is_some() { frame } else { 0 };
        match bound {
            None => Ok(emit::Depth { unit, base }),
            Some(_) if unit > 0 => {
                Err("the measure of a recursive function bounds its stack already".into())
            }
            Some(n) if total > n && self.checks.is_empty() => {
                Err(format!("needs {total} {EXCEEDED} {n}"))
            }
            Some(n) => Ok(emit::Depth {
                unit,
                base: base.max(n.saturating_sub(above)),
            }),
        }
    }
}
