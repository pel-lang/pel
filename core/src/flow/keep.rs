use super::grow::fill;
use super::spec::recursive;
use crate::model::{Cmp, Part, Unit, Width};
use crate::parse::turn::visit;
use crate::parse::{Body, Claim, Condition, Expr, Function, Guard, Kind, Lemma, Spec, Step};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::Arc;

pub(super) const BYTES: Kind = Kind::Slice(Unit::BYTE);
const WAYS: usize = 3;
const DEEP: usize = 8;
const PATHS: usize = 64;

pub(super) type Map = BTreeMap<String, Expr>;
type Spot = (usize, usize);

#[derive(Clone)]
pub(super) struct Made {
    pub(super) lemma: Lemma,
    needs: Vec<usize>,
    asked: bool,
}

struct Walk<'a> {
    maker: &'a Maker<'a>,
    this: usize,
    at: usize,
    down: Option<String>,
    fresh: [String; 2],
    reads: Vec<Expr>,
    ends: Vec<Expr>,
    needs: Vec<usize>,
    uneven: bool,
}

struct Maker<'a> {
    specs: &'a [Arc<Spec>],
    made: Vec<Made>,
    first: BTreeMap<Spot, usize>,
    ends: BTreeMap<Spot, Expr>,
}

pub(super) fn name(text: &str) -> Expr {
    Expr::Name(text.into())
}

pub(super) fn plus(a: Expr, b: Expr) -> Expr {
    match (a, b) {
        (Expr::Num(0), x) | (x, Expr::Num(0)) => x,
        (a, b) => Expr::Plus(Box::new(a), Box::new(b)),
    }
}

fn minus(a: Expr, b: Expr) -> Expr {
    match b {
        Expr::Num(0) => a,
        b => Expr::Minus(Box::new(a), Box::new(b)),
    }
}

fn same(a: &Expr, b: &Expr) -> bool {
    format!("{a:?}") == format!("{b:?}")
}

pub(super) fn full(e: &Expr, map: &Map) -> Option<Expr> {
    let mut e = e.clone();
    fill(&mut e, map).then_some(e)
}

fn first(guard: &Guard) -> Option<&str> {
    match guard {
        Guard::Test(_, Condition(Expr::Name(n), Cmp::Eq, Expr::Num(0))) => Some(n),
        _ => None,
    }
}

pub(super) fn falling(spec: &Spec) -> Option<&str> {
    match &spec.body {
        Body::If(guard, ..) => first(guard),
        _ => None,
    }
}

fn raised(e: &Expr, down: &str) -> (Expr, bool) {
    let mut out = e.clone();
    let mut changed = false;
    visit(&mut out, &mut |e| {
        let next = match &*e {
            Expr::Minus(a, one) if matches!(**one, Expr::Num(1)) => match &**a {
                Expr::Name(n) if n == down => Some((**a).clone()),
                Expr::Plus(_, n) if matches!(&**n, Expr::Name(n) if n == down) => {
                    Some((**a).clone())
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(next) = next {
            *e = next;
            changed = true;
        }
    });
    (out, changed)
}

fn atoms(guard: &Guard) -> usize {
    match guard {
        Guard::And(a, b) | Guard::Or(a, b) => atoms(a) + atoms(b),
        Guard::Not(a) => atoms(a),
        _ => 1,
    }
}

fn paths(steps: &[Step]) -> usize {
    let one = |step: &Step| match step {
        Step::If(guard, yes, no) => {
            let sides = paths(yes).saturating_add(paths(no));
            sides.saturating_mul(atoms(guard))
        }
        _ => 1,
    };
    steps.iter().map(one).fold(1, usize::saturating_mul)
}

impl Walk<'_> {
    fn body(&mut self, body: &Body, map: &Map, depth: usize) -> Option<Vec<Step>> {
        if depth > DEEP {
            return None;
        }
        match body {
            Body::Leaf(e) => self.expr(&full(e, map)?, depth),
            Body::Fields(all) => {
                let all = all.iter().map(|b| self.body(b, map, depth));
                Some(all.collect::<Option<Vec<_>>>()?.concat())
            }
            Body::Let(own, e, rest) => {
                let e = full(e, map)?;
                let mut out = self.expr(&e, depth)?;
                let mut map = map.clone();
                map.insert(own.clone(), e);
                out.extend(self.body(rest, &map, depth)?);
                Some(out)
            }
            Body::If(guard, yes, no) => {
                let (guard, mut out) = self.guard(guard, map, depth)?;
                let yes = self.body(yes, map, depth)?;
                let no = self.body(no, map, depth)?;
                if !yes.is_empty() || !no.is_empty() {
                    out.push(Step::If(guard, yes, no));
                }
                Some(out)
            }
        }
    }

    fn guard(&mut self, guard: &Guard, map: &Map, depth: usize) -> Option<(Guard, Vec<Step>)> {
        let mut pair = |a: &Guard, b: &Guard| {
            let (a, mut out) = self.guard(a, map, depth)?;
            let (b, more) = self.guard(b, map, depth)?;
            out.extend(more);
            Some(((Box::new(a), Box::new(b)), out))
        };
        Some(match guard {
            Guard::Test(line, Condition(a, op, b)) => {
                let (a, b) = (full(a, map)?, full(b, map)?);
                let mut out = self.expr(&a, depth)?;
                out.extend(self.expr(&b, depth)?);
                (Guard::Test(*line, Condition(a, *op, b)), out)
            }
            Guard::And(a, b) => {
                let ((a, b), out) = pair(a, b)?;
                (Guard::And(a, b), out)
            }
            Guard::Or(a, b) => {
                let ((a, b), out) = pair(a, b)?;
                (Guard::Or(a, b), out)
            }
            Guard::Not(a) => {
                let (a, out) = self.guard(a, map, depth)?;
                (Guard::Not(Box::new(a)), out)
            }
            Guard::Do(..) => return None,
        })
    }

    fn expr(&mut self, e: &Expr, depth: usize) -> Option<Vec<Step>> {
        let own = self.maker.specs[self.this].params[self.at].0.clone();
        let (mut all, mut out) = (Vec::new(), Vec::<Step>::new());
        visit(&mut e.clone(), &mut |e| all.push(e.clone()));
        for e in all {
            match &e {
                Expr::At(n, index, part) if *n == own => {
                    if *part != Part::Element {
                        return None;
                    }
                    self.reads.push((**index).clone());
                }
                Expr::Length(n) if *n == own => self.uneven = true,
                Expr::Matches(n, ..) if *n == own => return None,
                Expr::Find(..) | Expr::Old(_) => return None,
                Expr::Spec(k, args) => {
                    for step in self.inner(*k, args, depth)? {
                        let text = format!("{step:?}");
                        if out.iter().all(|s| format!("{s:?}") != text) {
                            out.push(step);
                        }
                    }
                }
                _ => {}
            }
        }
        Some(out)
    }

    fn inner(&mut self, k: usize, args: &[Expr], depth: usize) -> Option<Vec<Step>> {
        let maker = self.maker;
        let params = &maker.specs[self.this].params;
        let own = &params[self.at].0;
        let spot = |e: &Expr| match e {
            Expr::Name(n) if n == own => Some(None),
            Expr::Slice(n, a, _) if n == own => Some(Some((**a).clone())),
            _ => None,
        };
        let mut spots = args
            .iter()
            .enumerate()
            .filter_map(|(i, e)| Some((i, spot(e)?)));
        let Some((at, start)) = spots.next() else {
            return Some(Vec::new());
        };
        if spots.next().is_some() {
            return None;
        }
        let [twin, most] = &self.fresh;
        let far = |args: &[Expr], most: Expr| {
            let mut args = args.to_vec();
            let other = match &args[at] {
                Expr::Slice(_, a, b) => Expr::Slice(twin.clone(), a.clone(), b.clone()),
                _ => name(twin),
            };
            args.extend([other, most]);
            args
        };
        if k == self.this {
            if at != self.at || start.is_some() {
                return None;
            }
            let down = self.down.as_deref();
            let fixed = params.iter().zip(args);
            let mut moved = fixed.filter(|(p, e)| !same(e, &name(&p.0)));
            if moved.all(|(p, _)| Some(&*p.0) == down) {
                return Some(Vec::new());
            }
            return Some(vec![Step::Call(
                maker.made.len(),
                far(args, name(most)),
                None,
            )]);
        }
        let spec = &maker.specs[k];
        let names = spec.params.iter().map(|p| p.0.clone());
        let map = names.zip(args.iter().cloned()).collect::<Map>();
        if !spec.rules.is_empty() {
            return None;
        }
        if !recursive(&spec.body, k) {
            return self.body(&spec.body, &map, depth + 1);
        }
        let start = start.unwrap_or(Expr::Num(0));
        let end = full(maker.ends.get(&(k, at))?, &map)?;
        self.ends.push(plus(start.clone(), end));
        let Some(&lemma) = maker.first.get(&(k, at)) else {
            return Some(Vec::new());
        };
        self.needs.push(lemma);
        let most = minus(name(most), start);
        Some(vec![Step::Call(lemma, far(args, most), None)])
    }
}

impl Maker<'_> {
    fn one(&mut self, k: usize, at: usize, plain: bool, taken: &mut BTreeSet<String>) {
        let spec = &self.specs[k];
        let own = spec.params[at].0.clone();
        let fresh = |all: &[&str]| {
            let more = (2..).map(|n| format!("{own}{n}"));
            let known = |n: &String| spec.params.iter().any(|p| p.0 == *n);
            let mut names = all.iter().map(|n| (*n).to_string()).chain(more);
            names.find(|n| !known(n)).expect("a name")
        };
        let fresh = [fresh(&[]), fresh(&["m", "most"])];
        let mut walk = Walk {
            maker: self,
            this: k,
            at,
            down: falling(spec).map(String::from),
            fresh: fresh.clone(),
            reads: Vec::new(),
            ends: Vec::new(),
            needs: Vec::new(),
            uneven: false,
        };
        let Some(down) = walk.down.clone() else {
            return;
        };
        let names = spec.params.iter().map(|p| (p.0.clone(), name(&p.0)));
        let map = names.collect::<Map>();
        let Body::If(_, zero, next) = &spec.body else {
            return;
        };
        if walk.body(zero, &map, 0).is_none_or(|s| !s.is_empty()) || !walk.reads.is_empty() {
            return;
        }
        let steps = walk.body(next, &map, 0);
        let Some(steps) = steps.filter(|s| paths(s) <= PATHS) else {
            return;
        };
        let mut ends = Vec::<Expr>::new();
        let reads = walk.reads.iter().map(|e| (e, true));
        let wide = walk.ends.iter().map(|e| (e, false));
        for (e, read) in reads.chain(wide) {
            let (up, changed) = raised(e, &down);
            let end = match read && !changed {
                true => plus(up, Expr::Num(1)),
                false => up,
            };
            if ends.iter().all(|x| !same(x, &end)) {
                ends.push(end);
            }
        }
        for e in &walk.ends {
            if let Expr::Plus(a, b) = e {
                for part in [a, b] {
                    let (up, changed) = raised(part, &down);
                    if changed && ends.iter().all(|x| !same(x, &up)) {
                        ends.push(up);
                    }
                }
            }
        }
        let Some(end) = ends.first().cloned() else {
            return;
        };
        let (needs, uneven) = (walk.needs, walk.uneven);
        self.ends.insert((k, at), end);
        let [twin, most] = fresh;
        let spec = &self.specs[k];
        self.first.insert((k, at), self.made.len());
        let first = self.made.len();
        let mut ways = ends
            .iter()
            .take(WAYS)
            .map(|e| vec![e.clone()])
            .collect::<Vec<_>>();
        if (2..=WAYS).contains(&ends.len()) {
            ways.push(ends);
        }
        for ends in ways {
            let call = |own: &str| {
                let args = spec.params.iter().enumerate();
                let args = args.map(|(i, p)| name(if i == at { own } else { &p.0 }));
                Expr::Spec(k, args.collect())
            };
            let claim = |range, guards, goal| {
                let claim = Claim {
                    range,
                    guards,
                    goal,
                };
                (spec.line, claim)
            };
            let cell = |n: &str| Expr::At(n.into(), Box::new(name("j#")), Part::Element);
            let range = Some(("j#".to_string(), Expr::Num(0), name(&most)));
            let near = Condition(cell(&own), Cmp::Eq, cell(&twin));
            let mut requires = vec![claim(range, Vec::new(), near)];
            if uneven {
                let [a, b] = [&own, &twin].map(|n| Expr::Length(n.clone()));
                requires.push(claim(None, Vec::new(), Condition(a, Cmp::Eq, b)));
            }
            let below = |end: Expr| Condition(end, Cmp::Le, name(&most));
            let guards = ends.into_iter().map(below).collect();
            let goal = Condition(call(&own), Cmp::Eq, call(&twin));
            let mut names = (1..).map(|n| match n {
                1 => format!("{}_keeps_{own}", spec.name),
                n => format!("{}_keeps_{own}_{n}", spec.name),
            });
            let own_name = names.find(|n| taken.insert(n.clone())).expect("a name");
            let mut params = spec.params.clone();
            params.push((twin.clone(), spec.params[at].1));
            params.push((most.clone(), Kind::Scalar(Width::Word)));
            let index = self.made.len();
            let steps = steps
                .iter()
                .map(|s| renumbered(s, &|n| if n == first { index } else { n }));
            self.made.push(Made {
                lemma: Lemma {
                    name: own_name,
                    params,
                    requires,
                    ensures: vec![claim(None, guards, goal)],
                    induction: Some(down.clone()),
                    steps: steps.collect(),
                    rule: None,
                    keeps: Some((k, at)),
                    joins: None,
                    line: spec.line,
                },
                needs: needs.clone(),
                asked: !plain,
            });
        }
    }
}

fn renumbered(step: &Step, new: &dyn Fn(usize) -> usize) -> Step {
    let all = |steps: &[Step]| steps.iter().map(|s| renumbered(s, new)).collect();
    match step {
        Step::Call(k, args, range) => Step::Call(new(*k), args.clone(), range.clone()),
        Step::If(guard, a, b) => Step::If(guard.clone(), all(a), all(b)),
        Step::State(..) => step.clone(),
    }
}

pub(super) fn made(function: &Function, known: &dyn Fn(usize) -> bool) -> Vec<Made> {
    let mut taken = function.lemmas.iter().map(|l| l.name.clone());
    let mut taken = taken.by_ref().collect::<BTreeSet<_>>();
    let mut maker = Maker {
        specs: &function.specs,
        made: Vec::new(),
        first: BTreeMap::new(),
        ends: BTreeMap::new(),
    };
    for (k, spec) in function.specs.iter().enumerate() {
        if !spec.rules.is_empty() || !recursive(&spec.body, k) {
            continue;
        }
        for (at, (_, kind)) in spec.params.iter().enumerate() {
            let wide = matches!(kind, Kind::Slice(_)) && !known(k);
            if *kind == BYTES || wide {
                maker.one(k, at, known(k), &mut taken);
            }
        }
    }
    let mut made = maker.made;
    let more = super::chain::lemmas(&function.specs, made.len(), &mut taken);
    made.extend(more.into_iter().map(|own| Made {
        lemma: own.lemma,
        needs: own.needs,
        asked: true,
    }));
    for i in (0..made.len()).rev() {
        if made[i].asked {
            for n in made[i].needs.clone() {
                made[n].asked = true;
            }
        }
    }
    let mut made = sifted(made, &mut |own| own.asked);
    made.extend(
        super::order::lemmas(function)
            .into_iter()
            .map(|lemma| Made {
                lemma,
                needs: Vec::new(),
                asked: true,
            }),
    );
    made
}

impl Made {
    fn settle(&mut self, new: &dyn Fn(usize) -> usize) {
        self.needs.iter_mut().for_each(|n| *n = new(*n));
        let steps = self.lemma.steps.iter().map(|s| renumbered(s, new));
        self.lemma.steps = steps.collect();
    }
}

fn sifted(made: Vec<Made>, good: &mut dyn FnMut(&Made) -> bool) -> Vec<Made> {
    let mut places = BTreeMap::new();
    let mut out = Vec::new();
    for (i, mut own) in made.into_iter().enumerate() {
        if own.needs.iter().all(|n| places.contains_key(n)) && good(&own) {
            places.insert(i, out.len());
            own.settle(&|n| places.get(&n).copied().unwrap_or(n));
            out.push(own);
        }
    }
    out
}

pub(super) fn proved(made: Vec<Made>, good: &dyn Fn(&str) -> bool) -> Vec<Made> {
    let mut spots = BTreeSet::new();
    sifted(made, &mut |own| {
        let spot = own.lemma.keeps.map(|spot| (spot, own.lemma.joins));
        good(&own.lemma.name) && spot.is_none_or(|spot| spots.insert(spot))
    })
}

pub(super) fn chosen(made: &[Made], specs: usize, from: usize) -> Vec<Arc<Lemma>> {
    let inside = |own: &Made| own.lemma.keeps.is_none_or(|w| w.0 < specs);
    let own = sifted(made.to_vec(), &mut |own| inside(own));
    let own = own.into_iter().map(|mut own| {
        own.settle(&|n| from + n);
        Arc::new(own.lemma)
    });
    own.collect()
}

pub(super) fn told(function: &Function, proofs: &[&str]) -> String {
    let mut out = String::new();
    for lemma in &function.lemmas {
        let theorem = format!("theorem lemma_{}_0:", lemma.name);
        let Some((k, _)) = lemma
            .keeps
            .filter(|_| proofs.iter().any(|t| t.contains(&theorem)))
        else {
            continue;
        };
        let claims = |all: &[(usize, Claim)]| {
            let all = all.iter().map(|c| function.told(&c.1));
            Some(all.collect::<Option<Vec<_>>>()?.join(", "))
        };
        let sides = claims(&lemma.requires).zip(claims(&lemma.ensures));
        let (given, shown) = sides.unwrap_or_else(|| ("?".into(), "?".into()));
        let (line, name) = (lemma.line, &function.specs[k].name);
        writeln!(
            out,
            "{line}\t{name}\tlemma {}: requires {given} ensures {shown}",
            lemma.name
        )
        .unwrap();
    }
    out
}
