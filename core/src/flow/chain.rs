use super::keep::{falling, full, name, plus, Map, BYTES};
use crate::model::{Cmp, Part, Width};
use crate::parse::turn::visit;
use crate::parse::{Body, Claim, Condition, Expr, Guard, Kind, Lemma, Spec, Step};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const DEEP: usize = 4;

#[derive(Clone)]
struct State {
    starts: Vec<usize>,
    slice: usize,
    count: usize,
    place: Option<usize>,
    lemma: usize,
}

pub(super) struct Chain {
    pub(super) lemma: Lemma,
    pub(super) needs: Vec<usize>,
}

fn leaves<'a>(body: &'a Body, out: &mut Vec<&'a Expr>) {
    match body {
        Body::Leaf(e) => out.push(e),
        Body::Fields(all) => all.iter().for_each(|b| leaves(b, out)),
        Body::Let(_, e, rest) => {
            out.push(e);
            leaves(rest, out);
        }
        Body::If(guard, a, b) => {
            tests(guard, out);
            leaves(a, out);
            leaves(b, out);
        }
    }
}

fn tests<'a>(guard: &'a Guard, out: &mut Vec<&'a Expr>) {
    match guard {
        Guard::Test(_, Condition(a, _, b)) => out.extend([a, b]),
        Guard::And(a, b) | Guard::Or(a, b) => {
            tests(a, out);
            tests(b, out);
        }
        Guard::Not(a) | Guard::Do(_, a) => tests(a, out),
    }
}

fn halves(spec: &Spec) -> Option<(usize, &Body, &Body)> {
    let down = falling(spec)?;
    let count = spec.params.iter().position(|p| p.0 == down)?;
    match &spec.body {
        Body::If(_, zero, next) => Some((count, zero, next)),
        _ => None,
    }
}

fn place(spec: &Spec) -> Option<usize> {
    (!spec.fields.is_empty()).then(|| spec.params.len() - 1)
}

fn bytes(spec: &Spec) -> Option<usize> {
    let mut all = spec.params.iter().enumerate();
    let mut own = all.by_ref().filter(|(_, p)| matches!(p.1, Kind::Slice(_)));
    let (at, (_, kind)) = own.next()?;
    (*kind == BYTES && own.next().is_none()).then_some(at)
}

fn carried(spec: &Spec) -> Option<Vec<usize>> {
    let (count, zero, _) = halves(spec)?;
    let parts = match zero {
        Body::Fields(all) => all.iter().collect::<Vec<_>>(),
        one => vec![one],
    };
    let mut starts = Vec::new();
    for part in parts {
        let Body::Leaf(Expr::Name(n)) = part else {
            return None;
        };
        let at = spec.params.iter().position(|p| p.0 == *n)?;
        let scalar = matches!(spec.params[at].1, Kind::Scalar(_));
        if !scalar || at == count || starts.contains(&at) {
            return None;
        }
        starts.push(at);
    }
    Some(starts)
}

fn calls(specs: &[Arc<Spec>], body: &Body, map: Option<&Map>, depth: usize, out: &mut Vec<Expr>) {
    let mut all = Vec::new();
    leaves(body, &mut all);
    for e in all {
        let Some(mut e) = map.map_or_else(|| Some(e.clone()), |map| full(e, map)) else {
            continue;
        };
        let mut inner = Vec::new();
        visit(&mut e, &mut |e| {
            if let Expr::Spec(k, args) = &*e {
                inner.push((*k, args.clone()));
            }
        });
        out.push(e);
        for (k, args) in inner.into_iter().filter(|_| depth > 0) {
            let spec = &specs[k];
            if spec.rules.is_empty() && !super::spec::recursive(&spec.body, k) {
                let names = spec.params.iter().map(|p| p.0.clone());
                let map = names.zip(args).collect::<Map>();
                calls(specs, &spec.body, Some(&map), depth - 1, out);
            }
        }
    }
}

fn guide(
    specs: &[Arc<Spec>],
    spec: &Spec,
    slice: usize,
    states: &BTreeMap<usize, State>,
) -> Option<(usize, Vec<usize>)> {
    let (_, zero, next) = halves(spec)?;
    if !matches!(zero, Body::Leaf(Expr::Num(0))) || !spec.fields.is_empty() {
        return None;
    }
    let mut all = Vec::new();
    calls(specs, next, None, DEEP, &mut all);
    let mut found = None;
    for mut e in all {
        visit(&mut e, &mut |e| {
            let Expr::Spec(g, args) = &*e else {
                return;
            };
            let Some(state) = states.get(g).filter(|_| found.is_none()) else {
                return;
            };
            let own = |at: usize| match &args[at] {
                Expr::Name(n) => spec.params.iter().position(|p| p.0 == *n),
                _ => None,
            };
            let starts = state.starts.iter().map(|&at| own(at));
            let starts = starts.collect::<Option<Vec<_>>>();
            if own(state.slice) == Some(slice) {
                found = starts.map(|starts| (*g, starts));
            }
        });
    }
    found
}

pub(super) fn lemmas(
    specs: &[Arc<Spec>],
    first: usize,
    taken: &mut BTreeSet<String>,
) -> Vec<Chain> {
    let mut states = BTreeMap::new();
    let mut out = Vec::new();
    for (k, spec) in specs.iter().enumerate() {
        let open = spec.rules.is_empty() && super::spec::recursive(&spec.body, k);
        let Some((slice, (count, ..))) = bytes(spec).zip(halves(spec)).filter(|_| open) else {
            continue;
        };
        let lemma = first + out.len();
        if let Some(starts) = carried(spec) {
            let state = State {
                starts,
                slice,
                count,
                place: place(spec),
                lemma,
            };
            let own = (k, state.starts.clone());
            states.insert(k, state);
            out.push(one(specs, k, own, &states, taken));
        } else if let Some(guide) = guide(specs, spec, slice, &states) {
            out.push(one(specs, k, guide, &states, taken));
        }
    }
    out
}

fn one(
    specs: &[Arc<Spec>],
    k: usize,
    (g, starts): (usize, Vec<usize>),
    states: &BTreeMap<usize, State>,
    taken: &mut BTreeSet<String>,
) -> Chain {
    let spec = &specs[k];
    let state = &states[&g];
    let (slice, count) = (
        bytes(spec).expect("a slice"),
        halves(spec).expect("a count").0,
    );
    let mut fresh = Vec::<String>::new();
    for word in ["from", "part"] {
        let more = (2..).map(|n| format!("{word}{n}"));
        let mut names = std::iter::once(word.to_string()).chain(more);
        let free = |n: &String| spec.params.iter().all(|p| p.0 != *n);
        fresh.push(names.find(free).expect("a name"));
    }
    let (from, part) = (name(&fresh[0]), &fresh[1]);
    let (own, down) = (&spec.params[slice].0, &spec.params[count].0);
    let field = place(spec);
    let words = |end: Expr, at: usize| {
        let all = spec.params.iter().enumerate();
        let all = all.map(|(i, p)| match i {
            i if i == count => end.clone(),
            i if Some(i) == field => Expr::Num(at as u64),
            _ => name(&p.0),
        });
        all.collect::<Vec<_>>()
    };
    let before = |at: usize| {
        let mut args = vec![Expr::Num(0); specs[g].params.len()];
        for (&to, &from) in state.starts.iter().zip(&starts) {
            args[to] = name(&spec.params[from].0);
        }
        args[state.slice] = name(own);
        args[state.count] = from.clone();
        if let Some(place) = state.place {
            args[place] = Expr::Num(at as u64);
        }
        Expr::Spec(g, args)
    };
    let claim = |range, goal| {
        let guards = Vec::new();
        let claim = Claim {
            range,
            guards,
            goal,
        };
        (spec.line, claim)
    };
    let cell = |n: &str, at: Expr| Expr::At(n.into(), Box::new(at), Part::Element);
    let j = || name("j#");
    let near = Condition(cell(part, j()), Cmp::Eq, cell(own, plus(from.clone(), j())));
    let ensures = (0..spec.fields.len().max(1)).map(|at| {
        let mut rest = words(name(down), at);
        for (i, &start) in starts.iter().enumerate() {
            rest[start] = before(i);
        }
        rest[slice] = name(part);
        let rest = Expr::Spec(k, rest);
        let sum = match g == k {
            true => rest,
            false => plus(Expr::Spec(k, words(from.clone(), at)), rest),
        };
        let whole = Expr::Spec(k, words(plus(from.clone(), name(down)), at));
        claim(None, Condition(sum, Cmp::Eq, whole))
    });
    let mut params = spec.params.clone();
    params.truncate(field.unwrap_or(params.len()));
    params.push((fresh[0].clone(), Kind::Scalar(Width::Word)));
    params.push((part.clone(), BYTES));
    let mut names = (1..).map(|n| match n {
        1 => format!("{}_goes_on", spec.name),
        n => format!("{}_goes_on_{n}", spec.name),
    });
    let mut steps = Vec::new();
    if g != k {
        let mut args = vec![Expr::Num(0); specs[g].params.len()];
        for (&to, &from) in state.starts.iter().zip(&starts) {
            args[to] = name(&spec.params[from].0);
        }
        args[state.slice] = name(own);
        args[state.count] = Expr::Minus(Box::new(name(down)), Box::new(Expr::Num(1)));
        args.truncate(state.place.unwrap_or(args.len()));
        args.extend([from.clone(), name(part)]);
        steps.push(Step::Call(state.lemma, args, None));
    }
    Chain {
        needs: if g == k {
            Vec::new()
        } else {
            vec![state.lemma]
        },
        lemma: Lemma {
            name: names.find(|n| taken.insert(n.clone())).expect("a name"),
            params,
            requires: vec![claim(Some(("j#".into(), Expr::Num(0), name(down))), near)],
            ensures: ensures.collect(),
            induction: Some(down.clone()),
            steps,
            rule: None,
            keeps: Some((k, slice)),
            joins: Some(g),
            line: spec.line,
        },
    }
}
