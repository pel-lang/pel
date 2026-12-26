use super::solve::{self, Known, Solver};
use super::spec::Actual;
use super::{plain, Claim, Fact, Flow, Node, Term};
use crate::model::Cmp;
use std::fmt::Write;

const FAIR: usize = 1_500_000;
const TRIES: usize = 8;
const MOST: usize = 400;
const WIDE: usize = 12;
const NEAR: &str = "{ assumption | arith | { rewrite [add_zero] >> assumption } | { simp [add_zero] >> { assumption | arith } } }";

type Atom = (usize, usize, Term);
type Way = (Term, Option<Term>);

struct Climb {
    from: Term,
    start: Option<Term>,
    len: Term,
    place: Term,
}

fn mentions(flow: &mut Flow, claim: &Claim) -> Vec<Atom> {
    let mut all = Vec::new();
    for Fact(a, _, b) in claim.guards.iter().chain([&claim.goal]) {
        flow.subterms(*a, &mut all);
        flow.subterms(*b, &mut all);
    }
    let atoms = all.into_iter().filter_map(|x| counted(flow, x));
    atoms.collect()
}

fn counted(flow: &Flow, x: Term) -> Option<Atom> {
    let Node::Spec(k, list) = flow.node(x) else {
        return None;
    };
    let end = flow.actual_word(list, flow.specs[k].descent?)?;
    Some((k, list, end))
}

fn placed(flow: &mut Flow, k: usize, list: usize, end: Term) -> usize {
    let descent = flow.specs[k].descent.expect("a count");
    let mut words = flow.lists[list].clone();
    let mut at = 0;
    for word in &mut words {
        match word {
            Actual::Slice(..) => at += 3,
            Actual::Scalar(x) => {
                if at == descent {
                    *x = end;
                }
                at += 1;
            }
        }
    }
    flow.list(words)
}

fn swapped(flow: &mut Flow, x: Term, from: Term, to: Term, counts: bool) -> Term {
    if x == from && !counts {
        return to;
    }
    let Node::Spec(k, list) = flow.node(x) else {
        return flow.children(x, &mut |flow, y| swapped(flow, y, from, to, counts));
    };
    let descent = flow.specs[k].descent;
    let mut words = flow.lists[list].clone();
    let mut at = 0;
    for word in &mut words {
        match word {
            Actual::Slice(..) => at += 3,
            Actual::Scalar(y) => {
                *y = match counts && Some(at) == descent && *y == from {
                    true => to,
                    false => swapped(flow, *y, from, to, counts),
                };
                at += 1;
            }
        }
    }
    let list = flow.list(words);
    flow.term(Node::Spec(k, list))
}

fn turned(flow: &mut Flow, claim: &Claim, from: Term, to: Term, counts: bool) -> Claim {
    let mut own = |f: &Fact| {
        let [a, b] = [f.0, f.2].map(|x| swapped(flow, x, from, to, counts));
        Fact(a, f.1, b)
    };
    Claim {
        bound: None,
        guards: claim.guards.iter().map(&mut own).collect(),
        goal: own(&claim.goal),
    }
}

fn summands(flow: &Flow, x: Term, out: &mut Vec<Term>) {
    match flow.node(x) {
        Node::Add(a, b) => {
            summands(flow, a, out);
            summands(flow, b, out);
        }
        Node::Num(_) => {}
        _ => out.push(x),
    }
}

fn inside(flow: &mut Flow, facts: &[Fact]) -> Vec<Term> {
    let mut open = Vec::new();
    for Fact(a, _, b) in facts {
        flow.subterms(*a, &mut open);
        flow.subterms(*b, &mut open);
    }
    let mut out = open.clone();
    while let Some(x) = open.pop() {
        let Node::Spec(k, list) = flow.node(x) else {
            continue;
        };
        let def = flow.specs[k].clone();
        if def.descent.is_some() || def.least() || out.len() > MOST {
            continue;
        }
        for y in def.step.terms() {
            let y = flow.rebase(y, list, None);
            let mut inner = Vec::new();
            flow.subterms(y, &mut inner);
            inner.retain(|y| !out.contains(y));
            out.extend(&inner);
            open.extend(inner);
        }
    }
    out
}

fn ways(flow: &mut Flow, facts: &[Fact], told: &[Term], goal: &Claim) -> Vec<Way> {
    let atoms = mentions(flow, goal);
    let mut out = Vec::new();
    let one = flow.constant(1);
    for &(k, list, end) in &atoms {
        let mut starts = Vec::new();
        let near = told.iter().filter_map(|&x| counted(flow, x));
        let near = near.filter(|a| a.0 == k && a.2 != end).collect::<Vec<_>>();
        for (_, other, at) in near {
            if placed(flow, k, other, end) == list && flow.number(at) != Some(0) {
                starts.extend([at, flow.term(Node::Add(at, one))]);
            }
        }
        for &Fact(a, op, b) in facts {
            let below = match op {
                Cmp::Lt if b == end => flow.term(Node::Add(a, one)),
                Cmp::Le if b == end => a,
                _ => continue,
            };
            if flow.number(below).is_none() {
                starts.push(below);
            }
        }
        for start in starts {
            if start != end && flow.entails(facts, Fact(start, Cmp::Le, end)) {
                out.push((end, Some(start)));
            }
        }
        let mut parts = Vec::new();
        summands(flow, end, &mut parts);
        out.extend(parts.into_iter().rev().map(|x| (x, None)));
    }
    let mut seen = Vec::new();
    out.retain(|w| !seen.contains(w) && (seen.push(*w), true).1);
    out.truncate(TRIES);
    out
}

pub(super) fn tried(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
    let flow = flow.clone();
    flow.most
        .set(Some(if flow.brisk { FAIR / 5 } else { FAIR }));
    if flow.brisk {
        return Solver::lightly(&flow, known, base, goal).filter(solve::told);
    }
    Solver::fully(&flow, known, base, goal, None).filter(solve::told)
}

fn sides(flow: &mut Flow, atoms: &[Atom], way: &Climb, facts: &[Claim]) -> Vec<Claim> {
    let mut out = Vec::new();
    let zero = way.start.unwrap_or_else(|| flow.constant(0));
    let here = match way.start {
        Some(b) => flow.term(Node::Add(b, way.place)),
        None => way.place,
    };
    let bare = |goal| Claim {
        bound: None,
        guards: Vec::new(),
        goal,
    };
    let mut seen = Vec::new();
    for &(k, list, end) in atoms {
        if way.start.is_some() && end != way.from {
            continue;
        }
        let [low, high] = [zero, here].map(|x| swapped(flow, end, way.from, x, false));
        if low == high {
            continue;
        }
        for claim in facts {
            let near = mentions(flow, claim);
            if near.iter().any(|a| a.2 == low) {
                out.push(turned(flow, claim, low, high, true));
            }
        }
        let mut all = vec![(k, list)];
        let count = flow.specs[k].descent.expect("a count");
        for x in flow.specs[k].step.clone().terms() {
            let mut inner = Vec::new();
            flow.subterms(x, &mut inner);
            for y in inner {
                let y = flow.rebase(y, list, Some((count, end)));
                all.extend(counted(flow, y).filter(|a| a.2 == end).map(|a| (a.0, a.1)));
            }
        }
        for (j, list) in all {
            if seen.contains(&(j, list)) {
                continue;
            }
            seen.push((j, list));
            let [first, now] = [low, high].map(|x| {
                let list = placed(flow, j, list, x);
                flow.term(Node::Spec(j, list))
            });
            let up = flow.term(Node::Add(first, way.place));
            let down = flow.term(Node::Sub(first, way.place));
            let bit = flow.specs[j].result == crate::model::Width::Bool;
            out.push(bare(Fact(now, Cmp::Eq, first)));
            if !bit {
                out.push(bare(Fact(first, Cmp::Le, now)));
                out.push(bare(Fact(now, Cmp::Eq, up)));
                out.push(bare(Fact(now, Cmp::Eq, down)));
            }
        }
    }
    out
}

fn conjoined(flow: &Flow, all: &[Claim]) -> String {
    let texts = all
        .iter()
        .map(|c| format!("({})", flow.announce(c, &plain)));
    texts.collect::<Vec<_>>().join(" /\\ ")
}

pub(super) fn shown(flow: &Flow, name: &str, claim: &Claim, script: &str) -> String {
    let text = flow.announce(claim, &plain);
    let open = if claim.is_plain() { "" } else { "  intro\n" };
    format!("  have {name} \"{text}\"\n  {{\n{open}{script}  }}\n")
}

fn climbed(
    flow: &Flow,
    known: &Known,
    facts: &[Fact],
    goal: &Claim,
    (from, start): Way,
) -> Option<String> {
    let mut own = flow.clone();
    let flow = &mut own;
    let turn = flow.params;
    flow.params += 1;
    let place = flow.term(Node::Param(turn));
    let len = match start {
        Some(b) => flow.term(Node::Sub(from, b)),
        None => from,
    };
    let way = Climb {
        from,
        start,
        len,
        place,
    };
    let to = match start {
        Some(b) => flow.term(Node::Add(b, place)),
        None => place,
    };
    let mut first = turned(flow, goal, from, to, start.is_some());
    let old = first.guards.clone();
    first.guards = goal
        .guards
        .iter()
        .zip(old)
        .filter(|(a, b)| *a != b)
        .map(|x| x.1)
        .collect();
    if first.goal == goal.goal && first.guards.is_empty() {
        return None;
    }
    let own_atoms = mentions(flow, goal);
    let mut near = known.claims.clone();
    near.retain(|c| c.bound.is_none());
    near.extend(goal.guards.iter().map(|&g| Claim::from(g)));
    let mut all = vec![first];
    for claim in sides(flow, &own_atoms, &way, &near) {
        if !all.contains(&claim) && all.len() < if flow.brisk { WIDE / 2 } else { WIDE } {
            all.push(claim);
        }
    }
    let one = flow.constant(1);
    let next = flow.term(Node::Add(place, one));
    let zero = flow.constant(0);
    let at = |flow: &mut Flow, all: &[Claim], x: Term| {
        let map = std::collections::BTreeMap::from([(turn, x)]);
        let all = all.iter().map(|c| flow.replace_claim(c, &map));
        all.collect::<Vec<_>>()
    };
    let firsts = at(flow, &all, zero);
    let mut kept = Vec::new();
    for (claim, first) in all.into_iter().zip(firsts) {
        match tried(flow, known, facts, &first) {
            Some(script) => kept.push((claim, shown(flow, "zero", &first, &script))),
            None if kept.is_empty() => return None,
            None => {}
        }
    }
    let mut inside = facts.to_vec();
    inside.push(Fact(next, Cmp::Le, len));
    let (steps, lines) = loop {
        let claims = kept.iter().map(|k| k.0.clone()).collect::<Vec<_>>();
        let mut near = known.clone();
        near.claims.extend(claims.iter().cloned());
        let later = at(flow, &claims, next);
        let tries = later.iter().map(|c| tried(flow, &near, &inside, c));
        let tries = tries.collect::<Vec<_>>();
        tries[0].as_ref()?;
        if tries.iter().all(Option::is_some) {
            let lines = later.iter().zip(tries.into_iter().flatten());
            let lines = lines.map(|(c, script)| shown(flow, "next", c, &script));
            break (claims, lines.collect::<String>());
        }
        let mut good = tries.iter().map(Option::is_some);
        kept.retain(|_| good.next().expect("a try"));
    };
    let ends = at(flow, &steps, len);
    let mut near = known.clone();
    near.claims.extend(ends.iter().cloned());
    let last = tried(flow, &near, facts, goal)?;
    let (now, top) = (conjoined(flow, &steps), conjoined(flow, &ends));
    let filled = |x: &str| {
        let mut out = String::new();
        super::cache::parameters(&now, |text, p| {
            out.push_str(text);
            match p {
                Some(p) if p == turn => out.push_str(x),
                Some(p) => write!(out, "v{p}").expect("text"),
                None => {}
            }
        });
        out
    };
    let (zeros, nexts) = (filled("0"), filled(&format!("(v{turn} + 1)")));
    let [len, turn] = [way.len, way.place].map(|x| flow.show(x, &plain));
    let many = steps.len() > 1;
    let join = if many {
        format!("conjs >> {NEAR}")
    } else {
        NEAR.to_string()
    };
    let open = |name: &str| {
        if many {
            format!("; cases {name}")
        } else {
            String::new()
        }
    };
    let mut out = String::new();
    writeln!(
        out,
        "  have first \"0 <= {len} ==> {zeros}\"\n  {{\n  intro"
    )
    .ok()?;
    kept.iter().for_each(|k| out.push_str(&k.1));
    writeln!(out, "  {join}\n  }}").ok()?;
    writeln!(out, "  have step \"!{turn}. ({turn} <= {len} ==> {now}) ==> ({turn} + 1 <= {len} ==> {nexts})\"\n  {{\n  intro1; intro1; intro1\n  have below \"{turn} <= {len} ==> {now}\" {{ assumption }}\n  have room \"{turn} <= {len}\" {{ arith }}\n  have reached \"{now}\" {{ apply below >> assumption }}{}", open("reached")).ok()?;
    out.push_str(&lines);
    writeln!(out, "  {join}\n  }}").ok()?;
    writeln!(
        out,
        "  have climb \"!{turn}. {turn} <= {len} ==> {now}\" {{ apply count_up >> assumption }}"
    )
    .ok()?;
    writeln!(
        out,
        "  have top \"{top}\" {{ apply climb >> {NEAR} }}{}",
        open("top")
    )
    .ok()?;
    out.push_str(&last);
    Some(out)
}

pub(super) fn climb(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
    let found = super::parts::apart(flow, known, base, goal, 0);
    let found = found.or_else(|| {
        let mut calm = flow.clone();
        (calm.climbing, calm.awake) = (false, true);
        Solver::narrowly(&calm, known, base, goal)
    });
    let found = found.or_else(|| rounds(flow, known, base, goal));
    found.or_else(|| {
        let mut trial = flow.clone();
        trial.brisk = true;
        Solver::by_parts(&trial, known, base, goal, &|flow, claim| {
            let found = tried(flow, known, base, claim);
            found.or_else(|| rounds(flow, known, base, claim))
        })
    })
}

pub(super) fn rounds(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
    let mut trial = flow.clone();
    [true, false].into_iter().find_map(|brisk| {
        trial.brisk = brisk;
        steps(&trial, known, base, goal)
    })
}

fn steps(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
    let mut own = flow.clone();
    (own.climbing, own.awake) = (false, true);
    let mut facts = base.to_vec();
    facts.extend(&goal.guards);
    if let Some((p, low, high)) = goal.bound {
        let x = own.term(Node::Param(p));
        facts.extend([Fact(low, Cmp::Le, x), Fact(x, Cmp::Lt, high)]);
    }
    let mut near = facts.clone();
    near.extend(known.facts());
    let mut rest = known.claims.iter().collect::<Vec<_>>();
    rest.retain(|c| c.bound.is_none() && !c.guards.is_empty());
    loop {
        let held = |c: &&Claim| c.guards.iter().all(|&g| own.entails(&near, g));
        let (now, later): (Vec<_>, Vec<_>) = rest.into_iter().partition(held);
        if now.is_empty() {
            break;
        }
        near.extend(now.iter().map(|c| c.goal));
        rest = later;
    }
    let told = inside(&mut own, &near);
    let whole = |own: &mut Flow, goal: &Claim| {
        let ways = ways(own, &near, &told, goal).into_iter();
        ways.take(if flow.brisk { 2 } else { TRIES })
            .find_map(|way| climbed(own, known, &facts, goal, way))
    };
    let below = mentions(&mut own, goal).into_iter().any(|a| {
        let one = own.constant(1);
        own.ids.contains_key(&Node::Sub(a.2, one))
    });
    let open = || tried(&own, known, &facts, goal);
    if let Some(script) = below.then(open).flatten() {
        return Some(script);
    }
    if let Some(script) = whole(&mut own, goal) {
        return Some(script);
    }
    for (aim, way) in aims(&mut own, &near, &told, goal) {
        let found = match way {
            Some(way) => climbed(&own, known, &facts, &aim, way),
            None => None,
        };
        let found = match flow.brisk && way.is_some() {
            true => found,
            false => found.or_else(|| whole(&mut own, &aim)),
        };
        let Some(script) = found else {
            continue;
        };
        let mut near = known.clone();
        near.claims.push(aim.clone());
        if let Some(rest) = tried(&own, &near, &facts, goal) {
            return Some(shown(&own, "aim", &aim, &script) + &rest);
        }
    }
    None
}

fn aims(flow: &mut Flow, facts: &[Fact], told: &[Term], goal: &Claim) -> Vec<(Claim, Option<Way>)> {
    let mut open = Vec::new();
    for Fact(a, _, b) in goal.guards.iter().chain([&goal.goal]) {
        flow.subterms(*a, &mut open);
        flow.subterms(*b, &mut open);
    }
    let (mut close, mut out, mut seen) = (Vec::new(), Vec::new(), open.clone());
    let goals = open.clone();
    while let Some(x) = open.pop() {
        if seen.len() > MOST {
            break;
        }
        let Node::Spec(k, list) = flow.node(x) else {
            continue;
        };
        let def = flow.specs[k].clone();
        if def.descent.is_some() {
            let Some((_, _, end)) = counted(flow, x) else {
                continue;
            };
            for &y in told.iter().rev() {
                let near = counted(flow, y).filter(|a| a.0 == k && a.2 != end);
                let Some((_, other, start)) = near else {
                    continue;
                };
                let same = placed(flow, k, other, end) == list;
                if !same || !flow.entails(facts, Fact(start, Cmp::Le, end)) {
                    continue;
                }
                close.push((Fact(x, Cmp::Eq, y).into(), Some((end, Some(start)))));
                if def.result != crate::model::Width::Bool {
                    let next = flow.constant(1);
                    let next = flow.term(Node::Add(start, next));
                    let later = placed(flow, k, other, next);
                    let later = flow.term(Node::Spec(k, later));
                    let way = Some((end, Some(next)));
                    close.push((Fact(later, Cmp::Le, x).into(), way));
                    close.push((Fact(x, Cmp::Eq, later).into(), way));
                }
            }
            if def.result == crate::model::Width::Bool {
                let sides = [0, 1].map(|n| Fact(x, Cmp::Eq, flow.constant(n)));
                out.extend(sides.map(|f| (Claim::from(f), None)));
            }
        }
        let count = match def.descent {
            None => None,
            Some(w) => {
                let end = flow.actual_word(list, w);
                let below = end.and_then(|end| flow.lowered(end));
                let Some(below) = below.filter(|_| goals.contains(&x)) else {
                    continue;
                };
                Some((w, below))
            }
        };
        for y in def.step.terms() {
            let y = flow.rebase(y, list, count);
            let mut inner = Vec::new();
            flow.subterms(y, &mut inner);
            inner.retain(|y| !seen.contains(y));
            seen.extend(&inner);
            open.extend(inner);
        }
    }
    close.truncate(TRIES);
    out.truncate(TRIES);
    close.append(&mut out);
    close.retain(|(c, _)| *c != Claim::from(goal.goal) && c.goal.0 != c.goal.2);
    close
}

pub(super) fn told(name: &str, proofs: &[&str], (origins, reasons): (&str, &str)) -> String {
    let theorems = proofs.iter().flat_map(|t| t.split("\ntheorem "));
    let climbs = theorems.filter(|t| t.contains("  have climb \""));
    let mut out = String::new();
    for theorem in climbs {
        let own = theorem.split([':', ' ']).next().unwrap_or_default();
        let Some((_, n)) = own.rsplit_once('_') else {
            continue;
        };
        let line = origins
            .lines()
            .find_map(|r| r.strip_prefix(n)?.strip_prefix('\t'));
        let text = reasons
            .lines()
            .find_map(|r| r.strip_prefix(n)?.strip_prefix('\u{1f}'));
        let line = line.and_then(|r| r.split('\t').next());
        let text = text.and_then(|r| r.split('\u{1f}').next());
        if let Some((line, text)) = line.zip(text) {
            writeln!(out, "{line}\t{name}\tinduction for {text}").expect("text");
        }
    }
    out
}
