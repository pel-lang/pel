use super::climb::{rounds, shown, tried};
use super::solve::{Known, Solver, ARITH};
use super::spec::Tree;
use super::{plain, Claim, Fact, Flow, Node};
use crate::model::{Cmp, Width};
use std::collections::BTreeMap;

const MOST: usize = 24;
const DEEP: usize = 3;

type Shown = (Claim, Option<String>);

fn paths(
    flow: &mut Flow,
    around: (&Known, &[Fact]),
    (tree, list): (&Tree, usize),
    path: &mut Vec<Fact>,
    out: &mut Vec<Shown>,
) -> bool {
    match tree {
        Tree::Leaf(x) => {
            let x = flow.rebase(*x, list, None);
            let mut guards = path.clone();
            let goal = match flow.number(x) {
                Some(0) => match guards.pop() {
                    Some(last) => last.invert(),
                    None => return false,
                },
                Some(_) => return true,
                None => Fact(x, Cmp::Eq, flow.constant(1)),
            };
            let claim = Claim {
                bound: None,
                guards,
                goal,
            };
            out.push((claim, None));
            out.len() <= MOST
        }
        Tree::Test(Fact(a, op, b), yes, no) => {
            let [a, b] = [*a, *b].map(|x| flow.rebase(x, list, None));
            let fact = Fact(a, *op, b);
            for (fact, side) in [(fact, yes), (fact.invert(), no)] {
                let ends = [fact.0, fact.2].map(|x| flow.opens(x, &mut BTreeMap::new()));
                let never = Claim {
                    bound: None,
                    guards: path.clone(),
                    goal: fact.invert(),
                };
                let found = (ends == [true, true]).then(|| {
                    let mut facts = around.1.to_vec();
                    facts.push(fact);
                    let found = Solver::against(flow, around.0, &facts, &never, false)?;
                    let text = flow.state(fact, &plain);
                    let far = flow.state(never.goal, &plain);
                    Some(format!("  by_cases \"{far}\"\n  {{\n  {ARITH}\n  }}\n  {{\n  have never \"{text}\" {ARITH}\n{found}  }}\n"))
                });
                if let Some(found) = found.flatten() {
                    out.push((never, Some(found)));
                    continue;
                }
                path.push(fact);
                let good = paths(flow, around, (side, list), path, out);
                path.pop();
                if !good {
                    return false;
                }
            }
            true
        }
    }
}

fn statements(flow: &mut Flow, around: (&Known, &[Fact]), goal: Fact) -> Option<Vec<Shown>> {
    let Fact(x, Cmp::Eq, one) = goal else {
        return None;
    };
    let Node::Spec(k, list) = flow.node(x) else {
        return None;
    };
    let def = flow.specs[k].clone();
    let open = def.descent.is_none() && !def.least() && def.result == Width::Bool;
    if !open || flow.number(one) != Some(1) {
        return None;
    }
    let mut out = Vec::new();
    let whole = paths(flow, around, (&def.step, list), &mut Vec::new(), &mut out);
    (whole && out.len() > 1).then_some(out)
}

pub(super) fn apart(
    flow: &Flow,
    known: &Known,
    base: &[Fact],
    goal: &Claim,
    depth: usize,
) -> Option<String> {
    if depth == DEEP {
        return None;
    }
    let mut own = flow.clone();
    let mut facts = base.to_vec();
    facts.extend(&goal.guards);
    if let Some((p, low, high)) = goal.bound {
        let x = own.term(Node::Param(p));
        facts.extend([Fact(low, Cmp::Le, x), Fact(x, Cmp::Lt, high)]);
    }
    let all = statements(&mut own, (known, &facts), goal.goal)?;
    let mut out = String::new();
    let mut near = Known {
        claims: Vec::new(),
        ..known.clone()
    };
    for (i, (claim, done)) in all.iter().enumerate() {
        let mut calm = own.clone();
        (calm.brisk, calm.awake) = (true, true);
        let found = done.clone();
        let found = found.or_else(|| apart(&own, known, &facts, claim, depth + 1));
        let found = found.or_else(|| Solver::against(&calm, known, &facts, claim, true));
        let found = found.or_else(|| Solver::narrowly(&calm, known, &facts, claim));
        let found = found.or_else(|| tried(&calm, known, &facts, claim));
        let found = found.or_else(|| rounds(&own, known, &facts, claim))?;
        out += &shown(&own, &format!("part{depth}x{i}"), claim, &found);
        near.claims.push(claim.clone());
    }
    own.awake = true;
    let last = tried(&own, &near, &facts, goal)?;
    Some(out + &last)
}
