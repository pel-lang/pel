use super::{derive, operation, Atom, Condition, Form};
use crate::contracts::{Node, Term};
use crate::ir::Graph;
use crate::tree::{Binary, Type};

pub(super) const MAX_GOALS: usize = 48;

pub(super) fn opposite(f: &Form) -> Option<Form> {
    Form::lit(-1).minus(f)
}

fn atom(g: &Graph, t: &Term) -> Option<Form> {
    match &t.node {
        Node::Input(i) if !g.sig.by_address[*i] && g.sig.inputs[*i].number() => {
            Some(Form::argument(Atom::Input(*i)))
        }
        Node::Result if t.ty.number() => Some(Form::argument(Atom::Result)),
        Node::Length(v) => match v.node {
            Node::Result => Some(Form::argument(Atom::Result)),
            Node::Input(i) if matches!(g.sig.inputs[i], Type::View(..)) => {
                Some(Form::argument(Atom::Input(i)))
            }
            _ => None,
        },
        Node::Literal(n) => Some(Form::lit(*n as i128)),
        _ => None,
    }
}

struct Case {
    guards: Vec<Form>,
    value: Form,
}

impl Case {
    fn combine(op: Binary, a: &Self, b: &Self) -> Option<Self> {
        let guards = a.guards.iter().chain(&b.guards).cloned().collect();
        let value = operation(op, &a.value, &b.value)?;
        Some(Self { guards, value })
    }

    fn expand(g: &Graph, t: &Term) -> Option<Vec<Self>> {
        let Node::Binary(op, a, b) = &t.node else {
            return Some(vec![Self {
                guards: vec![],
                value: atom(g, t)?,
            }]);
        };
        let left = Self::expand(g, a)?;
        let right = Self::expand(g, b)?;
        let mut out = Vec::new();
        for x in &left {
            for y in &right {
                let mut case = Self::combine(*op, x, y)?;
                if *op == Binary::Sub && derive(&case.guards, &case.value).is_none() {
                    let mut guards = case.guards.clone();
                    guards.push(opposite(&case.value)?);
                    out.push(Self {
                        guards,
                        value: Form::lit(0),
                    });
                    case.guards.push(case.value.clone());
                }
                out.push(case);
                if out.len() > MAX_GOALS {
                    return None;
                }
            }
        }
        Some(out)
    }
}

pub(super) fn comparisons(g: &Graph, t: &Term) -> Option<Vec<(Vec<Form>, Condition)>> {
    let Node::Binary(op, a, b) = &t.node else {
        return None;
    };
    if !a.ty.number() || !b.ty.number() {
        return None;
    }
    let left = Case::expand(g, a)?;
    let right = Case::expand(g, b)?;
    let mut out = Vec::new();
    let mut cost = 0;
    for x in &left {
        for y in &right {
            cost += 1 + x.guards.len() + y.guards.len();
            if cost > MAX_GOALS {
                return None;
            }
            let guards = x.guards.iter().chain(&y.guards).cloned().collect();
            out.push((guards, Condition(*op, x.value.clone(), y.value.clone())));
        }
    }
    Some(out)
}

pub(super) fn assume(g: &Graph, t: &Term, positive: bool, known: &mut Vec<Form>) {
    let Some(mut cases) = comparisons(g, t) else {
        return;
    };
    if cases.len() == 1 {
        known.extend(cases.pop().unwrap().1.facts(positive));
        return;
    }
    let mut possible = Vec::new();
    let mut candidates = Vec::new();
    for (mut guards, condition) in cases {
        guards.extend(condition.facts(positive));
        let mut local = known.clone();
        local.extend_from_slice(&guards);
        if guards
            .iter()
            .filter_map(opposite)
            .any(|goal| derive(&local, &goal).is_some())
        {
            continue;
        }
        candidates.extend(guards);
        possible.push(local);
    }
    if !possible.is_empty() {
        candidates.sort_unstable();
        candidates.dedup();
        known.extend(
            candidates
                .into_iter()
                .filter(|f| possible.iter().all(|facts| derive(facts, f).is_some())),
        );
    }
}
