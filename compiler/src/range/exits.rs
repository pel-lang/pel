use super::results::candidates;
use super::{derive, premise, Atom, Form};
use crate::contracts::{Coverage, Node, Term};
use crate::ir::{Graph, WORD};
use crate::tree::Binary;

fn limits(t: &Term) -> Option<(Form, Form)> {
    let f = match &t.node {
        Node::Literal(n) => Form::lit((*n).into()),
        Node::Input(i) if t.ty.number() => Form::argument(Atom::Input(*i)),
        Node::Length(v) => {
            let Node::Input(i) = v.node else {
                return None;
            };
            Form::argument(Atom::Input(i))
        }
        Node::Index(..) | Node::Packed(..) => {
            return Some((Form::lit(0), Form::lit(t.ty.maximum().into())));
        }
        Node::Binary(Binary::Add, a, b) => {
            let (lo, hi) = limits(a)?;
            let (x, y) = limits(b)?;
            return Some((lo.plus(&x)?, hi.plus(&y)?));
        }
        Node::Binary(Binary::Sub, a, b) => {
            let (lo, hi) = limits(a)?;
            let (x, y) = limits(b)?;
            return Some((lo.minus(&y)?, hi.minus(&x)?));
        }
        _ => return None,
    };
    Some((f.clone(), f))
}

fn relate(g: &Graph, test: &Term, value: &Term, facts: &mut Vec<Form>) {
    let Node::Binary(op, a, b) = &test.node else {
        return;
    };
    if *op == Binary::And {
        relate(g, a, value, facts);
        relate(g, b, value, facts);
        return;
    }
    let result = Box::new(Term {
        ty: WORD,
        line: 0,
        node: Node::Result,
    });
    let node = if &**a == value {
        Node::Binary(*op, result, b.clone())
    } else if &**b == value {
        Node::Binary(*op, a.clone(), result)
    } else {
        return;
    };
    premise(
        g,
        &Term {
            ty: test.ty,
            line: 0,
            node,
        },
        true,
        facts,
    );
}

pub(super) fn shared(g: &Graph, coverage: &Coverage) -> Vec<Form> {
    let mut common = Vec::new();
    for (i, branch) in coverage.success.iter().enumerate() {
        let mut facts = Vec::new();
        if let Some(guard) = &branch.guard {
            premise(g, guard, true, &mut facts);
            if let Some(value) = &branch.value {
                relate(g, guard, value, &mut facts);
            }
        }
        if let Some((lo, hi)) = branch.value.as_deref().and_then(limits) {
            let result = Form::argument(Atom::Result);
            facts.extend(result.minus(&lo));
            facts.extend(hi.minus(&result));
        }
        if i == 0 {
            common.extend(facts.iter().cloned());
            for term in &g.contract.post {
                if common.len() >= 64 {
                    break;
                }
                candidates(g, term, true, &mut common);
            }
            common.retain(|f| !f.factors.is_empty());
            common.sort_unstable();
            common.dedup();
            common.truncate(64);
        }
        common.retain(|goal| derive(&facts, goal).is_some());
        if common.is_empty() {
            break;
        }
    }
    common
}
