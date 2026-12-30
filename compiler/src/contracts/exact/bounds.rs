use super::{Node, Term};
use crate::ir::{Label, Value};
use crate::tree::{Binary, WordOp};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub(super) type Site = (Label, usize, usize);

pub(crate) struct Exit {
    pub(crate) guard: Option<Rc<Term>>,
    pub(crate) value: Option<Rc<Term>>,
}

#[derive(Default)]
pub(crate) struct Coverage {
    pub(crate) success: Vec<Exit>,
    body: BTreeMap<Value, bool>,
    calls: BTreeMap<Site, BTreeMap<Value, bool>>,
}

impl Coverage {
    pub(super) fn record(&mut self, calls: &[Site], status: Value, safe: bool) {
        let checks = match calls {
            [] => &mut self.body,
            [site] => self.calls.entry(*site).or_default(),
            _ => return,
        };
        *checks.entry(status).or_insert(true) &= safe;
    }

    pub(crate) fn removable(&self, site: Option<Site>) -> BTreeSet<Value> {
        let checks = match site {
            None => Some(&self.body),
            Some(at) => self.calls.get(&at),
        };
        checks
            .into_iter()
            .flatten()
            .filter_map(|(&id, &safe)| safe.then_some(id))
            .collect()
    }
}

struct Window<'a> {
    base: Option<&'a Term>,
    end: &'a Term,
    remaining: u64,
}

fn window(test: &Term) -> Option<Window<'_>> {
    use Binary::*;
    let Node::Binary(op, x, y) = &test.node else {
        return None;
    };
    let (left, right) = match op {
        Lt | Le => (x, y),
        Gt | Ge => (y, x),
        _ => return None,
    };
    let mut remaining = u64::from(matches!(op, Lt | Gt));
    let (mut base, end) = match (&left.node, &right.node) {
        (Node::Literal(width), Node::Binary(Sub, end, start)) => {
            remaining = remaining.checked_add(*width)?;
            if remaining == 0 {
                return None;
            }
            (start, end)
        }
        _ => (left, right),
    };
    if !matches!(end.node, Node::Length(_)) {
        return None;
    }
    while let Node::Binary(Add, start, amount) = &base.node {
        let Node::Literal(n) = amount.node else { break };
        remaining = remaining.checked_add(n)?;
        base = start;
    }
    let base = if let Node::Literal(offset) = base.node {
        remaining = remaining.checked_add(offset)?;
        None
    } else {
        Some(base.as_ref())
    };
    Some(Window {
        base,
        end,
        remaining,
    })
}

fn any(test: &Term, accepts: &impl Fn(Window<'_>) -> bool) -> bool {
    match &test.node {
        Node::Binary(Binary::And, a, b) => any(a, accepts) || any(b, accepts),
        _ => window(test).is_some_and(accepts),
    }
}

fn ceiling(t: &Term, guard: Option<&Term>) -> Option<u64> {
    match &t.node {
        Node::Literal(n) => Some(*n),
        Node::Length(_) => Some(i64::MAX as u64),
        Node::Packed(..) | Node::Index(..) => Some(t.ty.maximum()),
        Node::Binary(Binary::Add, a, b) => ceiling(a, guard)?.checked_add(ceiling(b, guard)?),
        _ if guard.is_some_and(|g| any(g, &|bound| bound.base == Some(t))) => Some(i64::MAX as u64),
        _ => None,
    }
}

pub(super) fn guaranteed(guard: Option<&Term>, test: &Term) -> bool {
    if let Some(required) = window(test) {
        return guard.is_some_and(|g| {
            any(g, &|have| {
                required.base == have.base
                    && required.end == have.end
                    && required.remaining <= have.remaining
            })
        });
    }
    let Node::Binary(Binary::Eq, high, zero) = &test.node else {
        return false;
    };
    if !matches!(zero.node, Node::Literal(0)) {
        return false;
    }
    let Node::Binary(Binary::Word(WordOp::Carry), a, b) = &high.node else {
        return false;
    };
    let (Some(left), Some(right)) = (ceiling(a, guard), ceiling(b, guard)) else {
        return false;
    };
    left.checked_add(right).is_some()
}
