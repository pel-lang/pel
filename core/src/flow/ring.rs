use super::{Flow, Node, Term};
use std::collections::{BTreeMap, BTreeSet};

const TERMS: usize = 24;

type Sum = BTreeMap<Vec<Term>, u64>;

impl Flow {
    pub(super) fn factors(&self, x: Term, out: &mut BTreeSet<Term>) {
        match self.node(x) {
            Node::Num(_) => {}
            Node::Add(a, b) | Node::Mul(a, b) => {
                self.factors(a, out);
                self.factors(b, out);
            }
            _ => {
                out.insert(x);
            }
        }
    }

    pub(super) fn large(&self, x: Term) -> Option<u128> {
        match self.node(x) {
            Node::Num(n) => Some(n.into()),
            Node::Add(a, b) => self.large(a)?.checked_add(self.large(b)?),
            Node::Mul(a, b) => self.large(a)?.checked_mul(self.large(b)?),
            _ => None,
        }
    }

    pub(super) fn lowered(&mut self, x: Term) -> Option<Term> {
        match self.node(x) {
            Node::Num(n) => Some(self.constant(n.checked_sub(1)?)),
            Node::Add(a, b) => {
                if let Some(b) = self.lowered(b) {
                    return Some(self.term(Node::Add(a, b)));
                }
                let a = self.lowered(a)?;
                Some(self.term(Node::Add(a, b)))
            }
            _ => None,
        }
    }

    fn expand(&self, x: Term, names: &[(Term, Term)]) -> Option<Sum> {
        let mut out = Sum::new();
        match self.node(x) {
            Node::Num(n) => {
                out.insert(Vec::new(), n);
            }
            Node::Add(a, b) => {
                out = self.expand(a, names)?;
                for (part, n) in self.expand(b, names)? {
                    let sum = out.entry(part).or_default();
                    *sum = sum.checked_add(n)?;
                }
            }
            Node::Mul(a, b) => {
                let (left, right) = (self.expand(a, names)?, self.expand(b, names)?);
                for (p, m) in &left {
                    for (q, n) in &right {
                        let mut part = [p.as_slice(), q].concat();
                        part.sort_unstable();
                        let sum = out.entry(part).or_default();
                        *sum = sum.checked_add(m.checked_mul(*n)?)?;
                    }
                }
            }
            _ => match names.iter().find(|n| n.0 == x) {
                Some(&(_, to)) => return self.expand(to, &[]),
                None => {
                    out.insert(vec![x], 1);
                }
            },
        }
        (out.len() <= TERMS).then_some(out)
    }

    pub(super) fn polynomial(&mut self, x: Term, names: &[(Term, Term)]) -> Option<Term> {
        let mut out = self.constant(0);
        for (part, n) in self.expand(x, names)? {
            let times = self.constant(n);
            let part = part.into_iter().reduce(|a, b| self.term(Node::Mul(a, b)));
            let part = match part {
                Some(x) => self.term(Node::Mul(x, times)),
                None => times,
            };
            out = self.term(Node::Add(out, part));
        }
        Some(out)
    }
}
