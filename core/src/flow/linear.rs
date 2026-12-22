use super::{Fact, Flow, Node, Term};
use crate::model::Cmp;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Row {
    atoms: BTreeMap<Term, i128>,
    constant: i128,
}

impl Row {
    fn add(&mut self, other: &Self, by: i128) -> Option<()> {
        self.constant = self.constant.checked_add(other.constant.checked_mul(by)?)?;
        for (&x, &c) in &other.atoms {
            let slot = self.atoms.entry(x).or_default();
            *slot = slot.checked_add(c.checked_mul(by)?)?;
        }
        self.atoms.retain(|_, c| *c != 0);
        Some(())
    }

    fn tighten(&mut self) {
        let gcd = |mut a: i128, mut b: i128| {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a.abs()
        };
        let common = self.atoms.values().fold(0, |a, &b| gcd(a, b));
        if common > 1 {
            self.atoms.values_mut().for_each(|c| *c /= common);
            self.constant = self.constant.div_euclid(common);
        }
    }
}

impl Flow {
    fn row(&self, x: Term) -> Option<Row> {
        let mut out = Row::default();
        match self.node(x) {
            Node::Num(n) => out.constant = i128::from(n),
            Node::Add(a, b) => {
                out.add(&self.row(a)?, 1)?;
                out.add(&self.row(b)?, 1)?;
            }
            Node::Sub(a, b) => {
                out.add(&self.row(a)?, 1)?;
                out.add(&self.row(b)?, -1)?;
            }
            Node::Mul(a, b) => match (self.number(a), self.number(b)) {
                (Some(n), _) => out.add(&self.row(b)?, i128::from(n))?,
                (_, Some(n)) => out.add(&self.row(a)?, i128::from(n))?,
                _ => {
                    out.atoms.insert(x, 1);
                }
            },
            Node::Arg(_)
            | Node::Param(_)
            | Node::Load(..)
            | Node::Answer
            | Node::Spec(..)
            | Node::Decide(..) => {
                out.atoms.insert(x, 1);
            }
        }
        Some(out)
    }

    fn rows(&self, Fact(a, op, b): Fact, out: &mut Vec<Row>) -> Option<()> {
        let mut push = |low: Term, high: Term, gap: i128| {
            let mut row = self.row(high)?;
            row.add(&self.row(low)?, -1)?;
            row.constant -= gap;
            row.tighten();
            out.push(row);
            Some(())
        };
        match op {
            Cmp::Le => push(a, b, 0),
            Cmp::Lt => push(a, b, 1),
            Cmp::Ge => push(b, a, 0),
            Cmp::Gt => push(b, a, 1),
            Cmp::Eq => {
                push(a, b, 0)?;
                push(b, a, 0)
            }
            Cmp::Ne => Some(()),
        }
    }

    pub(super) fn entails(&self, facts: &[Fact], goal: Fact) -> bool {
        if facts.contains(&goal) || goal.0 == goal.2 && goal.1.test(0, 0) {
            return true;
        }
        let Fact(a, op, b) = goal;
        match op {
            Cmp::Eq => {
                self.entails(facts, Fact(a, Cmp::Le, b)) && self.entails(facts, Fact(b, Cmp::Le, a))
            }
            _ => {
                let mut scope = self.scope(goal);
                for _ in 0..3 {
                    let near = facts
                        .iter()
                        .copied()
                        .filter(|&f| self.within(f, &scope))
                        .collect::<Vec<_>>();
                    if self.refuted(&near, goal.invert()) {
                        return true;
                    }
                    if near.len() == facts.len() {
                        return false;
                    }
                    let mut wider = scope.clone();
                    for &f in facts.iter().filter(|&&f| self.touches(f, &scope)) {
                        self.mentions(f.0, &mut wider);
                        self.mentions(f.2, &mut wider);
                    }
                    if wider == scope {
                        return false;
                    }
                    scope = wider;
                }
                false
            }
        }
    }

    fn refuted(&self, facts: &[Fact], goal: Fact) -> bool {
        let mut rows = Vec::new();
        if self.rows(goal, &mut rows).is_none() {
            return false;
        }
        let mut atoms = rows[0].atoms.keys().copied().collect::<BTreeSet<_>>();
        let mut rest = Vec::new();
        for &fact in facts {
            if self.rows(fact, &mut rest).is_none() {
                return false;
            }
        }
        loop {
            let before = rows.len();
            rest.retain(|row| {
                let near = row.atoms.keys().any(|x| atoms.contains(x));
                if near {
                    atoms.extend(row.atoms.keys());
                    rows.push(row.clone());
                }
                !near
            });
            if rows.len() == before {
                break;
            }
        }
        rows.extend(atoms.iter().map(|&x| Row {
            atoms: BTreeMap::from([(x, 1)]),
            constant: 0,
        }));
        rows.sort();
        rows.dedup();
        let mut apart = Vec::new();
        for &Fact(a, op, b) in facts {
            if op == Cmp::Ne {
                let mut pair = Vec::new();
                if self.rows(Fact(a, Cmp::Lt, b), &mut pair).is_none()
                    || self.rows(Fact(b, Cmp::Lt, a), &mut pair).is_none()
                {
                    return false;
                }
                if pair[0].atoms.keys().all(|x| atoms.contains(x)) {
                    apart.push(pair);
                }
            }
        }
        self.absurd(rows, apart)
    }

    pub(super) fn inconsistent(&self, facts: &[Fact]) -> bool {
        let mut groups = Vec::<(BTreeSet<Term>, Vec<Fact>)>::new();
        for &fact in facts {
            let mut rows = Vec::new();
            let apart = Fact(fact.0, Cmp::Le, fact.2);
            let shape = if fact.1 == Cmp::Ne { apart } else { fact };
            if self.rows(shape, &mut rows).is_none() {
                return false;
            }
            let mut atoms = rows[0].atoms.keys().copied().collect::<BTreeSet<_>>();
            let mut members = vec![fact];
            groups.retain(|(other, facts)| {
                let apart = other.is_disjoint(&atoms);
                if !apart {
                    atoms.extend(other);
                    members.extend(facts);
                }
                apart
            });
            groups.push((atoms, members));
        }
        groups.iter().any(|(_, facts)| {
            facts
                .iter()
                .find(|f| f.1 != Cmp::Ne)
                .is_some_and(|&first| self.refuted(facts, first))
        })
    }

    fn absurd(&self, mut rows: Vec<Row>, mut apart: Vec<Vec<Row>>) -> bool {
        if self.contradiction(rows.clone()) {
            return true;
        }
        loop {
            let before = apart.len();
            let mut absurd = false;
            apart.retain(|pair| {
                let closed = [0, 1].map(|side| {
                    let mut with = rows.clone();
                    with.push(pair[side].clone());
                    self.contradiction(with)
                });
                match closed {
                    [true, true] => absurd = true,
                    [true, false] => rows.push(pair[1].clone()),
                    [false, true] => rows.push(pair[0].clone()),
                    [false, false] => return true,
                }
                false
            });
            if absurd {
                return true;
            }
            if apart.len() == before {
                return false;
            }
        }
    }

    fn contradiction(&self, mut rows: Vec<Row>) -> bool {
        loop {
            if rows.iter().any(|r| r.atoms.is_empty() && r.constant < 0) {
                return true;
            }
            rows.retain(|r| !r.atoms.is_empty());
            let mut counts = BTreeMap::<Term, (usize, usize)>::new();
            for row in &rows {
                for (&x, &c) in &row.atoms {
                    let slot = counts.entry(x).or_default();
                    if c > 0 {
                        slot.0 += 1;
                    } else {
                        slot.1 += 1;
                    }
                }
            }
            let Some((&x, _)) = counts.iter().min_by_key(|(_, (p, n))| p * n) else {
                return false;
            };
            let (with, mut next): (Vec<_>, Vec<_>) =
                rows.into_iter().partition(|r| r.atoms.contains_key(&x));
            for up in with.iter().filter(|r| r.atoms[&x] > 0) {
                for down in with.iter().filter(|r| r.atoms[&x] < 0) {
                    let mut row = Row::default();
                    if row.add(up, -down.atoms[&x]).is_none()
                        || row.add(down, up.atoms[&x]).is_none()
                    {
                        return false;
                    }
                    row.tighten();
                    next.push(row);
                }
            }
            next.sort();
            next.dedup();
            if next.len() > 400 {
                return false;
            }
            rows = next;
        }
    }
}
