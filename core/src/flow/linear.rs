use super::{Fact, Flow, Node, Term};
use crate::model::Cmp;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;

#[derive(Default)]
pub(super) struct Mix(u64);

impl Mix {
    fn step(&mut self, x: u64) {
        let wide = u128::from(self.0 ^ x ^ 0x9e37_79b9_7f4a_7c15) * 0xd6e8_feb8_6659_fd93;
        self.0 = (wide as u64) ^ (wide >> 64) as u64 ^ self.0.rotate_left(23);
    }
}

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        for part in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..part.len()].copy_from_slice(part);
            self.step(u64::from_le_bytes(word));
        }
        self.step(bytes.len() as u64);
    }

    fn write_u8(&mut self, x: u8) {
        self.step(x.into());
    }

    fn write_u32(&mut self, x: u32) {
        self.step(x.into());
    }

    fn write_u64(&mut self, x: u64) {
        self.step(x);
    }

    fn write_usize(&mut self, x: usize) {
        self.step(x as u64);
    }

    fn write_isize(&mut self, x: isize) {
        self.step(x as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

pub(super) type Quick<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Row {
    atoms: Vec<(Term, i128)>,
    constant: i128,
}

const FAR: u128 = i128::MAX as u128 - 65535;

impl Row {
    fn atom(x: Term) -> Self {
        Self {
            atoms: vec![(x, 1)],
            constant: 0,
        }
    }

    fn keys(&self) -> impl Iterator<Item = Term> + '_ {
        self.atoms.iter().map(|a| a.0)
    }

    fn at(&self, x: Term) -> i128 {
        self.atoms
            .binary_search_by_key(&x, |a| a.0)
            .map_or(0, |i| self.atoms[i].1)
    }

    fn join(&self, times: i128, other: &Self, by: i128) -> Option<Self> {
        let near = |c: i128| (c.unsigned_abs() <= FAR).then_some(c);
        let scale = |c: i128, by: i128| c.checked_mul(by).and_then(near);
        let sum = |a: i128, b: i128| a.checked_add(b).and_then(near);
        let constant = sum(scale(self.constant, times)?, scale(other.constant, by)?)?;
        let mut atoms = Vec::with_capacity(self.atoms.len() + other.atoms.len());
        let (mut i, mut j) = (0, 0);
        loop {
            let (x, c) = match (self.atoms.get(i), other.atoms.get(j)) {
                (Some(a), Some(b)) if a.0 == b.0 => {
                    (i, j) = (i + 1, j + 1);
                    (a.0, sum(scale(a.1, times)?, scale(b.1, by)?)?)
                }
                (Some(a), b) if b.is_none_or(|b| a.0 < b.0) => {
                    i += 1;
                    (a.0, scale(a.1, times)?)
                }
                (_, Some(b)) => {
                    j += 1;
                    (b.0, scale(b.1, by)?)
                }
                _ => break,
            };
            if c != 0 {
                atoms.push((x, c));
            }
        }
        Some(Self { atoms, constant })
    }

    fn add(&mut self, other: &Self, by: i128) -> Option<()> {
        *self = self.join(1, other, by)?;
        Some(())
    }

    fn against(&self, other: &Self) -> Ordering {
        let theirs = other.atoms.iter().map(|&(x, c)| (x, c.wrapping_neg()));
        let atoms = self.atoms.iter().copied().cmp(theirs);
        atoms.then_with(|| self.constant.cmp(&other.constant.wrapping_neg()))
    }

    fn tighten_all(&mut self) {
        let parts = self.atoms.iter().map(|a| a.1).chain([self.constant]);
        let common = parts.fold(0_i128, |mut a, mut b| {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a.abs()
        });
        if common > 1 {
            self.atoms.iter_mut().for_each(|a| a.1 /= common);
            self.constant /= common;
        }
    }

    fn tighten(&mut self) {
        let gcd = |mut a: i128, mut b: i128| {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a.abs()
        };
        let common = self.atoms.iter().fold(0, |a, b| gcd(a, b.1));
        if common > 1 {
            self.atoms.iter_mut().for_each(|a| a.1 /= common);
            self.constant = self.constant.div_euclid(common);
        }
    }
}

type Model = Quick<Term, i128>;

const MODELS: usize = 24;
const ROWS: usize = 1600;
const DENSE: usize = 400;

enum Search {
    Found(Model),
    Clash,
    Open,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Memory {
    gaps: Quick<(Term, Term), Option<Row>>,
    models: Vec<Arc<Model>>,
    fitting: Quick<u64, Vec<Arc<Model>>>,
    asked: Quick<u64, bool>,
}

impl Memory {
    pub(super) fn forget(&mut self) {
        self.models.clear();
        self.fitting.clear();
    }

    pub(super) fn count(&self) -> usize {
        self.asked.len()
    }

    pub(super) fn remember(&mut self, stored: Option<Vec<u8>>) -> usize {
        for &[ref key @ .., found] in stored.iter().flat_map(|s| s.as_chunks::<9>().0) {
            self.asked.insert(u64::from_le_bytes(*key), found == 1);
        }
        self.count()
    }

    pub(super) fn answers(&self) -> Vec<u8> {
        let mut rows = self.asked.iter().collect::<Vec<_>>();
        rows.sort_unstable();
        let row = |(key, found): (&u64, &bool)| {
            let key = key.to_le_bytes();
            key.into_iter().chain([u8::from(*found)])
        };
        rows.into_iter().flat_map(row).collect()
    }
}

impl Row {
    fn value(&self, model: &Model) -> i128 {
        self.atoms.iter().fold(self.constant, |sum, (x, c)| {
            sum.saturating_add(c.saturating_mul(model.get(x).copied().unwrap_or(0)))
        })
    }

    fn limit(&self, x: Term, model: &Model) -> (i128, i128) {
        let c = self.at(x);
        let rest = self.value(model) - c * model.get(&x).copied().unwrap_or(0);
        (c, rest)
    }
}

impl Flow {
    pub(super) fn halted(&self) -> bool {
        let halt = self.halt.as_ref();
        halt.is_some_and(|h| h.load(std::sync::atomic::Ordering::Relaxed))
    }

    fn gap(&self, a: Term, b: Term) -> Option<Row> {
        if let Some(found) = self.memory.borrow().gaps.get(&(a, b)) {
            return found.clone();
        }
        let found = self.row(b).and_then(|b| b.join(1, &self.row(a)?, -1));
        self.memory.borrow_mut().gaps.insert((a, b), found.clone());
        found
    }

    fn holds(&self, model: &Model, Fact(a, op, b): Fact) -> bool {
        let memory = self.memory.borrow();
        let Some(Some(row)) = memory.gaps.get(&(a, b)) else {
            return false;
        };
        let gap = row.value(model);
        match op {
            Cmp::Le => gap >= 0,
            Cmp::Lt => gap > 0,
            Cmp::Ge => gap <= 0,
            Cmp::Gt => gap < 0,
            Cmp::Eq => gap == 0,
            Cmp::Ne => gap != 0,
        }
    }

    fn escapes(&self, place: u64, facts: &[Fact], goal: Fact) -> bool {
        let goal = goal.invert();
        self.gap(goal.0, goal.2);
        if !self.memory.borrow().fitting.contains_key(&place) {
            for f in facts {
                self.gap(f.0, f.2);
            }
            let models = self.memory.borrow().models.clone();
            let fits = |m: &Arc<Model>| facts.iter().all(|&f| self.holds(m, f));
            let found = models.into_iter().filter(fits).collect();
            self.memory.borrow_mut().fitting.insert(place, found);
        }
        let memory = self.memory.borrow();
        let mut near = memory.fitting[&place].iter().rev();
        near.any(|m| self.holds(m, goal))
    }

    fn clashes(&self, place: u64, facts: &[Fact], goal: Fact) -> bool {
        let mut all = facts.to_vec();
        all.push(goal.invert());
        let mut rows = Vec::new();
        for &f in &all {
            if self.rows(f, &mut rows).is_none() {
                return false;
            }
        }
        let mut model = match self.model(rows.clone()) {
            Search::Found(model) => model,
            Search::Clash => return true,
            Search::Open => return false,
        };
        for _ in 0..12 {
            let Some(&bad) = all.iter().find(|&&f| !self.holds(&model, f)) else {
                let mut memory = self.memory.borrow_mut();
                if memory.models.len() >= MODELS {
                    memory.models.remove(0);
                }
                let model = Arc::new(model);
                memory.models.push(model.clone());
                memory.fitting.entry(place).or_default().push(model);
                return false;
            };
            if bad.1 != Cmp::Ne {
                return false;
            }
            let mark = rows.len();
            let sides = [Fact(bad.2, Cmp::Lt, bad.0), Fact(bad.0, Cmp::Lt, bad.2)];
            let next = sides.into_iter().find_map(|side| {
                rows.truncate(mark);
                self.rows(side, &mut rows)?;
                match self.model(rows.clone()) {
                    Search::Found(model) => Some(model),
                    _ => None,
                }
            });
            let Some(next) = next else {
                return false;
            };
            model = next;
        }
        false
    }

    fn model(&self, mut rows: Vec<Row>) -> Search {
        let atoms = rows.iter().flat_map(Row::keys).collect::<BTreeSet<_>>();
        rows.extend(atoms.into_iter().map(Row::atom));
        let mut trail = Vec::new();
        let Some(left) = self.reduce_rows(rows, None, Some(&mut trail)) else {
            return Search::Open;
        };
        if left.iter().any(|r| r.atoms.is_empty() && r.constant < 0) {
            return Search::Clash;
        }
        let model = Self::valued(&trail, true).or_else(|| Self::valued(&trail, false));
        model.map_or(Search::Open, Search::Found)
    }

    fn valued(trail: &[(Term, Vec<Row>)], spread: bool) -> Option<Model> {
        let mut model = Model::default();
        for (x, with) in trail.iter().rev() {
            let (mut low, mut high) = (0, i128::MAX);
            for row in with {
                let (c, rest) = row.limit(*x, &model);
                if c > 0 {
                    low = low.max(rest.div_euclid(c).checked_neg()?);
                } else {
                    high = high.min(rest.div_euclid(-c));
                }
            }
            if low > high {
                return None;
            }
            let step = (x.0 as i128 * 7919) % 1009;
            let room = (high - low).saturating_add(1);
            model.insert(*x, if spread { low + step % room } else { low });
        }
        Some(model)
    }

    pub(super) fn within_sum(&self, part: Term, x: Term) -> bool {
        x == part
            || match self.node(x) {
                Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                    self.within_sum(part, a) || self.within_sum(part, b)
                }
                _ => false,
            }
    }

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
                _ => out = Row::atom(x),
            },
            _ => out = Row::atom(x),
        }
        Some(out)
    }

    pub(super) fn invert(&mut self, pattern: Term, p: usize, x: Term) -> Option<Term> {
        let own = *self.ids.get(&Node::Param(p))?;
        let mut rest = self.row(pattern)?;
        let c = rest.at(own);
        if c == 0 {
            return None;
        }
        rest.add(&Row::atom(own), -c)?;
        if rest.keys().any(|y| self.free[y.0].contains(&p)) {
            return None;
        }
        let side = c.signum();
        let gap = self.row(x)?.join(side, &rest, -side)?;
        let c = c.abs();
        if gap.constant % c != 0 || gap.atoms.iter().any(|a| a.1 % c != 0) {
            return None;
        }
        self.rebuild(&gap, c)
    }

    pub(super) fn shifted(&mut self, x: Term, from: Term, to: Term) -> Option<Term> {
        if from == to {
            return Some(x);
        }
        let row = self.row(x)?.join(1, &self.row(from)?, -1)?;
        let row = row.join(1, &self.row(to)?, 1)?;
        self.rebuild(&row, 1)
    }

    pub(super) fn below(&mut self, x: Term) -> Option<Term> {
        let mut row = self.row(x)?;
        if row.constant <= 0 {
            return None;
        }
        row.constant -= 1;
        self.rebuild(&row, 1)
    }

    pub(super) fn gain(&self, from: Term, to: Term) -> Option<i128> {
        let gap = self.row(to)?.join(1, &self.row(from)?, -1)?;
        gap.atoms.is_empty().then_some(gap.constant)
    }

    pub(super) fn ends(&mut self, x: Term, count: Term, moves: &[(Term, i128)]) -> Vec<Term> {
        let ends = |flow: &Self| {
            let row = flow.row(x)?;
            let (gap, by) = (row.at(count), Row::atom(count));
            let mut first = row.clone();
            first.constant = first.constant.checked_sub(gap)?;
            let mut last = row.join(1, &by, gap.checked_neg()?)?;
            let turn = moves.iter().try_fold(0i128, |sum, &(y, n)| {
                sum.checked_add(row.at(y).checked_mul(n)?)
            })?;
            last = last.join(1, &by, turn)?;
            last.constant = last.constant.checked_sub(turn)?;
            Some([first, last])
        };
        let mut out = Vec::new();
        for mut row in ends(self).into_iter().flatten() {
            row.constant = row.constant.max(0);
            if row.atoms.iter().all(|a| a.1 > 0) {
                out.extend(self.rebuild(&row, 1));
            }
        }
        out
    }

    fn rebuild(&mut self, gap: &Row, c: i128) -> Option<Term> {
        let zero = self.constant(0);
        let mut sides = [zero, zero];
        for &(y, n) in &gap.atoms {
            let times = self.constant(u64::try_from((n / c).abs()).ok()?);
            let part = self.term(Node::Mul(y, times));
            let side = &mut sides[usize::from(n < 0)];
            *side = self.term(Node::Add(*side, part));
        }
        let n = gap.constant / c;
        let part = self.constant(u64::try_from(n.abs()).ok()?);
        let side = &mut sides[usize::from(n < 0)];
        *side = self.term(Node::Add(*side, part));
        Some(self.term(Node::Sub(sides[0], sides[1])))
    }

    pub(super) fn multiple(&self, x: Term) -> Option<(Term, i128)> {
        match self.row(x)?.atoms.as_slice() {
            &[(a, n)] if n > 1 => Some((a, n)),
            _ => None,
        }
    }

    fn opened(&self, row: &Row, facts: &[Fact]) -> Option<Row> {
        let divided = |y: Term| matches!(self.node(y), Node::Div(..) | Node::Mod(..));
        for &(y, c) in row.atoms.iter().filter(|a| !divided(a.0)) {
            let equal = facts.iter().filter(|f| f.1 == Cmp::Eq);
            let mut sides = equal.flat_map(|f| [(f.0, f.2), (f.2, f.0)]);
            let found = sides.find_map(|(from, to)| {
                let to = self.row(to).filter(|_| from == y)?;
                let plain = to.constant >= 0 && to.atoms.iter().all(|a| a.1 > 0);
                let fresh = !to.keys().any(|k| k == y || divided(k));
                (plain && fresh && to.atoms.len() > 1).then_some(to)
            });
            if let Some(to) = found {
                let mut next = row.clone();
                next.add(&Row::atom(y), c.checked_neg()?)?;
                next.add(&to, c)?;
                return Some(next);
            }
        }
        None
    }

    pub(super) fn residues(&mut self, x: Term, n: i128, facts: &[Fact]) -> Vec<(Term, Term)> {
        let mut out = Vec::new();
        let mut next = self.row(x);
        while let Some(row) = next.filter(|_| out.len() < 8) {
            out.extend(self.divided(&row, |c| (c / n, c % n), n));
            next = self.opened(&row, facts);
        }
        out
    }

    pub(super) fn split(&mut self, x: Term, n: u64) -> Vec<(Term, Term)> {
        let Some(row) = self.row(x) else {
            return Vec::new();
        };
        let n = i128::from(n);
        let mut out = Vec::new();
        out.extend(self.divided(&row, |c| if c % n == 0 { (c / n, 0) } else { (0, c) }, n));
        if row.atoms.iter().any(|a| a.1 > n && a.1 % n != 0) {
            out.extend(self.divided(&row, |c| (c / n, c % n), n));
        }
        out
    }

    pub(super) fn onward(&mut self, to: Term, from: Term) -> Term {
        let Some(row) = self.gap(from, to) else {
            return self.term(Node::Sub(to, from));
        };
        let zero = self.constant(0);
        let mut sides = [zero, zero];
        let all = row.atoms.iter().map(|&(x, c)| (Some(x), c));
        for (x, c) in all.chain([(None, row.constant)]) {
            let Ok(times) = u64::try_from(c.unsigned_abs()) else {
                return self.term(Node::Sub(to, from));
            };
            let times = self.constant(times);
            let part = x.map_or(times, |x| self.term(Node::Mul(x, times)));
            let side = &mut sides[usize::from(c < 0)];
            *side = self.term(Node::Add(*side, part));
        }
        self.term(Node::Sub(sides[0], sides[1]))
    }

    pub(super) fn summands(&self, x: Term) -> Vec<Term> {
        let row = self.row(x);
        row.iter().flat_map(Row::keys).collect()
    }

    pub(super) fn singles(&mut self, x: Term) -> Vec<(Term, Term)> {
        let Some(row) = self.row(x) else {
            return Vec::new();
        };
        let ones = row.atoms.iter().filter(|a| a.1 == 1).map(|a| a.0);
        let ones = ones.collect::<Vec<_>>();
        let mut out = Vec::new();
        for one in ones {
            let mut rest = row.clone();
            rest.atoms.retain(|a| a.0 != one);
            if self.laned() || !rest.atoms.is_empty() || rest.constant > 0 {
                let rest = self.divided(&rest, |c| (0, c), i128::MAX);
                out.extend(rest.map(|(_, rest)| (one, rest)));
            }
        }
        out
    }

    pub(super) fn pooled(&mut self, x: Term, n: Term) -> Option<(Term, Term)> {
        let row = self.row(x)?;
        if row.constant < 0 || row.atoms.len() + usize::from(row.constant > 0) < 2 {
            return None;
        }
        let whole = i128::from(self.number(n)?);
        let mut high = self.constant(u64::try_from(row.constant / whole).ok()?);
        let mut low = self.constant(u64::try_from(row.constant % whole).ok()?);
        for (x, c) in row.atoms {
            let times = self.constant(u64::try_from(c).ok()?);
            for (sum, part) in [(&mut high, Node::Div(x, n)), (&mut low, Node::Mod(x, n))] {
                let part = self.term(part);
                let part = self.term(Node::Mul(part, times));
                *sum = self.term(Node::Add(*sum, part));
            }
        }
        Some((high, low))
    }

    fn divided(
        &mut self,
        row: &Row,
        part: impl Fn(i128) -> (i128, i128),
        n: i128,
    ) -> Option<(Term, Term)> {
        if row.constant < 0 || row.atoms.iter().any(|a| a.1 < 0) {
            return None;
        }
        let zero = self.constant(0);
        let mut sums = [zero, zero];
        for &(x, c) in &row.atoms {
            let (high, low) = part(c);
            for (sum, times) in sums.iter_mut().zip([high, low]) {
                if times > 0 {
                    let times = self.constant(u64::try_from(times).ok()?);
                    let part = self.term(Node::Mul(x, times));
                    *sum = self.term(Node::Add(*sum, part));
                }
            }
        }
        let high = self.constant(u64::try_from(row.constant / n).ok()?);
        let low = self.constant(u64::try_from(row.constant % n).ok()?);
        Some((
            self.term(Node::Add(sums[0], high)),
            self.term(Node::Add(sums[1], low)),
        ))
    }

    pub(super) fn steps(&self, fact: Fact) -> BTreeSet<u64> {
        let mut keys = BTreeSet::new();
        self.keys(fact.0, &mut keys);
        self.keys(fact.2, &mut keys);
        let index = |x: Term| match self.node(x) {
            Node::Load(_, _, i, _) => match self.node(i) {
                Node::Add(_, n) => self.number(n).filter(|&n| n > 0),
                _ => None,
            },
            _ => None,
        };
        keys.into_iter().filter_map(index).collect()
    }

    pub(super) fn keys(&self, x: Term, out: &mut BTreeSet<Term>) {
        for x in self.row(x).iter().flat_map(Row::keys) {
            if !out.insert(x) {
                continue;
            }
            match self.node(x) {
                Node::Spec(_, list) => {
                    for actual in &self.lists[list] {
                        if let super::Actual::Scalar(x) = actual {
                            self.keys(*x, out);
                        }
                    }
                }
                Node::Decide(a, _, b) | Node::Div(a, b) | Node::Mod(a, b) | Node::Bits(_, a, b) => {
                    self.keys(a, out);
                    self.keys(b, out);
                }
                Node::Wrap(a) | Node::Pow2(a) => self.keys(a, out),
                _ => {}
            }
        }
    }

    fn rows(&self, Fact(a, op, b): Fact, out: &mut Vec<Row>) -> Option<()> {
        let mut push = |low: Term, high: Term, gap: i128| {
            let mut row = self.gap(low, high)?;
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

    pub(super) fn balances(&self, facts: &[Fact], Fact(a, op, b): Fact) -> bool {
        if op != Cmp::Eq {
            return false;
        }
        let Some(mut goal) = self.gap(a, b) else {
            return false;
        };
        let equal = facts.iter().filter(|f| f.1 == Cmp::Eq);
        let mut rows = equal.filter_map(|f| self.gap(f.0, f.2)).collect::<Vec<_>>();
        while let Some(mut row) = rows.pop() {
            row.tighten_all();
            let Some(&(x, n)) = row.atoms.iter().min_by_key(|a| a.1.unsigned_abs()) else {
                continue;
            };
            let clear = |other: &Row| -> Option<Row> {
                let Some(m) = other.atoms.iter().find(|a| a.0 == x).map(|a| a.1) else {
                    return Some(other.clone());
                };
                let mut out = other.join(n, &row, m.checked_neg()?)?;
                out.tighten_all();
                Some(out)
            };
            let Some(next) = clear(&goal) else {
                return false;
            };
            goal = next;
            rows = rows.iter().filter_map(clear).collect();
        }
        goal.atoms.is_empty() && goal.constant == 0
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
                let plain = self.number(a).zip(self.number(b));
                if plain.is_some_and(|(a, b)| op.test(a, b)) {
                    return true;
                }
                let mut key = Mix::default();
                facts.hash(&mut key);
                let place = key.finish();
                if plain.is_none() {
                    goal.hash(&mut key);
                }
                let key = key.finish();
                if let Some(&found) = self.memory.borrow().asked.get(&key) {
                    return found;
                }
                let found = !self.escapes(place, facts, goal) && self.derives(place, facts, goal);
                self.memory.borrow_mut().asked.insert(key, found);
                found
            }
        }
    }

    fn derives(&self, place: u64, facts: &[Fact], goal: Fact) -> bool {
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
                break;
            }
            let mut wider = scope.clone();
            for &f in facts.iter().filter(|&&f| self.touches(f, &scope)) {
                self.mentions(f.0, &mut wider);
                self.mentions(f.2, &mut wider);
            }
            if wider == scope {
                if self.refuted(facts, goal.invert()) {
                    return true;
                }
                break;
            }
            scope = wider;
        }
        self.clashes(place, facts, goal)
    }

    fn refuted(&self, facts: &[Fact], goal: Fact) -> bool {
        let mut rows = Vec::new();
        if self.rows(goal, &mut rows).is_none() {
            return false;
        }
        let mut atoms = rows[0].keys().collect::<BTreeSet<_>>();
        let mut rest = Vec::new();
        for &fact in facts {
            if self.rows(fact, &mut rest).is_none() {
                return false;
            }
        }
        let mut links = Vec::new();
        for &Fact(a, op, b) in facts.iter().filter(|_| self.laned()) {
            let mut row = Vec::new();
            if op == Cmp::Ne && self.rows(Fact(a, Cmp::Le, b), &mut row).is_some() {
                links.extend(row.iter().map(|r| r.keys().collect::<Vec<_>>()));
            }
        }
        loop {
            let before = rows.len() + atoms.len();
            for link in &links {
                if link.iter().any(|x| atoms.contains(x)) {
                    atoms.extend(link);
                }
            }
            rest.retain(|row| {
                let near = row.keys().any(|x| atoms.contains(&x));
                if near {
                    atoms.extend(row.keys());
                    rows.push(row.clone());
                }
                !near
            });
            if rows.len() + atoms.len() == before {
                break;
            }
        }
        rows.extend(atoms.iter().map(|&x| Row::atom(x)));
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
                if pair[0].keys().all(|x| atoms.contains(&x)) {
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
            let mut atoms = rows[0].keys().collect::<BTreeSet<_>>();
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

    fn absurd(&self, mut rows: Vec<Row>, apart: Vec<Vec<Row>>) -> bool {
        if self.contradiction(rows.clone()) {
            return true;
        }
        let mut groups = BTreeMap::<Vec<(Term, i128)>, BTreeSet<i128>>::new();
        for pair in apart {
            let mut row = pair[0].clone();
            row.constant += 1;
            let Some(lead) = row.atoms.first() else {
                if row.constant == 0 {
                    return true;
                }
                continue;
            };
            let sign = lead.1.signum();
            row.atoms.iter_mut().for_each(|a| a.1 *= sign);
            groups
                .entry(row.atoms)
                .or_default()
                .insert(-sign * row.constant);
        }
        loop {
            let mut changed = false;
            for (atoms, holes) in &groups {
                let Some((low, high)) = self.span(&rows, atoms) else {
                    continue;
                };
                let step = |mut n: i128, by: i128| {
                    while holes.contains(&n) {
                        n += by;
                    }
                    n
                };
                let next = (low.map(|n| step(n, 1)), high.map(|n| step(n, -1)));
                if let (Some(a), Some(b)) = next {
                    if a > b {
                        return true;
                    }
                }
                if next == (low, high) {
                    continue;
                }
                changed = true;
                let form = Row {
                    atoms: atoms.clone(),
                    constant: 0,
                };
                for (bound, sign) in [(next.0, 1), (next.1, -1)] {
                    let Some(n) = bound else { continue };
                    let Some(mut row) = Row::default().join(1, &form, sign) else {
                        return false;
                    };
                    row.constant = -sign * n;
                    rows.push(row);
                }
            }
            if !changed {
                return false;
            }
        }
    }

    fn span(&self, rows: &[Row], atoms: &[(Term, i128)]) -> Option<(Option<i128>, Option<i128>)> {
        let mut rows = rows.to_vec();
        let mark = Term(usize::MAX);
        for sign in [1, -1] {
            let mut row = Row {
                atoms: atoms.iter().map(|&(x, c)| (x, c * sign)).collect(),
                constant: 0,
            };
            row.atoms.push((mark, -sign));
            rows.push(row);
        }
        let (mut low, mut high) = (None::<i128>, None::<i128>);
        for row in self.eliminate(rows, Some(mark))? {
            let &[(_, c)] = row.atoms.as_slice() else {
                continue;
            };
            if c > 0 {
                let n = -row.constant.div_euclid(c);
                low = Some(low.map_or(n, |m| m.max(n)));
            } else {
                let n = row.constant.div_euclid(-c);
                high = Some(high.map_or(n, |m| m.min(n)));
            }
        }
        Some((low, high))
    }

    fn contradiction(&self, rows: Vec<Row>) -> bool {
        self.eliminate(rows, None)
            .is_some_and(|rows| rows.iter().any(|r| r.atoms.is_empty() && r.constant < 0))
    }

    fn eliminate(&self, rows: Vec<Row>, keep: Option<Term>) -> Option<Vec<Row>> {
        self.reduce_rows(rows, keep, None)
    }

    fn reduce_rows(
        &self,
        mut rows: Vec<Row>,
        keep: Option<Term>,
        mut trail: Option<&mut Vec<(Term, Vec<Row>)>>,
    ) -> Option<Vec<Row>> {
        loop {
            if rows.iter().any(|r| r.atoms.is_empty() && r.constant < 0) {
                return Some(rows);
            }
            rows.retain(|r| !r.atoms.is_empty());
            rows.sort_unstable();
            rows.dedup_by(|b, a| a.atoms == b.atoms);
            self.work.set(self.work.get() + rows.len());
            let many = rows.len() > DENSE && (rows.len() > ROWS || !self.laned());
            if many
                || self.most.get().is_some_and(|most| self.work.get() > most)
                || crate::heap::over()
            {
                return None;
            }
            let equal = rows.iter().filter(|r| r.atoms[0].1 < 0).find_map(|row| {
                let &(x, _) = row
                    .atoms
                    .iter()
                    .find(|a| a.1.abs() == 1 && Some(a.0) != keep)?;
                rows.binary_search_by(|other| other.against(row))
                    .ok()
                    .map(|_| (x, row.clone()))
            });
            if let Some((x, row)) = equal {
                let sign = row.at(x);
                if let Some(trail) = &mut trail {
                    let opposite = Row::default().join(1, &row, -1)?;
                    trail.push((x, vec![row.clone(), opposite]));
                }
                let mut next = Vec::with_capacity(rows.len());
                for other in rows {
                    let c = other.at(x);
                    if c == 0 {
                        next.push(other);
                        continue;
                    }
                    let mut joined = other.join(1, &row, -c * sign)?;
                    joined.tighten();
                    next.push(joined);
                }
                rows = next;
                continue;
            }
            if rows.len() > DENSE {
                return None;
            }
            let mut counts = BTreeMap::<Term, (usize, usize)>::new();
            for &(x, c) in rows.iter().flat_map(|r| &r.atoms) {
                let slot = counts.entry(x).or_default();
                if c > 0 {
                    slot.0 += 1;
                } else {
                    slot.1 += 1;
                }
            }
            let next = counts.iter().filter(|(x, _)| Some(**x) != keep);
            let Some((&x, _)) = next.min_by_key(|(_, (p, n))| p * n) else {
                return Some(rows);
            };
            let (with, mut next): (Vec<_>, Vec<_>) = rows.into_iter().partition(|r| r.at(x) != 0);
            if let Some(trail) = &mut trail {
                trail.push((x, with.clone()));
            }
            for up in with.iter().filter(|r| r.at(x) > 0) {
                for down in with.iter().filter(|r| r.at(x) < 0) {
                    let mut row = up.join(-down.at(x), down, up.at(x))?;
                    row.tighten();
                    next.push(row);
                }
            }
            rows = next;
        }
    }
}
