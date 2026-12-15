use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rat {
    pub n: i128,
    pub d: i128,
}

pub fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
    if a <= u64::MAX as u128 && b <= u64::MAX as u128 {
        let (mut x, mut y) = (a as u64, b as u64);
        while y != 0 {
            (x, y) = (y, x % y);
        }
        return i128::try_from(x).unwrap_or(1);
    }
    while b != 0 {
        (a, b) = (b, a % b);
    }
    i128::try_from(a).unwrap_or(1)
}

impl Rat {
    pub const ZERO: Rat = Rat { n: 0, d: 1 };
    pub const ONE: Rat = Rat { n: 1, d: 1 };

    pub fn int(n: i128) -> Rat {
        Rat { n, d: 1 }
    }

    pub fn new(n: i128, d: i128) -> Option<Rat> {
        if d == 0 {
            return None;
        }
        if d == 1 {
            return Some(Rat { n, d: 1 });
        }
        let g = gcd(n, d).max(1);
        let s = if d < 0 { -1 } else { 1 };
        Some(Rat { n: (n / g).checked_mul(s)?, d: (d / g).checked_mul(s)? })
    }

    pub fn add(self, o: Rat) -> Option<Rat> {
        if self.d == 1 && o.d == 1 {
            return Some(Rat { n: self.n.checked_add(o.n)?, d: 1 });
        }
        let g = gcd(self.d, o.d);
        let left = self.n.checked_mul(o.d / g)?;
        let right = o.n.checked_mul(self.d / g)?;
        Rat::new(left.checked_add(right)?, self.d.checked_mul(o.d / g)?)
    }

    pub fn neg(self) -> Option<Rat> {
        Some(Rat { n: self.n.checked_neg()?, d: self.d })
    }

    pub fn sub(self, o: Rat) -> Option<Rat> {
        self.add(o.neg()?)
    }

    pub fn mul(self, o: Rat) -> Option<Rat> {
        if self.d == 1 && o.d == 1 {
            return Some(Rat { n: self.n.checked_mul(o.n)?, d: 1 });
        }
        let a = Rat::new(self.n, o.d)?;
        let b = Rat::new(o.n, self.d)?;
        Some(Rat { n: a.n.checked_mul(b.n)?, d: a.d.checked_mul(b.d)? })
    }

    pub fn div(self, o: Rat) -> Option<Rat> {
        self.mul(Rat::new(o.d, o.n)?)
    }

    pub fn less(self, o: Rat) -> Option<bool> {
        if self.d == 1 && o.d == 1 {
            return Some(self.n.checked_add(o.n.checked_neg()?)? < 0);
        }
        Some(self.sub(o)?.n < 0)
    }
}

#[derive(Clone, Copy)]
struct Bound {
    at: Rat,
    hyp: usize,
    scale: Rat,
}

#[derive(Clone, Default)]
pub struct Simplex {
    rows: BTreeMap<usize, Rc<BTreeMap<usize, Rat>>>,
    lower: Vec<Option<Bound>>,
    upper: Vec<Option<Bound>>,
    value: Vec<Rat>,
    columns: HashMap<usize, usize>,
    forms: HashMap<Rc<[(usize, i128)]>, usize>,
}

pub type Conflict = Vec<(usize, i128)>;

pub enum Answer {
    Open,
    Conflict(Conflict),
    Unknown,
}

impl Simplex {
    fn column(&mut self) -> usize {
        self.lower.push(None);
        self.upper.push(None);
        self.value.push(Rat::ZERO);
        self.value.len() - 1
    }

    pub fn assert(&mut self, p: &[(usize, i128)], k: i128, hyp: usize) -> Answer {
        self.try_assert(p, k, hyp).unwrap_or(Answer::Unknown)
    }

    fn try_assert(&mut self, p: &[(usize, i128)], k: i128, hyp: usize) -> Option<Answer> {
        let mut form: Vec<(usize, i128)> = vec![];
        for (x, c) in p.iter().filter(|p| p.1 != 0) {
            let v = match self.columns.get(x) {
                Some(v) => *v,
                None => {
                    let v = self.column();
                    self.columns.insert(*x, v);
                    v
                }
            };
            form.push((v, *c));
        }
        if form.is_empty() {
            return Some(match k < 0 {
                true => Answer::Conflict(vec![(hyp, 1)]),
                false => Answer::Open,
            });
        }
        form.sort();
        let mut g = form.iter().fold(0, |g, (_, c)| gcd(g, *c));
        if form[0].1 < 0 {
            g = -g;
        }
        for f in &mut form {
            f.1 /= g;
        }
        let var = self.slack(form)?;
        let (at, scale) = (Rat::new(k.checked_neg()?, g)?, Rat::new(1, g.checked_abs()?)?);
        Some(match self.bound(var, Bound { at, hyp, scale }, g > 0)? {
            Some(c) => Answer::Conflict(c),
            None => Answer::Open,
        })
    }

    fn slack(&mut self, form: Vec<(usize, i128)>) -> Option<usize> {
        if let [(v, 1)] = form[..] {
            return Some(v);
        }
        if let Some(v) = self.forms.get(form.as_slice()) {
            return Some(*v);
        }
        let s = self.column();
        let mut row: BTreeMap<usize, Rat> = BTreeMap::new();
        let mut value = Rat::ZERO;
        for (v, c) in &form {
            let c = Rat::int(*c);
            value = value.add(self.value[*v].mul(c)?)?;
            match self.rows.get(v) {
                Some(r) => {
                    for (w, d) in r.iter() {
                        accumulate(&mut row, *w, d.mul(c)?)?;
                    }
                }
                None => accumulate(&mut row, *v, c)?,
            }
        }
        self.value[s] = value;
        self.rows.insert(s, Rc::new(row));
        self.forms.insert(form.into(), s);
        Some(s)
    }

    fn bound(&mut self, v: usize, b: Bound, is_lower: bool) -> Option<Option<Conflict>> {
        let (same, other) = match is_lower {
            true => (self.lower[v], self.upper[v]),
            false => (self.upper[v], self.lower[v]),
        };
        let tighter = |a: Rat, b: Rat| if is_lower { b.less(a) } else { a.less(b) };
        if let Some(old) = same {
            if !tighter(b.at, old.at)? {
                return Some(None);
            }
        }
        if let Some(o) = other {
            if tighter(b.at, o.at)? {
                return Some(Some(combine(&[(b, Rat::ONE), (o, Rat::ONE)])?));
            }
        }
        match is_lower {
            true => self.lower[v] = Some(b),
            false => self.upper[v] = Some(b),
        }
        if !self.rows.contains_key(&v) && tighter(b.at, self.value[v])? {
            self.shift(v, b.at)?;
        }
        Some(None)
    }

    fn shift(&mut self, v: usize, to: Rat) -> Option<()> {
        let delta = to.sub(self.value[v])?;
        self.value[v] = to;
        for (b, row) in &self.rows {
            if let Some(c) = row.get(&v) {
                self.value[*b] = self.value[*b].add(c.mul(delta)?)?;
            }
        }
        Some(())
    }

    pub(crate) fn coordinates(&self) -> impl Iterator<Item = (usize, Rat)> + '_ {
        self.columns.iter().map(|(x, v)| (*x, self.value[*v]))
    }

    pub fn point(&self) -> HashMap<usize, Rat> {
        self.coordinates().collect()
    }

    pub fn solve(&mut self) -> Answer {
        self.try_solve(true).unwrap_or(Answer::Unknown)
    }

    pub(crate) fn restore(&mut self) -> Answer {
        self.try_solve(false).unwrap_or(Answer::Unknown)
    }

    fn try_solve(&mut self, count: bool) -> Option<Answer> {
        for _ in 0..20_000 {
            if count {
                crate::auto::tick(1);
            }
            let mut broken = None;
            for b in self.rows.keys() {
                if let Some(l) = self.lower[*b] {
                    if self.value[*b].less(l.at)? {
                        broken = Some((*b, l, true));
                        break;
                    }
                }
                if let Some(u) = self.upper[*b] {
                    if u.at.less(self.value[*b])? {
                        broken = Some((*b, u, false));
                        break;
                    }
                }
            }
            let Some((b, limit, raise)) = broken else { return Some(Answer::Open) };
            let mut reasons = vec![(limit, Rat::ONE)];
            let mut pivot = None;
            for (v, c) in self.rows[&b].iter() {
                let up = (c.n > 0) == raise;
                let stop = if up { self.upper[*v] } else { self.lower[*v] };
                match stop {
                    Some(s) if s.at == self.value[*v] => {
                        reasons.push((s, if c.n < 0 { c.neg()? } else { *c }));
                    }
                    _ => {
                        pivot = Some(*v);
                        break;
                    }
                }
            }
            let Some(v) = pivot else { return Some(Answer::Conflict(combine(&reasons)?)) };
            let c = self.rows[&b][&v];
            let step = limit.at.sub(self.value[b])?.div(c)?;
            let to = self.value[v].add(step)?;
            self.shift(v, to)?;
            self.pivot(b, v)?;
        }
        None
    }

    fn pivot(&mut self, b: usize, v: usize) -> Option<()> {
        let row = self.rows.remove(&b)?;
        let c = *row.get(&v)?;
        let mut fresh = BTreeMap::new();
        for (&w, &d) in row.iter() {
            if w != v {
                fresh.insert(w, d.div(c)?.neg()?);
            }
        }
        fresh.insert(b, Rat::ONE.div(c)?);
        for other in self.rows.values_mut() {
            if other.contains_key(&v) {
                let other = Rc::make_mut(other);
                let k = other.remove(&v)?;
                for (w, d) in &fresh {
                    accumulate(other, *w, d.mul(k)?)?;
                }
            }
        }
        self.rows.insert(v, Rc::new(fresh));
        Some(())
    }
}

fn accumulate(row: &mut BTreeMap<usize, Rat>, v: usize, c: Rat) -> Option<()> {
    let sum = row.get(&v).copied().unwrap_or(Rat::ZERO).add(c)?;
    if sum.n == 0 {
        row.remove(&v);
    } else {
        row.insert(v, sum);
    }
    Some(())
}

fn combine(parts: &[(Bound, Rat)]) -> Option<Conflict> {
    let mut sum: BTreeMap<usize, Rat> = BTreeMap::new();
    for (b, k) in parts {
        accumulate(&mut sum, b.hyp, b.scale.mul(*k)?)?;
    }
    let mut scale: i128 = 1;
    for c in sum.values() {
        scale = (scale / gcd(scale, c.d)).checked_mul(c.d)?;
    }
    let mut out = vec![];
    for (h, c) in sum {
        out.push((h, c.n.checked_mul(scale / c.d)?));
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extend(lp: &mut Simplex, seed: usize, n: usize) -> Result<(), Conflict> {
        let conflicts = |result| match result {
            Answer::Open => Ok(()),
            Answer::Conflict(c) => Err(c),
            Answer::Unknown => panic!("bounded system overflowed"),
        };
        for i in 0..n {
            let v = (seed * 17 + 11 * i) % 7;
            let next = (v + 1 + seed % 3) % 7;
            let pair = [(v, 1), (next, -1)];
            let bound = if seed == 0 {
                2
            } else if seed % 4 == 0 {
                ((seed + i) % 5) as i128
            } else {
                ((seed * 13 + i * 19) % 17) as i128 - 8
            };
            conflicts(lp.assert(&pair, bound, seed * 100 + i))?;
            conflicts(lp.solve())?;
        }
        Ok(())
    }

    #[test]
    fn cloned_simplex_preserves_parent_and_siblings() {
        let mut base = Simplex::default();
        extend(&mut base, 0, 7).unwrap();
        let original = base.point();
        let parent_rows = base.rows.clone();
        let mut hits = [0; 2];
        for seed in 1..=128 {
            let mut copy = base.clone();
            let mut fresh = Simplex::default();
            extend(&mut fresh, 0, 7).unwrap();
            let expected = extend(&mut fresh, seed, 7);
            hits[usize::from(expected.is_ok())] += 1;
            assert_eq!(extend(&mut copy, seed, 7), expected);
            assert_eq!(copy.point(), fresh.point());
            assert_eq!(copy.rows, fresh.rows);
            assert_eq!(base.rows, parent_rows);
            assert_eq!(base.point(), original);
            assert!(base.rows.iter().all(|(i, row)| Rc::ptr_eq(row, &parent_rows[i])));
        }
        assert!(hits.iter().all(|n| *n > 0));
    }
}
