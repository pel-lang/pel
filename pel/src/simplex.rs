use pel_kernel::logic::{Poly, Term};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rat {
    pub n: i128,
    pub d: i128,
}

pub fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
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
        let g = gcd(n, d).max(1);
        let s = if d < 0 { -1 } else { 1 };
        Some(Rat { n: (n / g).checked_mul(s)?, d: (d / g).checked_mul(s)? })
    }

    pub fn add(self, o: Rat) -> Option<Rat> {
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
        let a = Rat::new(self.n, o.d)?;
        let b = Rat::new(o.n, self.d)?;
        Some(Rat { n: a.n.checked_mul(b.n)?, d: a.d.checked_mul(b.d)? })
    }

    pub fn div(self, o: Rat) -> Option<Rat> {
        self.mul(Rat::new(o.d, o.n)?)
    }

    pub fn less(self, o: Rat) -> Option<bool> {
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
    rows: BTreeMap<usize, BTreeMap<usize, Rat>>,
    lower: Vec<Option<Bound>>,
    upper: Vec<Option<Bound>>,
    value: Vec<Rat>,
    monos: HashMap<Vec<Term>, usize>,
    forms: HashMap<Vec<(usize, i128)>, usize>,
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

    pub fn eval(&self, t: &Term) -> Option<Rat> {
        let p = Poly::of(t).ok()?;
        let mut sum = Rat::ZERO;
        for (m, c) in &p.0 {
            let v = if m.is_empty() {
                Rat::ONE
            } else {
                self.monos.get(m).map_or(Rat::ZERO, |v| self.value[*v])
            };
            sum = sum.add(v.mul(Rat::int(*c))?)?;
        }
        Some(sum)
    }

    pub fn assert(&mut self, p: &Poly, equal: bool, hyp: usize) -> Answer {
        self.try_assert(p, equal, hyp).unwrap_or(Answer::Unknown)
    }

    fn try_assert(&mut self, p: &Poly, equal: bool, hyp: usize) -> Option<Answer> {
        let k = p.offset();
        let mut form: Vec<(usize, i128)> = vec![];
        for (m, c) in &p.0 {
            if !m.is_empty() {
                let v = match self.monos.get(m) {
                    Some(v) => *v,
                    None => {
                        let v = self.column();
                        self.monos.insert(m.clone(), v);
                        v
                    }
                };
                form.push((v, *c));
            }
        }
        if form.is_empty() {
            return Some(match (equal, k.signum()) {
                (_, 0) | (false, 1) => Answer::Open,
                (_, -1) => Answer::Conflict(vec![(hyp, 1)]),
                _ => Answer::Conflict(vec![(hyp, -1)]),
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
        let at = Rat::new(-k, g)?;
        let scale = Rat::new(1, g)?;
        if equal || g > 0 {
            if let Some(c) = self.bound(var, Bound { at, hyp, scale }, true)? {
                return Some(Answer::Conflict(c));
            }
        }
        if equal || g < 0 {
            let scale = scale.neg()?;
            if let Some(c) = self.bound(var, Bound { at, hyp, scale }, false)? {
                return Some(Answer::Conflict(c));
            }
        }
        Some(Answer::Open)
    }

    fn slack(&mut self, form: Vec<(usize, i128)>) -> Option<usize> {
        if let [(v, 1)] = form[..] {
            return Some(v);
        }
        if let Some(v) = self.forms.get(&form) {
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
                    for (w, d) in r {
                        accumulate(&mut row, *w, d.mul(c)?)?;
                    }
                }
                None => accumulate(&mut row, *v, c)?,
            }
        }
        self.value[s] = value;
        self.rows.insert(s, row);
        self.forms.insert(form, s);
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

    pub fn solve(&mut self) -> Answer {
        self.try_solve().unwrap_or(Answer::Unknown)
    }

    fn try_solve(&mut self) -> Option<Answer> {
        for _ in 0..20_000 {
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
            for (v, c) in &self.rows[&b] {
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
        let mut row = self.rows.remove(&b)?;
        let c = row.remove(&v)?;
        let mut fresh = BTreeMap::new();
        for (w, d) in row {
            fresh.insert(w, d.div(c)?.neg()?);
        }
        fresh.insert(b, Rat::ONE.div(c)?);
        for other in self.rows.values_mut() {
            if let Some(k) = other.remove(&v) {
                for (w, d) in &fresh {
                    accumulate(other, *w, d.mul(k)?)?;
                }
            }
        }
        self.rows.insert(v, fresh);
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
