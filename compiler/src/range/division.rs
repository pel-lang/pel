use super::{derive, Binary, Decision, Form, Op, Reason, State, Step, Value};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Residue {
    Constant(u64),
    Value(Value),
    Sum(Value, Value),
    Difference,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Origin {
    Constant(u64),
    Product {
        factor: Value,
        term: Value,
        residue: Residue,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Quotient {
    pub origin: Origin,
    pub adjacent: bool,
}

fn multiple(n: &Form, d: &Form) -> Option<u64> {
    let (x, y) = match d.factors.first_key_value() {
        Some((term, &k)) => (*n.factors.get(term)?, k),
        None => (n.constant, d.constant),
    };
    let q = x.checked_div(y)?;
    if d.scale(q)? != *n {
        return None;
    }
    q.try_into().ok()
}

impl State {
    fn residue(&self, tail: &Form) -> Option<Residue> {
        if tail.factors.is_empty() {
            return Some(Residue::Constant(tail.constant.try_into().ok()?));
        }
        let mut recent = self.summands.iter().rev().copied();
        if let Some(v) = recent.clone().take(32).find(|&v| self.get(v) == *tail) {
            return Some(Residue::Value(v));
        }
        for a in recent.by_ref().take(8) {
            let Some(rest) = tail.minus(&self.get(a)) else {
                continue;
            };
            if let Some(&b) = self
                .summands
                .iter()
                .rev()
                .take(8)
                .find(|&&b| self.get(b) == rest)
            {
                return Some(Residue::Sum(a, b));
            }
        }
        Some(Residue::Difference)
    }
}

impl Decision {
    fn establish(&self, goal: Form) -> Option<Reason> {
        let proof = derive(&self.premises, &goal)?;
        Some(Reason {
            goal,
            proof: Some(proof),
        })
    }

    fn interval(&self, n: &Form, d: &Form) -> Option<(Quotient, [Reason; 2])> {
        let first = self
            .premises
            .iter()
            .filter_map(|fact| multiple(&n.minus(fact)?, d))
            .chain(multiple(n, d))
            .max()
            .unwrap_or(0);
        let base = d.scale(i128::from(first))?;
        let lo = self.establish(n.minus(&base)?)?;
        let next = base.plus(d)?;
        if let Some(hi) = self.establish(next.greater(n)?) {
            return Some((
                Quotient {
                    origin: Origin::Constant(first),
                    adjacent: false,
                },
                [lo, hi],
            ));
        }
        let hi = self.establish(next.plus(d)?.greater(n)?)?;
        if let Some(lo) = self.establish(n.minus(&next)?) {
            return Some((
                Quotient {
                    origin: Origin::Constant(first.checked_add(1)?),
                    adjacent: false,
                },
                [lo, hi],
            ));
        }
        Some((
            Quotient {
                origin: Origin::Constant(first),
                adjacent: true,
            },
            [lo, hi],
        ))
    }

    fn split(&self, state: &State, n: &Form, d: &Form) -> Option<(Quotient, [Reason; 2])> {
        state
            .products
            .iter()
            .rev()
            .take(16)
            .find_map(|&(term, x, y)| {
                let factor = if state.get(y) == *d {
                    x
                } else if state.get(x) == *d {
                    y
                } else {
                    return None;
                };
                let tail = n.minus(&state.get(term))?;
                let lo = self.establish(tail.clone())?;
                let (adjacent, hi) = match self.establish(d.greater(&tail)?) {
                    Some(hi) => (false, hi),
                    None => (true, self.establish(d.scale(2)?.greater(&tail)?)?),
                };
                let residue = state.residue(&tail)?;
                let origin = Origin::Product {
                    factor,
                    term,
                    residue,
                };
                Some((Quotient { origin, adjacent }, [lo, hi]))
            })
    }

    pub(super) fn division(&mut self, state: &State, step: &Step) {
        let Op::Binary(Binary::Div | Binary::Mod, x, y) = step.op else {
            return;
        };
        if !self.justified() {
            return;
        }
        let (n, d) = (state.get(x), state.get(y));
        if let Some((q, bounds)) = self.interval(&n, &d).or_else(|| self.split(state, &n, &d)) {
            self.reasons.extend(bounds);
            self.quotient = Some(q);
        }
    }
}
