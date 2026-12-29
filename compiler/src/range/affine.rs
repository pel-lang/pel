use std::collections::{BTreeMap, BTreeSet};

const MAX: i128 = u64::MAX as i128;
const TERMS: usize = 16;
const BUDGET: usize = 192;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Atom {
    Input(usize),
    Result,
    Place(usize),
    Value(usize),
    Captured(usize),
    Returned(usize),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Form {
    pub constant: i128,
    pub factors: BTreeMap<Atom, i128>,
}

impl Form {
    pub(super) fn instantiate(
        &self,
        result: &Self,
        input: impl Fn(usize) -> Option<Self>,
    ) -> Option<Self> {
        let mut out = Self::lit(self.constant);
        for (&atom, &k) in &self.factors {
            let term = match atom {
                Atom::Result => result.clone(),
                Atom::Input(i) => input(i)?,
                _ => return None,
            };
            out = out.plus(&term.scale(k)?)?;
        }
        Some(out)
    }

    pub fn lit(n: i128) -> Self {
        Self {
            constant: n,
            factors: BTreeMap::new(),
        }
    }

    pub fn argument(atom: Atom) -> Self {
        Self {
            constant: 0,
            factors: BTreeMap::from([(atom, 1)]),
        }
    }

    pub fn scale(&self, k: i128) -> Option<Self> {
        if k == 0 {
            return Some(Self::lit(0));
        }
        let mut result = self.clone();
        result.constant = result.constant.checked_mul(k)?;
        for value in result.factors.values_mut() {
            *value = value.checked_mul(k)?;
        }
        Some(result)
    }

    pub fn plus(&self, right: &Self) -> Option<Self> {
        let mut result = self.clone();
        result.constant = result.constant.checked_add(right.constant)?;
        for (name, k) in &right.factors {
            let coeff = result.factors.entry(*name).or_default();
            *coeff = coeff.checked_add(*k)?;
            if *coeff == 0 {
                result.factors.remove(name);
            }
        }
        (result.factors.len() <= TERMS).then_some(result)
    }

    pub fn minus(&self, right: &Self) -> Option<Self> {
        self.plus(&right.scale(-1)?)
    }

    pub fn product(&self, right: &Self) -> Option<Self> {
        if self.factors.is_empty() {
            right.scale(self.constant)
        } else if right.factors.is_empty() {
            self.scale(right.constant)
        } else {
            None
        }
    }

    pub fn greater(&self, right: &Self) -> Option<Self> {
        self.minus(right)?.minus(&Self::lit(1))
    }

    pub fn fits(&self, max: i128) -> Option<Self> {
        Self::lit(max).minus(self)
    }

    fn lower(&self) -> Option<i128> {
        self.factors
            .values()
            .filter(|&&k| k < 0)
            .try_fold(self.constant, |n, &k| n.checked_add(k.checked_mul(MAX)?))
    }

    fn trivial(&self) -> bool {
        self.lower().is_some_and(|n| n >= 0)
    }
}

#[derive(Clone, Debug)]
pub(super) struct Witness {
    pub parts: Vec<(usize, i128)>,
}

impl Witness {
    pub fn validates(&self, assumptions: &[Form], goal: &Form) -> bool {
        let mut remainder = goal.clone();
        for &(i, weight) in &self.parts {
            if weight < 0 {
                return false;
            }
            let Some(next) = assumptions
                .get(i)
                .and_then(|a| a.scale(weight))
                .and_then(|a| remainder.minus(&a))
            else {
                return false;
            };
            remainder = next;
        }
        remainder.trivial()
    }
}

struct Search<'a> {
    facts: &'a [Form],
    spent: usize,
    used: Vec<(usize, i128)>,
}

impl Search<'_> {
    fn bounded(&mut self, goal: &Form) -> Option<()> {
        let mut value = goal.constant;
        let mut steps = Vec::new();
        for (atom, &factor) in &goal.factors {
            if factor >= 0 {
                continue;
            }
            let limit = self
                .facts
                .iter()
                .enumerate()
                .filter(|(_, f)| {
                    f.factors.len() == 1
                        && f.factors.get(atom) == Some(&-1)
                        && (0..MAX).contains(&f.constant)
                })
                .min_by_key(|(_, f)| f.constant);
            let high = if let Some((i, fact)) = limit {
                steps.push((i, factor.checked_neg()?));
                fact.constant
            } else {
                MAX
            };
            value = value.checked_add(factor.checked_mul(high)?)?;
        }
        if value < 0 {
            return None;
        }
        self.used.extend(steps);
        Some(())
    }

    fn visit(&mut self, goal: &Form, depth: usize) -> bool {
        if goal.trivial() || self.bounded(goal).is_some() {
            return true;
        }
        if depth == 0 || self.spent >= BUDGET {
            return false;
        }
        self.spent += 1;
        let mut candidates = Vec::new();
        for (idx, fact) in self.facts.iter().enumerate().rev() {
            if self.used.iter().any(|(i, _)| *i == idx) {
                continue;
            }
            let mut scales = BTreeSet::new();
            for (atom, k) in &goal.factors {
                if let Some(j) = fact.factors.get(atom) {
                    if j.signum() == k.signum() {
                        scales.insert(1);
                        if let Some(r) = k.checked_div(*j).filter(|v| *v > 1) {
                            scales.insert(r);
                        }
                    }
                }
            }
            for k in scales {
                let Some(sub) = fact.scale(k).and_then(|s| goal.minus(&s)) else {
                    continue;
                };
                if sub.trivial() {
                    self.used.push((idx, k));
                    return true;
                }
                if depth > 1 && sub != *goal {
                    candidates.push((sub.factors.len(), idx, k, sub));
                }
            }
        }
        candidates.sort_by_key(|x| x.0);
        for (_, idx, k, next) in candidates {
            self.used.push((idx, k));
            if self.visit(&next, depth - 1) {
                return true;
            }
            self.used.pop();
            if self.spent >= BUDGET {
                break;
            }
        }
        false
    }
}

pub(super) fn derive(facts: &[Form], goal: &Form) -> Option<Witness> {
    let mut search = Search {
        facts,
        spent: 0,
        used: vec![],
    };
    if !search.visit(goal, 3) {
        return None;
    }
    let w = Witness { parts: search.used };
    w.validates(facts, goal).then_some(w)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cancellation_needs_nonnegative_multipliers() {
        let a = Form::argument(Atom::Input(0));
        let b = Form::argument(Atom::Input(1));
        let c = Form::argument(Atom::Input(2));
        let premises = [b.greater(&a).unwrap(), c.minus(&b).unwrap()];
        let goal = c.greater(&a).unwrap();
        let w = derive(&premises, &goal).unwrap();
        assert!(w.validates(&premises, &goal));
        assert!(!w.validates(&premises, &goal.minus(&Form::lit(1)).unwrap()));
        assert!(!w.validates(&premises[..1], &goal));
        assert!(derive(&premises, &a.greater(&c).unwrap()).is_none());
        assert!(!Witness {
            parts: vec![(0, -1)]
        }
        .validates(&premises, &a.minus(&b).unwrap()));
        assert!(!Witness {
            parts: vec![(0, i128::MAX)]
        }
        .validates(&premises, &goal));
    }
    #[test]
    fn large_coefficients_fail_closed() {
        let a = Form::argument(Atom::Value(3));
        let large = a.scale(i128::MAX).unwrap();
        assert!(large.scale(2).is_none());
        assert!(large.plus(&a).is_none());
        assert!(large.scale(-1).unwrap().lower().is_none());
        assert!(Form::lit(i128::MIN).scale(-1).is_none());
    }
}
