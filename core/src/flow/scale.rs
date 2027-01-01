use super::facts::Licence;
use super::{emit, Cmp, Fact, Flow, Item, Node, Term, CLOSE};
use crate::arm::{Insn, Reg};
use std::collections::BTreeMap;

const WORD: u128 = 1 << 64;

pub(super) fn wanted() -> bool {
    crate::switch::on("PEL_SCALE") && Licence::Range.open() && super::adopt::given().is_none()
}

#[derive(Clone, Copy)]
pub(super) enum Step {
    Quotient(Scale),
    Product { operands: [Term; 3], subtract: bool },
    Factor(u64),
}

impl Step {
    pub(super) fn operands(self) -> Vec<Term> {
        match self {
            Self::Quotient(scale) => vec![scale.input, scale.factor],
            Self::Product { operands, .. } => operands.to_vec(),
            Self::Factor(_) => Vec::new(),
        }
    }

    pub(super) fn guarded(self) -> bool {
        match self {
            Self::Quotient(scale) => scale.guarded,
            Self::Product { .. } => true,
            Self::Factor(_) => false,
        }
    }

    pub(super) fn quotient(&self) -> Option<&Scale> {
        match self {
            Self::Quotient(scale) => Some(scale),
            _ => None,
        }
    }

    pub(super) fn product(self, x: Term) -> Option<Vec<Term>> {
        match self {
            Self::Product {
                operands: [a, b, c],
                ..
            } => Some(vec![a, b, c, x]),
            _ => None,
        }
    }

    pub(super) fn emit(self, code: &mut Vec<Insn>, d: Reg, regs: &[Reg]) {
        match self {
            Self::Quotient(_) => code.push(Insn::High(d, regs[0], regs[1])),
            Self::Product { subtract, .. } => {
                let multiply = Insn::Mul(d, regs[0], regs[1]).encode() & !(31 << 10);
                code.push(Insn::Plain(
                    multiply | u32::from(subtract) << 15 | u32::from(regs[2]) << 10,
                ));
            }
            Self::Factor(n) => {
                let start = code.len();
                emit::load_constant(code, d, n);
                if let [Insn::Movz(_, 0), Insn::Movk(_, lane, part), ..] = code[start..] {
                    let first = Insn::Movz(d, part).encode() | (u32::from(lane) << 21);
                    code.remove(start);
                    code[start] = Insn::Plain(first);
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Scale {
    input: Term,
    factor: Term,
    guarded: bool,
    divisor: u64,
    exact: Reciprocal,
}

#[derive(Clone, Copy)]
struct Reciprocal {
    factor: u64,
    bound: u64,
    excess: u128,
    blocks: u128,
}

impl Reciprocal {
    fn rounded(divisor: u64, precision: u32) -> Option<Self> {
        let d = u128::from(divisor);
        let m = (1u128 << precision).div_ceil(d) << (64 - precision);
        let excess = m * d - WORD;
        let blocks = (m - 1).checked_div(excess)?;
        if blocks == 0 {
            return None;
        }
        let bound = u64::try_from(d * (blocks + 1) - 2).unwrap_or(u64::MAX);
        Some(Self {
            factor: m.try_into().ok()?,
            bound,
            excess,
            blocks,
        })
    }

    fn cost(self) -> usize {
        let mut code = Vec::new();
        Step::Factor(self.factor).emit(&mut code, 0, &[]);
        code.len()
    }
}

impl Scale {
    pub(super) fn prove(&self, i: usize, v: &str, m: &str, high: &str) -> (String, String) {
        let d = self.divisor;
        let Reciprocal {
            bound,
            excess,
            blocks,
            ..
        } = self.exact;
        let quotient = format!("(DIV {v} {d})");
        let proof = format!(
            r#"have range{i} "{v} <= {bound}" {{ {CLOSE} }}
  have scaled{i} "{high} = {quotient}"
  {{ have exact "DIV ({v} * {m}) {WORD} = {quotient}" {{ apply quotient_scale "{v}" "{d}" "{m}" "{WORD}" "{excess}" "{blocks}" {{ simp }} {{ simp }} {{ simp }} {{ simp }} {{ arith }} }}
    simp [table_divide, exact] }}"#
        );
        (proof, quotient)
    }
}

impl Flow {
    pub(super) fn can_scale(&self, n: Node) -> bool {
        let product = |t| matches!(self.node(t), Node::Mul(..));
        match n {
            Node::Div(_, b) => self
                .number(b)
                .is_some_and(|d| d > 1 && !d.is_power_of_two()),
            Node::Add(a, b) => product(a) || product(b),
            Node::Sub(_, b) => product(b),
            _ => false,
        }
    }

    pub(super) fn prefer_scales(&self, base: &emit::Code, trial: &emit::Code) -> bool {
        if trial.frame > base.frame || trial.cells > base.cells || base.placed != trial.placed {
            return false;
        }
        let divisions =
            |code: &[Insn]| code.iter().filter(|op| matches!(op, Insn::Div(..))).count();
        let mut saved = 0;
        for &k in &base.placed {
            let old = &base.segments[&k].code;
            let new = &trial.segments[&k].code;
            let Some(removed) = divisions(old).checked_sub(divisions(new)) else {
                return false;
            };
            saved += removed;
            if new.len() > old.len() && !self.blocks[k].loops.is_empty() {
                return false;
            }
        }
        trial.size < base.size || saved > 0 && trial.size <= base.size + 4 * saved
    }

    fn scale_facts(&self, k: usize) -> Vec<Fact> {
        let mut known = self.globals.clone();
        for j in std::iter::successors(Some(k), |&j| self.blocks[j].above) {
            let block = &self.blocks[j];
            known.extend(block.via);
            known.extend(block.items.iter().filter_map(|item| match *item {
                Item::Typed(x, fact) => match self.node(x) {
                    Node::Load(..) => Some(fact),
                    Node::Div(_, n) if self.number(n).is_some_and(|n| n > 0) => Some(fact),
                    _ => None,
                },
                _ => None,
            }));
        }
        known
    }

    fn fusion(&self, x: Term, uses: &BTreeMap<Term, usize>, max: Term) -> Option<(Step, Fact)> {
        let (a, b, subtract) = match self.node(x) {
            Node::Add(a, b) => (a, b, false),
            Node::Sub(a, b) => (a, b, true),
            _ => return None,
        };
        if self.operands(x) != [a, b] {
            return None;
        }
        let join = |base, product| {
            let Node::Mul(left, right) = self.node(product) else {
                return None;
            };
            if uses.get(&product) != Some(&1) || self.operands(product) != [left, right] {
                return None;
            }
            let op = Step::Product {
                operands: [left, right, base],
                subtract,
            };
            let bound = if subtract {
                Fact(product, Cmp::Le, base)
            } else {
                Fact(x, Cmp::Le, max)
            };
            Some((op, bound))
        };
        join(a, b).or_else(|| if subtract { None } else { join(b, a) })
    }

    pub(super) fn settle_scales(&mut self, sites: impl Iterator<Item = (usize, Term)>) {
        let mut uses = BTreeMap::<Term, Vec<usize>>::new();
        for (k, x) in sites {
            if self.can_scale(self.node(x)) {
                uses.entry(x).or_default().push(k);
            }
        }
        let mut counts = BTreeMap::new();
        let reads = self.wanted().into_iter().flat_map(|x| self.operands(x));
        for x in reads.chain(self.order.iter().flat_map(|&k| self.roots(k))) {
            *counts.entry(x).or_insert(0) += 1;
        }
        let max = self.constant(u64::MAX);
        let mut ranges = BTreeMap::new();
        for (x, points) in uses {
            for &k in &points {
                ranges.entry(k).or_insert_with(|| self.scale_facts(k));
            }
            let Node::Div(input, by) = self.node(x) else {
                let Some((product, fact)) = self.fusion(x, &counts, max) else {
                    continue;
                };
                if points
                    .iter()
                    .all(|k| self.grants(Licence::Range, &ranges[k], fact))
                {
                    self.arithmetic_steps.insert(x, product);
                    for k in points {
                        self.told_of(k, Licence::Range, fact);
                    }
                }
                continue;
            };
            let divisor = self.number(by).expect("a constant divisor");
            let budget = if points.iter().all(|&k| !self.blocks[k].loops.is_empty()) {
                4
            } else {
                2
            };
            let mut candidates = [16, 32, 48, 64]
                .into_iter()
                .filter_map(|width| Reciprocal::rounded(divisor, width))
                .map(|m| (m.cost(), m))
                .filter(|&(cost, _)| cost <= budget)
                .collect::<Vec<_>>();
            candidates.sort_by_key(|&(cost, _)| cost);
            for (_, exact) in candidates {
                let limit = self.constant(exact.bound);
                let fact = Fact(input, Cmp::Le, limit);
                if !points
                    .iter()
                    .all(|k| self.grants(Licence::Range, &ranges[k], fact))
                {
                    continue;
                }
                let guarded = !self.grants(Licence::Range, &self.globals, fact);
                let factor = self.constant(exact.factor);
                self.arithmetic_steps
                    .insert(factor, Step::Factor(exact.factor));
                self.arithmetic_steps.insert(
                    x,
                    Step::Quotient(Scale {
                        input,
                        factor,
                        guarded,
                        divisor,
                        exact,
                    }),
                );
                for &k in &points {
                    self.told_of(k, Licence::Range, fact);
                }
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Reciprocal, WORD};

    #[test]
    fn rounded_multipliers_stop_before_the_first_inexact_quotient() {
        for d in (3..=1024).chain([65535, 65537, 274177, u64::MAX]) {
            for width in [16, 32, 48, 64] {
                let Some(scale) = Reciprocal::rounded(d, width) else {
                    continue;
                };
                let m = u128::from(scale.factor);
                assert_eq!(m * u128::from(d), WORD + scale.excess);
                assert!(scale.excess * scale.blocks < m);
                let high = |x: u64| (u128::from(x) * m / WORD) as u64;
                for x in [0, d - 1, d, scale.bound - 1, scale.bound] {
                    assert_eq!(high(x), x / d);
                }
                if let Some(outside) = scale.bound.checked_add(1) {
                    assert_ne!(high(outside), outside / d);
                }
            }
        }
        let short = Reciprocal::rounded(17, 16).unwrap();
        assert_eq!(short.bound, 4095);
        assert_eq!(short.cost(), 1);
    }
}
