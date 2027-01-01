use super::{Cmp, Fact, Flow, Node, Row, Term};
use crate::flow::{plain, CLOSE};

fn reciprocal(scale: u128, factor: u64, limit: u128) -> Option<(u64, u128, u128)> {
    let m = u128::from(factor);
    if m == 0 {
        return None;
    }
    let d = scale.div_ceil(m);
    let divisor = u64::try_from(d).ok()?;
    let excess = (m * d).checked_sub(scale)?;
    let blocks = limit.checked_div(d)?.max(1);
    (excess.checked_mul(blocks)? < m).then_some((divisor, excess, blocks))
}

#[derive(Clone, Copy)]
struct Floor {
    slope: u64,
    offset: u64,
    size: u64,
}

impl Floor {
    fn formula(self, x: &str) -> String {
        format!(
            "(DIV ({x} * {} + {}) {})",
            self.slope, self.offset, self.size
        )
    }

    fn residual(self, slope: u64) -> Self {
        Self {
            slope: self.slope - slope * self.size,
            offset: self.offset % self.size,
            size: self.size,
        }
    }

    fn height(self, bound: u64) -> u128 {
        (u128::from(self.slope) * u128::from(bound) + u128::from(self.offset))
            / u128::from(self.size)
    }

    fn inverse(self) -> Option<Self> {
        if self.slope == 0 || self.slope >= self.size {
            return None;
        }
        Some(Self {
            slope: self.size,
            offset: self.size - self.offset - 1,
            size: self.slope,
        })
    }

    fn proof(self, other: Self, bound: u64, depth: u32) -> Option<String> {
        if self.offset / self.size != other.offset / other.size {
            return None;
        }
        let slope = (self.slope / self.size).min(other.slope / other.size);
        let [a, b] = [self, other].map(|f| f.residual(slope));
        let top = u64::try_from(a.height(bound)).ok()?;
        if b.height(bound) != u128::from(top) {
            return None;
        }
        let index = format!("slot{depth}");
        let [x, y] = [self, other].map(|f| f.formula(&index));
        let proof = if top == 0 || top == bound {
            let gain = slope + u64::from(top != 0);
            let start = self.offset / self.size;
            format!("have line \"{x} = {index} * {gain} + {start}\" {{ arith }}; arith")
        } else {
            let (p, q) = (a.inverse()?, b.inverse()?);
            let next = p.proof(q, top - 1, depth + 1)?;
            let [left, right] = [a, b].map(|f| f.formula(&index));
            let direction = |l: &str, r: &str, reverse: bool| {
                let [below, above] = [p, q].map(|f| f.formula(r));
                let (own, other) = if reverse {
                    (&below, &above)
                } else {
                    (&above, &below)
                };
                format!("have ordered \"{l} <= {r}\" {{ cases \"{r} < {top}\" {{ have edge \"{below} = {above}\" {{ apply floors{}; arith }}; have within \"{index} <= {own}\" {{ arith }}; have across \"{index} <= {other}\" {{ arith }}; arith }} {{ arith }} }}",depth+1)
            };
            format!(
                "{{ arith | {{ {next}; {}; {}; arith }} }}",
                direction(&left, &right, false),
                direction(&right, &left, true)
            )
        };
        Some(format!("have floors{depth} \"!{index}. {index} <= {bound} ==> {x} = {y}\" {{ intro; {proof} }}"))
    }
}

impl Flow {
    fn wide_product(&self, mut x: Term) -> Option<(Term, u64, u128)> {
        let mut scale = 1u128;
        while let Node::Div(a, b) = self.node(x) {
            scale = scale.checked_mul(u128::from(self.number(b)?))?;
            x = a;
        }
        if scale <= u128::from(u64::MAX) {
            return None;
        }
        let Node::Mul(a, b) = self.node(x) else {
            return None;
        };
        if let Some(m) = self.number(b) {
            Some((a, m, scale))
        } else {
            Some((b, self.number(a)?, scale))
        }
    }

    pub(in crate::flow) fn wide_quotient(
        &mut self,
        x: Term,
        facts: &[Fact],
    ) -> Option<(Term, String)> {
        let (arg, m, scale) = self.wide_product(x)?;
        let [_, high] = self.floor_interval(arg, facts)?;
        let (d, excess, blocks) = reciprocal(scale, m, u128::from(high) + 1)?;
        let max = self.constant(high);
        if !self.entails(facts, Fact(arg, Cmp::Le, max)) {
            return None;
        }
        let (mut input, mut total) = (arg, d);
        while let Node::Div(a, b) = self.node(input) {
            let Some(next) = self
                .number(b)
                .filter(|n| *n > 0)
                .and_then(|n| total.checked_mul(n))
            else {
                break;
            };
            input = a;
            total = next;
        }
        let by = self.constant(total);
        let q = self.term(Node::Div(input, by));
        let v = self.show(arg, &plain);
        let proof = format!(
            "have scaled \"DIV ({v} * {m}) {scale} = DIV {v} {d}\" {{ apply quotient_scale \"{v}\" \"{d}\" \"{m}\" \"{scale}\" \"{excess}\" \"{blocks}\" {{ simp }} {{ simp }} {{ simp }} {{ simp }} {{ {CLOSE} }} }}; note flip arith_mult_comm \"{m}\" \"{v}\"; simp [flip, table_divide, scaled]"
        );
        Some((q, proof))
    }

    fn floor_axis(&mut self, row: &Row, facts: &[Fact]) -> Option<(Term, [u64; 2], i128)> {
        if let &[(arg, slope)] = row.atoms.as_slice() {
            return Some((arg, self.floor_interval(arg, facts)?, slope));
        }
        if row.atoms.is_empty() || row.atoms.iter().any(|&(_, n)| n <= 0) {
            return None;
        }
        let slope = row.factor();
        let arg = self.rebuild(row, slope)?;
        let mut range = [0u64; 2];
        for &(atom, c) in &row.atoms {
            let weight = u64::try_from(c / slope).ok()?;
            let bounds = self.floor_interval(atom, facts)?;
            for (n, value) in range.iter_mut().zip(bounds) {
                *n = n.saturating_add(value.saturating_mul(weight));
            }
        }
        let [lo, hi] = self.floor_interval(arg, facts)?;
        let range = [range[0].max(lo), range[1].min(hi)];
        (range[0] <= range[1]).then_some((arg, range, slope))
    }

    fn affine_floor(&mut self, x: Term, facts: &[Fact]) -> Option<(Term, [u64; 2], Floor)> {
        let Node::Div(a, b) = self.node(x) else {
            return None;
        };
        let size = self.number(b).filter(|n| *n > 0)?;
        let input = if matches!(self.node(a), Node::Wrap(_)) {
            facts
                .iter()
                .find(|f| f.0 == a && f.1 == Cmp::Eq)
                .map_or(a, |f| f.2)
        } else {
            a
        };
        let mut row = self.row(input)?;
        let constant = std::mem::take(&mut row.constant);
        let (arg, range, slope) = self.floor_axis(&row, facts)?;
        let offset = slope
            .checked_mul(i128::from(range[0]))?
            .checked_add(constant)?;
        Some((
            arg,
            range,
            Floor {
                slope: slope.try_into().ok()?,
                offset: offset.try_into().ok()?,
                size,
            },
        ))
    }

    fn floor_interval(&self, x: Term, facts: &[Fact]) -> Option<[u64; 2]> {
        let [mut low, mut high] = match self.node(x) {
            Node::Div(a, b) if self.number(b).is_some_and(|d| d > 0) => {
                let d = self.number(b)?;
                self.floor_interval(a, facts)?.map(|n| n / d)
            }
            _ => [0, self.ceiling(x)],
        };
        for &Fact(a, op, b) in facts {
            let (op, limit) = if a == x {
                (op, b)
            } else if b == x {
                (op.reverse(), a)
            } else {
                continue;
            };
            let Some(k) = self.number(limit) else {
                continue;
            };
            match op {
                Cmp::Le => high = high.min(k),
                Cmp::Lt => high = high.min(k.checked_sub(1)?),
                Cmp::Ge => low = low.max(k),
                Cmp::Gt => low = low.max(k.checked_add(1)?),
                Cmp::Eq => {
                    low = low.max(k);
                    high = high.min(k);
                }
                Cmp::Ne => {}
            }
        }
        (low <= high).then_some([low, high])
    }

    pub(in crate::flow) fn floor_profile(
        &mut self,
        x: Term,
        facts: &[Fact],
    ) -> Option<(Term, u64, u128)> {
        let (arg, [lo, hi], floor) = self.affine_floor(x, facts)?;
        Some((arg, floor.offset / floor.size, floor.height(hi - lo)))
    }

    pub(in crate::flow) fn quotient_guard(
        &mut self,
        guard: Fact,
        facts: &[Fact],
    ) -> Option<(Fact, String)> {
        let (product, n) = match guard {
            Fact(p, Cmp::Le, n) | Fact(n, Cmp::Ge, p) => (p, n),
            _ => return None,
        };
        let Node::Mul(q, d) = self.node(product) else {
            return None;
        };
        self.number(d).filter(|k| *k > 0)?;
        let bound = self.term(Node::Div(n, d));
        let proof = self.floor_proof(q, bound, facts)?;
        Some((Fact(q, Cmp::Eq, bound), proof))
    }

    pub(in crate::flow) fn floor_proof(
        &mut self,
        x: Term,
        y: Term,
        facts: &[Fact],
    ) -> Option<String> {
        let (arg, [lo, hi], a) = self.affine_floor(x, facts)?;
        let (other, _, b) = self.affine_floor(y, facts)?;
        if arg != other || x == y {
            return None;
        }
        let [low, high] = [lo, hi].map(|n| self.constant(n));
        if !self.entails(facts, Fact(arg, Cmp::Le, high))
            || lo > 0 && !self.entails(facts, Fact(low, Cmp::Le, arg))
        {
            return None;
        }
        let mut proof = a.proof(b, hi - lo, 0)?;
        let mut value = self.show(arg, &plain);
        if lo != 0 {
            let shifted = format!("(DIFF {value} {lo})");
            proof.push_str(&format!(
                "; have base \"{value} = {lo} + {shifted}\" {{ apply diff_spec; arith }}"
            ));
            value = shifted;
        }
        let [l, r] = [a, b].map(|f| f.formula(&value));
        Some(format!(
            "{proof}; have agreeing \"{l} = {r}\" {{ apply floors0; arith }}; {{ arith | {{ diffs; arith }} }}"
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{reciprocal, Floor};

    #[test]
    fn a_reciprocal_must_work_at_every_quotient_boundary() {
        for bits in 1..=6 {
            let limit = 1u64 << bits;
            for shift in 0..bits {
                let scale = limit << shift;
                for m in 0..limit {
                    for end in [limit, limit / 2] {
                        let found = reciprocal(scale.into(), m, end.into()).map(|r| r.0);
                        let exact = (1..end).find(|d| (0..end).all(|x| x * m / scale == x / d));
                        assert_eq!(found.filter(|&d| d < end), exact);
                    }
                }
            }
        }
    }

    #[test]
    fn the_scale_can_fill_all_128_bits() {
        let word = 1u128 << 64;
        let factor = (1u64 << 63) + 1;
        let result = reciprocal(word << 63, factor, word);
        assert_eq!(result, Some((u64::MAX, (word >> 1) - 1, 1)));
        assert!(reciprocal(word << 63, factor - 1, word).is_none());
    }

    #[test]
    fn inverse_thresholds_agree_with_every_point() {
        let mut forms = Vec::new();
        for size in 1..=5 {
            for slope in 0..=6 {
                for offset in 0..=4 {
                    forms.push(Floor {
                        slope,
                        offset,
                        size,
                    });
                }
            }
        }
        for &a in &forms {
            for &b in &forms {
                for bound in [0, 1, 4, 17] {
                    let equal = (0..=bound).all(|x| a.height(x) == b.height(x));
                    assert_eq!(a.proof(b, bound, 0).is_some(), equal);
                }
            }
        }
    }

    #[test]
    fn the_last_word_can_be_the_only_counterexample() {
        let max = u64::MAX;
        let identity = Floor {
            slope: 1,
            offset: 0,
            size: 1,
        };
        let rounded = Floor {
            slope: max - 1,
            offset: max - 1,
            size: max,
        };
        assert!(identity.proof(rounded, max - 1, 0).is_some());
        assert!(identity.proof(rounded, max, 0).is_none());
    }
}
