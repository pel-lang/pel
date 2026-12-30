use super::{lands, BTreeSet, Reg, Scalar, Second, Walk};

impl Walk<'_> {
    pub(super) fn interval(
        &self,
        head: usize,
        cycle: &BTreeSet<usize>,
        mut carried: Vec<Reg>,
    ) -> Option<Vec<Reg>> {
        if !matches!(carried.len(), 2 | 3) {
            return None;
        }
        let Scalar::Sum(true, true, true, 31, a, Second::Reg(b, 0, 0)) = self.steps[head] else {
            return None;
        };
        let Scalar::Test(cond, _) = *self.steps.get(head + 1)? else {
            return None;
        };
        let (to, _) = lands(self.steps, head + 1)?;
        let (lo, hi) = match (cycle.contains(&to), cycle.contains(&(head + 2)), cond) {
            (false, true, 2) | (true, false, 3) => (a, b),
            (false, true, 9) | (true, false, 8) => (b, a),
            _ => return None,
        };
        if lo == hi || !carried.contains(&lo) || !carried.contains(&hi) {
            return None;
        }
        carried.retain(|&r| r != lo && r != hi);
        carried.splice(0..0, [lo, hi]);
        Some(carried)
    }
}
