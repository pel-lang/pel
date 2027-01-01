use super::{lands, BTreeMap, BTreeSet, Reg, Scalar, Second, Walk};

fn compared(steps: &[Scalar], mut head: usize) -> Option<(usize, Reg, Reg)> {
    let mut inputs = BTreeMap::new();
    while let Scalar::Logic(true, 1, false, dst, 31, Second::Reg(src, 0, 0)) = *steps.get(head)? {
        if dst >= 31 || src >= 31 {
            return None;
        }
        inputs.insert(dst, *inputs.get(&src).unwrap_or(&src));
        head += 1;
    }
    let Scalar::Sum(true, true, true, 31, a, Second::Reg(b, 0, 0)) = steps[head] else {
        return None;
    };
    let source = |r| inputs.get(&r).copied().unwrap_or(r);
    Some((head, source(a), source(b)))
}

impl Walk<'_> {
    pub(super) fn loop_bounds(&self, head: usize, cycle: &BTreeSet<usize>) -> Option<(Reg, Reg)> {
        let (head, a, b) = compared(self.steps, head)?;
        let Scalar::Test(cond, _) = *self.steps.get(head + 1)? else {
            return None;
        };
        let (to, _) = lands(self.steps, head + 1)?;
        let (lo, hi) = match (cycle.contains(&to), cycle.contains(&(head + 2)), cond) {
            (false, true, 2) | (true, false, 3) => (a, b),
            (false, true, 9) | (true, false, 8) => (b, a),
            _ => return None,
        };
        Some((lo, hi))
    }

    pub(super) fn stride(&self, head: usize, cycle: &BTreeSet<usize>, cursor: Reg) -> Option<u64> {
        let mut states = BTreeMap::from([(head, BTreeMap::from([(cursor, 0i64)]))]);
        let mut queue = BTreeSet::from([head]);
        let mut stride = None;
        while let Some(i) = queue.pop_first() {
            let mut known = states[&i].clone();
            let step = self.steps[i];
            let change = match step {
                Scalar::Logic(true, 1, false, d, 31, Second::Reg(n, 0, 0)) if d < 31 => {
                    Some((d, n, 0))
                }
                Scalar::Sum(true, minus, _, d, n, Second::Const(k)) if d < 31 => {
                    let nbytes = i64::try_from(k).ok()?;
                    Some((d, n, if minus { -nbytes } else { nbytes }))
                }
                _ => step.pace().map(|(r, delta)| (r, r, delta)),
            };
            let update =
                change.and_then(|(d, n, step)| Some((d, known.get(&n)?.checked_add(step)?)));
            for r in step.written() {
                known.remove(&r);
            }
            if let Some((d, k)) = update {
                known.insert(d, k);
            }
            for to in super::nexts(self.steps, i).filter(|to| cycle.contains(to)) {
                if to == head {
                    let delta = u64::try_from(*known.get(&cursor)?).ok()?;
                    if delta == 0 || stride.replace(delta).is_some_and(|old| old != delta) {
                        return None;
                    }
                } else if let Some(seen) = states.get_mut(&to) {
                    let size = seen.len();
                    seen.retain(|r, delta| known.get(r) == Some(delta));
                    if seen.len() != size {
                        queue.insert(to);
                    }
                } else {
                    states.insert(to, known.clone());
                    queue.insert(to);
                }
            }
        }
        stride
    }

    pub(super) fn interval(
        &self,
        head: usize,
        cycle: &BTreeSet<usize>,
        mut carried: Vec<Reg>,
    ) -> Option<Vec<Reg>> {
        if !matches!(carried.len(), 2 | 3) {
            return None;
        }
        let (lo, hi) = self.loop_bounds(head, cycle)?;
        if lo == hi || !carried.contains(&lo) || !carried.contains(&hi) {
            return None;
        }
        carried.retain(|&r| r != lo && r != hi);
        carried.splice(0..0, [lo, hi]);
        Some(carried)
    }
}

#[test]
fn loop_comparison_uses_the_values_on_entry() {
    let cmp = Scalar::Sum(true, true, true, 31, 3, Second::Reg(4, 0, 0));
    let copy = |d, n| Scalar::Logic(true, 1, false, d, 31, Second::Reg(n, 0, 0));
    let swaps = [copy(5, 3), copy(3, 4), copy(4, 5), cmp];
    assert_eq!(compared(&swaps, 0), Some((3, 4, 3)));
    assert_eq!(compared(&swaps, 3), Some((3, 3, 4)));
    assert_eq!(compared(&swaps[..3], 0), None);
    for op in [
        copy(4, 31),
        Scalar::Logic(false, 1, false, 4, 31, Second::Reg(2, 0, 0)),
        Scalar::Logic(true, 1, false, 4, 31, Second::Reg(2, 0, 1)),
    ] {
        assert_eq!(compared(&[op, cmp], 0), None);
    }
}
