use crate::ir::Comparison;

const MAX_TESTS: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Pattern {
    runs: [(u8, u8); MAX_TESTS],
    len: u8,
    pub inverted: bool,
}

impl Pattern {
    fn cover(members: &[u64; 4], inverted: bool) -> Option<(usize, Self)> {
        let mut plan = Self {
            runs: [(0, 0); MAX_TESTS],
            len: 0,
            inverted,
        };
        let active = |x: usize| (members[x / 64] >> (x % 64) & 1 != 0) != inverted;
        let mut tests = 0;
        let mut x = 0;
        while x < 256 {
            if !active(x) {
                x += 1;
                continue;
            }
            let start = x;
            while x < 255 && active(x + 1) {
                x += 1;
            }
            tests += 1 + usize::from(start != 0 && start != x && x != 255);
            if tests > MAX_TESTS || (start == 0 && x == 255) {
                return None;
            }
            plan.runs[plan.len as usize] = (start as u8, x as u8);
            plan.len += 1;
            x += 1;
        }
        (tests > 0).then_some((tests, plan))
    }

    pub fn select(members: &[u64; 4]) -> Option<Self> {
        [false, true]
            .into_iter()
            .filter_map(|invert| Self::cover(members, invert))
            .min_by_key(|(tests, plan)| (*tests, plan.inverted))
            .map(|(_, plan)| plan)
    }

    pub fn intervals(&self) -> impl Iterator<Item = ((Comparison, u8), Option<u8>)> + '_ {
        use Comparison::*;
        self.runs[..self.len as usize]
            .iter()
            .map(|&(a, b)| match (a, b) {
                _ if a == b => ((Eq, a), None),
                (0, _) => ((Ls, b), None),
                (_, 255) => ((Hs, a), None),
                _ => ((Hs, a), Some(b)),
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(accept: impl Fn(u8) -> bool) -> Option<Pattern> {
        let mut members = [0u64; 4];
        for x in 0u8..=255 {
            if accept(x) {
                members[usize::from(x) / 64] |= 1 << (x % 64);
            }
        }
        let plan = Pattern::select(&members)?;
        for x in 0u8..=255 {
            let hit = plan.intervals().any(|((kind, a), hi)| {
                let first = match kind {
                    Comparison::Eq => x == a,
                    Comparison::Hs => x >= a,
                    Comparison::Ls => x <= a,
                    _ => unreachable!(),
                };
                first && hi.is_none_or(|b| x <= b)
            });
            assert_eq!(hit != plan.inverted, accept(x));
        }
        Some(plan)
    }

    #[test]
    fn selects_shorter_complete_covers() {
        assert!(check(|x| x != 17 && x != 32).unwrap().inverted);
        assert!(
            !check(|x| matches!(x, 0 | 5..=8 | 11..=14 | 249..=255))
                .unwrap()
                .inverted
        );
        for x in 0..=255 {
            check(|v| v == x).unwrap();
            check(|v| v != x).unwrap();
        }
        assert!(check(|_| false).is_none());
        assert!(check(|_| true).is_none());
        assert!(check(|v| v & 1 == 0).is_none());
    }
}
