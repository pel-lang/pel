const CAPACITY: usize = 12;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Band {
    pub low: u8,
    pub high: u8,
    pub amount: u8,
}

impl Band {
    fn cost(self, first: bool) -> usize {
        let Band { low, high, amount } = self;
        let comparisons = if low == high || low == 0 || high == 255 {
            1
        } else {
            2
        };
        let scale = amount != 1;
        comparisons * 5 + usize::from(scale) + 4 * (1 + usize::from(scale && !first))
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Score {
    bands: [Band; CAPACITY],
    pub origin: u8,
    pub rows: u8,
    pub maximum: u8,
}

fn constants(row: [u8; 16]) -> usize {
    if row.iter().all(|x| *x == row[0]) {
        return 1;
    }
    let half = |bytes: &[u8]| {
        1 + bytes
            .chunks_exact(2)
            .filter(|v| *v != [0, 0])
            .count()
            .max(1)
    };
    half(&row[8..])
        + if row[..8] == row[8..] {
            0
        } else {
            half(&row[..8])
        }
}

impl Score {
    fn bands(&self) -> impl Iterator<Item = Band> + '_ {
        self.bands.iter().copied().take_while(|b| b.amount != 0)
    }

    fn covered(&self, band: Band) -> bool {
        band.low >= self.origin && band.high - self.origin < self.rows * 16
    }

    pub(crate) fn residual(&self) -> impl Iterator<Item = Band> + '_ {
        self.bands().filter(|&b| !self.covered(b))
    }

    pub(crate) fn row(&self, index: u8) -> [u8; 16] {
        let mut bytes = [0; 16];
        let start = self.origin + index * 16;
        for b in self.bands().filter(|&b| self.covered(b)) {
            let lo = start.max(b.low);
            let hi = (start + 15).min(b.high);
            if lo <= hi {
                bytes[usize::from(lo - start)..=usize::from(hi - start)].fill(b.amount);
            }
        }
        bytes
    }

    fn cost(&self) -> usize {
        let setup: usize = (0..self.rows).map(|i| constants(self.row(i))).sum();
        let table = match self.rows {
            0 => 0,
            1 => 4,
            _ => 8,
        };
        let shift = if self.origin == 0 { 0 } else { 5 };
        let rest: usize = self
            .residual()
            .enumerate()
            .map(|(i, b)| b.cost(i == 0 && self.rows == 0))
            .sum();
        setup + shift + table + rest
    }

    fn matches(&self, values: &[u8; 256]) -> bool {
        let mut computed = [0; 256];
        for i in 0..self.rows {
            let at = usize::from(self.origin) + 16 * usize::from(i);
            computed[at..at + 16].copy_from_slice(&self.row(i));
        }
        for b in self.residual() {
            let slice = &mut computed[usize::from(b.low)..=usize::from(b.high)];
            if slice.iter().any(|&v| v != 0) {
                return false;
            }
            slice.fill(b.amount);
        }
        &computed == values
    }

    pub(crate) fn select(values: &[u8; 256]) -> Option<Self> {
        let mut plain = Self::default();
        let mut count = 0;
        let mut i = 0;
        while i < 256 {
            let low = i;
            let amount = values[i];
            i += 1;
            while i < 256 && values[i] == amount {
                i += 1;
            }
            if amount != 0 {
                *plain.bands.get_mut(count)? = Band {
                    low: low as u8,
                    high: (i - 1) as u8,
                    amount,
                };
                plain.maximum = plain.maximum.max(amount);
                count += 1;
            }
        }
        if count == 0 {
            return None;
        }
        let mut best = plain;
        let mut cost = best.cost();
        let starts = std::iter::once(0).chain(plain.bands().map(|b| b.low).filter(|&low| low != 0));
        for origin in starts {
            for rows in 1..=4 {
                if usize::from(origin) + 16 * usize::from(rows) > 256 {
                    break;
                }
                let candidate = Self {
                    rows,
                    origin,
                    ..plain
                };
                let next = candidate.cost();
                if next < cost {
                    best = candidate;
                    cost = next;
                }
            }
        }
        (cost <= 96 && best.matches(values)).then_some(best)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(values: [u8; 256]) -> Score {
        let plan = Score::select(&values).unwrap();
        assert_eq!(plan.maximum, *values.iter().max().unwrap());
        for x in 0..=u8::MAX {
            let index = x.wrapping_sub(plan.origin);
            let mut sum = if index < plan.rows * 16 {
                plan.row(index / 16)[usize::from(index % 16)]
            } else {
                0
            };
            for b in plan.residual() {
                if (b.low..=b.high).contains(&x) {
                    assert_eq!(sum, 0);
                    sum = b.amount;
                }
            }
            assert_eq!(sum, values[usize::from(x)]);
        }
        plan
    }

    #[test]
    fn finite_maps_compare_intervals_and_indexed_windows() {
        assert_eq!(Score::select(&[0; 256]), None);
        assert_eq!(Score::select(&std::array::from_fn(|i| i as u8)), None);
        for x in 0..256 {
            let mut v = [0; 256];
            v[x] = 185;
            assert!(check(v).cost() <= 10);
            v[..=x].fill(63);
            check(v);
            v[x..].fill(65);
            check(v);
        }
        for start in 0..=192 {
            let mut v = [0; 256];
            for i in 0..8 {
                v[start + i * 8..start + i * 8 + 3].fill((i * 36 + 1) as u8);
            }
            let plan = check(v);
            assert!(plan.rows > 0);
        }
    }
}
