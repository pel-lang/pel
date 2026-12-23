#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mask {
    pub wide: u8,
    pub turn: u8,
    pub ones: u8,
}

pub fn mask(value: u64) -> Option<Mask> {
    if value == 0 || value == u64::MAX {
        return None;
    }
    let mut size = 64;
    while size > 2 {
        let half = size / 2;
        let low = (1u64 << half) - 1;
        if value & low != (value >> half) & low {
            break;
        }
        size = half;
    }
    let full = u64::MAX >> (64 - size);
    let part = value & full;
    let count = part.count_ones();
    let run = (1u64 << count) - 1;
    let turned = |by: u32| match by {
        0 => run,
        by => (run >> by | run << (size - by)) & full,
    };
    let turn = (0..size).find(|&by| turned(by) == part)?;
    let head = match size {
        64 => 0,
        size => 64 - 2 * size,
    };
    Some(Mask {
        wide: u8::from(size == 64),
        turn: turn as u8,
        ones: (head + count - 1) as u8,
    })
}

#[cfg(test)]
mod tests {
    use super::{mask, Mask};
    use std::collections::BTreeSet;

    fn expand(m: Mask) -> Option<u64> {
        let joined = u32::from(m.wide) << 6 | (!u32::from(m.ones) & 63);
        let size = 1u32 << joined.checked_ilog2()?;
        let (s, r) = (
            u32::from(m.ones) & (size - 1),
            u32::from(m.turn) & (size - 1),
        );
        if size < 2 || s == size - 1 {
            return None;
        }
        let bit = |i: u32| u64::from((i % size + r) % size <= s);
        Some((0..64).map(|i| bit(i) << i).sum())
    }

    #[test]
    fn every_pattern_is_found() {
        let mut seen = BTreeSet::new();
        for wide in 0..2 {
            for turn in 0..64 {
                for ones in 0..64 {
                    let made = Mask { wide, turn, ones };
                    if let Some(value) = expand(made) {
                        let found = mask(value).expect("a pattern");
                        assert_eq!(expand(found), Some(value));
                        seen.insert(value);
                    }
                }
            }
        }
        assert_eq!(seen.len(), 5334);
    }

    #[test]
    fn other_values_have_no_pattern() {
        for value in [0, 5, 0x1234, 0x5c5c, 0x0064_0001, u64::MAX, u64::MAX - 4] {
            let known = mask(value).and_then(expand);
            assert!(known.is_none() || known == Some(value));
        }
        assert!([0, 5, 0x1234, u64::MAX].iter().all(|&n| mask(n).is_none()));
    }
}
