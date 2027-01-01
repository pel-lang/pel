use super::*;
use crate::range::score::{Band, Score};

fn binary(op: u32, d: u32, a: u32, b: u32) -> u32 {
    op | b << 16 | a << 5 | d
}

fn accumulate(band: Band, groups: u32, first: bool, mut emit: impl FnMut(u32)) {
    let Band { low, high, amount } = band;
    let (cc, key, width) = if low == high {
        (Cc::Eq, low, None)
    } else if low == 0 {
        (Cc::Ls, high, None)
    } else if high == 255 {
        (Cc::Hs, low, None)
    } else {
        (Cc::Ls, low, Some(high - low))
    };
    emit(splat(key, 24));
    if let Some(n) = width {
        emit(splat(n, 25));
    }
    if amount != 1 {
        emit(splat(amount, 26));
    }
    for j in 0..groups {
        let input = 16 + j;
        let out = 20 + j;
        let (x, y) = if width.is_some() {
            emit(binary(0x6e208400, 27, input, 24));
            (27, 25)
        } else {
            (input, 24)
        };
        emit(compare(cc, 0, true, x, y) & !31 | 27);
        if amount == 1 {
            if first {
                emit(0x6e20b800 | 27 << 5 | out);
            } else {
                emit(binary(0x6e208400, out, out, 27));
            }
        } else {
            emit(binary(0x4e201c00, if first { out } else { 27 }, 27, 26));
            if !first {
                emit(binary(0x4ea01c00, out, out, 27));
            }
        }
    }
}

impl Emit<'_> {
    fn row(&mut self, v: u32, bytes: [u8; 16]) {
        if bytes.iter().all(|&x| x == bytes[0]) {
            self.put(splat(bytes[0], v), Effect::Boundary);
            return;
        }
        let [low, high]: [[u8; 8]; 2] = bytes.as_chunks::<8>().0.try_into().unwrap();
        self.number(13, u64::from_le_bytes(high));
        self.put(0x4e080c00 | 13 << 5 | v, Effect::Boundary);
        if low != high {
            self.number(13, u64::from_le_bytes(low));
            self.put(0x4e081c00 | 13 << 5 | v, Effect::Boundary);
        }
    }

    pub(in crate::arm64::encode) fn score_rows(&mut self, plan: Score) {
        for i in 0..plan.rows {
            self.row(28 + u32::from(i), plan.row(i));
        }
    }

    pub(super) fn scores(&mut self, d: u32, plan: Score, groups: u32) {
        let mut emit = |word| self.put(word, Effect::Boundary);
        if plan.rows > 0 {
            if plan.origin != 0 {
                emit(splat(plan.origin, 24));
            }
            let table = 0x4e000000 | (u32::from(plan.rows) - 1) << 13;
            for j in 0..groups {
                let mut x = 16 + j;
                if plan.origin != 0 {
                    emit(binary(0x6e208400, 27, x, 24));
                    x = 27;
                }
                emit(binary(table, 20 + j, 28, x));
            }
        }
        for (i, band) in plan.residual().enumerate() {
            accumulate(band, groups, plan.rows == 0 && i == 0, &mut emit);
        }
        let sum = |v: u32| 0x6e303800 | v << 5 | v;
        let widen = groups > 1 && plan.maximum > u8::MAX / 4;
        if widen {
            for v in 20..20 + groups {
                emit(sum(v));
            }
        }
        if groups > 1 {
            let add = 0x4e208400 | u32::from(widen) << 22;
            for (a, b) in [(20, 21), (22, 23), (20, 22)] {
                emit(binary(add, a, a, b));
            }
        }
        if !widen {
            emit(sum(20));
        }
        emit(0x0e023c00 | 20 << 5 | d);
    }
}
