mod scores;
use super::*;
use crate::range::scan::Mapping;

fn compare(cc: Cc, size: u32, masked: bool, a: u32, b: u32) -> u32 {
    let op = match cc {
        Cc::Ne if !masked => 0x6e201c00,
        Cc::Eq | Cc::Ne => 0x6e208c00 | size << 22,
        Cc::Hi | Cc::Lo => 0x6e203400 | size << 22,
        Cc::Hs | Cc::Ls => 0x6e203c00 | size << 22,
    };
    let (n, m) = if matches!(cc, Cc::Lo | Cc::Ls) {
        (b, a)
    } else {
        (a, b)
    };
    op | m << 16 | n << 5 | a
}

fn immediate(byte: u8) -> u32 {
    splat(byte, 20)
}

fn splat(byte: u8, v: u32) -> u32 {
    let n = u32::from(byte);
    0x4f00e400 | (n >> 5) << 16 | (n & 31) << 5 | v
}

fn classify(plan: crate::range::pattern::Pattern, groups: u32, emit: &mut impl FnMut(u32)) {
    let mut terms = plan.intervals().peekable();
    let mut first = true;
    while let Some(((cc, key), end)) = terms.next() {
        let last = terms.peek().is_none();
        emit(immediate(key));
        if let Some(hi) = end {
            emit(immediate(hi) + 1);
        }
        for j in 0..groups {
            let input = 16 + j;
            let saved = 24 + j;
            let result = if last { input } else { saved };
            let part = if first { result } else { 22 };
            let dest = if end.is_some() { 23 } else { part };
            emit(compare(cc, 0, true, input, 20) & !31 | dest);
            if end.is_some() {
                emit(compare(Cc::Ls, 0, true, input, 21) & !31 | 22);
                emit(0x4e201c00 | 22 << 16 | 23 << 5 | part);
            }
            if !first {
                emit(0x4ea01c00 | part << 16 | saved << 5 | result);
            }
        }
        first = false;
    }
}

impl Emit<'_> {
    pub(super) fn probe(&mut self, d: u32, probe: Probe) {
        let left = self.read(probe.a, 12);
        let right = self.read(probe.b, 13);
        let size = probe.width.trailing_zeros();
        let load = |v: u32, x: u32, step: u32| 0x3dc00000 | step << 10 | x << 5 | v;
        let mut emit = |word| self.put(word, Effect::Boundary);
        let groups = if probe.masked { 1 } else { 4 };
        if probe.scalar {
            emit(0x4e000c00 | 1 << (16 + size) | right << 5 | 20);
        }
        for j in 0..groups {
            emit(load(16 + j, left, j));
            if !probe.scalar {
                emit(load(20 + j, right, j));
            }
        }
        for j in 0..groups {
            let a = 16 + j;
            let b = if probe.scalar { 20 } else { 20 + j };
            emit(compare(probe.cc, size, probe.masked, a, b));
        }
        if probe.masked {
            emit(0x0f0c8400 | 16 << 5 | 16);
            emit(0x9e660000 | 16 << 5 | d);
            if probe.cc == Cc::Ne {
                emit(0xaa2003e0 | d << 16 | d);
            }
            return;
        }
        for (a, b) in [(16, 17), (18, 19), (16, 18)] {
            emit(0x4ea01c00 | b << 16 | a << 5 | a);
        }
        emit(0x6e30a800 | 16 << 5 | 16);
        emit(0x0e013c00 | 16 << 5 | d);
    }

    pub(super) fn events(
        &mut self,
        d: u32,
        base: Arg,
        test: ByteTest,
        weights: Option<Arg>,
        wide: bool,
    ) {
        let p = self.read(base, 12);
        let needle = match test {
            ByteTest::Compare(_, Num(n)) if n <= 255 => immediate(n as u8),
            ByteTest::Compare(_, key) => 0x4e010c00 | self.read(key, 13) << 5 | 20,
            ByteTest::Class(_) | ByteTest::Prepared(_) => 0,
        };
        let w = weights.map(|x| self.read(x, 14));
        let mut emit = |word| self.put(word, Effect::Boundary);
        let groups = if wide {
            emit(0xad400000 | 17 << 10 | p << 5 | 16);
            emit(0xad410000 | 19 << 10 | p << 5 | 18);
            4
        } else {
            emit(0x3dc00000 | p << 5 | 16);
            1
        };
        let inverted = match test {
            ByteTest::Compare(cc, _) => {
                emit(needle);
                if let Some(w) = w {
                    emit(0x4e080c00 | w << 5 | 21);
                }
                for v in 16..16 + groups {
                    emit(compare(cc, 0, true, v, 20));
                }
                cc == Cc::Ne
            }
            ByteTest::Class(Mapping::Score(plan)) | ByteTest::Prepared(plan) => {
                debug_assert!(w.is_none());
                if matches!(test, ByteTest::Class(_)) {
                    self.score_rows(plan);
                }
                self.scores(d, plan, groups);
                return;
            }
            ByteTest::Class(Mapping::Pattern(plan)) => {
                debug_assert!(w.is_none());
                classify(plan, groups, &mut emit);
                plan.inverted
            }
        };
        if weights.is_none() {
            if wide {
                emit(0x4e318610);
                emit(0x4e338652);
                emit(0x4e328610);
            }
            emit(0x6e20ba10);
            emit(0x4e31ba10);
            emit(0x0e013e00 | d);
            if inverted {
                emit(0xd2800000 | (16 * groups) << 5 | 13);
                emit(0xcb000000 | d << 16 | 13 << 5 | d);
            }
            return;
        }
        for v in 16..16 + groups {
            let op = if inverted { 0x4e601c00 } else { 0x4e201c00 };
            emit(op | v << 16 | 21 << 5 | v);
        }
        let pairs = |a: u32, b: u32| 0x4e20bc00 | b << 16 | a << 5 | a;
        if wide {
            emit(pairs(16, 17));
            emit(pairs(18, 19));
            emit(pairs(16, 18));
            emit(pairs(16, 16));
            emit(0x9e660000 | 16 << 5 | d);
        } else {
            for _ in 0..3 {
                emit(pairs(16, 16));
            }
            emit(0x0e023c00 | 16 << 5 | d);
        }
    }
}
