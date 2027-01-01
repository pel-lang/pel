use super::table::{meaning, Value};
use super::{Reg, Single, Vector, SLOT};
use crate::model::Size;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Second {
    Const(u64),
    Reg(Reg, u8, u8),
    Wide(Reg, u8, u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Group {
    pub(crate) size: Size,
    pub(crate) whole: bool,
    pub(crate) mixed: bool,
    pub(crate) count: u8,
    pub(crate) first: u8,
}

impl Group {
    pub(crate) fn regs(self) -> impl Iterator<Item = Reg> {
        (0..self.count).map(move |i| SLOT + Reg::from((self.first + i) % 32))
    }

    pub(crate) fn width(self) -> u64 {
        if self.whole {
            16
        } else {
            8
        }
    }

    pub(crate) fn bytes(self) -> u64 {
        self.width() * u64::from(self.count)
    }

    fn read(name: &str, all: &[u64]) -> Option<(Self, Reg, At)> {
        let (front, own) = match name {
            "Wmany" => ([1, 0, all[0], 0], &all[1..]),
            _ => ([all[0], all[1], all[2], all[3]], &all[4..]),
        };
        let ([whole, moved, 1, by], &[op, size, first, base]) = (front, own) else {
            return None;
        };
        let count = match op {
            7 => 1,
            8 | 10 => 2,
            6 => 3,
            0 | 2 => 4,
            _ => return None,
        };
        let sizes = [Size::Byte, Size::Half, Size::Word, Size::Double];
        let group = Self {
            size: sizes[size as usize % 4],
            whole: whole == 1,
            mixed: matches!(op, 0 | 8),
            count,
            first: first as u8,
        };
        let at = match (moved, by) {
            (0, _) => At::Near(0, 0),
            (_, 31) => At::Near(2, group.bytes()),
            _ => return None,
        };
        Some((group, base as Reg, at))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum At {
    Near(u8, u64),
    Far(Reg, u8, u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Scalar {
    Const(Reg, u64),
    Place(bool, Reg, i64),
    Insert(bool, Reg, u8, u64),
    Sum(bool, bool, bool, Reg, Reg, Second),
    Logic(bool, u8, bool, Reg, Reg, Second),
    Field(bool, u8, Reg, Reg, u8, u8),
    One(bool, u8, Reg, Reg),
    Two(bool, u8, Reg, Reg, Reg),
    Product(bool, u8, bool, Reg, Reg, Reg, Reg),
    Choice(bool, bool, bool, Reg, [Reg; 2], u8),
    Carry(Reg, Reg, Reg),
    Also(bool, Reg, Second, u8, u8),
    Memory(u8, u8, Reg, Reg, At),
    Pair(u8, bool, [Reg; 2], Reg, At),
    Frame(bool, u64),
    Quads(Size, bool, [Option<Reg>; 2], Reg, At),
    StoreLane(u8, Reg, Reg, Reg),
    Group(Group, Reg, At),
    Packed(Reg, Reg),
    Lanes(Vector),
    Low(Vector),
    Single(Single),
    Zero(bool, bool, Reg, i64),
    Bit(bool, Reg, u8, i64),
    Test(u8, i64),
    Sure(i64),
    Jump(i64),
    Break,
    Ret,
}

pub(crate) fn mask(wide: bool, whole: bool, turn: u8, ones: u8) -> u64 {
    let size = match (whole, ones) {
        (true, _) => 64,
        (_, 0..=31) => 32,
        (_, 32..=47) => 16,
        (_, 48..=55) => 8,
        (_, 56..=59) => 4,
        _ => 2,
    };
    let (turn, ones) = (u32::from(turn) % size, u32::from(ones) % size);
    let one = u64::MAX >> (63 - ones);
    let full = u64::MAX >> (64 - size);
    let part = match turn {
        0 => one,
        _ => (one >> turn | one << (size - turn)) & full,
    };
    let all = (0..64 / size).fold(0, |all, k| all | part << (k * size));
    match wide {
        true => all,
        false => all & 0xffff_ffff,
    }
}

pub(crate) fn scalar(word: u32) -> Option<Scalar> {
    let made = meaning(word)?;
    let Value::Form(outer, mut all) = made else {
        return None;
    };
    let name = match outer {
        "Ext" => match all.remove(0) {
            Value::Form(name, inner) => {
                all = inner;
                name
            }
            _ => return None,
        },
        "Wide" | "Vector" => {
            let lanes = Vector::read(word).map(Scalar::Lanes);
            let half = matches!(&all[0], Value::Form("Wlow", _));
            let half = half.then(|| Vector::read(word | 1 << 30)).flatten();
            let lanes = lanes.or_else(|| half.map(Scalar::Low));
            return lanes.or_else(|| vector(all.remove(0)));
        }
        name => name,
    };
    let all = all.into_iter().map(|x| match x {
        Value::Num(n) => Some(n),
        _ => None,
    });
    let all = all.collect::<Option<Vec<_>>>()?;
    let at = |i: usize| all[i];
    let reg = |i: usize| all[i] as Reg;
    let small = |i: usize| all[i] as u8;
    let on = |i: usize| all[i] == 1;
    let far = |i: usize| all[i].cast_signed();
    let plain = |i: usize| Second::Reg(reg(i), 0, 0);
    use Scalar::*;
    Some(match name {
        "Movz" => Const(reg(0), at(1)),
        "Adr" => Place(false, reg(0), far(1)),
        "Pcrel" if reg(1) < 31 => Place(on(0), reg(1), far(2)),
        "Mov" => Logic(true, 1, false, reg(0), 31, plain(1)),
        "Add" | "Sub" => Sum(true, name == "Sub", false, reg(0), reg(1), plain(2)),
        "Addi" | "Subi" => {
            let second = Second::Const(at(2));
            Sum(true, name == "Subi", false, reg(0), reg(1), second)
        }
        "Cmp" => Sum(true, true, true, 31, reg(0), plain(1)),
        "Andx" => Logic(true, 0, false, reg(0), reg(1), plain(2)),
        "Orr" => Logic(true, 1, false, reg(0), reg(1), plain(2)),
        "Eor" => Logic(true, 2, false, reg(0), reg(1), plain(2)),
        "Mul" => Product(true, 0, false, reg(0), reg(1), reg(2), 31),
        "Udiv" => Two(true, 2, reg(0), reg(1), reg(2)),
        "Lsr8" => Field(true, 2, reg(0), reg(1), 8, 63),
        "CsetEq" => Choice(true, false, true, reg(0), [31; 2], 1),
        "CsetLo" => Choice(true, false, true, reg(0), [31; 2], 2),
        "Ldrb" => Memory(0, 1, reg(0), reg(1), At::Far(reg(2), 3, 0)),
        "Strb" => Memory(0, 0, reg(0), reg(1), At::Far(reg(2), 3, 0)),
        "Ldrq" => Memory(3, 1, reg(0), reg(1), At::Far(reg(2), 3, 1)),
        "Strq" => Memory(3, 0, reg(0), reg(1), At::Far(reg(2), 3, 1)),
        "Subsp" | "Addsp" => Frame(name == "Subsp", at(0)),
        "Strx" => Memory(3, 0, reg(0), 31, At::Near(0, at(1))),
        "Ldrx" => Memory(3, 1, reg(0), 31, At::Near(0, at(1))),
        "Cbz" => Zero(true, false, reg(0), far(1)),
        "Bne" => Test(1, far(0)),
        "Bhs" => Test(2, far(0)),
        "Blo" => Test(3, far(0)),
        "Branch" => Jump(far(0)),
        "Ret" => Ret,
        "Movw" if at(1) == 3 => Insert(on(0), reg(2), small(3), at(4)),
        "Movw" => {
            let value = at(4) << (16 * at(3));
            let value = if at(1) == 0 { !value } else { value };
            let cut = if on(0) { u64::MAX } else { 0xffff_ffff };
            Const(reg(2), value & cut)
        }
        "AddI" => {
            let second = Second::Const(at(5));
            Sum(on(0), on(1), on(2), reg(3), reg(4), second)
        }
        "AddR" => {
            let second = Second::Reg(reg(6), small(3), small(7));
            Sum(on(0), on(1), on(2), reg(4), reg(5), second)
        }
        "AddX" => {
            let second = Second::Wide(reg(5), small(6), small(7));
            Sum(on(0), on(1), on(2), reg(3), reg(4), second)
        }
        "LogI" => {
            let second = Second::Const(mask(on(0), on(4), small(5), small(6)));
            Logic(on(0), small(1), false, reg(2), reg(3), second)
        }
        "LogR" => {
            let second = Second::Reg(reg(6), small(3), small(7));
            Logic(on(0), small(1), on(2), reg(4), reg(5), second)
        }
        "Bfm" => Field(on(0), small(1), reg(2), reg(3), small(4), small(5)),
        "Dp1" => One(on(0), small(1), reg(2), reg(3)),
        "Dp2" => Two(on(0), small(1), reg(2), reg(3), reg(4)),
        "Dp3" => Product(on(0), small(1), on(2), reg(3), reg(4), reg(5), reg(6)),
        "Csel" => Choice(on(0), on(1), on(2), reg(3), [reg(4), reg(5)], small(6)),
        "Ccmp" if on(1) => {
            let second = match on(2) {
                true => Second::Const(at(4)),
                false => plain(4),
            };
            Also(on(0), reg(3), second, small(5), small(6))
        }
        "Ldst" => Memory(
            small(0),
            small(1),
            reg(2),
            reg(3),
            At::Near(small(4), at(5)),
        ),
        "Ldp" => {
            let pair = [reg(2), reg(3)];
            Pair(small(0), on(1), pair, reg(4), At::Near(small(5), at(6)))
        }
        "Ldsr" => {
            let place = At::Far(reg(4), small(5), small(6));
            Memory(small(0), small(1), reg(2), reg(3), place)
        }
        "Bcond" => Test(small(0), far(1)),
        "Cbr" => Zero(on(0), on(1), reg(2), far(3)),
        "Tbr" => Bit(on(0), reg(1), small(2), far(3)),
        _ => return None,
    })
}

fn vector(form: Value) -> Option<Scalar> {
    let Value::Form(name, all) = form else {
        return None;
    };
    let all = all.into_iter().map(|x| match x {
        Value::Num(n) => Some(n),
        _ => None,
    });
    let all = all.collect::<Option<Vec<_>>>()?;
    if let Some(op) = Single::read(name, &all) {
        return Some(Scalar::Single(op));
    }
    let seat = |i: usize| Some(SLOT + all[i] as Reg);
    let by = |i: usize, bits: u32| {
        let by = all[i].cast_signed();
        if by >> (bits - 1) == 1 {
            by - (1 << bits)
        } else {
            by
        }
    };
    let near = |i: usize| At::Near(0, by(i, 9).cast_unsigned());
    let way = |before: u64| if before == 1 { 1 } else { 2 };
    let one = |size, load: u64, t: usize, at| {
        Scalar::Quads(size, load == 1, [seat(t), None], all[t + 1] as Reg, at)
    };
    let far = |i: usize, by: u8| At::Far(all[i] as Reg, 3, by * all[i + 1] as u8);
    let (quad, half) = (Size::Quad, Size::Double);
    Some(match (name, all[0]) {
        ("Vshrn", _) => Scalar::Packed(seat(0)?, seat(1)?),
        ("Wq", load) => one(quad, load, 1, At::Near(0, 16 * all[3])),
        ("Wqnear", load) => one(quad, load, 1, near(3)),
        ("Wqfar", load) => one(quad, load, 1, far(3, 4)),
        ("Ws", 3) => one(half, all[1], 2, At::Near(0, 8 * all[4])),
        ("Wsnear", 3) => one(half, all[1], 2, near(4)),
        ("Wsfar", 3) => one(half, all[1], 2, far(4, 3)),
        ("Vldr", 16) => one(quad, 1, 1, At::Far(all[3] as Reg, 3, 0)),
        ("Vldr", 8) => one(half, 1, 1, At::Far(all[3] as Reg, 3, 0)),
        ("Wmany" | "Wmore", _) => {
            let (group, base, at) = Group::read(name, &all)?;
            Scalar::Group(group, base, at)
        }
        ("Wstlane", lane) if all[3] != 31 => {
            Scalar::StoreLane(lane as u8, seat(2)?, all[3] as Reg, all[1] as Reg)
        }
        ("Wmove", 3 | 4) => {
            let size = if all[0] == 4 { quad } else { half };
            let at = At::Near(way(all[2]), by(5, 9).cast_unsigned());
            one(size, all[1], 3, at)
        }
        ("Wtwin" | "Wtwins", 1 | 2) => {
            let size = if all[0] == 2 { quad } else { half };
            let (way, own) = if name == "Wtwin" {
                (0, 2)
            } else {
                (way(all[2]), 3)
            };
            let by = by(own + 3, 7) * size.bytes().cast_signed();
            let regs = [seat(own), seat(own + 1)];
            let at = At::Near(way, by.cast_unsigned());
            Scalar::Quads(size, all[1] == 1, regs, all[own + 2] as Reg, at)
        }
        _ => return None,
    })
}

impl Scalar {
    pub(crate) fn lands(self, at: usize) -> Option<(usize, bool)> {
        use Scalar::*;
        let (far, always) = match self {
            Zero(.., far) | Bit(.., far) => (far, false),
            Test(cond, far) => (far, cond > 13),
            Jump(far) => (far, true),
            _ => return None,
        };
        let to = i64::try_from(at).ok()?.checked_add(far / 4)?;
        Some((usize::try_from(to).ok()?, always))
    }

    pub(crate) fn step(self) -> bool {
        self == Scalar::Jump(4)
    }

    pub(crate) fn written(self) -> Vec<Reg> {
        use Scalar::*;
        let mut out = match self {
            Packed(d, _)
            | Const(d, _)
            | Place(_, d, _)
            | Insert(_, d, ..)
            | Sum(_, _, _, d, ..)
            | Logic(_, _, _, d, ..) => vec![d],
            Field(_, _, d, ..) | One(_, _, d, _) | Two(_, _, d, ..) => vec![d],
            Product(_, _, _, d, ..) | Choice(_, _, _, d, ..) | Carry(d, ..) => vec![d],
            Quads(_, load, regs, n, at) => {
                let moved = !matches!(at, At::Near(0, _) | At::Far(..));
                let own = regs.into_iter().flatten().filter(|_| load);
                own.chain(moved.then_some(n)).collect()
            }
            StoreLane(_, _, n, _) => vec![n],
            Group(group, n, at) => {
                let moved = matches!(at, At::Near(2, _)).then_some(n);
                group.regs().chain(moved).collect()
            }
            Lanes(op) | Low(op) => op.written().into_iter().collect(),
            Single(op) => vec![op.written()],
            Memory(_, kind, t, n, at) => {
                let moved = !matches!(at, At::Near(0, _) | At::Far(..));
                let moved = moved.then_some(n);
                (kind != 0).then_some(t).into_iter().chain(moved).collect()
            }
            Pair(_, load, pair, n, at) => {
                let moved = !matches!(at, At::Near(0, _));
                let own = pair.into_iter().filter(|_| load);
                own.chain(moved.then_some(n)).collect()
            }
            _ => Vec::new(),
        };
        out.retain(|r| *r != 31);
        out
    }

    pub(crate) fn used(self) -> Vec<Reg> {
        use Scalar::*;
        let second = |s: Second| match s {
            Second::Const(_) => None,
            Second::Reg(m, ..) | Second::Wide(m, ..) => Some(m),
        };
        let mut out = match self {
            Packed(_, n) => vec![n],
            Insert(_, d, ..) => vec![d],
            Sum(.., n, s) | Logic(.., n, s) => [n].into_iter().chain(second(s)).collect(),
            Also(_, n, s, ..) => [n].into_iter().chain(second(s)).collect(),
            Field(_, 1, d, n, ..) => vec![d, n],
            Field(_, _, _, n, ..) | One(.., n) => vec![n],
            Two(.., n, m) | Carry(_, n, m) => vec![n, m],
            Product(.., n, m, a) => vec![n, m, a],
            Choice(.., pair, _) => pair.to_vec(),
            Memory(_, kind, t, n, at) => {
                let far = match at {
                    At::Far(m, ..) => Some(m),
                    At::Near(..) => None,
                };
                let own = (kind == 0).then_some(t);
                [n].into_iter().chain(own).chain(far).collect()
            }
            Pair(_, load, pair, n, _) => {
                let own = pair.into_iter().filter(|_| !load);
                [n].into_iter().chain(own).collect()
            }
            Quads(_, load, regs, n, at) => {
                let far = match at {
                    At::Far(m, ..) => Some(m),
                    At::Near(..) => None,
                };
                let own = regs.into_iter().flatten().filter(|_| !load);
                own.chain([n]).chain(far).collect()
            }
            StoreLane(_, t, n, m) => vec![t, n, m],
            Group(_, n, _) => vec![n],
            Lanes(op) | Low(op) => op.used(),
            Single(op) => op.used(),
            Zero(_, _, t, _) | Bit(_, t, ..) => vec![t],
            _ => Vec::new(),
        };
        out.retain(|r| *r != 31);
        out
    }

    pub(crate) fn pace(self) -> Option<(Reg, i64)> {
        match self {
            Scalar::Sum(true, minus, _, d, n, Second::Const(k)) if d == n => {
                let k = k.cast_signed();
                Some((d, if minus { -k } else { k }))
            }
            Scalar::StoreLane(_, _, n, 31) => Some((n, 8)),
            Scalar::Memory(.., n, At::Near(1 | 2, k))
            | Scalar::Group(_, n, At::Near(1 | 2, k))
            | Scalar::Quads(.., n, At::Near(1 | 2, k)) => Some((n, k.cast_signed())),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Single as Own, Trio};
    use super::*;

    #[test]
    fn a_word_becomes_one_step() {
        use Scalar::*;
        for (word, step) in [
            (
                0xcb0103e0,
                Sum(true, true, false, 0, 31, Second::Reg(1, 0, 0)),
            ),
            (
                0x8b430401,
                Sum(true, false, false, 1, 0, Second::Reg(3, 1, 1)),
            ),
            (0x121a0529, Logic(false, 0, false, 9, 9, Second::Const(192))),
            (0x385ff409, Memory(0, 1, 9, 0, At::Near(2, u64::MAX))),
            (0xb8636800, Memory(2, 1, 0, 0, At::Far(3, 3, 0))),
            (0x54ffff61, Test(1, -20)),
            (0x7a491804, Also(false, 0, Second::Const(9), 1, 4)),
            (0xa9007c1f, Pair(2, false, [31, 31], 0, At::Near(0, 0))),
            (0x29419807, Pair(0, true, [7, 6], 0, At::Near(0, 12))),
            (0xd503201f, Jump(4)),
            (
                0x3dc00820,
                Quads(Size::Quad, true, [Some(32), None], 1, At::Near(0, 32)),
            ),
            (
                0xad3f8520,
                Quads(
                    Size::Quad,
                    false,
                    [Some(32), Some(33)],
                    9,
                    At::Near(0, -16i64 as u64),
                ),
            ),
            (
                0x6d400420,
                Quads(Size::Double, true, [Some(32), Some(33)], 1, At::Near(0, 0)),
            ),
            (
                0x3ce86820,
                Quads(Size::Quad, true, [Some(32), None], 1, At::Far(8, 3, 0)),
            ),
            (
                0x4e211c41,
                Lanes(Vector::Three(Trio::And, Size::Byte, 33, 34, 33)),
            ),
            (0x6e205841, Single(Own::Not(true, 33, 34))),
            (0x2e205841, Single(Own::Not(false, 33, 34))),
            (
                0x0e221ce7,
                Low(Vector::Three(Trio::And, Size::Byte, 39, 39, 34)),
            ),
            (0x5ef1b800, Single(Own::Halves(32, 32))),
            (0x6f00e400, Single(Own::Fixed(Size::Byte, true, 32, 0))),
            (0x4f000420, Single(Own::Fixed(Size::Word, true, 32, 1))),
            (0x6f000400, Single(Own::Fixed(Size::Byte, true, 32, 0xff))),
            (0x0f00e420, Single(Own::Fixed(Size::Byte, false, 32, 1))),
            (0x2f08a441, Single(Own::Grow(Size::Byte, false, 0, 33, 34))),
            (0x2f09a441, Single(Own::Grow(Size::Byte, false, 1, 33, 34))),
            (0x6f20a441, Single(Own::Grow(Size::Word, true, 0, 33, 34))),
            (0x9e660083, Single(Own::Out(Size::Double, 3, 36))),
            (0x1e260028, Single(Own::Out(Size::Word, 8, 33))),
            (0x0d8a8460, StoreLane(0, 32, 3, 10)),
            (0x4d8b8463, StoreLane(1, 35, 3, 11)),
            (0x4d9f841f, StoreLane(1, 63, 0, 31)),
            (0x9e670064, Single(Own::In(36, 3))),
            (0x4e081cc5, Single(Own::Set(37, 6))),
        ] {
            assert_eq!(scalar(word), Some(step), "{word:08x}");
        }
        assert_eq!(mask(true, false, 0, 0x3c), 0x5555_5555_5555_5555);
        assert_eq!(mask(false, false, 24, 7), 0xff00);
        assert_eq!(Test(1, -20).lands(3), None);
        assert_eq!(Test(1, -20).lands(5), Some((0, false)));
    }
}
