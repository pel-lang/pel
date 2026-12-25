use super::table::{meaning, Value};
use super::Reg;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Second {
    Const(u64),
    Reg(Reg, u8, u8),
    Wide(Reg, u8, u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum At {
    Near(u8, u64),
    Far(Reg, u8, u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Scalar {
    Const(Reg, u64),
    Insert(bool, Reg, u8, u64),
    Sum(bool, bool, bool, Reg, Reg, Second),
    Logic(bool, u8, bool, Reg, Reg, Second),
    Field(bool, u8, Reg, Reg, u8, u8),
    One(bool, u8, Reg, Reg),
    Two(bool, u8, Reg, Reg, Reg),
    Product(bool, u8, bool, Reg, Reg, Reg, Reg),
    Choice(bool, bool, bool, Reg, [Reg; 2], u8),
    Memory(u8, u8, Reg, Reg, At),
    Zero(bool, bool, Reg, i64),
    Bit(bool, Reg, u8, i64),
    Test(u8, i64),
    Jump(i64),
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
        "Wide" | "Vector" => return None,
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
        "Ldst" => Memory(
            small(0),
            small(1),
            reg(2),
            reg(3),
            At::Near(small(4), at(5)),
        ),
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
            Const(d, _) | Insert(_, d, ..) | Sum(_, _, _, d, ..) | Logic(_, _, _, d, ..) => vec![d],
            Field(_, _, d, ..) | One(_, _, d, _) | Two(_, _, d, ..) => vec![d],
            Product(_, _, _, d, ..) | Choice(_, _, _, d, ..) => vec![d],
            Memory(_, kind, t, n, at) => {
                let moved = !matches!(at, At::Near(0, _) | At::Far(..));
                let moved = moved.then_some(n);
                (kind != 0).then_some(t).into_iter().chain(moved).collect()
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
            Insert(_, d, ..) => vec![d],
            Sum(.., n, s) | Logic(.., n, s) => [n].into_iter().chain(second(s)).collect(),
            Field(_, 1, d, n, ..) => vec![d, n],
            Field(_, _, _, n, ..) | One(.., n) => vec![n],
            Two(.., n, m) => vec![n, m],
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
            Scalar::Memory(.., n, At::Near(1 | 2, k)) => Some((n, k.cast_signed())),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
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
            (0xd503201f, Jump(4)),
        ] {
            assert_eq!(scalar(word), Some(step), "{word:08x}");
        }
        assert_eq!(mask(true, false, 0, 0x3c), 0x5555_5555_5555_5555);
        assert_eq!(mask(false, false, 24, 7), 0xff00);
        assert_eq!(Test(1, -20).lands(3), None);
        assert_eq!(Test(1, -20).lands(5), Some((0, false)));
    }
}
