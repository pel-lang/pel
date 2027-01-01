use super::scalar::{scalar, At, Scalar};
use super::{Insn, Reg, CELLS, FRAME};
use crate::model::Size;

impl Insn {
    pub(crate) fn read(word: u32) -> Option<Self> {
        use Insn::*;
        let reg = |at: u32| (word >> at & 31) as Reg;
        let (d, n, m) = (reg(0), reg(5), reg(16));
        let small = (word >> 10 & 4095) as u16;
        let cell = FRAME + small.min(CELLS - 1);
        let near = word >> 5 & 0x7ffff;
        let back = |far: u32, bits: u32| 4 * ((1 << bits) - far);
        let climbs = near >> 18 == 1;
        let leap = word & 0x03ffffff;
        let all = [
            Ret,
            Lower(small),
            Raise(small),
            Movz(d, (word >> 5) as u16),
            Mov(d, m),
            Mirror(d, n),
            Zeros(d, n),
            Lanes(super::Lanes::Narrow(super::SLOT + d, super::SLOT + n)),
            Add(d, n, m),
            Sub(d, n, m),
            Mul(d, n, m),
            Div(d, n, m),
            And(d, n, m),
            Or(d, n, m),
            Xor(d, n, m),
            Field(d, n, 8, 63),
            Addi(d, n, small),
            Subi(d, n, small),
            Cmpi(n, small),
            Cmp(n, m),
            Load(d, n, m, Size::Byte),
            Store(d, n, m, Size::Byte),
            Load(d, n, m, Size::Double),
            Store(d, n, m, Size::Double),
            Select(d, n, m, (word >> 12 & 15) as u8, word >> 10 & 1 == 1),
            Stash(cell, d),
            Recall(d, cell),
        ];
        let jumps = [
            Empty(d, 4 * near),
            Filled(d, 4 * near),
            Beq(4 * near),
            Bne(4 * near),
            Bhs(4 * near),
            Blo(4 * near),
        ];
        let turns = [
            RepeatNe(back(near, 19)),
            RepeatHs(back(near, 19)),
            Repeat(back(near, 19)),
        ];
        let jumps = jumps.into_iter().filter(|_| !climbs);
        let turns = turns.into_iter().filter(|_| climbs);
        let far = match leap >> 25 == 1 {
            true => Back(back(leap, 26)),
            false => Jump(4 * leap),
        };
        let mut all = all.into_iter().chain(jumps).chain(turns).chain([far]);
        let Some(op) = all.find(|op| op.encode() == word) else {
            let lanes = super::Vector::read(word).map(Insn::Vector);
            return lanes.or_else(|| Self::plain(word));
        };
        let fits = match op {
            Select(_, _, _, test, _) => test < 4,
            Stash(_, t) | Recall(t, _) => t < 31,
            _ => true,
        };
        let same = super::table::meaning(word).is_some_and(|x| x.text() == op.term());
        match fits && same {
            true => Some(op),
            false => Self::plain(word),
        }
    }

    fn plain(word: u32) -> Option<Self> {
        match scalar(word)? {
            Scalar::Memory(2, _, _, 31, At::Near(0, _)) => Some(Insn::Plain(word)),
            Scalar::Frame(..) | Scalar::Pair(_, _, _, 31, _) => None,
            Scalar::Pair(_, true, pair, n, At::Near(1.., _)) if pair.contains(&n) => None,
            Scalar::Memory(_, _, _, 31, _) | Scalar::Sum(_, _, false, 31, ..) => None,
            Scalar::Sum(.., 31, second) if !matches!(second, super::scalar::Second::Reg(..)) => {
                None
            }
            Scalar::Logic(_, 0..3, _, 31, ..) => None,
            Scalar::Memory(_, 1.., t, n, At::Near(1 | 2, _)) if t == n => None,
            _ => Some(Insn::Plain(word)),
        }
    }

    pub(crate) fn scalar(self) -> Option<Scalar> {
        scalar(self.encode())
    }

    pub(crate) fn climbs(self) -> Option<u32> {
        match self {
            Insn::Back(n) | Insn::RepeatNe(n) | Insn::RepeatHs(n) | Insn::Repeat(n) => Some(n),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_word_reads_as_the_instruction_that_writes_it() {
        for word in [
            0xd2800008, 0xb40000e1, 0x38401409, 0x121a0529, 0x7102013f, 0x9a880508, 0xf1000421,
            0x0f0c8610, 0x9e660202, 0x4e083e02, 0xdac00042, 0xdac01042, 0xd342fc42, 0xaa2203e2,
            0x54ffff61, 0xaa0803e0, 0xd65f03c0, 0xd10043ff, 0x910083ff, 0xf90007e8, 0xf9400be9,
        ] {
            assert_eq!(Insn::read(word).expect("a reading").encode(), word);
        }
        for word in [
            0x121a0529, 0xaa1f03e8, 0xcb0103e0, 0x385ff409, 0x0b010000, 0xd503201f, 0x6f00e400,
            0x0e221ce7, 0x2f09a441,
        ] {
            assert_eq!(Insn::read(word), Some(Insn::Plain(word)));
        }
        for word in [
            0xf90003ff, 0xa9bf7bfd, 0x9100005f, 0x00000000, 0x2f40a441, 0x4e181cc5, 0x9e66009f,
            0x4e040fe1, 0x0e013c3f,
        ] {
            assert_eq!(Insn::read(word), None);
        }
    }
}
