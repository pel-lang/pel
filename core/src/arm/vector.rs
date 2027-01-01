use super::{Reg, SLOT};
use crate::model::Size;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trio {
    Add,
    Sub,
    Mul,
    AddMul,
    SubMul,
    Equal,
    Above,
    Least,
    Max,
    Min,
    And,
    Or,
    Xor,
    Pick,
    Even,
    Odd,
    ZipLow,
    ZipHigh,
    Look,
    Pairs,
    Ushl,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Double {
    Sum,
    Onto,
    Product,
    Gather,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Single {
    Long(Double, Size, bool, [Reg; 3]),
    Narrow(bool, Size, bool, [Reg; 3]),
    Not(bool, Reg, Reg),
    Neg(Size, Reg, Reg),
    Halves(Reg, Reg),
    Fixed(Size, bool, Reg, u64),
    Grow(Size, bool, u8, Reg, Reg),
    Out(Size, Reg, Reg),
    In(Reg, Reg),
    Set(Reg, Reg),
    Cnt(Reg, Reg),
    Orr(Size, Reg, u64),
}

fn fixed(turned: bool, kind: u64, bits: u64) -> (Size, u64) {
    let by = 8 * (kind % 8 / 2);
    let (size, x) = match kind {
        0..=7 => (Size::Word, bits << by),
        8..=11 => (Size::Half, bits << by),
        12 => (Size::Word, bits << 8 | 0xff),
        13 => (Size::Word, bits << 16 | 0xffff),
        14 if turned => {
            let all = (0..8).filter(|k| bits >> k & 1 == 1);
            return (Size::Double, all.map(|k| 0xff << (8 * k)).sum());
        }
        14 => return (Size::Byte, bits),
        _ => {
            let (sign, high, low) = (bits >> 7, bits >> 6 & 1, bits & 63);
            return match turned {
                true => (
                    Size::Double,
                    sign << 63 | (1 ^ high) << 62 | (high * 255) << 54 | low << 48,
                ),
                false => (
                    Size::Word,
                    sign << 31 | (1 ^ high) << 30 | (high * 31) << 25 | low << 19,
                ),
            };
        }
    };
    let ones = u64::MAX >> (64 - 8 * size.bytes());
    (size, if turned { x ^ ones } else { x })
}

fn shortest((size, x): (Size, u64)) -> (Size, u64) {
    let step = 8 * size.bytes() as usize;
    let whole = (0..64).step_by(step).fold(0, |all, by| all | x << by);
    let sizes = [Size::Byte, Size::Half, Size::Word, Size::Double];
    let fits = sizes.into_iter().map(|size| {
        let bits = 8 * size.bytes();
        (size, whole & u64::MAX >> (64 - bits), bits)
    });
    let mut fits = fits.filter(|&(_, own, bits)| {
        (0..64)
            .step_by(bits as usize)
            .fold(0, |all, by| all | own << by)
            == whole
    });
    fits.next().map_or((size, x), |(size, own, _)| (size, own))
}

impl Single {
    pub(crate) fn read(name: &str, all: &[u64]) -> Option<Self> {
        let r = |i: usize| all[i] as Reg;
        let v = |i: usize| SLOT + r(i);
        let found = match (name, all) {
            ("Wnot", [..]) => Self::Not(true, v(0), v(1)),
            ("Wlow", &[2, ..]) => Self::Not(false, v(4), v(5)),
            ("Wsign", &[1, size, _, _]) => {
                let size = [Size::Byte, Size::Half, Size::Word, Size::Double]
                    .get(size as usize)
                    .copied()?;
                Self::Neg(size, v(2), v(3))
            }
            ("Whalves", [..]) => Self::Halves(v(0), v(1)),
            ("Wcnt", &[_, _]) => Self::Cnt(v(0), v(1)),
            ("Worr", &[kind, bits, _]) => {
                let (size, x) = fixed(false, kind, bits);
                Self::Orr(size, v(2), x)
            }
            ("Wconst", &[whole, op, kind, bits, _]) => {
                let (size, x) = shortest(fixed(op == 1, kind, bits));
                return Some(Self::Fixed(size, whole == 1, v(4), x));
            }
            ("Wlong", &[high, 1, op, size, ..]) => {
                let op = match op {
                    0 => Double::Sum,
                    1 => Double::Onto,
                    8 => Double::Gather,
                    12 => Double::Product,
                    _ => return None,
                };
                let size = [Size::Byte, Size::Half, Size::Word]
                    .get(size as usize)
                    .copied()?;
                Self::Long(op, size, high == 1, [v(4), v(5), v(6)])
            }
            ("Wnarrow", &[high, turned, 4, size, ..]) => {
                let size = [Size::Byte, Size::Half, Size::Word]
                    .get(size as usize)
                    .copied()?;
                Self::Narrow(turned == 1, size, high == 1, [v(4), v(5), v(6)])
            }
            ("Wgrow", &[high, 1, by, ..]) => {
                let sizes = [Size::Byte, Size::Half, Size::Word];
                let size = sizes
                    .into_iter()
                    .find(|s| (8 * s.bytes()..16 * s.bytes()).contains(&by))?;
                let shift = (by - 8 * size.bytes()) as u8;
                Self::Grow(size, high == 1, shift, v(3), v(4))
            }
            ("Vfmovx", [..]) => Self::Out(Size::Double, r(0), v(1)),
            ("Wfmovw", [..]) => Self::Out(Size::Word, r(0), v(1)),
            ("Vfmovd", [..]) => Self::In(v(0), r(1)),
            ("Wput", &[8, ..]) => Self::Set(v(1), r(2)),
            _ => return None,
        };
        let plain = [Some(found.written()), found.used().first().copied()];
        (!plain.contains(&Some(31))).then_some(found)
    }

    pub(crate) fn written(self) -> Reg {
        match self {
            Self::Not(_, d, _) | Self::Grow(.., d, _) | Self::Out(_, d, _) => d,
            Self::Cnt(d, _) | Self::Orr(_, d, _) => d,
            Self::In(d, _) | Self::Set(d, _) | Self::Halves(d, _) | Self::Neg(_, d, _) => d,
            Self::Fixed(_, _, d, _) | Self::Long(.., [d, ..]) => d,
            Self::Narrow(.., [d, ..]) => d,
        }
    }

    pub(crate) fn used(self) -> Vec<Reg> {
        match self {
            Self::Not(.., n) | Self::Grow(.., n) | Self::Out(.., n) | Self::In(_, n) => vec![n],
            Self::Halves(_, n) | Self::Neg(_, _, n) => vec![n],
            Self::Cnt(_, n) | Self::Orr(_, n, _) => vec![n],
            Self::Fixed(..) => Vec::new(),
            Self::Long(Double::Gather, .., all) => vec![all[1], all[2], all[0]],
            Self::Narrow(_, _, true, all) => vec![all[1], all[2], all[0]],
            Self::Long(.., [_, n, m]) | Self::Narrow(.., [_, n, m]) => vec![n, m],
            Self::Set(d, n) => vec![n, d],
        }
    }
}

const TRIOS: [Trio; 21] = [
    Trio::Add,
    Trio::Sub,
    Trio::Mul,
    Trio::AddMul,
    Trio::SubMul,
    Trio::Equal,
    Trio::Above,
    Trio::Least,
    Trio::Max,
    Trio::Min,
    Trio::And,
    Trio::Or,
    Trio::Xor,
    Trio::Pick,
    Trio::Even,
    Trio::Odd,
    Trio::ZipLow,
    Trio::ZipHigh,
    Trio::Look,
    Trio::Pairs,
    Trio::Ushl,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vector {
    Product(bool, Size, Reg, Reg, Reg),
    Three(Trio, Size, Reg, Reg, Reg),
    By(Trio, Reg, Reg, Reg, u8),
    Table(u8, Reg, Reg, Reg),
    Spread(Size, Reg, Reg),
    Take(Size, Reg, Reg, u8),
    Set(Reg, Reg),
    Sum(Size, Reg, Reg),
    SumSigned(Size, Reg, Reg),
    AddAcross(Size, Reg, Reg),
    Largest(Size, Reg, Reg),
    Left(Size, Reg, Reg, u8),
    Right(Size, Reg, Reg, u8),
    Read(Reg, Reg, u16),
    Write(Reg, Reg, u16),
    Reach(Reg, Reg, Reg),
    Put(Reg, Reg, Reg),
}

impl Trio {
    fn term(self, size: Size, [d, n, m]: [Reg; 3]) -> String {
        let narrow = match (self, size) {
            (Self::Add, Size::Word) => Some("Vadd4"),
            (Self::Equal, Size::Byte) => Some("Vceq"),
            (Self::Above, Size::Byte) => Some("Vhi"),
            (Self::Min, Size::Byte) => Some("Vmin"),
            (Self::And, _) => Some("Vand"),
            (Self::Xor, _) => Some("Veor"),
            _ => None,
        };
        if let Some(name) = narrow {
            return format!("Vector ({name} {d} {n} {m})");
        }
        let form = match self {
            Self::Add => "0 16",
            Self::Sub => "1 16",
            Self::Mul => "0 19",
            Self::AddMul => "0 18",
            Self::SubMul => "1 18",
            Self::Equal => "1 17",
            Self::Above => "1 6",
            Self::Least => "1 7",
            Self::Max => "1 12",
            Self::Min => "1 13",
            Self::Pick => return format!("Wide (Wlogic 1 1 {d} {n} {m})"),
            Self::Even => return format!("Wide (Wmix 1 {} {d} {n} {m})", size as u8),
            Self::Odd => return format!("Wide (Wmix 5 {} {d} {n} {m})", size as u8),
            Self::ZipLow => return format!("Wide (Wmix 3 {} {d} {n} {m})", size as u8),
            Self::ZipHigh => return format!("Wide (Wmix 7 {} {d} {n} {m})", size as u8),
            Self::Look => return format!("Wide (Wtable 0 {d} {n} {m})"),
            Self::Pairs => return format!("Wide (Waddp {} {d} {n} {m})", size as u8),
            Self::Ushl => return format!("Wide (Wushl {} {d} {n} {m})", size as u8),
            _ => return format!("Wide (Wlogic 0 2 {d} {n} {m})"),
        };
        format!("Wide (Wthree {form} {} {d} {n} {m})", size as u8)
    }

    fn base(self, size: Size) -> u32 {
        let form = match self {
            Self::Add => 0x4e208400,
            Self::Sub => 0x6e208400,
            Self::Mul => 0x4e209c00,
            Self::AddMul => 0x4e209400,
            Self::SubMul => 0x6e209400,
            Self::Equal => 0x6e208c00,
            Self::Above => 0x6e203400,
            Self::Least => 0x6e203c00,
            Self::Max => 0x6e206400,
            Self::Min => 0x6e206c00,
            Self::Even => 0x4e001800,
            Self::Odd => 0x4e005800,
            Self::ZipLow => 0x4e003800,
            Self::ZipHigh => 0x4e007800,
            Self::Pairs => 0x4e20bc00,
            Self::Ushl => 0x6e204400,
            Self::Look => return 0x4e000000,
            Self::And => return 0x4e201c00,
            Self::Or => return 0x4ea01c00,
            Self::Xor => return 0x6e201c00,
            Self::Pick => return 0x6e601c00,
        };
        form | (size as u32) << 22
    }

    pub fn tied(self) -> bool {
        matches!(self, Self::AddMul | Self::SubMul | Self::Pick)
    }
}

impl Vector {
    pub(crate) fn read(word: u32) -> Option<Self> {
        use Vector::*;
        let reg = |at: u32| (word >> at & 31) as Reg;
        let v = |at: u32| SLOT + reg(at);
        let (d, n, m) = (v(0), v(5), v(16));
        let sizes = [Size::Byte, Size::Half, Size::Word, Size::Double];
        let threes = TRIOS.iter().flat_map(|&op| {
            let made = move |size| Three(op, size, d, n, m);
            sizes.into_iter().map(made)
        });
        let tables = (2..=4).map(|count| Table(count, d, n, m));
        let turns = sizes.into_iter().flat_map(|size| {
            let bits = 8 * size.bytes() as u8;
            let left = (0..bits).map(move |k| Left(size, d, n, k));
            let right = (1..=bits).map(move |k| Right(size, d, n, k));
            let takes = (0..16 / size.bytes() as u8).map(move |i| Take(size, reg(0), n, i));
            let spread = Spread(size, d, reg(5));
            let reductions = [Largest(size, d, n), AddAcross(size, d, n), Sum(size, d, n)];
            left.chain(right)
                .chain(takes)
                .chain([spread])
                .chain(reductions.into_iter().filter(move |_| size != Size::Double))
        });
        let found = threes
            .chain(tables)
            .chain(turns)
            .find(|op| op.encode() == word)?;
        let same = super::table::meaning(word).is_some_and(|x| x.text() == found.term());
        let plain = [found.written(), found.used().first().copied()];
        (same && !plain.contains(&Some(31))).then_some(found)
    }

    pub(crate) fn used(self) -> Vec<Reg> {
        use Vector::*;
        match self {
            Three(op, _, d, n, m) if op.tied() => vec![d, n, m],
            Three(_, _, _, n, m) | Product(_, _, _, n, m) => vec![n, m],
            Table(count, _, n, m) => (0..Reg::from(count))
                .map(|j| SLOT + (n - SLOT + j) % 32)
                .chain([m])
                .collect(),
            Sum(_, _, n) => vec![n],
            Spread(_, _, n) | Take(_, _, n, _) => vec![n],
            Left(_, _, n, _) | Right(_, _, n, _) | Largest(_, _, n) | AddAcross(_, _, n) => vec![n],
            _ => Vec::new(),
        }
    }

    pub fn copy(d: Reg, n: Reg) -> Self {
        Self::Three(Trio::Or, Size::Byte, d, n, n)
    }

    pub fn zero(d: Reg) -> Self {
        Self::Three(Trio::Xor, Size::Byte, d, d, d)
    }

    pub fn written(self) -> Option<Reg> {
        use Vector::*;
        match self {
            Product(_, _, d, ..) | Three(_, _, d, ..) | By(_, d, ..) | Table(_, d, ..) => Some(d),
            Spread(_, d, _) | Take(_, d, ..) | Set(d, _) => Some(d),
            Sum(_, d, _)
            | SumSigned(_, d, _)
            | AddAcross(_, d, _)
            | Largest(_, d, _)
            | Left(_, d, ..)
            | Right(_, d, ..) => Some(d),
            Read(d, ..) | Reach(d, ..) => Some(d),
            Write(..) | Put(..) => None,
        }
    }

    pub fn encode(self) -> u32 {
        use Vector::*;
        let v = |r: Reg| u32::from(r - SLOT);
        let x = u32::from;
        let two = |d: u32, n: u32| n << 5 | d;
        let lane = |size: Size, i: u8| (2 * u32::from(i) + 1) << (16 + size as u32);
        let bits = |size: Size| 8 * size.bytes() as u32;
        match self {
            Product(high, size, d, n, m) => {
                0x2e20c000
                    | u32::from(high) << 30
                    | (size as u32) << 22
                    | v(m) << 16
                    | two(v(d), v(n))
            }
            Three(op, size, d, n, m) => op.base(size) | v(m) << 16 | two(v(d), v(n)),
            By(op, d, n, m, i) => {
                let form = match op {
                    Trio::AddMul => 0x6f800000,
                    Trio::SubMul => 0x6f804000,
                    _ => 0x4f808000,
                };
                let i = u32::from(i);
                form | (i & 1) << 21 | (i >> 1) << 11 | v(m) << 16 | two(v(d), v(n))
            }
            Table(count, d, n, m) => {
                0x4e000000 | (u32::from(count) - 1) << 13 | v(m) << 16 | two(v(d), v(n))
            }
            Spread(size, d, n) => 0x4e000c00 | lane(size, 0) | two(v(d), x(n)),
            Set(d, n) => 0x4e081c00 | two(v(d), x(n)),
            Take(size @ Size::Double, d, n, i) => 0x4e003c00 | lane(size, i) | two(x(d), v(n)),
            Take(size, d, n, i) => 0x0e003c00 | lane(size, i) | two(x(d), v(n)),
            SumSigned(size, d, n) => 0x4e303800 | (size as u32) << 22 | two(v(d), v(n)),
            AddAcross(size, d, n) => 0x4e31b800 | (size as u32) << 22 | two(v(d), v(n)),
            Sum(size, d, n) => 0x6e303800 | (size as u32) << 22 | two(v(d), v(n)),
            Largest(size, d, n) => 0x6e30a800 | (size as u32) << 22 | two(v(d), v(n)),
            Left(size, d, n, k) => 0x4f005400 | (bits(size) + u32::from(k)) << 16 | two(v(d), v(n)),
            Right(size, d, n, k) => {
                0x6f000400 | (2 * bits(size) - u32::from(k)) << 16 | two(v(d), v(n))
            }
            Read(d, n, off) => 0x3dc00000 | u32::from(off / 16) << 10 | two(v(d), x(n)),
            Write(d, n, off) => 0x3d800000 | u32::from(off / 16) << 10 | two(v(d), x(n)),
            Reach(d, n, m) => 0x3ce06800 | x(m) << 16 | two(v(d), x(n)),
            Put(d, n, m) => 0x3ca06800 | x(m) << 16 | two(v(d), x(n)),
        }
    }

    pub fn term(self) -> String {
        use Vector::*;
        let v = |r: Reg| r - SLOT;
        let bits = |size: Size| 8 * size.bytes() as u8;
        let wide = |text: String| format!("Wide ({text})");
        match self {
            Product(high, size, d, n, m) => wide(format!(
                "Wlong {} 1 12 {} {} {} {}",
                u8::from(high),
                size as u8,
                v(d),
                v(n),
                v(m)
            )),
            Three(op, size, d, n, m) => op.term(size, [v(d), v(n), v(m)]),
            By(op, d, n, m, i) => {
                let form = match op {
                    Trio::AddMul => "1 0",
                    Trio::SubMul => "1 4",
                    _ => "0 8",
                };
                let (low, high) = (i & 1, i >> 1);
                let [d, n, m] = [d, n, m].map(v);
                wide(format!("Wpart {form} {low} {high} {d} {n} {m}"))
            }
            Table(count, d, n, m) => {
                wide(format!("Wtable {} {} {} {}", count - 1, v(d), v(n), v(m)))
            }
            Spread(size, d, n) => wide(format!("Wdup {} {} {n}", size.bytes(), v(d))),
            Take(Size::Byte, d, n, 0) => format!("Vector (Vmov {d} {})", v(n)),
            Take(Size::Double, d, n, 1) => format!("Vector (Vmovh {d} {})", v(n)),
            Set(d, n) => wide(format!("Wput 8 {} {n}", v(d))),
            Take(size, d, n, i) => {
                let place = (2 * i + 1) << size as u8;
                let whole = u8::from(size == Size::Double);
                wide(format!("Wget {whole} {place} {d} {}", v(n)))
            }
            SumSigned(size, d, n) => wide(format!("Wsum 0 {} {} {}", size as u8, v(d), v(n))),
            Sum(size, d, n) => wide(format!("Wsum 1 {} {} {}", size as u8, v(d), v(n))),
            AddAcross(size, d, n) => wide(format!("Wadds {} {} {}", size as u8, v(d), v(n))),
            Largest(size, d, n) => wide(format!("Wmost 1 0 {} {} {}", size as u8, v(d), v(n))),
            Left(Size::Word, d, n, k) => format!("Vector (Vshl4 {} {} {k})", v(d), v(n)),
            Left(size, d, n, k) => {
                wide(format!("Wshift 0 10 {} {} {}", bits(size) + k, v(d), v(n)))
            }
            Right(size, d, n, k) => {
                let k = 2 * u16::from(bits(size)) - u16::from(k);
                wide(format!("Wshift 1 0 {k} {} {}", v(d), v(n)))
            }
            Read(d, n, off) => wide(format!("Wq 1 {} {n} {}", v(d), off / 16)),
            Write(d, n, off) => wide(format!("Wq 0 {} {n} {}", v(d), off / 16)),
            Reach(d, n, m) => format!("Vector (Vldr 16 {} {n} {m})", v(d)),
            Put(d, n, m) => wide(format!("Wqfar 0 {} {n} {m} 0", v(d))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::scalar::Scalar;
    use super::super::{Insn, Lanes, Reg, SLOT};
    use super::{Single, Trio, Vector};
    use crate::model::Size;
    use std::process::Command;

    const SIZES: [Size; 4] = [Size::Byte, Size::Half, Size::Word, Size::Double];
    const PLACES: [[Reg; 3]; 4] = [[0, 1, 2], [31, 0, 15], [5, 31, 16], [18, 9, 31]];

    fn shape(size: Size) -> (&'static str, char) {
        match size {
            Size::Byte => ("16b", 'b'),
            Size::Half => ("8h", 'h'),
            Size::Word => ("4s", 's'),
            _ => ("2d", 'd'),
        }
    }

    fn threes(out: &mut Vec<(u32, String)>, [d, n, m]: [Reg; 3]) {
        use Trio::*;
        let v = |r: Reg| r + SLOT;
        for size in SIZES {
            let all = shape(size).0;
            for (op, name) in [
                (Add, "add"),
                (Sub, "sub"),
                (Mul, "mul"),
                (AddMul, "mla"),
                (SubMul, "mls"),
                (Equal, "cmeq"),
                (Above, "cmhi"),
                (Least, "cmhs"),
                (Max, "umax"),
                (Min, "umin"),
                (And, "and"),
                (Or, "orr"),
                (Xor, "eor"),
                (Pick, "bsl"),
                (Even, "uzp1"),
                (Odd, "uzp2"),
                (ZipLow, "zip1"),
                (ZipHigh, "zip2"),
                (Pairs, "addp"),
                (Ushl, "ushl"),
            ] {
                let narrow = matches!(op, Mul | AddMul | SubMul | Max | Min);
                if narrow && matches!(size, Size::Double) {
                    continue;
                }
                let all = match op {
                    And | Or | Xor | Pick => "16b",
                    _ => all,
                };
                let made = Vector::Three(op, size, v(d), v(n), v(m));
                let text = format!("{name} v{d}.{all}, v{n}.{all}, v{m}.{all}");
                out.push((made.encode(), text));
            }
        }
        for (size, low, wide) in [
            (Size::Byte, "8b", "8h"),
            (Size::Half, "4h", "4s"),
            (Size::Word, "2s", "2d"),
        ] {
            for (high, name, src) in [(false, "umull", low), (true, "umull2", shape(size).0)] {
                let made = Vector::Product(high, size, v(d), v(n), v(m));
                let text = format!("{name} v{d}.{wide}, v{n}.{src}, v{m}.{src}");
                out.push((made.encode(), text));
            }
        }
        for i in 0..4 {
            for (op, name) in [(AddMul, "mla"), (SubMul, "mls"), (Mul, "mul")] {
                let made = Vector::By(op, v(d), v(n), v(m), i);
                let text = format!("{name} v{d}.4s, v{n}.4s, v{m}.s[{i}]");
                out.push((made.encode(), text));
            }
        }
    }

    fn twos(out: &mut Vec<(u32, String)>, [d, n, _]: [Reg; 3]) {
        let v = |r: Reg| r + SLOT;
        let mut add = |made: Vector, text: String| out.push((made.encode(), text));
        for size in SIZES {
            let (all, one) = shape(size);
            let bits = 8 * size.bytes() as u8;
            let wide = matches!(size, Size::Double);
            let w = if wide { 'x' } else { 'w' };
            let (x, y) = (d.min(28), n.min(28));
            add(
                Vector::Spread(size, v(d), y),
                format!("dup v{d}.{all}, {w}{y}"),
            );
            if wide {
                add(Vector::Set(v(d), y), format!("ins v{d}.d[0], x{y}"));
            }
            for i in 0..16 / size.bytes() as u8 {
                let text = format!("umov {w}{x}, v{n}.{one}[{i}]");
                add(Vector::Take(size, x, v(n), i), text);
            }
            for k in 0..bits {
                let text = format!("shl v{d}.{all}, v{n}.{all}, #{k}");
                add(Vector::Left(size, v(d), v(n), k), text);
            }
            for k in 1..=bits {
                let text = format!("ushr v{d}.{all}, v{n}.{all}, #{k}");
                add(Vector::Right(size, v(d), v(n), k), text);
            }
            if !wide {
                let up = ['h', 's', 'd'][size as usize];
                add(
                    Vector::Sum(size, v(d), v(n)),
                    format!("uaddlv {up}{d}, v{n}.{all}"),
                );
                add(
                    Vector::SumSigned(size, v(d), v(n)),
                    format!("saddlv {up}{d}, v{n}.{all}"),
                );
                add(
                    Vector::AddAcross(size, v(d), v(n)),
                    format!("addv {one}{d}, v{n}.{all}"),
                );
                add(
                    Vector::Largest(size, v(d), v(n)),
                    format!("umaxv {one}{d}, v{n}.{all}"),
                );
            }
        }
        for off in (0..=65520).step_by(16) {
            let y = n.min(28);
            add(
                Vector::Read(v(d), y, off),
                format!("ldr q{d}, [x{y}, #{off}]"),
            );
            add(
                Vector::Write(v(d), y, off),
                format!("str q{d}, [x{y}, #{off}]"),
            );
        }
    }

    fn bytes(out: &mut Vec<(u32, String)>, [d, n, m]: [Reg; 3]) {
        let v = |r: Reg| r + SLOT;
        for (made, name) in [
            (Lanes::Same(v(d), v(n), v(m)), "cmeq"),
            (Lanes::Least(v(d), v(n), v(m)), "umin"),
            (Lanes::Above(v(d), v(n), v(m)), "cmhi"),
            (Lanes::Differ(v(d), v(n), v(m)), "eor"),
        ] {
            let text = format!("{name} v{d}.16b, v{n}.16b, v{m}.16b");
            out.push((made.encode(), text));
        }
        let made = Vector::Three(Trio::Look, Size::Byte, v(d), v(n), v(m));
        let text = format!("tbl v{d}.16b, {{v{n}.16b}}, v{m}.16b");
        out.push((made.encode(), text));
        for count in 1..=4u8 {
            let table = (0..u16::from(count)).map(|k| format!("v{}.16b", (n + k) % 32));
            let table = table.collect::<Vec<_>>().join(", ");
            let made = Vector::Table(count, v(d), v(n), v(m));
            out.push((
                made.encode(),
                format!("tbl v{d}.16b, {{{table}}}, v{m}.16b"),
            ));
        }
        let made = Lanes::Narrow(v(d), v(n));
        out.push((made.encode(), format!("shrn v{d}.8b, v{n}.8h, #4")));
        let (x, y) = (n.min(28), m.min(28));
        for (made, name) in [
            (Vector::Reach(v(d), x, y), "ldr"),
            (Vector::Put(v(d), x, y), "str"),
        ] {
            out.push((made.encode(), format!("{name} q{d}, [x{x}, x{y}]")));
        }
        let made = Lanes::Quad(v(d), x, y);
        let text = format!("ldr q{d}, [x{x}, x{y}]");
        out.push((made.encode(), text));
    }

    #[test]
    fn pairwise_add_and_shift_read_both_sources_before_writing() {
        let v = |r: Reg| SLOT + r;
        let aliases = [[16, 16, 17], [17, 16, 17], [18, 31, 31], [31, 31, 31]];
        for size in SIZES {
            for [d, n, m] in PLACES.into_iter().chain(aliases) {
                for (op, name) in [(Trio::Pairs, "Waddp"), (Trio::Ushl, "Wushl")] {
                    let made = Vector::Three(op, size, v(d), v(n), v(m));
                    let word = made.encode();
                    assert_eq!(Vector::read(word), Some(made));
                    assert_eq!(made.used(), [v(n), v(m)]);
                    assert_eq!(made.written(), Some(v(d)));
                    for bit in (0..32).filter(|bit| 0xff20fc00u32 & (1 << bit) != 0) {
                        let other = super::super::table::meaning(word ^ (1 << bit));
                        assert!(!other.is_some_and(|op| op.text().contains(name)));
                    }
                }
            }
        }
    }

    #[test]
    fn immediate_or_preserves_its_input_and_selects_one_byte() {
        for mode in (1..12).step_by(2) {
            let size = if mode < 8 { Size::Word } else { Size::Half };
            let shift = 8 * (mode / 2 % 4);
            for imm in [0u32, 1, 16, 31, 32, 128, 255] {
                let word = 0x4f00041f | (imm >> 5) << 16 | mode << 12 | (imm & 31) << 5;
                let found = Insn::read(word).and_then(Insn::scalar);
                let op = Single::Orr(size, SLOT + 31, u64::from(imm) << shift);
                assert_eq!(found, Some(Scalar::Single(op)));
                assert_eq!(op.used(), [op.written()]);
                for bit in (0..32).filter(|bit| 0xfff81c00u32 & (1 << bit) != 0) {
                    let other = super::super::table::meaning(word ^ (1 << bit));
                    assert!(!other.is_some_and(|op| op.text().contains("Worr")));
                }
            }
        }
    }

    #[test]
    fn count_and_widening_shift_read_only_the_selected_source() {
        let reg = SLOT + 31;
        let cnt = Single::Cnt(reg, reg);
        assert_eq!(
            Insn::read(0x4e205bff).and_then(Insn::scalar),
            Some(Scalar::Single(cnt))
        );
        assert_eq!(cnt.used(), [reg]);
        for size in [Size::Byte, Size::Half, Size::Word] {
            for shift in 0..(8 * size.bytes()) as u8 {
                for high in [false, true] {
                    let v = 8 * size.bytes() as u32 + u32::from(shift);
                    let word = 0x2f00a7ff | u32::from(high) << 30 | v << 16;
                    let op = Single::Grow(size, high, shift, reg, reg);
                    assert_eq!(
                        Insn::read(word).and_then(Insn::scalar),
                        Some(Scalar::Single(op))
                    );
                    assert_eq!(op.used(), [reg]);
                    assert_eq!(op.written(), reg);
                }
            }
        }
    }

    #[test]
    fn table_and_sum_inputs_include_every_register_read() {
        let v = |n: Reg| n + SLOT;
        for (word, count) in [(0x4e102394, 2), (0x4e104394, 3), (0x4e106394, 4)] {
            let table = Vector::Table(count, v(20), v(28), v(16));
            assert_eq!(Vector::read(word), Some(table));
            assert_eq!(table.written(), Some(v(20)));
            let inputs = (28..28 + Reg::from(count)).chain([16]).map(v);
            assert_eq!(table.used(), inputs.collect::<Vec<_>>());
        }
        let sum = Vector::Sum(Size::Byte, v(20), v(20));
        assert_eq!(Vector::read(0x6e303a94), Some(sum));
        assert_eq!(sum.used(), vec![v(20)]);
        let take = Vector::Take(Size::Half, 4, v(20), 0);
        assert_eq!(Vector::read(0x0e023e84), Some(take));
        assert_eq!(take.used(), vec![v(20)]);
        for word in [0x4e105394, 0x0e104394, 0x6ef03a94, 0x4e303a94, 0x0e023e9f] {
            assert_eq!(Vector::read(word), None);
        }
    }

    #[test]
    fn vectors_are_encoded_as_the_assembler_does() {
        let mut all = Vec::new();
        for place in PLACES {
            threes(&mut all, place);
            twos(&mut all, place);
            bytes(&mut all, place);
        }
        let folder = std::env::temp_dir().join(format!("pel-vectors-{}", std::process::id()));
        std::fs::create_dir_all(&folder).expect("a folder");
        let (source, object) = (folder.join("all.s"), folder.join("all.o"));
        let mark = [0x9e37_79b9_u32, 0x7f4a_7c15, 0xf39c_c060, 0x5ced_c834];
        let words = mark.map(|w| format!(".long {w:#x}\n")).concat();
        let lines = all.iter().map(|row| format!("{}\n", row.1));
        let text = format!(".text\n{words}{}", lines.collect::<String>());
        std::fs::write(&source, text).expect("a written file");
        let run = Command::new("cc")
            .args(["-c", "-o"])
            .args([&object, &source])
            .output()
            .expect("a C compiler");
        let told = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success(), "{told}");
        let made = std::fs::read(&object).expect("an object");
        std::fs::remove_dir_all(&folder).expect("an empty place");
        let mark = mark.map(u32::to_le_bytes).concat();
        let at = made.windows(16).position(|w| w == mark).expect("the mark") + 16;
        let right = made[at..].as_chunks::<4>().0.iter();
        let right = right.map(|w| u32::from_le_bytes(*w));
        let mut wrong = Vec::new();
        for ((own, text), right) in all.iter().zip(right) {
            if *own != right {
                wrong.push(format!(
                    "{text}: {own:#010x}, the assembler has {right:#010x}"
                ));
            }
        }
        assert!(all.len() > 33000, "{}", all.len());
        assert!(
            wrong.is_empty(),
            "{} of {}\n{}",
            wrong.len(),
            all.len(),
            wrong.join("\n")
        );
    }
}
