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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vector {
    Three(Trio, Size, Reg, Reg, Reg),
    By(Trio, Reg, Reg, Reg, u8),
    Spread(Size, Reg, Reg),
    Take(Size, Reg, Reg, u8),
    Sum(Size, Reg, Reg),
    Largest(Size, Reg, Reg),
    Left(Size, Reg, Reg, u8),
    Right(Size, Reg, Reg, u8),
    Read(Reg, Reg, u16),
    Write(Reg, Reg, u16),
    Reach(Reg, Reg, Reg),
    Put(Reg, Reg, Reg),
}

impl Trio {
    fn code(self) -> u8 {
        self as u8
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
    pub fn copy(d: Reg, n: Reg) -> Self {
        Self::Three(Trio::Or, Size::Byte, d, n, n)
    }

    pub fn written(self) -> Option<Reg> {
        use Vector::*;
        match self {
            Three(_, _, d, ..) | By(_, d, ..) | Spread(_, d, _) | Take(_, d, ..) => Some(d),
            Sum(_, d, _) | Largest(_, d, _) | Left(_, d, ..) | Right(_, d, ..) => Some(d),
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
            Spread(size, d, n) => 0x4e000c00 | lane(size, 0) | two(v(d), x(n)),
            Take(size @ Size::Double, d, n, i) => 0x4e003c00 | lane(size, i) | two(x(d), v(n)),
            Take(size, d, n, i) => 0x0e003c00 | lane(size, i) | two(x(d), v(n)),
            Sum(size, d, n) => 0x6e303800 | (size as u32) << 22 | two(v(d), v(n)),
            Largest(size, d, n) => 0x6e30a800 | (size as u32) << 22 | two(v(d), v(n)),
            Left(size, d, n, k) => 0x4f005400 | (bits(size) + u32::from(k)) << 16 | two(v(d), v(n)),
            Right(size, d, n, k) => {
                0x6f000400 | (2 * bits(size) - u32::from(k)) << 16 | two(v(d), v(n))
            }
            Read(d, n, off) => 0x3dc00000 | u32::from(off / 16) << 10 | two(v(d), x(n)),
            Reach(d, n, m) => 0x3ce06800 | x(m) << 16 | two(v(d), x(n)),
            Put(d, n, m) => 0x3ca06800 | x(m) << 16 | two(v(d), x(n)),
            Write(d, n, off) => 0x3d800000 | u32::from(off / 16) << 10 | two(v(d), x(n)),
        }
    }

    pub fn term(self) -> String {
        use Vector::*;
        let v = |r: Reg| r - SLOT;
        let text = match self {
            Three(Trio::Add, Size::Word, d, n, m) => format!("Vadd4 {} {} {}", v(d), v(n), v(m)),
            Three(op, size, d, n, m) => {
                let (op, size) = (op.code(), size as u8);
                format!("Vthree {op} {size} {} {} {}", v(d), v(n), v(m))
            }
            By(op, d, n, m, i) => format!("Vby {} {} {} {} {i}", op.code(), v(d), v(n), v(m)),
            Spread(size, d, n) => format!("Vspread {} {} {n}", size as u8, v(d)),
            Take(size, d, n, i) => format!("Vtake {} {d} {} {i}", size as u8, v(n)),
            Sum(size, d, n) => format!("Vsum {} {} {}", size as u8, v(d), v(n)),
            Largest(size, d, n) => format!("Vlargest {} {} {}", size as u8, v(d), v(n)),
            Left(size, d, n, k) => format!("Vleft {} {} {} {k}", size as u8, v(d), v(n)),
            Right(size, d, n, k) => format!("Vright {} {} {} {k}", size as u8, v(d), v(n)),
            Read(d, n, off) => format!("Vread {} {n} {off}", v(d)),
            Reach(d, n, m) => format!("Vldr 16 {} {n} {m}", v(d)),
            Put(d, n, m) => return format!("Wide (Wqfar 0 {} {n} {m} 0)", v(d)),
            Write(d, n, off) => format!("Vwrite {} {n} {off}", v(d)),
        };
        format!("Vector ({text})")
    }
}
