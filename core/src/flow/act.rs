use crate::model::Size;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Act {
    Spread,
    Add,
    Sub,
    Mul,
    Min,
    Max,
    Equal,
    Above,
    Least,
    And,
    Or,
    Xor,
    Select,
    Left(u8),
    Right(u8),
    At,
    Sum,
    Largest,
    First,
    Join,
    Even,
    Odd,
    ZipLow,
    ZipHigh,
    SumSigned,
    Bits,
    Look,
    Pairs,
    Cnt,
    Ushl,
}

pub(super) fn missing(size: Size, k: u64) -> String {
    let count = 16 / size.bytes();
    format!("this vector has {count} lanes, so it has no lane {k}")
}

impl Act {
    pub fn wide(self) -> bool {
        !matches!(
            self,
            Self::At | Self::Sum | Self::SumSigned | Self::Largest | Self::First | Self::Bits
        )
    }

    pub(super) fn reckons(self) -> bool {
        use Act::*;
        matches!(self, Add | Sub | Mul | And | Or | Xor | Left(_) | Right(_))
    }

    pub(super) fn arity(self) -> usize {
        match self {
            Self::Select => 3,
            Self::Spread | Self::Left(_) | Self::Right(_) | Self::Cnt => 1,
            Self::At | Self::Sum | Self::SumSigned => 1,
            Self::Largest | Self::First | Self::Bits => 1,
            _ => 2,
        }
    }

    pub fn most(self, size: Size) -> u128 {
        let lane = size.limit() - 1;
        match self {
            Self::At | Self::Largest => lane,
            Self::Sum => lane * u128::from(16 / size.bytes()),
            Self::First => u128::from(16 / size.bytes()),
            Self::Bits | Self::SumSigned => u128::from(u64::MAX),
            _ => u128::MAX,
        }
    }

    pub fn name(self) -> String {
        match self {
            Self::Left(k) => format!("lane_left {k}"),
            Self::Right(k) => format!("lane_right {k}"),
            act => format!("lane_{act:?}").to_lowercase(),
        }
    }
}
