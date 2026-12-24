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
    Take(u8),
    Sum,
    Largest,
}

impl Act {
    pub fn wide(self) -> bool {
        !matches!(self, Self::Take(_) | Self::Sum | Self::Largest)
    }

    pub(super) fn arity(self) -> usize {
        match self {
            Self::Select => 3,
            Self::Spread | Self::Left(_) | Self::Right(_) => 1,
            Self::Take(_) | Self::Sum | Self::Largest => 1,
            _ => 2,
        }
    }

    pub fn most(self, size: Size) -> u128 {
        let lane = size.limit() - 1;
        match self {
            Self::Take(_) | Self::Largest => lane,
            Self::Sum => lane * u128::from(16 / size.bytes()),
            _ => u128::MAX,
        }
    }

    pub fn name(self) -> String {
        match self {
            Self::Left(k) => format!("lane_left {k}"),
            Self::Right(k) => format!("lane_right {k}"),
            Self::Take(k) => format!("lane_take {k}"),
            act => format!("lane_{act:?}").to_lowercase(),
        }
    }
}
