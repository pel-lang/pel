use super::{Expr, Parser};
use crate::model::{Part, Size};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Lane {
    Spread(Size),
    Min,
    Max,
    Equal,
    Less,
    Most,
    Above,
    Least,
    Select,
    Sum,
    Largest,
    First,
    Join(Size),
    Even,
    Odd,
    ZipLow,
    ZipHigh,
    SumSigned,
    View(Size),
}

pub(super) fn vector(name: &str) -> Option<Size> {
    match name {
        "u8x16" => Some(Size::Byte),
        "u16x8" => Some(Size::Half),
        "u32x4" => Some(Size::Word),
        "u64x2" => Some(Size::Double),
        _ => None,
    }
}

pub(super) fn access(name: &str) -> Option<Part> {
    let (kind, _) = name.split_once('_')?;
    let rest = &name[kind.len() + 1..];
    matches!(kind, "read" | "write").then_some(())?;
    vector(rest).map(Part::Lanes)
}

impl Parser<'_> {
    pub(super) fn laned(&self) -> Option<Lane> {
        let at = |k: usize| self.tokens.get(self.pos + k).map_or("", |t| t.1);
        if [at(0), at(2)] != [".", "("] {
            return None;
        }
        Some(match at(1) {
            "min" => Lane::Min,
            "max" => Lane::Max,
            "eq" => Lane::Equal,
            "lt" => Lane::Less,
            "le" => Lane::Most,
            "gt" => Lane::Above,
            "ge" => Lane::Least,
            "select" => Lane::Select,
            "sum" => Lane::Sum,
            "largest" => Lane::Largest,
            "first" => Lane::First,
            "evens" => Lane::Even,
            "odds" => Lane::Odd,
            "zip_low" => Lane::ZipLow,
            "zip_high" => Lane::ZipHigh,
            "sum_signed" => Lane::SumSigned,
            _ => return None,
        })
    }

    pub(super) fn lane(&mut self, op: Lane, x: Expr, depth: usize) -> Result<Expr, String> {
        self.pos += 2;
        self.expect("(")?;
        let mut all = vec![x];
        while self.token() != ")" {
            if all.len() > 1 {
                self.expect(",")?;
            }
            let mark = self.mark();
            let next = self.expr(depth + 1)?;
            all = self.all_held(mark, all)?;
            all.push(next);
        }
        self.expect(")")?;
        let wanted = match op {
            Lane::Sum | Lane::SumSigned | Lane::Largest | Lane::First => 1,
            Lane::Select => 3,
            _ => 2,
        };
        if all.len() != wanted {
            return Err("this method takes another number of arguments".into());
        }
        Ok(Expr::Lane(op, all))
    }

    pub(super) fn spread_of(&mut self, size: Size, depth: usize) -> Result<Expr, String> {
        let join = self.token() == "join";
        self.expect(if join { "join" } else { "splat" })?;
        self.expect("(")?;
        let mut all = vec![self.expr(depth + 1)?];
        if join {
            self.expect(",")?;
            all.push(self.expr(depth + 1)?);
        }
        self.expect(")")?;
        let act = if join { Lane::Join } else { Lane::Spread };
        Ok(Expr::Lane(act(size), all))
    }
}
