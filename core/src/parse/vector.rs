use super::{Expr, Parser};
use crate::model::{Part, Size};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Lane {
    Spread(Size),
    Sub,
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
            "wrapping_sub" => Lane::Sub,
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
            Lane::Sum | Lane::Largest => 1,
            Lane::Select => 3,
            _ => 2,
        };
        if all.len() != wanted {
            return Err("this method takes another number of arguments".into());
        }
        Ok(Expr::Lane(op, all))
    }

    pub(super) fn spread_of(&mut self, size: Size, depth: usize) -> Result<Expr, String> {
        self.expect("splat")?;
        self.expect("(")?;
        let x = self.expr(depth + 1)?;
        self.expect(")")?;
        Ok(Expr::Lane(Lane::Spread(size), vec![x]))
    }
}
