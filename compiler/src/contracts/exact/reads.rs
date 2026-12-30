use super::{Expr, Node, Result, UNSUPPORTED, WORD};
use crate::ir::Lane;
use crate::tree::{Binary, Endian, Type, Unit};

#[derive(Clone)]
pub(super) enum Cell {
    Element(Expr),
    Packed {
        view: Expr,
        index: Expr,
        width: usize,
    },
}

impl Cell {
    pub(super) fn locate(
        view: Expr,
        index: Expr,
        ty: Type,
        width: usize,
    ) -> Result<(Self, Vec<Expr>)> {
        use Binary::*;
        let Type::Cell(unit, false) = ty else {
            return Err(UNSUPPORTED);
        };
        if view.term.ty != Type::View(unit, false) || !index.term.ty.number() {
            return Err(UNSUPPORTED);
        }
        let length = view.length()?;
        if width == 1 {
            let bound = index.binary(Lt, &length, Type::Bool)?;
            let element = view.pair(&index, unit.value_type(), Node::Index)?;
            return Ok((Self::Element(element), vec![bound]));
        }
        if unit != Unit::BYTE || !matches!(width, 2 | 4 | 8) {
            return Err(UNSUPPORTED);
        }
        let end = match index.term.node {
            Node::Literal(n) => n.checked_add(width as u64),
            _ => None,
        };
        let bounds = if let Some(n) = end {
            vec![length.binary(Ge, &Expr::word(n), Type::Bool)?]
        } else {
            vec![
                index.binary(Le, &length, Type::Bool)?,
                length.binary(Sub, &index, WORD)?.binary(
                    Ge,
                    &Expr::word(width as u64),
                    Type::Bool,
                )?,
            ]
        };
        Ok((Self::Packed { view, index, width }, bounds))
    }

    pub(super) fn read(&self, cell: Type, lane: Lane, ty: Type) -> Result<Expr> {
        if lane.offset != 0 || !lane.unit.integer() || ty != lane.unit.value_type() {
            return Err(UNSUPPORTED);
        }
        match self {
            Self::Element(value)
                if cell == Type::Cell(lane.unit, false)
                    && (lane.order.is_none() || lane.unit == Unit::BYTE) =>
            {
                Ok(value.clone())
            }
            Self::Packed { view, index, width }
                if cell == Type::Cell(Unit::BYTE, false) && lane.unit.width() == *width =>
            {
                let order = lane.order.ok_or(UNSUPPORTED)?;
                let part = |i: usize| {
                    let digit = match order {
                        Endian::Little => i,
                        Endian::Big => width - i - 1,
                    };
                    let at = index.binary(Binary::Add, &Expr::word(i as u64), WORD)?;
                    let byte = view.pair(&at, Type::Number(Unit::BYTE), Node::Index)?;
                    byte.binary(Binary::Mul, &Expr::word(1 << (8 * digit)), WORD)
                };
                let mut sum = part(0)?;
                for i in 1..*width {
                    sum = sum.binary(
                        Binary::Add,
                        &part(i)?,
                        if i + 1 == *width { ty } else { WORD },
                    )?;
                }
                Ok(sum)
            }
            _ => Err(UNSUPPORTED),
        }
    }
}
