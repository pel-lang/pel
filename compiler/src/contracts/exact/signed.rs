use super::{Checks, Expr, Node, Path, Result, EXPRESSION_LIMIT, LIMIT, UNSUPPORTED};
use crate::tree::{Binary, Type, Unit};

const INTEGER: Type = Type::Number(Unit::I64);

impl Expr {
    fn integer(n: i64) -> Self {
        Self::new(INTEGER, Node::Literal(n as u64))
    }

    pub(super) fn cast(&self, ty: Type) -> Result<Self> {
        if self.size >= EXPRESSION_LIMIT {
            return Err(LIMIT);
        }
        let mut value = Self::new(ty, Node::Cast(self.child()));
        value.size = self.size + 1;
        Ok(value)
    }

    fn compare(&self, op: Binary, rhs: &Self) -> Result<Self> {
        self.pair(rhs, Type::Bool, |a, b| Node::Signed(op, a, b))
    }
}

impl Path {
    pub(super) fn convert(
        &mut self,
        value: Expr,
        from: Type,
        to: Type,
        checked: bool,
        checks: &mut Checks,
    ) -> Result<Expr> {
        use Binary::*;
        let Type::Number(unit) = to else {
            return Err(UNSUPPORTED);
        };
        if !from.number() {
            return Err(UNSUPPORTED);
        }
        if checked {
            let floor = if unit.signed() {
                i64::MIN >> (64 - unit.width() * 8)
            } else {
                0
            };
            let ceiling = if unit.signed() {
                !floor
            } else {
                to.maximum().min(i64::MAX as u64) as i64
            };
            let valid = if from.signed() {
                let min = value.compare(Ge, &Expr::integer(floor))?;
                if ceiling == i64::MAX {
                    min
                } else {
                    let max = value.compare(Le, &Expr::integer(ceiling))?;
                    min.binary(And, &max, Type::Bool)?
                }
            } else {
                value.binary(Le, &Expr::word(ceiling as u64), Type::Bool)?
            };
            checks.check(self, valid, 34)?;
            if from.signed() && unit.signed() {
                return Ok(value);
            }
        }
        value.cast(to)
    }

    pub(super) fn signed(
        &mut self,
        op: Binary,
        left: Expr,
        right: Expr,
        ty: Type,
        checked: bool,
        checks: &mut Checks,
    ) -> Result<Expr> {
        use Binary::*;
        let result = left.pair(&right, ty, |a, b| Node::Signed(op, a, b))?;
        if checked {
            match op {
                Add | Sub | Mul => {
                    let min = result.compare(Ge, &Expr::integer(i64::MIN))?;
                    let max = result.compare(Le, &Expr::integer(i64::MAX))?;
                    checks.check(self, min.binary(And, &max, Type::Bool)?, 75)?;
                }
                Div | Mod => {
                    checks.check(self, right.compare(Ne, &Expr::integer(0))?, 33)?;
                    let a = left.compare(Ne, &Expr::integer(i64::MIN))?;
                    let b = right.compare(Ne, &Expr::integer(-1))?;
                    checks.check(self, a.binary(Or, &b, Type::Bool)?, 75)?;
                }
                Shl | Shr => {
                    checks.check(self, right.binary(Lt, &Expr::word(64), Type::Bool)?, 75)?
                }
                _ => return Err(UNSUPPORTED),
            }
        }
        Ok(result)
    }
}
