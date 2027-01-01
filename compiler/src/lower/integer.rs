use super::*;

const SIGNED: Type = Type::Number(Unit::I64);

fn bounds(ty: Type, operand: &Expr) -> (i128, i128) {
    let Type::Number(u) = ty else { unreachable!() };
    if let Kind::Number(n, _, _) = operand.kind {
        let value = if u.signed() {
            n as i64 as i128
        } else {
            n as i128
        };
        return (value, value);
    }
    let top = 1i128 << (u.width() * 8);
    if u.signed() {
        (-top / 2, top / 2 - 1)
    } else {
        (0, top - 1)
    }
}

fn total(op: Binary, (a, b): (i128, i128), (c, d): (i128, i128)) -> bool {
    let fits = |n| i64::try_from(n).is_ok();
    match op {
        Binary::Add => fits(a + c) && fits(b + d),
        Binary::Sub => fits(a - d) && fits(b - c),
        Binary::Mul => [a * c, a * d, b * c, b * d].into_iter().all(fits),
        Binary::Div | Binary::Mod => c > 0 || (d < 0 && (d < -1 || a > i64::MIN as i128)),
        Binary::Shr | Binary::Shl => c >= 0 && d < 64,
        _ => false,
    }
}

impl Build<'_, '_> {
    pub(super) fn fit_integer(&mut self, v: Value, from: Unit, to: Unit) -> Result<Value> {
        let ty = Type::Number(to);
        if from.signed() == to.signed() && from.width() <= to.width() {
            return Ok(v);
        }
        if from.unsigned() {
            if to.unsigned() {
                return self.checked(Op::Fits(v), ty, None);
            }
            if from.width() < to.width() {
                return Ok(self.raw(Op::Convert(v), ty, None));
            }
        }
        self.checked(Op::Convert(v), ty, None)
    }

    pub(super) fn cast(&mut self, unit: Unit, x: &Expr) -> Result<Value> {
        let a = self.eval(x)?;
        if !self.ty(a).number() {
            return Err(self.error("integer cast needs an integer operand"));
        }
        Ok(self.raw(Op::Convert(a), Type::Number(unit), None))
    }

    pub(super) fn negative(&mut self, x: &Expr) -> Result<Value> {
        let a = self.eval(x)?;
        if !self.ty(a).signed() {
            return Err(self.error("unary minus needs a signed integer"));
        }
        let zero = self.raw(Op::Constant(0), SIGNED, None);
        let op = Op::Signed(Binary::Sub, zero, a);
        if total(Binary::Sub, (0, 0), bounds(self.ty(a), x)) {
            Ok(self.raw(op, SIGNED, None))
        } else {
            self.checked(op, SIGNED, None)
        }
    }

    pub(super) fn complement(&mut self, x: &Expr) -> Result<Value> {
        let a = self.eval(x)?;
        let ty = self.ty(a);
        if ty == Type::Bool {
            return Ok(self.raw(Op::Not(a), ty, None));
        }
        if !ty.number() {
            return Err(self.error("expected a boolean or an integer"));
        }
        let word = if ty.signed() { SIGNED } else { WORD };
        let ones = self.raw(Op::Constant(u64::MAX), word, None);
        let node = if ty.signed() {
            Op::Signed(Binary::Xor, a, ones)
        } else {
            Op::Binary(Binary::Xor, a, ones)
        };
        Ok(self.raw(node, word, None))
    }

    pub(super) fn binary(&mut self, op: Binary, left: &Expr, right: &Expr) -> Result<Value> {
        use Binary::*;
        let a = self.eval(left)?;
        let b = self.eval(right)?;
        let unit = match (self.ty(a), self.ty(b)) {
            (Type::Number(l), Type::Number(r)) => {
                crate::values::operand_unit(op, (left, l), (right, r)).ok_or_else(|| {
                    self.error("incompatible integer operands, use an explicit cast")
                })?
            }
            (Type::Bool, Type::Bool) if matches!(op, Eq | Ne) => {
                return Ok(self.raw(Op::Binary(op, a, b), Type::Bool, None))
            }
            _ => return Err(self.error("incompatible operands")),
        };
        let ty = Type::Number(unit);
        let node = if unit.signed() {
            Op::Signed(op, a, b)
        } else {
            Op::Binary(op, a, b)
        };
        match op {
            Eq | Ne | Lt | Gt | Le | Ge => Ok(self.raw(node, Type::Bool, None)),
            Word(_) | Xor | Band | Bor => Ok(self.raw(node, ty, None)),
            _ if unit.signed()
                && total(op, bounds(self.ty(a), left), bounds(self.ty(b), right)) =>
            {
                Ok(self.raw(node, ty, None))
            }
            _ => self.checked(node, ty, None),
        }
    }
}
