use super::{Expr, Op, Parser};

pub(crate) fn value(e: &Expr) -> Result<u64, String> {
    let checked = |x: Option<u64>| x.ok_or_else(|| "a constant must fit in 64 bits".to_string());
    match e {
        Expr::Num(n) => Ok(*n),
        Expr::Plus(a, b) => checked(value(a)?.checked_add(value(b)?)),
        Expr::Minus(a, b) => value(a)?
            .checked_sub(value(b)?)
            .ok_or_else(|| "a constant cannot be negative".into()),
        Expr::Times(a, b) => checked(value(a)?.checked_mul(value(b)?)),
        Expr::Binary(op, a, b) => {
            let (a, b) = (value(a)?, value(b)?);
            let zero = || "a constant divides by zero".to_string();
            match op {
                Op::Div => a.checked_div(b).ok_or_else(zero),
                Op::Rem => a.checked_rem(b).ok_or_else(zero),
                Op::And => Ok(a & b),
                Op::Or => Ok(a | b),
                Op::Xor => Ok(a ^ b),
                Op::Shl | Op::Shr if b >= 64 => Err("a constant shifts by 64 or more".into()),
                Op::Shl => checked(a.checked_mul(1 << b)),
                Op::Shr => Ok(a >> b),
                Op::Add => Ok(a.wrapping_add(b)),
                Op::Mul => Ok(a.wrapping_mul(b)),
                Op::High => Ok(((u128::from(a) * u128::from(b)) >> 64) as u64),
                Op::Leading => Ok(u64::from(a.leading_zeros())),
                Op::Trailing => Ok(u64::from(a.trailing_zeros())),
            }
        }
        _ => Err("a constant needs a number".into()),
    }
}

impl Parser<'_> {
    pub(super) fn fixed(&mut self) -> Result<u64, String> {
        let found = self.ghostly(|p| p.expr(0))?;
        value(&found)
    }
}
