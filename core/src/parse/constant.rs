use super::{Expr, Op, Parser};
use crate::model::Width;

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
                Op::Spin if !(1..32).contains(&b) => Err(crate::flow::SPIN.into()),
                Op::Spin => Ok(u64::from((a as u32).rotate_left(b as u32))),
                Op::Minus => Ok(a.wrapping_sub(b)),
                Op::Swap => Ok(a.swap_bytes()),
                Op::Not => Ok(!a),
                Op::Carry => Ok(u64::from(a.checked_add(b).is_none())),
                Op::Signed | Op::Natural | Op::Into | Op::Onto | Op::Fits => Ok(a),
                Op::Flip
                | Op::Exact
                | Op::Extend
                | Op::Join
                | Op::Take
                | Op::Grow
                | Op::Share
                | Op::Rest
                | Op::Slide => Err("a constant is a natural number".into()),
                Op::Leading => Ok(u64::from(a.leading_zeros())),
                Op::Trailing => Ok(u64::from(a.trailing_zeros())),
            }
        }
        _ => Err("a constant needs a number".into()),
    }
}

impl Parser<'_> {
    pub(super) fn constant(&mut self, width: Width) -> Result<Expr, String> {
        if let Width::Signed(size) = width {
            let n = self.balance()?;
            let half = 1i128 << (8 * size.bytes() - 1);
            let own = i128::from(n.cast_signed());
            return match (-half..half).contains(&own) {
                true => Ok(super::signed::fixed(n, true)),
                false => Err(format!("the constant {own} does not fit into its type")),
            };
        }
        let found = self.ghostly(|p| p.expr(0))?;
        let own = matches!(&found, Expr::Variant(w, _) if *w == width);
        if matches!(width, Width::Bool | Width::Enum(_)) {
            return match own {
                true => Ok(found),
                false => Err("a constant of this type needs one of its values".into()),
            };
        }
        let n = value(&found)?;
        if width.size().is_some_and(|s| u128::from(n) >= s.limit()) {
            return Err(format!("the constant {n} does not fit into its type"));
        }
        Ok(Expr::Num(n))
    }

    pub(super) fn fixed(&mut self) -> Result<u64, String> {
        let found = self.ghostly(|p| p.expr(0))?;
        value(&found)
    }
}
