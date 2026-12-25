use super::record::Shape;
use super::{Condition, Expr, Lane, Op, Parser};
use crate::model::{Cmp, Part, Size, Width};

const TOP: u64 = 1 << 63;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) enum Sign {
    Any,
    Natural,
    Signed,
}

#[derive(Default)]
struct Sum {
    more: Vec<Expr>,
    less: Vec<Expr>,
    fixed: i128,
}

fn single(op: Op, x: Expr) -> Expr {
    Expr::Binary(op, Box::new(x), Box::new(Expr::Num(0)))
}

pub(super) fn fixed(n: u64, signed: bool) -> Expr {
    match signed {
        true => single(Op::Signed, Expr::Num(n)),
        false => Expr::Num(n),
    }
}

fn tally(e: &Expr) -> Result<i128, String> {
    let two = |a: &Expr, b: &Expr| Ok::<_, String>((tally(a)?, tally(b)?));
    let zero = || "a constant divides by zero".to_string();
    let found = match e {
        Expr::Num(n) => i128::from(*n),
        Expr::Binary(Op::Signed, a, _) => i128::from(super::constant::value(a)?.cast_signed()),
        Expr::Plus(a, b) | Expr::Binary(Op::Join, a, b) => two(a, b).map(|(a, b)| a + b)?,
        Expr::Minus(a, b) | Expr::Binary(Op::Take, a, b) => two(a, b).map(|(a, b)| a - b)?,
        Expr::Times(a, b) | Expr::Binary(Op::Grow, a, b) => two(a, b).map(|(a, b)| a * b)?,
        Expr::Binary(Op::Div | Op::Share, a, b) => {
            let (a, b) = two(a, b)?;
            a.checked_div(b).ok_or_else(zero)?
        }
        Expr::Binary(Op::Rem | Op::Rest, a, b) => {
            let (a, b) = two(a, b)?;
            a.checked_rem(b).ok_or_else(zero)?
        }
        e => i128::from(super::constant::value(e)?),
    };
    match i64::try_from(found) {
        Ok(_) => Ok(found),
        Err(_) => Err("this constant does not fit in i64".into()),
    }
}

fn sized(op: Op, x: Expr, size: Size) -> Expr {
    Expr::Binary(op, Box::new(x), Box::new(Expr::Num(8 * size.bytes())))
}

fn whole(mut all: Vec<Expr>, fixed: i128) -> Result<Expr, String> {
    let small = |n: i128| u64::try_from(n).map_err(|_| "a constant is too large");
    let rest = match small(fixed) {
        Ok(n) => n,
        Err(_) => {
            let count = Expr::Num(small(fixed >> 63)?);
            all.push(Expr::Times(Box::new(Expr::Num(TOP)), Box::new(count)));
            small(fixed & i128::from(TOP - 1))?
        }
    };
    if rest > 0 {
        all.push(Expr::Num(rest));
    }
    let plus = |a, b| Expr::Plus(Box::new(a), Box::new(b));
    Ok(all.into_iter().reduce(plus).unwrap_or(Expr::Num(0)))
}

fn leaves(e: &Expr, out: &mut Vec<Expr>, fixed: &mut i128) {
    match e {
        Expr::Num(n) => *fixed += i128::from(*n),
        Expr::Times(a, b) if matches!((&**a, &**b), (Expr::Num(_), Expr::Num(_))) => {
            if let (Expr::Num(a), Expr::Num(b)) = (&**a, &**b) {
                *fixed += i128::from(*a) * i128::from(*b);
            }
        }
        Expr::Plus(a, b) => {
            leaves(a, out, fixed);
            leaves(b, out, fixed);
        }
        e => out.push(e.clone()),
    }
}

impl Sum {
    fn of(e: &Expr) -> Self {
        let mut out = Self::default();
        match e {
            Expr::Num(n) => out.fixed = i128::from(*n),
            Expr::Binary(Op::Signed, a, _) if matches!(**a, Expr::Num(_)) => {
                if let Expr::Num(n) = **a {
                    out.fixed = i128::from(n.cast_signed());
                }
            }
            Expr::Binary(Op::Exact, a, b) => {
                let mut under = 0;
                leaves(a, &mut out.more, &mut out.fixed);
                leaves(b, &mut out.less, &mut under);
                out.fixed -= under;
            }
            e => {
                out.more.push(single(Op::Flip, e.clone()));
                out.fixed = -i128::from(TOP);
            }
        }
        out
    }

    fn minus(self) -> Self {
        Self {
            more: self.less,
            less: self.more,
            fixed: -self.fixed,
        }
    }

    fn plus(mut self, other: Self) -> Self {
        self.more.extend(other.more);
        self.less.extend(other.less);
        self.fixed += other.fixed;
        self
    }

    fn known(&self) -> Option<i128> {
        (self.more.is_empty() && self.less.is_empty()).then_some(self.fixed)
    }

    fn times(self, n: i128) -> Result<Self, String> {
        let fixed = self.fixed.checked_mul(n).ok_or("a constant is too large")?;
        let own = if n < 0 { self.minus() } else { self };
        let factor = u64::try_from(n.unsigned_abs()).map_err(|_| "a constant is too large")?;
        let grown = |all: Vec<Expr>| {
            let all = all.into_iter();
            all.map(|x| Expr::Times(Box::new(x), Box::new(Expr::Num(factor))))
                .collect()
        };
        Ok(Self {
            more: grown(own.more),
            less: grown(own.less),
            fixed,
        })
    }

    fn sides(self) -> Result<(Expr, Expr), String> {
        Ok((
            whole(self.more, self.fixed.max(0))?,
            whole(self.less, (-self.fixed).max(0))?,
        ))
    }

    fn close(self) -> Result<Expr, String> {
        if let Some(n) = self.known().and_then(|n| i64::try_from(n).ok()) {
            return Ok(single(Op::Signed, Expr::Num(n.cast_unsigned())));
        }
        let (a, b) = self.sides()?;
        Ok(Expr::Binary(Op::Exact, Box::new(a), Box::new(b)))
    }
}

fn exact(e: &Expr) -> bool {
    match e {
        Expr::Binary(Op::Exact, ..) => true,
        Expr::Old(e) => exact(e),
        _ => false,
    }
}

fn word(e: Expr) -> Result<Expr, String> {
    match exact(&e) {
        true => Err("signed arithmetic in a contract can only be compared here: convert each value before the arithmetic, or use a wrapping operation".into()),
        false => Ok(e),
    }
}

impl Parser<'_> {
    fn width(&self, e: &Expr) -> Option<Width> {
        match e {
            Expr::Name(name) => match self.typed(name) {
                Some(Shape::Scalar(width)) => Some(width),
                _ => self.field(name),
            },
            Expr::Old(e) => self.width(e),
            Expr::Spec(k, all) => Some(self.specs.get(*k)?.gives(all)),
            _ => None,
        }
    }

    pub(super) fn sign(&self, e: &Expr) -> Sign {
        match e {
            Expr::Num(_) => Sign::Any,
            Expr::Binary(op, ..) if op.signed() => Sign::Signed,
            Expr::Lane(Lane::SumSigned, _) => Sign::Signed,
            Expr::Old(e) => self.sign(e),
            e => match self.width(e) {
                Some(Width::Signed(_)) => Sign::Signed,
                _ => Sign::Natural,
            },
        }
    }

    fn both(&self, a: &Expr, b: &Expr) -> Result<bool, String> {
        match (self.sign(a), self.sign(b)) {
            (Sign::Signed, Sign::Natural) | (Sign::Natural, Sign::Signed) => {
                Err("a signed and an unsigned number meet here, convert one with 'as'".into())
            }
            (a, b) => {
                let signed = a == Sign::Signed || b == Sign::Signed;
                Ok(signed)
            }
        }
    }

    fn literals(all: [&Expr; 2]) -> Result<(), String> {
        match all.iter().any(|e| matches!(e, Expr::Num(n) if *n >= TOP)) {
            true => Err("this number does not fit in i64".into()),
            false => Ok(()),
        }
    }

    pub(super) fn signed_sum(
        &self,
        sign: &str,
        a: Expr,
        b: Expr,
    ) -> Result<Result<Expr, (Expr, Expr)>, String> {
        if !self.both(&a, &b)? {
            return Ok(Err((a, b)));
        }
        Self::literals([&a, &b])?;
        let sums = matches!(sign, "+" | "-" | "*");
        if self.ghost && sums {
            let (x, y) = (Sum::of(&a), Sum::of(&b));
            let found = match (sign, x.known(), y.known()) {
                ("+", ..) => x.plus(y),
                ("-", ..) => x.plus(y.minus()),
                (_, _, Some(n)) => x.times(n)?,
                (_, Some(n), _) => y.times(n)?,
                _ => return Err("a contract multiplies signed values only by a constant, use 'wrapping_mul' for the low 64 bits".into()),
            };
            return Ok(Ok(found.close()?));
        }
        let op = match sign {
            "+" => Op::Join,
            "-" => Op::Take,
            "*" => Op::Grow,
            "/" => Op::Share,
            _ => Op::Rest,
        };
        let (a, b) = (Box::new(word(a)?), Box::new(word(b)?));
        Ok(Ok(Expr::Binary(op, a, b)))
    }

    pub(super) fn signed_bits(&self, op: Op, a: Expr, b: Expr) -> Result<Expr, String> {
        let shift = matches!(op, Op::Shl | Op::Shr);
        let signed = match shift {
            true if self.sign(&b) == Sign::Signed => {
                return Err("a shift distance is unsigned".into())
            }
            true => self.sign(&a) == Sign::Signed,
            false => self.both(&a, &b)?,
        };
        let (a, b) = (Box::new(word(a)?), Box::new(word(b)?));
        Ok(match (signed, op) {
            (true, Op::Shr) => Expr::Binary(Op::Slide, a, b),
            (true, op) => single(Op::Signed, Expr::Binary(op, a, b)),
            (false, op) => Expr::Binary(op, a, b),
        })
    }

    pub(super) fn balance(&mut self) -> Result<u64, String> {
        let found = self.expr(0)?;
        Ok((tally(&found)? as i64).cast_unsigned())
    }

    pub(super) fn negative(&self, x: Expr) -> Result<Expr, String> {
        if let Expr::Num(n) = x {
            return match n <= TOP {
                true => Ok(single(Op::Signed, Expr::Num(n.wrapping_neg()))),
                false => Err("this number does not fit in i64".into()),
            };
        }
        if self.sign(&x) != Sign::Signed {
            return Err("'-' needs a signed number, convert it with 'as i64'".into());
        }
        let found = self.signed_sum("-", Expr::Num(0), x)?;
        found.map_err(|_| "missing signed number".into())
    }

    pub(super) fn flipped(&self, x: Expr) -> Result<Expr, String> {
        let signed = self.sign(&x) == Sign::Signed;
        let found = single(Op::Not, word(x)?);
        Ok(match signed {
            true => single(Op::Signed, found),
            false => found,
        })
    }

    pub(super) fn method(&self, op: Op, a: Expr, b: Expr) -> Result<Expr, String> {
        let keeps = matches!(op, Op::Add | Op::Mul | Op::Minus);
        let signed = match op {
            Op::Leading | Op::Trailing | Op::Swap => self.sign(&a) == Sign::Signed,
            _ => self.both(&a, &b)?,
        };
        if signed && matches!(op, Op::Carry) {
            return Err("'add_high' needs unsigned numbers".into());
        }
        if signed {
            Self::literals([&a, &b])?;
        }
        let found = Expr::Binary(op, Box::new(word(a)?), Box::new(word(b)?));
        Ok(match signed && (keeps || op == Op::Swap) {
            true => single(Op::Signed, found),
            false => found,
        })
    }

    pub(super) fn contrast(&self, a: Expr, op: Cmp, b: Expr) -> Result<Condition, String> {
        if let Some(c) = self.alike(&a, op, &b)? {
            return Ok(c);
        }
        let plain = |e: &Expr| matches!(e, Expr::Record(..) | Expr::Slice(..) | Expr::Find(..));
        if plain(&a) || plain(&b) || !self.both(&a, &b)? {
            return Ok(Condition(a, op, b));
        }
        Self::literals([&a, &b])?;
        if exact(&a) || exact(&b) {
            let (a, b) = Sum::of(&a).plus(Sum::of(&b).minus()).sides()?;
            return Ok(Condition(a, op, b));
        }
        Ok(match op {
            Cmp::Eq | Cmp::Ne => Condition(a, op, b),
            _ => Condition(single(Op::Flip, a), op, single(Op::Flip, b)),
        })
    }

    pub(super) fn cast(&self, x: Expr, width: Width) -> Result<Expr, String> {
        let x = word(x)?;
        let signed = self.sign(&x) == Sign::Signed;
        Ok(match (width, signed) {
            (Width::Signed(Size::Double), true) if !self.ghost => x,
            (Width::Signed(Size::Double), _) => single(Op::Signed, x),
            (Width::Signed(size), _) => match &x {
                _ if !self.ghost && self.width(&x) == Some(width) => x,
                _ => sized(Op::Extend, x, size),
            },
            (_, true) => single(Op::Natural, x),
            _ => x,
        })
    }

    pub(super) fn received(&self, x: Expr, width: Width, free: bool) -> Result<Expr, String> {
        let sign = match x {
            Expr::Record(..) | Expr::Predicate(..) | Expr::Variant(..) | Expr::Slice(..) => {
                return match width {
                    Width::Signed(_) => Err("expected a signed number".into()),
                    _ => Ok(x),
                }
            }
            _ => self.sign(&x),
        };
        let Width::Signed(size) = width else {
            return match (sign, free, width.size()) {
                (Sign::Signed, true, Some(_)) => Ok(single(Op::Onto, word(x)?)),
                (Sign::Signed, ..) => {
                    Err("expected an unsigned number, convert this signed one with 'as'".into())
                }
                _ => Ok(x),
            };
        };
        let x = match sign {
            Sign::Signed => word(x)?,
            Sign::Any => {
                Self::literals([&x, &x])?;
                single(Op::Signed, x)
            }
            Sign::Natural if free => single(Op::Into, x),
            Sign::Natural => {
                return Err("expected a signed number, convert this one with 'as'".into())
            }
        };
        Ok(match size {
            Size::Double => x,
            _ if self.width(&x) == Some(width) => x,
            size => sized(Op::Fits, x, size),
        })
    }

    pub(super) fn shown(&self, x: &Expr) -> Width {
        match self.sign(x) {
            Sign::Signed => Width::Signed(Size::Double),
            _ => Width::Word,
        }
    }

    pub(super) fn known_sign(x: Expr, signed: bool) -> Expr {
        match signed {
            true => single(Op::Signed, x),
            false => x,
        }
    }

    pub(super) fn loaded(x: Expr, width: Width) -> Expr {
        match width {
            Width::Signed(Size::Double) => single(Op::Signed, x),
            Width::Signed(size) => sized(Op::Extend, x, size),
            _ => x,
        }
    }

    pub(super) fn place(&self, x: Expr) -> (Expr, Width) {
        match x {
            Expr::Binary(Op::Signed, a, _) if matches!(*a, Expr::At(..)) => {
                (*a, Width::Signed(Size::Double))
            }
            Expr::Binary(Op::Extend, a, bits) if matches!(*a, Expr::At(..)) => {
                let size = match *bits {
                    Expr::Num(8) => Size::Byte,
                    Expr::Num(16) => Size::Half,
                    Expr::Num(32) => Size::Word,
                    _ => Size::Double,
                };
                (*a, Width::Signed(size))
            }
            x => {
                let width = self.width(&x).unwrap_or(Width::Word);
                (x, width)
            }
        }
    }

    pub(super) fn packed(&self, value: Expr, width: Width) -> Result<Expr, String> {
        let value = self.received(value, width, false)?;
        Ok(match width {
            Width::Signed(size) if size != Size::Double => {
                let limit = Expr::Num(1 << (8 * size.bytes()));
                Expr::Binary(Op::Rem, Box::new(value), Box::new(limit))
            }
            _ => value,
        })
    }

    pub(super) fn ranged(&self, name: &str, width: Width) -> Vec<Condition> {
        let Width::Signed(size) = width else {
            return Vec::new();
        };
        if size == Size::Double {
            return Vec::new();
        }
        let half = 1 << (8 * size.bytes() - 1);
        let up = || single(Op::Flip, Expr::Name(name.into()));
        vec![
            Condition(up(), Cmp::Ge, Expr::Num(TOP - half)),
            Condition(up(), Cmp::Le, Expr::Num(TOP + half - 1)),
        ]
    }

    pub(super) fn wide(name: &str) -> Option<(Size, bool)> {
        Some(match name {
            "read_u16_le" | "write_u16_le" => (Size::Half, false),
            "read_u32_le" | "write_u32_le" => (Size::Word, false),
            "read_u64_le" | "write_u64_le" => (Size::Double, false),
            "read_i16_le" | "write_i16_le" => (Size::Half, true),
            "read_i32_le" | "write_i32_le" => (Size::Word, true),
            "read_i64_le" | "write_i64_le" => (Size::Double, true),
            _ => return None,
        })
    }

    pub(super) fn signed_part(name: String, index: Expr, size: Size, signed: bool) -> Expr {
        let own = Expr::At(name, Box::new(index), Part::Wide(size));
        match signed {
            true => Self::loaded(own, Width::Signed(size)),
            false => own,
        }
    }
}

impl Op {
    fn signed(self) -> bool {
        matches!(
            self,
            Self::Signed
                | Self::Exact
                | Self::Join
                | Self::Take
                | Self::Grow
                | Self::Share
                | Self::Rest
                | Self::Slide
                | Self::Extend
                | Self::Into
                | Self::Fits
        )
    }
}
