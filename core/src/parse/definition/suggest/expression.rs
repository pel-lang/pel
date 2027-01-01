use super::super::path::Infix;
use super::{Arithmetic, Scalar, Size, LARGE};
use crate::model::{Cmp, LONGEST};
use std::rc::Rc;

const MAX: u128 = u64::MAX as u128;
const UNAVAILABLE: &str = "a check needs a value that cannot be expressed on the entry inputs";

#[derive(Clone)]
pub(super) struct Expr(Rc<Node>);

struct Node {
    text: String,
    most: Option<u128>,
    shape: Shape,
}

enum Shape {
    Number(u128),
    Truth,
    Atom,
    Read,
    Length,
    Math(Arithmetic, Expr, Expr),
    Predicate(Condition),
    Hidden,
}

#[derive(Clone)]
pub(super) struct Condition(pub Expr, pub Cmp, pub Expr);

impl Expr {
    fn new(text: String, most: Option<u128>, shape: Shape) -> Self {
        Self(Rc::new(Node { text, most, shape }))
    }

    pub(super) fn hidden() -> Self {
        Self::new(String::new(), None, Shape::Hidden)
    }

    pub(super) fn number(n: u128) -> Self {
        Self::new(n.to_string(), Some(n), Shape::Number(n))
    }

    pub(super) fn truth(value: bool) -> Self {
        Self::new(value.to_string(), Some(1), Shape::Truth)
    }

    pub(super) fn entry(name: String, kind: Scalar) -> Self {
        Self::new(name, Some(kind.most().into()), Shape::Atom)
    }

    pub(super) fn length(name: &str) -> Self {
        Self::new(
            format!("{name}.len()"),
            Some((LONGEST - 1).into()),
            Shape::Length,
        )
    }

    pub(super) fn read(name: &str, size: Size, index: Self, wide: Option<Size>) -> Self {
        if index.0.text.is_empty() {
            return Self::hidden();
        }
        let at = index.text();
        let text = match wide {
            Some(width) => format!("{name}.read_u{}_le({at})", width.bytes() * 8),
            None => format!("{name}[{at}]"),
        };
        if text.len() > 512 {
            return Self::hidden();
        }
        Self::new(text, Some(wide.unwrap_or(size).limit() - 1), Shape::Read)
    }

    pub(super) fn predicate(test: Condition) -> Self {
        match test.text() {
            Ok(text) => Self::new(format!("({text})"), Some(1), Shape::Predicate(test)),
            Err(_) => Self::hidden(),
        }
    }

    fn constant(&self) -> Option<u128> {
        if let Shape::Number(n) = self.0.shape {
            Some(n)
        } else {
            None
        }
    }

    pub(super) fn text(&self) -> &str {
        let s = &self.0.text;
        if matches!(self.0.shape, Shape::Math(..)) {
            &s[1..s.len() - 1]
        } else {
            s
        }
    }

    fn offset(&self) -> (&str, u128) {
        match &self.0.shape {
            Shape::Number(n) => ("", *n),
            Shape::Math(Arithmetic::Add, x, y) if y.constant().is_some() => {
                (x.text(), y.constant().unwrap())
            }
            _ => (self.text(), 0),
        }
    }

    pub(super) fn independent(&self) -> bool {
        match &self.0.shape {
            Shape::Number(_) | Shape::Truth | Shape::Length | Shape::Atom => true,
            Shape::Math(_, x, y) => x.independent() && y.independent(),
            Shape::Hidden | Shape::Predicate(_) | Shape::Read => false,
        }
    }

    fn includes(&self, x: &Self) -> bool {
        if self.0.text == x.0.text {
            return true;
        }
        match &self.0.shape {
            Shape::Math(Arithmetic::Add, a, b) => a.includes(x) || b.includes(x),
            Shape::Math(Arithmetic::Mul, a, b) if matches!(b.constant(), Some(1..)) => {
                a.includes(x)
            }
            _ => false,
        }
    }

    fn ceiling(&self, bound: &Self, cap: u128) -> Option<u128> {
        if self.0.text == bound.0.text {
            return Some(cap);
        }
        match &self.0.shape {
            Shape::Math(op @ (Arithmetic::Add | Arithmetic::Mul), x, y) => {
                op.natural(x.ceiling(bound, cap)?, y.ceiling(bound, cap)?)
            }
            _ => self.0.most,
        }
    }

    pub(super) fn math(mut x: Self, op: Arithmetic, mut y: Self) -> Self {
        use Arithmetic::*;
        if x.0.text.is_empty() || y.0.text.is_empty() {
            return Self::hidden();
        }
        if let (Some(a), Some(b)) = (x.constant(), y.constant()) {
            if let Some(value) = op.natural(a, b) {
                if value <= MAX {
                    return Self::number(value);
                }
            }
        }
        if matches!(op, Add | Mul) && x.constant().is_some() {
            std::mem::swap(&mut x, &mut y);
        }
        match (op, y.constant()) {
            (Add | Sub, Some(0)) | (Mul | Div, Some(1)) => return x,
            (Mul, Some(0)) => return Self::number(0),
            (Add, Some(delta)) => {
                if let Shape::Math(Add, base, tail) = &x.0.shape {
                    if let Some(n) = tail
                        .constant()
                        .and_then(|n| n.checked_add(delta))
                        .filter(|&n| n <= MAX)
                    {
                        y = Self::number(n);
                        x = base.clone();
                    }
                }
            }
            _ => (),
        }
        let most = match op {
            Add | Mul => x.0.most.zip(y.0.most).and_then(|(a, b)| op.natural(a, b)),
            Div | Shr if y.constant().is_some() => {
                x.0.most.and_then(|a| op.natural(a, y.constant()?))
            }
            Sub | Div | Shr => x.0.most,
            Rem => y.0.most.map(|n| n.saturating_sub(1)),
            And => x.0.most.into_iter().chain(y.0.most).chain([MAX]).min(),
            _ => Some(MAX),
        };
        let a = &x.0.text;
        let b = &y.0.text;
        let expression = Infix(a, op, b).to_string();
        if expression.len() > 512 {
            return Self::hidden();
        }
        Self::new(format!("({expression})"), most, Shape::Math(op, x, y))
    }
}

impl Condition {
    pub(super) fn new(a: Expr, cmp: Cmp, b: Expr) -> Self {
        if matches!(cmp, Cmp::Eq | Cmp::Ne) {
            for (left, right) in [(&a, &b), (&b, &a)] {
                if let (Shape::Predicate(test), Shape::Truth) = (&left.0.shape, &right.0.shape) {
                    return if (right.text() == "true") == (cmp == Cmp::Eq) {
                        test.clone()
                    } else {
                        test.inverse()
                    };
                }
            }
        }
        Self(a, cmp, b)
    }

    pub(super) fn inverse(&self) -> Self {
        Self(self.0.clone(), self.1.invert(), self.2.clone())
    }

    pub(super) fn text(&self) -> Result<String, String> {
        let Self(a, c, b) = self;
        if a.0.text.is_empty() || b.0.text.is_empty() {
            return Err(UNAVAILABLE.into());
        }
        let value = format!(
            "{} {} {}",
            a.text(),
            super::super::path::comparison(*c),
            b.text()
        );
        if value.len() > 768 {
            return Err(LARGE.into());
        }
        Ok(value)
    }

    pub(super) fn known(&self) -> Option<bool> {
        let Self(a, c, b) = self;
        if !a.0.text.is_empty() && a.0.text == b.0.text {
            return Some(c.test(0, 0));
        }
        if let (Shape::Truth, Shape::Truth) = (&a.0.shape, &b.0.shape) {
            return Some(c.test(a.text(), b.text()));
        }
        let range = |e: &Expr| (e.constant().unwrap_or(0), e.0.most.unwrap_or(u128::MAX));
        let ((l, h), (r, k)) = (range(a), range(b));
        if h < r || k < l || l == h && r == k {
            return Some(c.test(l, r));
        }
        match c {
            Cmp::Le | Cmp::Gt if h <= r => Some(*c == Cmp::Le),
            Cmp::Ge | Cmp::Lt if k <= l => Some(*c == Cmp::Ge),
            _ => None,
        }
    }

    pub(super) fn simplified(self) -> Self {
        let Self(mut a, mut c, mut b) = self;
        if c == Cmp::Gt && matches!(a.0.shape, Shape::Length) {
            std::mem::swap(&mut a, &mut b);
            c = Cmp::Lt;
        }
        if c == Cmp::Ge {
            if let (Shape::Math(Arithmetic::Sub, len, at), Some(1..)) = (&a.0.shape, b.constant()) {
                if matches!(len.0.shape, Shape::Length) {
                    return Self(
                        Expr::math(at.clone(), Arithmetic::Add, b),
                        Cmp::Le,
                        len.clone(),
                    );
                }
            }
            if matches!(a.0.shape, Shape::Length) {
                std::mem::swap(&mut a, &mut b);
                c = Cmp::Le;
            }
        }
        if c == Cmp::Lt
            && matches!(b.0.shape, Shape::Length)
            && a.constant().is_some_and(|n| n < MAX)
        {
            a = Expr::number(a.constant().unwrap() + 1);
            c = Cmp::Le;
        }
        Self(a, c, b)
    }

    pub(super) fn prior(guard: &[super::super::Guard]) -> Option<Self> {
        use super::super::{Condition as Comparison, Expr as Source, Guard};
        let [Guard::Test(_, Comparison(a, c, b))] = guard else {
            return None;
        };
        let convert = |x: &Source| match x {
            Source::Name(name) => Some(Expr::entry(name.clone(), Scalar::Word)),
            Source::Length(name) => Some(Expr::length(name)),
            Source::Num(v) => Some(Expr::number((*v).into())),
            _ => None,
        };
        Some(Self(convert(a)?, *c, convert(b)?).simplified())
    }

    pub(super) fn covers(&self, other: &Self) -> bool {
        let Self(a, c, b) = self;
        let Self(x, k, y) = other;
        if !matches!(c, Cmp::Lt | Cmp::Le) || !matches!(k, Cmp::Lt | Cmp::Le) {
            return false;
        }
        let ((s, t), (u, v)) = (a.offset(), x.offset());
        let right =
            b.text() == y.text() || matches!(b.0.shape, Shape::Length) && y.constant() == Some(MAX);
        right
            && (s == u && t + u128::from(*c == Cmp::Lt) >= v + u128::from(*k == Cmp::Lt)
                || (*k == Cmp::Le || *c == Cmp::Lt) && a.independent() && a.includes(x))
    }

    pub(super) fn implies(&self, other: &Self) -> bool {
        let Self(a, c, b) = self;
        let Self(x, k, y) = other;
        if [a, b, x, y].iter().any(|e| e.0.text.is_empty()) {
            return false;
        }
        if a.text() == x.text() && c == k && b.text() == y.text()
            || a.text() == y.text() && c.reverse() == *k && b.text() == x.text()
            || self.covers(other)
        {
            return true;
        }
        if !matches!(k, Cmp::Le | Cmp::Lt) {
            return false;
        }
        let (left, right, strict) = match c {
            Cmp::Lt | Cmp::Le | Cmp::Eq => (a, b, *c == Cmp::Lt),
            Cmp::Gt | Cmp::Ge => (b, a, *c == Cmp::Gt),
            Cmp::Ne => return false,
        };
        if right.text() == y.text() {
            if let Some((at, n)) = left.constant().zip(x.constant()) {
                return n + u128::from(*k == Cmp::Lt) <= at + u128::from(strict);
            }
        }
        let Some(limit) = right.0.most.zip(y.constant()) else {
            return false;
        };
        let cap = limit.0.saturating_sub(u128::from(strict));
        x.ceiling(left, cap)
            .is_some_and(|bound| k.test(bound, limit.1))
    }
}
