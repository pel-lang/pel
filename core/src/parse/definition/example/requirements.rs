use super::super::{Arithmetic, Condition, Expr, Guard, Part, Size, Word};
use super::graph::Frame;
use super::input::Cells;
use super::{Issue, LIMIT};

const UNKNOWN: Issue = Issue::Inconclusive("could not evaluate requires");

impl Frame<'_> {
    fn data(&self, name: &str) -> Result<(Size, &Cells), Issue> {
        self.slices
            .iter()
            .find(|(slice, _)| slice.name == name)
            .map(|(slice, data)| (slice.size, *data))
            .ok_or(UNKNOWN)
    }

    pub(super) fn natural(&self, expr: &Expr, fuel: &mut usize) -> Result<u128, Issue> {
        *fuel = fuel.checked_sub(1).ok_or(LIMIT)?;
        let n = match expr {
            Expr::Num(n) | Expr::Variant(_, n) => u128::from(*n),
            Expr::Name(name) => u128::from(
                self.words
                    .iter()
                    .find_map(|(w, &x)| match w {
                        Word::Name(n, _) if n == name => Some(x),
                        _ => None,
                    })
                    .ok_or(UNKNOWN)?,
            ),
            Expr::Length(name) => u128::from(self.data(name)?.1.len),
            Expr::At(name, index, part) => {
                let (size, data) = self.data(name)?;
                let wide = match (size, part) {
                    (_, Part::Element) => None,
                    (Size::Byte, Part::Wide(width)) if width.bytes() <= 8 => Some(*width),
                    _ => return Err(UNKNOWN),
                };
                let index = u64::try_from(self.natural(index, fuel)?).map_err(|_| UNKNOWN)?;
                u128::from(data.read(index, wide).ok_or(UNKNOWN)?)
            }
            Expr::Predicate(c) => u128::from(self.comparison(c, fuel)?),
            _ => {
                let (a, op, b) = Arithmetic::operands(expr).ok_or(UNKNOWN)?;
                op.natural(self.natural(a, fuel)?, self.natural(b, fuel)?)
                    .ok_or(UNKNOWN)?
            }
        };
        Ok(n)
    }

    fn comparison(
        &self,
        Condition(a, cmp, b): &Condition,
        fuel: &mut usize,
    ) -> Result<bool, Issue> {
        Ok(cmp.test(self.natural(a, fuel)?, self.natural(b, fuel)?))
    }

    fn guard(&self, guard: &Guard, fuel: &mut usize) -> Result<bool, Issue> {
        *fuel = fuel.checked_sub(1).ok_or(LIMIT)?;
        match guard {
            Guard::Test(_, condition) => self.comparison(condition, fuel),
            Guard::And(a, b) => Ok(self.guard(a, fuel)? && self.guard(b, fuel)?),
            Guard::Or(a, b) => Ok(self.guard(a, fuel)? || self.guard(b, fuel)?),
            Guard::Not(g) => Ok(!self.guard(g, fuel)?),
            Guard::Do(..) => Err(UNKNOWN),
        }
    }

    pub(super) fn requires(
        &self,
        guards: &[(usize, Guard)],
        fuel: &mut usize,
    ) -> Result<(), Issue> {
        for (line, guard) in guards {
            if !self.guard(guard, fuel)? {
                return Err(Issue::Outside(*line));
            }
        }
        Ok(())
    }
}
