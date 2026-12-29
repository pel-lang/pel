use super::super::super::{Arithmetic, Condition, Expr, Guard, Input, Op, Part, Word};
use super::super::{Frame, Issue, LIMIT, UNKNOWN};
use super::search::{Priority, Source, Trace};
use crate::model::Cmp;

impl Trace<'_> {
    fn natural(&mut self, frame: &Frame, e: &Expr) -> Result<usize, Issue> {
        let from = match e {
            Expr::Name(name) => {
                let slot = self
                    .model
                    .params
                    .iter()
                    .position(|p| matches!(p,Input::Scalar(Word::Name(n,_)) if n==name))
                    .ok_or(UNKNOWN)?;
                Source::Word(slot)
            }
            Expr::Length(name) | Expr::At(name, ..) => {
                let (s, data) = frame
                    .slices
                    .iter()
                    .find(|(s, _)| s.name == *name)
                    .ok_or(UNKNOWN)?;
                let slot = self.slot(frame, s)?;
                if let Expr::At(_, i, part) = e {
                    let index = self.natural(frame, i)?;
                    let pos = u64::try_from(self.nodes[index].value).map_err(|_| UNKNOWN)?;
                    let wide = match part {
                        Part::Element => None,
                        Part::Wide(size) if size.bytes() <= 8 => Some(*size),
                        _ => return Err(UNKNOWN),
                    };
                    let end = u128::from(pos) + u128::from(wide.map_or(1, |size| size.bytes()));
                    if end > u128::from(data.len) {
                        let len = self.node(data.len, Source::Length(slot));
                        self.wish(len, end, Priority::Repair, 0);
                        return Err(UNKNOWN);
                    }
                    Source::Cell(slot, pos, wide)
                } else {
                    Source::Length(slot)
                }
            }
            Expr::Plus(a, b) | Expr::Minus(a, b) | Expr::Times(a, b) | Expr::Binary(_, a, b) => {
                use Arithmetic::*;
                let op = match e {
                    Expr::Plus(..) => Add,
                    Expr::Minus(..) => Sub,
                    Expr::Times(..) => Mul,
                    Expr::Binary(Op::Div, ..) => Div,
                    Expr::Binary(Op::Rem, ..) => Rem,
                    Expr::Binary(Op::And, ..) => And,
                    Expr::Binary(Op::Or, ..) => Or,
                    Expr::Binary(Op::Xor, ..) => Xor,
                    Expr::Binary(Op::Shl, ..) => Shl,
                    Expr::Binary(Op::Shr, ..) => Shr,
                    _ => {
                        let value = frame.natural(e, &mut self.fuel)?;
                        return Ok(self.node(value, Source::Fixed));
                    }
                };
                Source::Math(self.natural(frame, a)?, op, self.natural(frame, b)?)
            }
            Expr::Predicate(c) => {
                Source::Predicate(self.natural(frame, &c.0)?, c.1, self.natural(frame, &c.2)?)
            }
            _ => Source::Fixed,
        };
        let value = frame.natural(e, &mut self.fuel)?;
        Ok(self.node(value, from))
    }

    fn guard(
        &mut self,
        frame: &Frame,
        guard: &Guard,
        tests: &mut Vec<(usize, Cmp, usize)>,
    ) -> Result<bool, Issue> {
        self.fuel = self.fuel.checked_sub(1).ok_or(LIMIT)?;
        match guard {
            Guard::Test(_, Condition(x, cmp, y)) => {
                let a = self.natural(frame, x)?;
                let b = self.natural(frame, y)?;
                let yes = cmp.test(self.nodes[a].value, self.nodes[b].value);
                tests.push((a, if yes { cmp.invert() } else { *cmp }, b));
                Ok(yes)
            }
            Guard::And(a, b) => Ok(self.guard(frame, a, tests)? && self.guard(frame, b, tests)?),
            Guard::Or(a, b) => Ok(self.guard(frame, a, tests)? || self.guard(frame, b, tests)?),
            Guard::Not(a) => Ok(!self.guard(frame, a, tests)?),
            Guard::Do(..) => Err(UNKNOWN),
        }
    }

    pub fn entry(&mut self, frame: &Frame, guards: &[(usize, Guard)]) -> Result<(), Issue> {
        let mut tests = vec![];
        for (_, guard) in guards {
            tests.clear();
            if !self.guard(frame, guard, &mut tests)? {
                for (a, cmp, b) in tests {
                    self.satisfy(a, cmp, b, Priority::Repair, 0);
                }
                break;
            }
        }
        Ok(())
    }
}
