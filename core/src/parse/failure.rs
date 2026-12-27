use super::record::{form, Form, Shape};
use super::{Condition, Expr, Guard, Line, Parser, Stmt};
use crate::model::{Cmp, Width};

impl Parser<'_> {
    pub(super) fn outcome(&mut self) -> Result<(Shape, bool), String> {
        if self.token() == "error"
            && self.enumeration("error").is_err()
            && self.record("error").is_none()
        {
            self.pos += 1;
            return Ok((Shape::Scalar(Width::Word), true));
        }
        Ok((self.shape()?, false))
    }

    pub(super) fn tried(
        &mut self,
        line: usize,
        out: &mut Vec<Line>,
    ) -> Result<Option<Vec<super::group::Output>>, String> {
        if self.behind() != Some("?") {
            return Ok(None);
        }
        let name = self.token().to_string();
        let fails = |f: &Form| f.fails;
        if !form(&self.functions, &name).is_some_and(fails) {
            return Err(format!(
                "'{name}' has no 'error' as its last result, so '?' cannot follow it"
            ));
        }
        if !self.failing {
            return Err(format!("'{name}(..)?' passes its error on, so this function needs 'error' as its last result"));
        }
        let (name, args) = self.call()?.ok_or("expected a function call")?;
        self.expect("?")?;
        let mut call = self.unpack_call(line, name, args, None, out)?;
        let error = call.values.pop().ok_or("expected an error")?.single()?;
        let test = Guard::Test(line, Condition(error.clone(), Cmp::Ne, Expr::Num(0)));
        let failure = self.failed_exit(self.cleanups.len(), line, error)?;
        self.searches
            .expand(line, Stmt::If(test, failure, Vec::new()), out)?;
        Ok(Some(call.bind(self, line, out)?))
    }

    pub(super) fn failure(&self, error: Expr) -> Result<Stmt, String> {
        let mut loans = self.borrowed().iter();
        let mut given = Vec::new();
        for &result in &self.answers {
            for shape in self.result_fields(result) {
                if matches!(shape, Shape::Slice(_)) {
                    let loan = loans.next().ok_or("missing source for empty result")?;
                    let zero = || Box::new(Expr::Num(0));
                    given.push(Expr::Slice(loan.source.clone(), zero(), zero()));
                    continue;
                }
                for (_, width) in self.parts("", shape) {
                    given.push(match width {
                        Width::Vector(_) => {
                            return Err(
                                "'?' cannot leave a function with a vector as a result".into()
                            )
                        }
                        Width::Bool | Width::Enum(_) => Expr::Variant(width, 0),
                        _ => Expr::Num(0),
                    });
                }
            }
        }
        given.pop().ok_or("missing error result")?;
        Ok(match given.is_empty() {
            true => Stmt::Return(error),
            false => {
                given.push(error);
                Stmt::Give(given)
            }
        })
    }
}
