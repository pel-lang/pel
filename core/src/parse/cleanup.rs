use super::{record, Cmp, Condition, Expr, Guard, Line, Parser, Shape, Stmt, Width};
use std::ops::Range;

#[derive(Clone, PartialEq)]
pub(super) struct Cleanup {
    line: usize,
    name: String,
    arguments: Vec<Expr>,
    propagate: bool,
}

impl Parser<'_> {
    pub(super) fn defer(&mut self, line: usize, out: &mut Vec<Line>) -> Result<(), String> {
        let (name, args) = self.call()?.ok_or("expected a call after 'defer'")?;
        let propagate = self.eat("?");
        self.expect(";")?;
        let form = record::form(&self.functions, &name)
            .ok_or_else(|| format!("expected a function after 'defer', found '{name}'"))?;
        if propagate && !form.fails {
            return Err(format!(
                "'{name}' has no 'error' as its last result, so '?' cannot follow it"
            ));
        }
        if propagate && !self.failing {
            return Err(format!(
                "deferring '{name}(..)?' needs 'error' as the last result of this function"
            ));
        }
        if !propagate && (form.fails || form.effects) {
            return Err(format!("'defer' cannot discard the result of '{name}'"));
        }
        if !form.loans.is_empty() {
            return Err(format!(
                "'defer' cannot receive a borrowed slice from '{name}'"
            ));
        }
        let mut slots = Vec::new();
        for (&shape, &write) in form.params.iter().zip(&form.access) {
            match shape {
                Shape::Slice(_) => slots.push((shape, write)),
                _ => {
                    for (_, width) in self.parts("", shape) {
                        slots.push((Shape::Scalar(width), false));
                    }
                }
            }
        }
        if slots.len() != args.len() {
            return Err(format!("cannot capture the arguments of '{name}'"));
        }
        self.flush(out);
        let mut arguments = Vec::new();
        for (i, (arg, (shape, write))) in args.into_iter().zip(slots).enumerate() {
            if self.protocols.get(&name).is_some_and(|p| p.captures(i)) {
                arguments.push(arg);
                continue;
            }
            if matches!(shape, Shape::Slice(_)) && matches!(arg, Expr::Name(_)) {
                arguments.push(arg);
                continue;
            }
            let width = match shape {
                Shape::Scalar(width) => Some(width),
                _ => None,
            };
            let local = self.hidden();
            self.declare(&local, shape)?;
            let stmt = Stmt::Let(local.clone(), arg, write, width);
            self.searches.expand(line, stmt, out)?;
            let signed = matches!(width, Some(Width::Signed(_)));
            arguments.push(Self::known_sign(Expr::Name(local), signed));
        }
        self.cleanups.push(Cleanup {
            line,
            name,
            arguments,
            propagate,
        });
        Ok(())
    }

    fn run_cleanups(
        &mut self,
        range: Range<usize>,
        out: &mut Vec<Line>,
    ) -> Result<Vec<(usize, Expr)>, String> {
        let mut errors = Vec::new();
        for at in range.rev() {
            let call = self.cleanups[at].clone();
            let mut results = self.called(call.line, call.name, call.arguments, out)?;
            if call.propagate {
                errors.push((
                    call.line,
                    results.pop().ok_or("expected an error")?.single()?,
                ));
            }
        }
        Ok(errors)
    }

    pub(super) fn failed_exit(
        &mut self,
        count: usize,
        line: usize,
        error: Expr,
    ) -> Result<Vec<Line>, String> {
        let mut failed = Vec::new();
        self.run_cleanups(0..count, &mut failed)?;
        failed.push(Line(line, self.failure(error)?));
        Ok(failed)
    }

    pub(super) fn unwind(
        &mut self,
        from: usize,
        primary: Option<&Expr>,
        out: &mut Vec<Line>,
    ) -> Result<(), String> {
        let errors = self.run_cleanups(from..self.cleanups.len(), out)?;
        if matches!(primary, Some(Expr::Num(n)) if *n != 0) {
            return Ok(());
        }
        for (line, error) in errors {
            let test = |x, op| Guard::Test(line, Condition(x, op, Expr::Num(0)));
            let mut guard = test(error.clone(), Cmp::Ne);
            if let Some(value) = primary {
                if !matches!(value, Expr::Num(0)) {
                    let success = test(value.clone(), Cmp::Eq);
                    guard = Guard::And(Box::new(success), Box::new(guard));
                }
            }
            let failed = self.failed_exit(from, line, error)?;
            out.push(Line(line, Stmt::If(guard, failed, Vec::new())));
        }
        Ok(())
    }

    fn outgoing(
        &mut self,
        line: usize,
        at: usize,
        value: Expr,
        out: &mut Vec<Line>,
    ) -> Result<Expr, String> {
        match value {
            Expr::Name(ref name)
                if !self.protocols.is_empty() && name.contains('.') && self.scalar_result(at) =>
            {
                let held = self.hidden();
                out.push(Line(line, Stmt::Let(held.clone(), value, false, None)));
                Ok(Expr::Name(held))
            }
            Expr::Slice(name, lo, hi) => {
                let lo = self.settled(line, *lo, out)?;
                let hi = self.settled(line, *hi, out)?;
                Ok(Expr::Slice(name, Box::new(lo), Box::new(hi)))
            }
            value => self.settled(line, value, out),
        }
    }

    pub(super) fn leave(
        &mut self,
        line: usize,
        stmt: Stmt,
        out: &mut Vec<Line>,
    ) -> Result<(), String> {
        if self.cleanups.is_empty() {
            return self.searches.expand(line, stmt, out);
        }
        let exit = match stmt {
            Stmt::Continue | Stmt::Break => {
                self.unwind(self.turn, None, out)?;
                return self.searches.expand(line, stmt, out);
            }
            Stmt::Return(x) => Stmt::Return(self.outgoing(line, 0, x, out)?),
            Stmt::Give(all) => {
                let saved = all
                    .into_iter()
                    .enumerate()
                    .map(|(at, x)| self.outgoing(line, at, x, out));
                Stmt::Give(saved.collect::<Result<_, _>>()?)
            }
            Stmt::Call(name, args) => {
                let values = self.called(line, name, args, out)?;
                let mut values = self.spread(
                    values
                        .into_iter()
                        .flat_map(super::group::Output::fields)
                        .collect(),
                );
                match values.len() {
                    1 => Stmt::Return(values.remove(0)),
                    _ => Stmt::Give(values),
                }
            }
            _ => return self.searches.expand(line, stmt, out),
        };
        let primary = match &exit {
            Stmt::Return(value) => Some(value),
            Stmt::Give(values) => values.last(),
            _ => None,
        };
        self.unwind(0, primary, out)?;
        self.searches.expand(line, exit, out)
    }
}
