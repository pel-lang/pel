use super::record::Shape;
use super::{
    Access, Claim, Cmp, Condition, Expr, Guard, Line, Parser, Signature, Stmt, Unit, Width,
};
use crate::model::Returned;

#[derive(Clone)]
pub(super) struct Loan {
    pub source: String,
    pub argument: usize,
    pub result: usize,
    pub slot: usize,
    pub unit: Unit,
    pub input: Access,
    pub access: Access,
}

pub(super) struct Lent {
    pub names: [(String, bool); 2],
    pub bind: Stmt,
    pub value: Expr,
}

fn index(n: usize) -> Expr {
    Expr::Name(format!("result.{n}"))
}

fn fact(a: Expr, op: Cmp, b: Expr) -> Claim {
    Claim {
        range: None,
        guards: Vec::new(),
        goal: Condition(a, op, b),
    }
}

impl Loan {
    pub(super) fn bounds(&self) -> [Claim; 2] {
        [
            fact(index(self.slot), Cmp::Le, index(self.slot + 1)),
            fact(
                index(self.slot + 1),
                Cmp::Le,
                Expr::Length(self.source.clone()),
            ),
        ]
    }
}

impl Parser<'_> {
    pub(super) fn borrowed(&self) -> Option<&Loan> {
        self.functions.last()?.loan.as_ref()
    }

    pub(super) fn returning_slice(
        &mut self,
        signature: &mut Signature,
        results: &[Shape],
    ) -> Result<Loan, String> {
        let from = self.pos;
        self.expect("&")?;
        let access = if self.eat("mut") {
            Access::Write
        } else {
            Access::Read
        };
        let unit = self.element()?;
        let compatible = |b: &crate::model::Buffer| {
            b.unit == unit && (b.access == Access::Write || access == Access::Read)
        };
        let source = if self.eat("from") {
            self.place_name()?
        } else {
            let mut possible = signature.real().filter(|b| compatible(b));
            let Some(one) = possible.next() else {
                return Err(
                    "a returned slice needs an input of the same type and sufficient access".into(),
                );
            };
            if possible.next().is_some() {
                return Err("name the source of the returned slice with 'from'".into());
            }
            one.name.clone()
        };
        let buffer = signature
            .real()
            .find(|b| b.name == source && compatible(b))
            .ok_or_else(|| format!("'{source}' cannot lend a slice of the returned type"))?;
        let input = buffer.access;
        let mut argument = 0;
        for (name, shape) in &self.types {
            if name == &source {
                break;
            }
            if !matches!(shape, Shape::Group(_)) {
                argument += self.parts(name, *shape).len().max(1);
            }
        }
        let slot = results.iter().map(|&s| self.parts("", s).len()).sum();
        signature.returned = Some(Returned {
            source: buffer.region,
            access,
            slot,
        });
        let part = from..self.pos;
        self.noted(|head| {
            head.results.push(part);
            head.given.push(super::head::kinds(vec![
                ("start".into(), Width::Word),
                ("end".into(), Width::Word),
            ]));
        });
        Ok(Loan {
            source,
            argument,
            result: results.len(),
            slot,
            unit,
            input,
            access,
        })
    }

    pub(super) fn returned_range(&mut self) -> Result<Option<Guard>, String> {
        if !self.ghost || self.token() != "result" {
            return Ok(None);
        }
        let Some(loan) = self.borrowed() else {
            return Ok(None);
        };
        let (result, slot) = (loan.result, loan.slot);
        let source = loan.source.clone();
        let (line, saved) = (self.line(), self.pos);
        self.pos += 1;
        let at = if self.answers.len() > 1 && self.eat(".") {
            self.number()? as usize
        } else {
            0
        };
        if !self.eat("is") {
            self.pos = saved;
            return Ok(None);
        }
        if at != result {
            return Err(format!("result.{at} is not the borrowed slice"));
        }
        let span = self.expr(0)?;
        let (base, lo, hi) = match span {
            Expr::Name(n) => (n.clone(), Expr::Num(0), Expr::Length(n)),
            Expr::Slice(n, lo, hi) => (n, *lo, *hi),
            _ => return Err(format!("expected a range of '{source}' after 'result is'")),
        };
        if base != source {
            return Err(format!("the result must borrow from '{source}'"));
        }
        let endpoint = |k, e| Box::new(Guard::Test(line, Condition(index(k), Cmp::Eq, e)));
        Ok(Some(Guard::And(endpoint(slot, lo), endpoint(slot + 1, hi))))
    }

    pub(super) fn borrowed_length(&mut self, slot: usize) -> Result<Expr, String> {
        self.expect(".")?;
        self.expect("len")?;
        self.expect("(")?;
        self.expect(")")?;
        Ok(Expr::Minus(
            Box::new(index(slot + 1)),
            Box::new(index(slot)),
        ))
    }

    pub(super) fn lend(
        &mut self,
        loan: &Loan,
        line: usize,
        args: &mut [Expr],
        out: &mut Vec<Line>,
    ) -> Result<Lent, String> {
        let parent = args.get_mut(loan.argument).ok_or("missing source slice")?;
        let base = match parent {
            Expr::Name(base) => base.clone(),
            Expr::Slice(..) => {
                let n = self.hidden();
                self.declare(&n, Shape::Slice(loan.unit))?;
                let value = std::mem::replace(parent, Expr::Name(n.clone()));
                self.searches.expand(
                    line,
                    Stmt::Let(n.clone(), value, loan.input == Access::Write, None),
                    out,
                )?;
                n
            }
            _ => return Err(format!("expected a slice for '{}'", loan.source)),
        };
        let (lo, hi) = (self.hidden(), self.hidden());
        let names = [(lo.clone(), false), (hi.clone(), false)];
        let view = Expr::Slice(base, Box::new(Expr::Name(lo)), Box::new(Expr::Name(hi)));
        let result = self.hidden();
        self.declare(&result, Shape::Slice(loan.unit))?;
        let bind = Stmt::Let(result.clone(), view, loan.access == Access::Write, None);
        let value = Expr::Slice(
            result.clone(),
            Box::new(Expr::Num(0)),
            Box::new(Expr::Length(result)),
        );
        Ok(Lent { names, bind, value })
    }
}
