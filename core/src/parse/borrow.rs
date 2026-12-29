use super::record::Shape;
use super::{
    group::Member, Access, Claim, Cmp, Condition, Expr, Guard, Line, Parser, Signature, Stmt, Unit,
};
use crate::model::Returned;

#[derive(Clone, PartialEq)]
pub(super) struct Loan {
    pub source: String,
    pub argument: usize,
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
    pub(super) fn borrowed(&self) -> &[Loan] {
        self.functions.last().map_or(&[], |form| &form.loans)
    }

    fn source_loan(
        &self,
        signature: &mut Signature,
        unit: Unit,
        access: Access,
        source: Option<String>,
        slot: usize,
    ) -> Result<Loan, String> {
        let compatible = |b: &crate::model::Buffer| {
            b.unit == unit && (b.access == Access::Write || access == Access::Read)
        };
        let source = if let Some(name) = source {
            name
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
        let argument = signature.argument_index(buffer.region);
        signature.returned.push(Returned {
            source: buffer.region,
            access,
            slot,
        });
        Ok(Loan {
            source,
            argument,
            slot,
            unit,
            input,
            access,
        })
    }

    pub(super) fn loan_result(
        &mut self,
        signature: &mut Signature,
        results: &[Shape],
        loans: &mut Vec<Loan>,
    ) -> Result<Shape, String> {
        let mut slot = results.iter().map(|&s| self.shape_layout(s).words).sum();
        if self.eat("&") {
            let access = if self.eat("mut") {
                Access::Write
            } else {
                Access::Read
            };
            let unit = self.element()?;
            let source = if self.eat("from") {
                Some(self.place_name()?)
            } else {
                None
            };
            loans.push(self.source_loan(signature, unit, access, source, slot)?);
            return Ok(Shape::Slice(unit));
        }
        let k = self
            .group(self.token())
            .ok_or("expected a borrowed struct")?;
        self.pos += 1;
        let fields = self.fields_of("", k);
        let mut sources = std::collections::BTreeMap::new();
        let mut common = None;
        if self.eat("from") {
            if self.eat("(") {
                loop {
                    let mut key = self.ident()?;
                    while self.eat(".") {
                        key.push('.');
                        key.push_str(&self.ident()?);
                    }
                    self.expect(":")?;
                    if sources.insert(key.clone(), self.place_name()?).is_some() {
                        return Err(format!("repeated source for '{key}'"));
                    }
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect(")")?;
            } else {
                common = Some(self.place_name()?);
            }
        }
        for Member { name, shape, write } in fields {
            if let Shape::Slice(unit) = shape {
                let source = sources
                    .remove(name.trim_start_matches('.'))
                    .or_else(|| common.clone());
                let access = if write { Access::Write } else { Access::Read };
                loans.push(self.source_loan(signature, unit, access, source, slot)?);
            }
            slot += self.shape_layout(shape).words;
        }
        if let Some(key) = sources.keys().next() {
            return Err(format!("'{key}' is not a returned slice field"));
        }
        Ok(Shape::Group(k))
    }

    pub(super) fn returned_range(&mut self) -> Result<Option<Guard>, String> {
        if !self.ghost || self.token() != "result" {
            return Ok(None);
        }
        if self.borrowed().is_empty() {
            return Ok(None);
        }
        let (line, saved) = (self.line(), self.pos);
        self.pos += 1;
        let (at, slot, _) = self.result_position()?;
        if !self.eat("is") {
            self.pos = saved;
            return Ok(None);
        }
        let Some(loan) = self.borrowed().iter().find(|loan| loan.slot == slot) else {
            return Err(format!("result.{at} is not the borrowed slice"));
        };
        let source = loan.source.clone();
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
