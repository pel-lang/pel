use super::{Claim, Condition, Expr, Parser};
use crate::model::{Access, Cmp, Part, Signature, Width};
use std::collections::BTreeMap;

struct Span {
    line: usize,
    start: Expr,
    stop: Option<Expr>,
}

fn entry(e: &Expr, signature: &Signature) -> bool {
    match e {
        Expr::Num(_) => true,
        Expr::Name(name) => signature.scalars.iter().any(|s| {
            s.name == *name
                && !s.shade()
                && matches!(
                    s.width,
                    Width::Word | Width::Long | Width::Half | Width::Byte
                )
        }),
        Expr::Length(name) => signature.buffer(name).is_some_and(|b| !b.ghost && !b.crew),
        Expr::Plus(a, b) | Expr::Minus(a, b) | Expr::Times(a, b) => {
            entry(a, signature) && entry(b, signature)
        }
        _ => false,
    }
}

fn bound(a: Expr, relation: Cmp, b: Expr) -> Claim {
    Claim {
        range: None,
        guards: Vec::new(),
        goal: Condition(a, relation, b),
    }
}

fn unchanged(name: &str, index: &str, lo: Expr, hi: Expr, except: Option<Expr>) -> Claim {
    let i = Expr::Name(index.into());
    let cell = Expr::At(name.into(), Box::new(i.clone()), Part::Element);
    Claim {
        range: Some((index.into(), lo, hi)),
        guards: except
            .into_iter()
            .map(|at| Condition(i.clone(), Cmp::Ne, at))
            .collect(),
        goal: Condition(cell.clone(), Cmp::Eq, Expr::Old(Box::new(cell))),
    }
}

fn frame(out: &mut Vec<(usize, Claim)>, name: &str, index: &str, spans: &[Span]) {
    let Some(last) = spans.last() else {
        return;
    };
    let length = Expr::Length(name.into());
    if spans.len() == 1 && last.stop.is_none() {
        let at = last.start.clone();
        out.push((last.line, bound(at.clone(), Cmp::Lt, length.clone())));
        let kept = unchanged(name, index, Expr::Num(0), length, Some(at));
        out.push((last.line, kept));
        return;
    }
    let mut gaps = Vec::new();
    let mut next = Expr::Num(0);
    for (k, span) in spans.iter().enumerate() {
        let start = span.start.clone();
        if k != 0 {
            out.push((span.line, bound(next.clone(), Cmp::Le, start.clone())));
        }
        gaps.push((span.line, unchanged(name, index, next, start.clone(), None)));
        next = match &span.stop {
            Some(end) => {
                out.push((span.line, bound(start, Cmp::Le, end.clone())));
                end.clone()
            }
            None => Expr::Plus(Box::new(start), Box::new(Expr::Num(1))),
        };
    }
    out.push((last.line, bound(next.clone(), Cmp::Le, length.clone())));
    out.extend(gaps);
    out.push((last.line, unchanged(name, index, next, length, None)));
}

impl Parser<'_> {
    pub(super) fn changes_at(&self, at: usize) -> bool {
        self.tokens.get(at).is_some_and(|t| t.1 == "changes")
            && self
                .tokens
                .get(at + 1)
                .is_some_and(|t| super::identifier(t.1))
    }

    fn endpoint(&mut self, signature: &Signature) -> Result<Expr, String> {
        let value = self.ghostly(|p| p.expr(0))?;
        if !entry(&value, signature) {
            return Err("a 'changes' index uses unsigned parameters, constants, slice lengths and +, - or *".into());
        }
        Ok(value)
    }

    pub(super) fn changes(&mut self, signature: &Signature) -> Result<Vec<(usize, Claim)>, String> {
        let mut out = Vec::new();
        if !self.eat("changes") {
            return Ok(out);
        }
        let mut areas = BTreeMap::<String, Vec<Span>>::new();
        loop {
            let (line, from) = (self.line(), self.pos);
            let name = self.place_name()?;
            let writable = signature.buffer(&name).is_some_and(|b| {
                b.access == Access::Write && !b.ghost && !b.crew && b.unit.record.is_none()
            });
            if !writable {
                return Err(format!(
                    "'changes' needs a mutable slice of numbers, found '{name}'"
                ));
            }
            self.expect("[")?;
            let start = self.endpoint(signature)?;
            let stop = if self.eat("..") {
                Some(self.endpoint(signature)?)
            } else {
                None
            };
            self.expect("]")?;
            self.clause("changes", from);
            areas
                .entry(name)
                .or_default()
                .push(Span { line, start, stop });
            if !self.another() {
                break;
            }
        }
        let mut index = String::from("i");
        while self.typed(&index).is_some() || self.constants.named(&index).is_some() {
            index.push('_');
        }
        for (name, spans) in areas {
            frame(&mut out, &name, &index, &spans);
        }
        Ok(out)
    }
}
