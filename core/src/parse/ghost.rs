use super::history::found;
use super::record::Shape;
use super::{Claim, Expr, Function, Line, Parser, Stmt};
use crate::model::{Reason, Signature};
use std::collections::BTreeSet;

pub(super) const PLAIN: &str =
    "ghost parameters need a plain function: no io, inline, system, threads or declaration";

impl Parser<'_> {
    pub(super) fn shade(&mut self, signature: &mut Signature) -> Result<(), String> {
        let name = self.ident()?;
        self.expect(":")?;
        let shape = if self.eat("&") {
            if self.token() == "mut" {
                return Err(format!("the ghost '{name}' can only be read"));
            }
            let unit = self.element()?;
            signature.add_shade(name.clone(), unit);
            Shape::Slice(unit)
        } else {
            let shape = self.shape()?;
            for (part, width) in self.parts(&name, shape) {
                self.shades.push(part.clone());
                signature.add_dark(part, width);
            }
            shape
        };
        self.declare(&name, shape)?;
        self.shades.push(name);
        Ok(())
    }

    pub(super) fn lit(&self, name: &str) -> Result<(), String> {
        if !self.ghost && self.shades.iter().any(|s| s == name) {
            return Err(format!("'{name}' exists only in contracts"));
        }
        Ok(())
    }

    pub(super) fn promised(&self, ensures: &[(usize, Claim)]) -> Result<(), String> {
        let named = ensures.iter().flat_map(|(_, c)| c.names());
        let named = named.collect::<BTreeSet<_>>();
        let within = |s: &&String| {
            let inner = format!("{s}.");
            let part =
                |n: &String| n == *s || n.starts_with(&inner) || s.starts_with(&format!("{n}."));
            !named.iter().any(part)
        };
        match self.shades.iter().find(within) {
            Some(name) => Err(format!("no line of 'ensures' names the ghost '{name}'")),
            None => Ok(()),
        }
    }
}

struct Light {
    names: BTreeSet<String>,
    gone: Vec<(usize, Reason)>,
}

impl Light {
    fn free(&self, names: &BTreeSet<String>) -> bool {
        self.names.is_disjoint(names)
    }

    fn keep(&mut self, line: usize, claim: &Claim, why: Reason) -> bool {
        let free = self.free(&claim.names());
        if !free {
            self.gone.push((line, why));
        }
        free
    }

    fn claims(&mut self, claims: &mut Vec<(usize, Claim)>, why: Reason) {
        claims.retain(|(line, c)| self.keep(*line, c, why));
    }

    fn lines(&mut self, lines: &mut Vec<Line>) {
        lines.retain_mut(|Line(line, stmt)| match stmt {
            Stmt::Assert(goal) => {
                let claim = Claim {
                    range: None,
                    guards: Vec::new(),
                    goal: goal.clone(),
                };
                self.keep(*line, &claim, Reason::Assertion)
            }
            Stmt::State(claims) => {
                claims.retain(|c| self.keep(*line, c, Reason::Assertion));
                !claims.is_empty()
            }
            Stmt::Invariant(claims) => {
                self.claims(claims, Reason::Invariant);
                !claims.is_empty()
            }
            Stmt::Apply(_, args, range) => {
                let mut names = BTreeSet::new();
                let ends = range.iter().flat_map(|(_, lo, hi)| [lo, hi]);
                let all = args.iter().chain(ends);
                all.for_each(|e: &Expr| found(e, &mut names));
                self.free(&names)
            }
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => {
                self.lines(body);
                true
            }
            Stmt::If(_, a, b) => {
                self.lines(a);
                self.lines(b);
                true
            }
            _ => true,
        });
    }
}

impl Function {
    pub(crate) fn lit(&mut self) -> Vec<(usize, Reason)> {
        let own = &mut self.signature;
        let buffers = own.buffers.iter().filter(|b| b.shade()).map(|b| &b.name);
        let scalars = own.scalars.iter().filter(|s| s.shade()).map(|s| &s.name);
        let names = buffers.chain(scalars).cloned().collect::<BTreeSet<_>>();
        if names.is_empty() {
            return Vec::new();
        }
        let mut light = Light {
            names,
            gone: Vec::new(),
        };
        own.buffers.retain(|b| !b.shade());
        own.scalars.retain(|s| !s.shade());
        self.example.retain(|(_, c)| light.free(&c.names()));
        light.claims(&mut self.requires, Reason::Precondition);
        light.claims(&mut self.ensures, Reason::Postcondition);
        light.lines(&mut self.body);
        light.gone
    }
}
