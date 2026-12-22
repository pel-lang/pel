use super::{Expr, Guard, Parser};
use crate::model::Width;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Slice,
    Scalar(Width),
}

#[derive(Clone, Debug)]
pub enum Body {
    Leaf(Expr),
    Let(String, Expr, Box<Self>),
    If(Guard, Box<Self>, Box<Self>),
}

#[derive(Clone, Debug)]
pub struct Spec {
    pub name: String,
    pub params: Vec<(String, Kind)>,
    pub result: Width,
    pub body: Body,
    pub line: usize,
}

impl Parser<'_> {
    pub(super) fn spec(&mut self) -> Result<Spec, String> {
        let line = self.line();
        self.expect("spec")?;
        self.expect("fn")?;
        let name = self.ident()?;
        if self.specs.iter().any(|s| s.name == name) {
            return Err(format!("duplicate specification function '{name}'"));
        }
        self.expect("(")?;
        let mut params = Vec::<(String, Kind)>::new();
        while !self.eat(")") {
            if !params.is_empty() {
                self.expect(",")?;
            }
            let param = self.ident()?;
            if params.iter().any(|(n, _)| *n == param) {
                return Err(format!("duplicate parameter '{param}'"));
            }
            self.expect(":")?;
            let kind = if self.eat("&") {
                for token in ["[", "u8", "]"] {
                    self.expect(token)?;
                }
                Kind::Slice
            } else {
                Kind::Scalar(self.scalar()?)
            };
            params.push((param, kind));
        }
        if params.len() > 12 {
            return Err("too many specification parameters".into());
        }
        self.expect("->")?;
        let result = self.scalar()?;
        self.specs.push(Spec {
            name,
            params,
            result,
            body: Body::Leaf(Expr::Num(0)),
            line,
        });
        let body = self.definition(result, 0)?;
        let mut spec = self.specs.pop().ok_or("missing specification")?;
        spec.body = body;
        Ok(spec)
    }

    fn definition(&mut self, result: Width, depth: usize) -> Result<Body, String> {
        if depth > 48 {
            return Err("too many nested blocks".into());
        }
        self.expect("{")?;
        let body = self.contents(result, depth)?;
        self.expect("}")?;
        Ok(body)
    }

    fn contents(&mut self, result: Width, depth: usize) -> Result<Body, String> {
        if self.eat("let") {
            let name = self.ident()?;
            self.expect("=")?;
            let value = self.expr(0)?;
            self.expect(";")?;
            let rest = self.contents(result, depth + 1)?;
            return Ok(Body::Let(name, value, Box::new(rest)));
        }
        if self.eat("if") {
            let guard = self.guard(0, 0)?;
            let yes = self.definition(result, depth + 1)?;
            self.expect("else")?;
            let no = if self.token() == "if" {
                self.contents(result, depth + 1)?
            } else {
                self.definition(result, depth + 1)?
            };
            return Ok(Body::If(guard, Box::new(yes), Box::new(no)));
        }
        let start = self.pos;
        let value = self.expr(0)?;
        if result == Width::Bool && (self.token() != "}" || matches!(value, Expr::Predicate(_))) {
            self.pos = start;
            let guard = self.guard(0, 0)?;
            let answer = |v| Box::new(Body::Leaf(Expr::Variant(Width::Bool, v)));
            return Ok(Body::If(guard, answer(1), answer(0)));
        }
        Ok(Body::Leaf(value))
    }

    pub(super) fn apply(&mut self, index: usize, depth: usize) -> Result<Expr, String> {
        self.expect("(")?;
        let count = self.specs[index].params.len();
        let mut args = Vec::new();
        while !self.eat(")") {
            if !args.is_empty() {
                self.expect(",")?;
            }
            args.push(self.expr(depth + 1)?);
        }
        if args.len() != count {
            return Err(format!(
                "'{}' takes {count} arguments, found {}",
                self.specs[index].name,
                args.len()
            ));
        }
        Ok(Expr::Spec(index, args))
    }

    pub(super) fn known(&self, name: &str) -> Option<usize> {
        self.specs.iter().position(|s| s.name == name)
    }
}

impl Expr {
    pub(crate) fn specified(&self) -> bool {
        match self {
            Self::Spec(..) | Self::Binary(..) => true,
            Self::Num(_) | Self::Variant(..) | Self::Name(_) | Self::Length(_) => false,
            Self::Predicate(c) => c.0.specified() || c.2.specified(),
            Self::At(_, a, _) | Self::Matches(_, a, _) | Self::Old(a) => a.specified(),
            Self::Find(a, b)
            | Self::Slice(_, a, b)
            | Self::Plus(a, b)
            | Self::Times(a, b)
            | Self::Minus(a, b) => a.specified() || b.specified(),
        }
    }
}

impl super::Condition {
    pub(crate) fn specified(&self) -> bool {
        self.0.specified() || self.2.specified()
    }
}

impl super::Claim {
    pub(crate) fn specified(&self) -> bool {
        self.goal.specified()
            || self.guards.iter().any(super::Condition::specified)
            || self
                .range
                .as_ref()
                .is_some_and(|(_, a, b)| a.specified() || b.specified())
    }
}
