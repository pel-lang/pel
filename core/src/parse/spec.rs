use super::{Claim, Expr, Guard, Parser};
use crate::model::{Size, Width};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Slice(Size),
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

type Range = (String, Expr, Expr);

#[derive(Clone, Debug)]
pub enum Step {
    Call(usize, Vec<Expr>, Option<Range>),
    If(Guard, Vec<Self>, Vec<Self>),
}

impl Step {
    pub fn calls(&self, index: usize) -> bool {
        match self {
            Self::Call(k, ..) => *k == index,
            Self::If(_, a, b) => a.iter().chain(b).any(|s| s.calls(index)),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Lemma {
    pub name: String,
    pub params: Vec<(String, Kind)>,
    pub requires: Vec<(usize, Claim)>,
    pub ensures: Vec<(usize, Claim)>,
    pub induction: Option<String>,
    pub steps: Vec<Step>,
    pub line: usize,
}

impl Parser<'_> {
    pub(super) fn lemma(&mut self) -> Result<Lemma, String> {
        let line = self.line();
        self.expect("lemma")?;
        let name = self.ident()?;
        if self.known(&name).is_some() || self.proved(&name).is_some() {
            return Err(format!("duplicate lemma '{name}'"));
        }
        let params = self.parameters()?;
        let requires = self.claims("requires")?;
        let ensures = self.claims("ensures")?;
        if ensures.is_empty() {
            return Err("a lemma needs an ensures clause".into());
        }
        self.expect("{")?;
        let mut induction = None;
        let mut steps = Vec::new();
        while !self.eat("}") {
            if self.eat("induction") {
                let name = self.ident()?;
                if !params
                    .iter()
                    .any(|(n, k)| *n == name && *k == Kind::Scalar(Width::Word))
                {
                    return Err("induction needs a usize parameter".into());
                }
                if induction.replace(name).is_some() {
                    return Err("expected at most one induction".into());
                }
                self.expect(";")?;
            } else {
                steps.push(self.reasoning(&name, params.len(), 0)?);
            }
        }
        if induction.is_none() && steps.iter().any(|s| s.calls(self.lemmas.len())) {
            return Err("a lemma that calls itself needs an induction".into());
        }
        Ok(Lemma {
            name,
            params,
            requires,
            ensures,
            induction,
            steps,
            line,
        })
    }

    fn reasoning(&mut self, name: &str, params: usize, depth: usize) -> Result<Step, String> {
        if depth > 32 {
            return Err("lemma body too deep".into());
        }
        if self.eat("if") {
            let guard = self.guard(0, 0)?;
            let yes = self.arm(name, params, depth)?;
            let no = if !self.eat("else") {
                Vec::new()
            } else if self.token() == "if" {
                vec![self.reasoning(name, params, depth + 1)?]
            } else {
                self.arm(name, params, depth)?
            };
            return Ok(Step::If(guard, yes, no));
        }
        let range = if self.eat("forall") {
            let range = self.range()?;
            self.expect(":")?;
            Some(range)
        } else {
            None
        };
        let found = self.ident()?;
        let own = (found == name).then_some(self.lemmas.len());
        let index = own
            .or_else(|| self.proved(&found))
            .ok_or_else(|| format!("unknown lemma '{found}'"))?;
        let count = self.lemmas.get(index).map_or(params, |l| l.params.len());
        let args = self.arguments(&found, count, 0)?;
        self.expect(";")?;
        Ok(Step::Call(index, args, range))
    }

    fn arm(&mut self, name: &str, params: usize, depth: usize) -> Result<Vec<Step>, String> {
        self.expect("{")?;
        let mut out = Vec::new();
        while !self.eat("}") {
            out.push(self.reasoning(name, params, depth + 1)?);
        }
        Ok(out)
    }

    pub(super) fn claims(&mut self, key: &str) -> Result<Vec<(usize, Claim)>, String> {
        let mut out = Vec::new();
        if self.eat(key) {
            loop {
                let line = self.line();
                out.extend(self.claim()?.into_iter().map(|c| (line, c)));
                if !self.eat(",") {
                    break;
                }
            }
        }
        Ok(out)
    }

    pub(super) fn proved(&self, name: &str) -> Option<usize> {
        self.lemmas.iter().position(|l| l.name == name)
    }

    fn parameters(&mut self) -> Result<Vec<(String, Kind)>, String> {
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
                Kind::Slice(self.element()?)
            } else {
                Kind::Scalar(self.scalar()?)
            };
            params.push((param, kind));
        }
        if params.len() > 12 {
            return Err("too many specification parameters".into());
        }
        Ok(params)
    }

    pub(super) fn arguments(
        &mut self,
        name: &str,
        count: usize,
        depth: usize,
    ) -> Result<Vec<Expr>, String> {
        self.expect("(")?;
        let mut args = Vec::new();
        while !self.eat(")") {
            if !args.is_empty() {
                self.expect(",")?;
            }
            args.push(self.expr(depth + 1)?);
        }
        if args.len() != count {
            return Err(format!(
                "'{name}' takes {count} arguments, found {}",
                args.len()
            ));
        }
        Ok(args)
    }

    pub(super) fn spec(&mut self) -> Result<Spec, String> {
        let line = self.line();
        self.expect("spec")?;
        self.expect("fn")?;
        let name = self.ident()?;
        if self.specs.iter().any(|s| s.name == name) {
            return Err(format!("duplicate specification function '{name}'"));
        }
        let params = self.parameters()?;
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
        let name = self.specs[index].name.clone();
        let count = self.specs[index].params.len();
        Ok(Expr::Spec(index, self.arguments(&name, count, depth)?))
    }

    pub(super) fn known(&self, name: &str) -> Option<usize> {
        self.specs.iter().position(|s| s.name == name)
    }
}

impl Expr {
    fn answers(&self) -> bool {
        match self {
            Self::Name(name) => name.starts_with("result"),
            Self::Num(_) | Self::Variant(..) | Self::Length(_) => false,
            Self::Spec(_, args) => args.iter().any(Self::answers),
            Self::Predicate(c) => c.0.answers() || c.2.answers(),
            Self::At(_, a, _) | Self::Matches(_, a, _) | Self::Old(a) => a.answers(),
            Self::Find(a, b)
            | Self::Slice(_, a, b)
            | Self::Plus(a, b)
            | Self::Times(a, b)
            | Self::Minus(a, b)
            | Self::Binary(_, a, b) => a.answers() || b.answers(),
        }
    }

    pub(crate) fn specified(&self) -> bool {
        match self {
            Self::Spec(..) | Self::Binary(..) => true,
            Self::Name(name) => name.starts_with("result."),
            Self::Num(_) | Self::Variant(..) | Self::Length(_) => false,
            Self::Predicate(c) => c.0.specified() || c.2.specified(),
            Self::Old(a) => a.specified() || a.answers(),
            Self::At(_, a, _) | Self::Matches(_, a, _) => a.specified(),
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
    pub(crate) fn plain(&self) -> Option<&super::Condition> {
        let flat = self.range.is_none() && self.guards.is_empty() && !self.specified();
        flat.then_some(&self.goal)
    }

    pub(crate) fn specified(&self) -> bool {
        self.goal.specified()
            || self.guards.iter().any(super::Condition::specified)
            || self
                .range
                .as_ref()
                .is_some_and(|(_, a, b)| a.specified() || b.specified())
    }
}
