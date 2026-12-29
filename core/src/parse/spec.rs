use super::history::past;
use super::record::{self, Form, Shape};
use super::{Claim, Condition, Expr, Guard, Parser};
use crate::model::{address, Access, Beside, Buffer, Cmp, Signature, Unit, Width};
use std::sync::Arc;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Slice(Unit),
    Scalar(Width),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    Leaf(Expr),
    Fields(Vec<Self>),
    Let(String, Expr, Box<Self>),
    If(Guard, Box<Self>, Box<Self>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub name: String,
    pub params: Vec<(String, Kind)>,
    pub result: Width,
    pub fields: Vec<(String, Width)>,
    pub body: Body,
    pub rules: Vec<Arc<Lemma>>,
    pub fine: bool,
    pub(crate) texts: Option<Arc<[u8]>>,
    pub line: usize,
}

impl Spec {
    pub fn field(&self, args: &[Expr]) -> Option<&(String, Width)> {
        match args.last() {
            Some(Expr::Num(k)) => self.fields.get(usize::try_from(*k).ok()?),
            _ => None,
        }
    }

    pub fn gives(&self, args: &[Expr]) -> Width {
        self.field(args).map_or(self.result, |f| f.1)
    }
}

type Range = (String, Expr, Expr);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Call(usize, Vec<Expr>, Option<Range>),
    If(Guard, Vec<Self>, Vec<Self>),
    State(usize, Vec<Claim>),
}

type Names = Vec<(String, Kind)>;

impl Step {
    pub fn calls(&self, index: usize) -> bool {
        match self {
            Self::Call(k, ..) => *k == index,
            Self::If(_, a, b) => a.iter().chain(b).any(|s| s.calls(index)),
            Self::State(..) => false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lemma {
    pub name: String,
    pub params: Vec<(String, Kind)>,
    pub requires: Vec<(usize, Claim)>,
    pub ensures: Vec<(usize, Claim)>,
    pub induction: Option<String>,
    pub steps: Vec<Step>,
    pub rule: Option<(usize, usize)>,
    pub keeps: Option<(usize, usize)>,
    pub joins: Option<usize>,
    pub line: usize,
}

impl Body {
    fn part(&self, at: usize) -> Self {
        match self {
            Self::Fields(all) => all[at].clone(),
            Self::Leaf(_) => self.clone(),
            Self::Let(name, e, rest) => Self::Let(name.clone(), e.clone(), rest.part(at).into()),
            Self::If(guard, yes, no) => {
                Self::If(guard.clone(), yes.part(at).into(), no.part(at).into())
            }
        }
    }
}

fn current(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Num(_) | Expr::Variant(..) | Expr::Length(_) | Expr::Old(_) => false,
        Expr::Name(own) => own == name,
        Expr::Predicate(c) => current(&c.0, name) || current(&c.2, name),
        Expr::At(own, x, _) | Expr::Matches(own, x, _) => own == name || current(x, name),
        Expr::Spec(_, all) | Expr::Record(_, all) | Expr::Lane(_, all) => {
            all.iter().any(|x| current(x, name))
        }
        Expr::Slice(own, a, b) => own == name || current(a, name) || current(b, name),
        Expr::Find(a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => current(a, name) || current(b, name),
    }
}

fn within(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Num(_) | Expr::Variant(..) | Expr::Length(_) | Expr::Name(_) => Vec::new(),
        Expr::Old(x) | Expr::At(_, x, _) | Expr::Matches(_, x, _) => vec![x],
        Expr::Predicate(c) => vec![&c.0, &c.2],
        Expr::Spec(_, list) | Expr::Record(_, list) | Expr::Lane(_, list) => list.iter().collect(),
        Expr::Slice(_, a, b)
        | Expr::Find(a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => vec![a, b],
    }
}

fn places<'a>(signature: &'a Signature, e: &Expr, out: &mut Vec<&'a str>) {
    if let Expr::Name(own) = e {
        let found = |b: &&Buffer| address(&b.name) == *own;
        out.extend(signature.placed().find(found).map(|b| &*b.name));
    }
    for part in within(e) {
        places(signature, part, out);
    }
}

fn ordered(signature: &Signature, c: &Condition) -> Result<(), String> {
    let mut all = Vec::new();
    places(signature, &c.0, &mut all);
    places(signature, &c.2, &mut all);
    all.sort_unstable();
    all.dedup();
    if let ([a, b, ..], false) = (&all[..], matches!(c.1, Cmp::Eq | Cmp::Ne)) {
        return Err(format!("C does not say which of two different places comes first, so 'address({a})' and 'address({b})' can only be equal or not"));
    }
    let mut rest = vec![&c.0, &c.2];
    while let Some(e) = rest.pop() {
        match e {
            Expr::Predicate(own) => ordered(signature, own)?,
            _ => rest.extend(within(e)),
        }
    }
    Ok(())
}

pub(super) fn placed(signature: &Signature, ensures: &[(usize, Claim)]) -> Result<(), String> {
    for (_, claim) in ensures {
        for c in claim.guards.iter().chain([&claim.goal]) {
            ordered(signature, c)?;
        }
    }
    Ok(())
}

pub(super) fn settled(signature: &Signature, ensures: &[(usize, Claim)]) -> Result<(), String> {
    for (_, g) in &signature.twins {
        let name = signature.buffers.iter().find(|b| b.region.0 == *g);
        let name = name.map_or("", |b| &b.name);
        for (_, claim) in ensures {
            let range = claim.range.iter().flat_map(|(_, a, b)| [a, b]);
            let tests = claim.guards.iter().chain([&claim.goal]);
            let mut all = range.chain(tests.flat_map(|c| [&c.0, &c.2]));
            if all.any(|x| current(x, name)) {
                return Err(format!("'{name}' may be the same memory as a slice that is written: say which value is meant, and write old(..) around '{name}' in 'ensures'"));
            }
        }
    }
    Ok(())
}

impl Parser<'_> {
    pub(super) fn lemma(&mut self) -> Result<Lemma, String> {
        self.ghostly(Self::proposition)
    }

    fn proposition(&mut self) -> Result<Lemma, String> {
        let line = self.line();
        self.expect("lemma")?;
        let name = self.ident()?;
        self.user_definition(&name)?;
        if self.known(&name).is_some() || self.proved(&name).is_some() {
            return Err(format!("duplicate lemma '{name}'"));
        }
        let (params, shapes) = self.parameters()?;
        self.ghosts.push(Form {
            name: name.clone(),
            params: shapes,
            groups: Vec::new(),
            results: Vec::new(),
            tables: Vec::new(),
            writes: false,
            effects: false,
            outside: false,
            fails: false,
            crew: None,
            loans: Vec::new(),
            access: Vec::new(),
        });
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
                self.reasoning(&name, 0, &mut steps)?;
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
            rule: None,
            keeps: None,
            joins: None,
            line,
        })
    }

    fn reasoning(&mut self, name: &str, depth: usize, out: &mut Vec<Step>) -> Result<(), String> {
        if depth > 32 {
            return Err("lemma body too deep".into());
        }
        if self.eat("if") {
            let guard = self.guard(0, 0)?;
            let yes = self.arm(name, depth)?;
            let mut no = Vec::new();
            if self.eat("else") {
                match self.token() {
                    "if" => self.reasoning(name, depth + 1, &mut no)?,
                    _ => no = self.arm(name, depth)?,
                }
            }
            out.push(Step::If(guard, yes, no));
            return Ok(());
        }
        let range = if self.eat("forall") {
            let range = self.range()?;
            self.expect(":")?;
            Some(range)
        } else {
            None
        };
        if self.token() == "assert" {
            if range.is_some() {
                return Err("write 'assert forall j in a..b: ..', with 'assert' first".into());
            }
            self.pos += 1;
            loop {
                let line = self.line();
                out.push(Step::State(line, self.claim()?));
                if !self.another() {
                    break;
                }
            }
            return self.expect(";");
        }
        let found = self.ident()?;
        let own = (found == name).then_some(self.lemmas.len());
        let index = own
            .or_else(|| self.proved(&found))
            .ok_or_else(|| format!("unknown lemma '{found}'"))?;
        let args = self.arguments(&found, 0)?;
        out.push(Step::Call(index, args, range));
        self.expect(";")
    }

    fn arm(&mut self, name: &str, depth: usize) -> Result<Vec<Step>, String> {
        self.expect("{")?;
        let mut out = Vec::new();
        while !self.eat("}") {
            self.reasoning(name, depth + 1, &mut out)?;
        }
        Ok(out)
    }

    pub(super) fn claims(&mut self, key: &str) -> Result<Vec<(usize, Claim)>, String> {
        let mut out = Vec::new();
        if self.eat(key) {
            loop {
                let (line, from) = (self.line(), self.pos);
                out.extend(self.claim()?.into_iter().map(|c| (line, c)));
                self.clause(key, from);
                if !self.another() {
                    break;
                }
            }
        }
        Ok(out)
    }

    pub(super) fn twins(&mut self, signature: &Signature) -> Result<Vec<(usize, usize)>, String> {
        let mut out = Vec::new();
        while self.eat("same") {
            let from = self.pos;
            self.expect("or")?;
            self.expect("apart")?;
            let first = self.ident()?;
            self.expect(",")?;
            let second = self.ident()?;
            self.clause("same", from);
            let slice = |name: &str| {
                let found = signature.placed().find(|b| b.name == name);
                found.ok_or_else(|| format!("'same or apart' names two slices, '{name}' is none"))
            };
            let mut pair = [slice(&first)?, slice(&second)?];
            if pair[0].access != Access::Write {
                pair.swap(0, 1);
            }
            let [h, g] = pair;
            if h.access != Access::Write || g.access == Access::Write {
                return Err(
                    "'same or apart' names one slice that is written and one that is only read"
                        .into(),
                );
            }
            if h.unit != g.unit {
                return Err(format!("'{first}' and '{second}' have elements of different types, so 'same or apart' cannot name them"));
            }
            if h.fixed.is_none() || h.fixed != g.fixed {
                return Err(format!("'same or apart' needs the same length in both types, as in '&[u8; 32]', and '{first}' and '{second}' have none"));
            }
            if out.iter().any(|(_, x)| *x == g.region.0) || out.len() == 2 {
                return Err(
                    "'same or apart' stands at most twice, and names each slice that is read once"
                        .into(),
                );
            }
            out.push((h.region.0, g.region.0));
        }
        Ok(out)
    }

    pub(super) fn beside(&mut self) -> Result<Beside, String> {
        let mut out = Beside::default();
        if !self.eat("beside") {
            return Ok(out);
        }
        let from = self.pos;
        if self.eat("page") {
            out.page = Some(self.number()?);
        }
        while self.eat("at") {
            let place = self.number()?;
            let name = self.ident()?;
            if !self.token().starts_with("b\"") || out.all.iter().any(|x| x.1 == name) {
                return Err(format!(
                    "'beside' gives the bytes of each constant once, also of '{name}'"
                ));
            }
            let mut bytes = Vec::new();
            while self.token().starts_with("b\"") {
                bytes.extend(super::literal::decode(self.token())?);
                self.pos += 1;
            }
            out.all.push((place, name, bytes));
        }
        self.clause("beside", from);
        Ok(out)
    }

    pub(super) fn extended(
        &mut self,
        signature: &Signature,
    ) -> Result<Vec<(String, bool)>, String> {
        let mut out = Vec::new();
        if !self.eat("macos") {
            return Ok(out);
        }
        loop {
            let from = self.pos;
            let name = self.ident()?;
            self.expect(":")?;
            let sign = match self.token() {
                "unsigned" | "signed" => Some(self.ident()?),
                _ => None,
            };
            let kind = match self.eat("bool") {
                true => "bool".to_string(),
                false => self.ident()?,
            };
            let width = match (&*kind, &sign) {
                ("char", _) => Width::Byte,
                ("short", _) => Width::Half,
                ("bool", None) => Width::Bool,
                _ => return Err("'macos' names the C type of an argument: char, short, bool, or one of the first two with 'unsigned' or 'signed'".into()),
            };
            let known = signature.scalars.iter().find(|s| s.name == name);
            if !known.is_some_and(|s| s.width == width && !s.shade()) {
                return Err(format!("'macos' names an argument of type u8, u16 or bool by its C type, '{name}: {kind}' is none"));
            }
            if out.iter().any(|(n, _)| *n == name) {
                return Err(format!("'macos' names '{name}' twice"));
            }
            self.clause("macos", from);
            out.push((
                name,
                width != Width::Bool && sign.as_deref() != Some("unsigned"),
            ));
            if !self.eat(",") {
                return Ok(out);
            }
        }
    }

    pub(super) fn releasing(&self) -> bool {
        let next = self
            .tokens
            .get(self.pos + 1)
            .and_then(|t| t.1.chars().next());
        let opens = next.is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '('));
        self.token() == "releases" && opens
    }

    pub(super) fn releases(
        &mut self,
        signature: &Signature,
    ) -> Result<Vec<(usize, Claim)>, String> {
        let mut out = Vec::new();
        if !self.releasing() {
            return Ok(out);
        }
        self.pos += 1;
        loop {
            let (line, from) = (self.line(), self.pos);
            let all = self.ghostly(|p| p.release(signature))?;
            self.clause("releases", from);
            out.extend(all.into_iter().map(|c| (line, c)));
            if !self.another() {
                return Ok(out);
            }
        }
    }

    fn release(&mut self, signature: &Signature) -> Result<Vec<Claim>, String> {
        let mut depth = 0;
        let guarded = self.tokens.read_from(self.pos).map(|t| t.1).find(|&t| {
            match t {
                "(" | "[" => depth += 1,
                ")" | "]" => depth -= 1,
                _ => {}
            }
            depth == 0 && matches!(t, "==>" | "," | "{" | ";")
        });
        let guards = match guarded {
            Some("==>") => {
                let guard = self.guard(0, 0)?;
                self.expect("==>")?;
                guard.clauses(false)?
            }
            _ => vec![Vec::new()],
        };
        let Expr::Slice(name, low, high) = self.expr(0)? else {
            return Err("'releases' names a part of a slice: releases out[a..b]".into());
        };
        let buffer = signature.buffer(&name);
        if !buffer.is_some_and(|b| b.access == Access::Write) {
            return Err(format!(
                "only a part of a `&mut` slice can be released, '{name}' is none"
            ));
        }
        let turn = self.hidden();
        let one = self.element_of(name.clone(), Expr::Name(turn.clone()));
        if matches!(one, Expr::Record(..)) {
            return Err(format!(
                "'releases' takes a slice of numbers, '{name}' holds records"
            ));
        }
        let each = |guards: Vec<Condition>| Claim {
            range: Some((turn.clone(), (*low).clone(), (*high).clone())),
            guards: guards.into_iter().map(Condition::invert).collect(),
            goal: Condition(one.clone(), Cmp::Eq, one.clone()),
        };
        Ok(guards.into_iter().map(each).collect())
    }

    pub(super) fn proved(&self, name: &str) -> Option<usize> {
        self.lemmas.position(name)
    }

    pub(super) fn parameters(&mut self) -> Result<(Names, Vec<Shape>), String> {
        self.types.clear();
        self.answers.clear();
        let mut shapes = Vec::new();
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
            let shape = if self.eat("&") {
                Shape::Slice(self.element()?)
            } else {
                self.shape()?
            };
            match shape {
                Shape::Slice(unit) => params.push((param.clone(), Kind::Slice(unit))),
                shape => {
                    let parts = self.parts(&param, shape).into_iter();
                    params.extend(parts.map(|(part, width)| (part, Kind::Scalar(width))));
                }
            }
            self.declare(&param, shape)?;
            shapes.push(shape);
        }
        if params.len() > 16 {
            let count = params.len();
            return Err(format!("too many specification parameters: {count} instead of at most 16; each field of a struct counts as one"));
        }
        Ok((params, shapes))
    }

    pub(super) fn arguments(&mut self, name: &str, depth: usize) -> Result<Vec<Expr>, String> {
        self.expect("(")?;
        let mut args = Vec::new();
        while !self.eat(")") {
            if !args.is_empty() {
                self.expect(",")?;
            }
            args.push(self.expr(depth + 1)?);
        }
        self.given(record::form(&self.ghosts, name), args)
    }

    pub(super) fn spec(&mut self) -> Result<Spec, String> {
        self.ghostly(Self::meaning)
    }

    fn meaning(&mut self) -> Result<Spec, String> {
        let line = self.line();
        self.expect("spec")?;
        self.expect("fn")?;
        let name = self.ident()?;
        self.user_definition(&name)?;
        if self.known(&name).is_some() {
            return Err(format!("duplicate specification function '{name}'"));
        }
        let (mut params, shapes) = self.parameters()?;
        let wide = |p: &&(String, Kind)| matches!(p.1, Kind::Scalar(Width::Vector(_)));
        if let Some((param, _)) = params.iter().find(wide) {
            return Err(format!("'{param}' is a vector, but a specification function takes only numbers and slices; pass its lanes, for example {param}[0]"));
        }
        self.expect("->")?;
        let answer = self.shape()?;
        let fields = self.yielded(&name, answer)?;
        let result = match answer {
            Shape::Scalar(width) => width,
            _ => Width::Word,
        };
        if !fields.is_empty() {
            params.push((self.hidden(), Kind::Scalar(Width::Word)));
        }
        self.ghosts.push(Form {
            name: name.clone(),
            params: shapes,
            groups: Vec::new(),
            results: vec![answer],
            tables: Vec::new(),
            writes: false,
            effects: false,
            outside: false,
            fails: false,
            crew: None,
            loans: Vec::new(),
            access: Vec::new(),
        });
        self.specs.push(Arc::new(Spec {
            name,
            params,
            result,
            fields,
            body: Body::Leaf(Expr::Num(0)),
            rules: Vec::new(),
            fine: false,
            texts: None,
            line,
        }));
        if self.ruled() {
            let rules = self.rules(self.specs.len() - 1)?;
            for rule in &rules {
                self.lemmas.push(rule.clone());
            }
            let spec = self.specs.pop().ok_or("missing specification")?;
            return Ok(Spec {
                rules,
                ..Arc::unwrap_or_clone(spec)
            });
        }
        let body = self.definition(answer, 0)?;
        let spec = self.specs.pop().ok_or("missing specification")?;
        let mut spec = Arc::unwrap_or_clone(spec);
        spec.body = body;
        Ok(spec)
    }

    fn definition(&mut self, result: Shape, depth: usize) -> Result<Body, String> {
        if depth > 48 {
            return Err("too many nested blocks".into());
        }
        self.expect("{")?;
        let body = self.contents(result, depth)?;
        self.expect("}")?;
        Ok(body)
    }

    pub(super) fn contents(&mut self, result: Shape, depth: usize) -> Result<Body, String> {
        if self.eat("let") {
            let name = self.ident()?;
            self.expect("=")?;
            let value = self.expr(0)?;
            self.expect(";")?;
            let shape = match &value {
                Expr::Record(k, _) => Shape::Record(*k),
                _ => Shape::Scalar(Width::Word),
            };
            let scope = self.types.len();
            self.declare(&name, shape)?;
            let rest = self.contents(result, depth + 1)?;
            self.types.truncate(scope);
            let parts = self.parts(&name, shape).into_iter();
            let bound = parts.zip(self.spread(vec![value])).rev();
            return Ok(bound.fold(rest, |rest, ((part, _), value)| {
                Body::Let(part, value, Box::new(rest))
            }));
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
        if let Shape::Record(k) = result {
            let next = self.tokens.get(self.pos + 1).map_or("", |t| t.1);
            if self.token() == self.records[k].title() && next == "{" {
                return Ok(Body::Fields(self.fielded(k, depth)?));
            }
        }
        let truthful = result == Shape::Scalar(Width::Bool);
        if !truthful {
            self.chosen_inside()?;
            if self.token() == "if" {
                return self.contents(result, depth + 1);
            }
        }
        let start = self.pos;
        let truth = self
            .tokens
            .read_from(self.pos)
            .map(|t| t.1)
            .find(|&t| t != "(")
            == Some("!");
        let value = self.expr(0);
        if !truthful {
            let value = value?;
            self.expects(&value, result)?;
            return Ok(match value {
                Expr::Record(_, all) => Body::Fields(all.into_iter().map(Body::Leaf).collect()),
                value => Body::Leaf(value),
            });
        }
        if let (Ok(value), "}" | ",") = (value, self.token()) {
            if !truth && !matches!(value, Expr::Predicate(_)) {
                return Ok(Body::Leaf(value));
            }
        }
        self.pos = start;
        let guard = self.implied(0)?;
        let answer = |v| Box::new(Body::Leaf(Expr::Variant(Width::Bool, v)));
        Ok(Body::If(guard, answer(1), answer(0)))
    }

    fn fielded(&mut self, k: usize, depth: usize) -> Result<Vec<Body>, String> {
        self.pos += 1;
        self.expect("{")?;
        let mut found = vec![None; self.records[k].count_leaves()];
        while !self.eat("}") {
            if self.eat("..") {
                let value = self.expr(0)?;
                self.expects(&value, Shape::Record(k))?;
                for (slot, value) in found.iter_mut().zip(self.spread(vec![value])) {
                    slot.get_or_insert(Body::Leaf(value));
                }
                self.expect("}")?;
                break;
            }
            let start = self.pos;
            let name = self.plain_name()?;
            let (leaves, shape) = self.records[k].place(&name)?;
            if !self.eat(":") {
                self.pos = start;
            }
            let body = self.contents(shape, depth + 1)?;
            for (at, slot) in found[leaves].iter_mut().enumerate() {
                let own = match shape {
                    Shape::Record(_) => body.part(at),
                    _ => body.clone(),
                };
                if slot.replace(own).is_some() {
                    return Err(format!("repeated field '{name}'"));
                }
            }
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        let all = found.into_iter().collect::<Option<Vec<_>>>();
        all.ok_or_else(|| format!("missing field in '{}'", self.records[k].title()))
    }

    pub(super) fn implied(&mut self, depth: usize) -> Result<Guard, String> {
        let left = self.guard(0, depth)?;
        if !self.ghost || !self.eat("==>") {
            return Ok(left);
        }
        let right = self.implied(depth + 1)?;
        let none = Box::new(Guard::Not(Box::new(left)));
        Ok(Guard::Or(none, Box::new(right)))
    }

    pub(super) fn either(&mut self, depth: usize) -> Result<Guard, String> {
        let test = Box::new(self.guard(0, depth + 1)?);
        self.expect("{")?;
        let yes = Box::new(self.implied(depth + 1)?);
        self.expect("}")?;
        self.expect("else")?;
        let no = if self.eat("if") {
            self.either(depth + 1)?
        } else {
            self.expect("{")?;
            let no = self.implied(depth + 1)?;
            self.expect("}")?;
            no
        };
        let other = Box::new(Guard::Not(test.clone()));
        Ok(Guard::Or(
            Box::new(Guard::And(test, yes)),
            Box::new(Guard::And(other, Box::new(no))),
        ))
    }

    pub(super) fn apply(&mut self, index: usize, depth: usize) -> Result<Expr, String> {
        let name = self.specs[index].name.clone();
        let args = self.arguments(&name, depth)?;
        let form = record::form(&self.ghosts, &name);
        let Some(&Shape::Record(k)) = form.and_then(|f| f.results.first()) else {
            return Ok(Expr::Spec(index, args));
        };
        let one = |field| {
            let mut all = args.clone();
            all.push(Expr::Num(field as u64));
            Expr::Spec(index, all)
        };
        let all = 0..self.specs[index].fields.len();
        self.project(Expr::Record(k, all.map(one).collect()))
    }

    pub(super) fn known(&self, name: &str) -> Option<usize> {
        self.specs.position(name)
    }
}

impl Expr {
    fn answers(&self) -> bool {
        match self {
            Self::Name(name) => name.starts_with("result"),
            Self::Num(_) | Self::Variant(..) | Self::Length(_) => false,
            Self::Spec(_, args) | Self::Record(_, args) | Self::Lane(_, args) => {
                args.iter().any(Self::answers)
            }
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

    pub(crate) fn searches(&self) -> bool {
        match self {
            Self::Find(..) => true,
            Self::Num(_) | Self::Variant(..) | Self::Length(_) | Self::Name(_) => false,
            Self::Record(_, all) | Self::Spec(_, all) | Self::Lane(_, all) => {
                all.iter().any(Self::searches)
            }
            Self::Predicate(c) => c.0.searches() || c.2.searches(),
            Self::Old(a) | Self::At(_, a, _) | Self::Matches(_, a, _) => a.searches(),
            Self::Slice(_, a, b)
            | Self::Plus(a, b)
            | Self::Times(a, b)
            | Self::Minus(a, b)
            | Self::Binary(_, a, b) => a.searches() || b.searches(),
        }
    }

    pub(crate) fn specified(&self) -> bool {
        match self {
            Self::Spec(..) | Self::Binary(..) | Self::Lane(..) => true,
            Self::Name(name) => name.starts_with("result.") || past(name),
            Self::Num(_) | Self::Variant(..) => false,
            Self::Length(name) => past(name),
            Self::Record(_, all) => all.iter().any(Self::specified),
            Self::Predicate(c) => c.0.specified() || c.2.specified(),
            Self::Old(a) => a.specified() || a.answers(),
            Self::At(name, a, _) | Self::Matches(name, a, _) => past(name) || a.specified(),
            Self::Slice(name, a, b) => past(name) || a.specified() || b.specified(),
            Self::Find(a, b) | Self::Plus(a, b) | Self::Times(a, b) | Self::Minus(a, b) => {
                a.specified() || b.specified()
            }
        }
    }
}

impl super::Condition {
    pub(crate) fn sought(&self) -> Option<[Claim; 3]> {
        self.search_parts(false)
    }

    fn search_parts(&self, postcondition: bool) -> Option<[Claim; 3]> {
        let Self(a, op, b) = self;
        let (answer, found) = match (a, b) {
            (Expr::Name(_), _) => (a, b),
            (_, Expr::Name(_)) => (b, a),
            _ => return None,
        };
        let (found, old) = match found {
            Expr::Old(inner) if postcondition => (inner.as_ref(), true),
            other => (other, false),
        };
        let snapshot = |x: Expr| if old { Expr::Old(Box::new(x)) } else { x };
        let Expr::Find(source, needle) = found else {
            return None;
        };
        if *op != Cmp::Eq || needle.searches() {
            return None;
        }
        let index = "$index".to_string();
        let at = Box::new(Expr::Name(index.clone()));
        let (source, base, end) = match source.as_ref() {
            Expr::Name(name) => (name, None, Expr::Length(name.clone())),
            Expr::Slice(name, lo, hi) if !lo.searches() && !hi.searches() => (
                name,
                Some(lo),
                snapshot(Expr::Minus(hi.clone(), lo.clone())),
            ),
            _ => return None,
        };
        let read = |at| {
            let at = match base {
                None => at,
                Some(start) => Box::new(Expr::Plus(start.clone(), at)),
            };
            snapshot(Expr::At(source.clone(), at, crate::model::Part::Element))
        };
        let needle = snapshot(needle.as_ref().clone());
        let claim = |range, guards, goal| Claim {
            range,
            guards,
            goal,
        };
        let test = |op| Self(answer.clone(), op, end.clone());
        let hit = read(Box::new(answer.clone()));
        let hit = Self(hit, Cmp::Eq, needle.clone());
        let miss = Self(read(at), Cmp::Ne, needle);
        let range = Some((index, Expr::Num(0), answer.clone()));
        Some([
            claim(None, Vec::new(), test(Cmp::Le)),
            claim(None, vec![test(Cmp::Lt)], hit),
            claim(range, Vec::new(), miss),
        ])
    }

    pub(crate) fn specified(&self) -> bool {
        self.0.specified() || self.2.specified()
    }
}

impl super::Claim {
    pub(crate) fn searches(&self) -> bool {
        let range = self.range.iter().flat_map(|(_, a, b)| [a, b]);
        let tests = self.guards.iter().chain([&self.goal]);
        let mut all = tests.flat_map(|c| [&c.0, &c.2]).chain(range);
        all.any(Expr::searches)
    }

    pub(crate) fn sought(&self) -> Option<[Self; 3]> {
        let parts = self.plain()?.search_parts(true)?;
        matches!(&parts[0].goal.0, Expr::Name(name) if name == "result").then_some(parts)
    }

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
