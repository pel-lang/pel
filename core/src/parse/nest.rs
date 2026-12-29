use super::record::{form, Form, Shape};
use super::{Condition, Expr, Guard, Line, Parser, Stmt};
use crate::model::{Cmp, Width};

pub(super) type Mark = (usize, usize);

fn reads(e: &Expr) -> bool {
    match e {
        Expr::At(..) | Expr::Find(..) | Expr::Matches(..) => true,
        Expr::Name(_) | Expr::Num(_) | Expr::Variant(..) | Expr::Length(_) => false,
        Expr::Predicate(c) => reads(&c.0) || reads(&c.2),
        Expr::Old(x) => reads(x),
        Expr::Spec(_, all) | Expr::Record(_, all) | Expr::Lane(_, all) => all.iter().any(reads),
        Expr::Slice(_, a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => reads(a) || reads(b),
    }
}

fn deferred(guard: &Guard) -> bool {
    match guard {
        Guard::Test(..) => false,
        Guard::Not(a) => deferred(a),
        Guard::And(a, b) | Guard::Or(a, b) => deferred(a) || deferred(b),
        Guard::Do(..) => true,
    }
}

pub fn conditional(lines: &[Line]) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::If(guard, yes, no) => deferred(guard) || conditional(yes) || conditional(no),
        Stmt::For(_, _, _, body) | Stmt::While(_, body) | Stmt::Loop(body) => conditional(body),
        _ => false,
    })
}

impl Parser<'_> {
    pub(super) fn mark(&self) -> Mark {
        (self.pending.len(), self.writes)
    }

    pub(super) fn flush(&mut self, out: &mut Vec<Line>) {
        out.append(&mut self.pending);
    }

    pub(super) fn held(&mut self, mark: Mark, x: Expr) -> Result<Expr, String> {
        Ok(self.all_held(mark, vec![x])?.remove(0))
    }

    pub(super) fn all_held(&mut self, mark: Mark, all: Vec<Expr>) -> Result<Vec<Expr>, String> {
        if self.writes == mark.1 {
            return Ok(all);
        }
        let mut at = mark.0;
        all.into_iter().map(|x| self.keep(&mut at, x)).collect()
    }

    fn keep(&mut self, at: &mut usize, x: Expr) -> Result<Expr, String> {
        if !reads(&x) {
            return Ok(x);
        }
        let mut each = |x: Expr| self.keep(at, x);
        Ok(match x {
            Expr::Record(k, all) => {
                Expr::Record(k, all.into_iter().map(each).collect::<Result<_, _>>()?)
            }
            Expr::Slice(name, a, b) => Expr::Slice(name, Box::new(each(*a)?), Box::new(each(*b)?)),
            Expr::Predicate(c) => Expr::Predicate(Box::new(Condition(each(c.0)?, c.1, each(c.2)?))),
            x => {
                let signed = self.shown(&x) != Width::Word;
                let (name, line) = (self.hidden(), self.line());
                let mut lines = Vec::new();
                let stmt = Stmt::Let(name.clone(), x, false, None);
                self.searches.expand(line, stmt, &mut lines)?;
                let count = lines.len();
                self.pending.splice(*at..*at, lines);
                *at += count;
                Self::known_sign(Expr::Name(name), signed)
            }
        })
    }

    fn compares(&self) -> bool {
        let mut open = Vec::new();
        for at in self.pos..self.tokens.len() {
            let before = match at > self.pos {
                true => self.tokens[at - 1].1,
                false => "(",
            };
            let word = |t: &str| t.starts_with(|c: char| c.is_alphanumeric() || c == '_');
            let level = open.iter().all(|&plain| plain);
            match self.tokens[at].1 {
                "(" => open.push(!word(before) && !matches!(before, ")" | "]")),
                "[" | "{" => open.push(false),
                ")" | "]" | "}" if open.pop().is_none() => return false,
                "," | ";" | "" if open.is_empty() => return false,
                "" => return false,
                "<" | ">" | "<=" | ">=" | "==" | "!=" | "&&" | "||" if level => return true,
                "!" if level && self.opposes(at) => return true,
                _ => {}
            }
        }
        false
    }

    fn opposes(&self, at: usize) -> bool {
        let token = |k: usize| self.tokens.get(k).map_or("", |t| t.1);
        let mut k = at;
        while matches!(token(k), "!" | "(") {
            k += 1;
        }
        let first = token(k);
        if matches!(first, "true" | "false") {
            return true;
        }
        let mut path = Vec::new();
        while token(k + 1) == "." {
            path.push(token(k + 2));
            k += 2;
        }
        let path = path.join(".");
        if token(k + 1) == "(" {
            let form = form(&self.functions, first).filter(|_| path.is_empty());
            let truth = |f: &Form| matches!(f.results[..], [Shape::Scalar(Width::Bool)]);
            return form.is_some_and(truth)
                || path.ends_with("starts_with")
                || path.ends_with("matches_at");
        }
        let width = match self.typed(first) {
            Some(Shape::Scalar(width)) if path.is_empty() => Some(width),
            Some(Shape::Record(k)) => self.records[k].width_of(&path),
            _ => None,
        };
        width == Some(Width::Bool)
    }

    pub(super) fn value(&mut self, depth: usize) -> Result<Expr, String> {
        if !self.compares() {
            return self.expr(depth);
        }
        let line = self.line();
        let test = self.guard(0, depth)?;
        if self.ghost {
            return match test {
                Guard::Test(_, c) => Ok(Expr::Predicate(Box::new(c))),
                _ => Err(
                    "a condition with several parts cannot stand here; give it a `spec fn` name"
                        .into(),
                ),
            };
        }
        self.truth(line, test)
    }

    pub(super) fn truth(&mut self, line: usize, mut test: Guard) -> Result<Expr, String> {
        let name = self.hidden();
        let truth = |v| Expr::Variant(Width::Bool, v);
        let start = Stmt::Let(name.clone(), truth(0), true, Some(Width::Bool));
        self.searches.guard(line, &mut test, &mut self.pending)?;
        self.pending.push(Line(line, start));
        if matches!(test, Guard::Test(..)) {
            self.pending.push(Line(line, Stmt::Level(true)));
        }
        let set = vec![Line(line, Stmt::Set(name.clone(), truth(1)))];
        self.pending
            .push(Line(line, Stmt::If(test, set, Vec::new())));
        let found = self.hidden();
        let end = Stmt::Let(found.clone(), Expr::Name(name), false, Some(Width::Bool));
        self.pending.push(Line(line, end));
        Ok(Expr::Name(found))
    }

    pub(super) fn compared(&mut self, line: usize, x: Expr) -> Result<Expr, String> {
        match x {
            Expr::Predicate(c) if !self.ghost => self.truth(line, Guard::Test(line, *c)),
            x => Ok(x),
        }
    }

    pub(super) fn rooted(&mut self, mark: Mark, place: Expr) -> Result<Expr, String> {
        Ok(match place {
            Expr::At(name, index, part) => Expr::At(name, Box::new(self.held(mark, *index)?), part),
            Expr::Binary(op, x, n) if matches!(*x, Expr::At(..)) => {
                Expr::Binary(op, Box::new(self.rooted(mark, *x)?), n)
            }
            Expr::Record(k, all) => {
                let all = all.into_iter().map(|x| self.rooted(mark, x));
                Expr::Record(k, all.collect::<Result<_, _>>()?)
            }
            x => x,
        })
    }

    pub(super) fn passed(&mut self, name: &str) -> Result<Vec<Expr>, String> {
        if form(&self.functions, name).is_none() && self.proved(name).is_none() {
            self.equality.outside();
        }
        self.expect("(")?;
        let mut args = Vec::new();
        while !self.eat(")") {
            if !args.is_empty() {
                self.expect(",")?;
            }
            let mark = self.mark();
            let shape = form(&self.functions, name).and_then(|f| {
                match f.groups.iter().find(|(at, _)| *at == args.len()) {
                    Some(&(_, k)) => Some(Shape::Group(k)),
                    None => f.params.get(args.len()).copied(),
                }
            });
            let next = match self
                .import
                .map(|f| f.0)
                .filter(|f| f.name == name && shape.is_none())
            {
                Some(import) => self.linked_argument(name, &import.signature, args.len())?,
                None => self.argument(shape)?,
            };
            args = self.all_held(mark, args)?;
            args.extend(next);
        }
        self.argument_modes(name, &args)?;
        self.given(form(&self.functions, name), args)
    }

    pub(super) fn nested(&mut self, name: String, depth: usize) -> Result<Expr, String> {
        let value = self.nested_output(name)?.single()?;
        if let Expr::Slice(base, ..) = &value {
            if matches!(self.token(), "." | "[") {
                return self.suffix(base.clone(), depth);
            }
        }
        self.project(value)
    }

    pub(super) fn nested_output(&mut self, name: String) -> Result<super::group::Output, String> {
        if self.ghost {
            return Err(format!("a specification cannot call '{name}'"));
        }
        if self.proved(&name).is_some() {
            return Err(format!("'{name}' is a lemma, use it as a statement"));
        }
        let line = self.line();
        let args = self.passed(&name)?;
        let mut out = std::mem::take(&mut self.pending);
        let found = self.called(line, name.clone(), args, &mut out);
        self.pending = out;
        if form(&self.functions, &name).is_none_or(|f| f.writes) {
            self.writes += 1;
        }
        let mut found = found?;
        match (found.pop(), found.is_empty()) {
            (Some(value), true) => self.project_output(value),
            _ => Err(format!("unpack the results of '{name}'")),
        }
    }

    pub(super) fn whole(&self) -> bool {
        self.behind() == Some(";")
    }

    pub(super) fn after_call(&self) -> Option<usize> {
        let mut depth = 0;
        for at in self.pos + 1..self.tokens.len() {
            match self.tokens[at].1 {
                "(" => depth += 1,
                ")" => depth -= 1,
                "" => return None,
                _ => {}
            }
            if depth == 0 {
                return Some(at + 1);
            }
        }
        None
    }

    pub(super) fn behind(&self) -> Option<&str> {
        Some(self.tokens.get(self.after_call()?)?.1)
    }

    pub(super) fn combined(
        &mut self,
        line: usize,
        mark: Mark,
        and: bool,
        mut node: Guard,
        mut rhs: Guard,
    ) -> Result<Guard, String> {
        let mut lines = self.pending.split_off(mark.0);
        if self.writes == mark.1 {
            if !lines.is_empty() {
                rhs = Guard::Do(lines, Box::new(rhs));
            }
            let (a, b) = (Box::new(node), Box::new(rhs));
            return Ok(if and {
                Guard::And(a, b)
            } else {
                Guard::Or(a, b)
            });
        }
        let name = self.hidden();
        let truth = |v| Expr::Variant(Width::Bool, v);
        let set = || vec![Line(line, Stmt::Set(name.clone(), truth(1)))];
        self.searches.guard(line, &mut rhs, &mut lines)?;
        lines.push(Line(line, Stmt::If(rhs, set(), Vec::new())));
        let start = Stmt::Let(name.clone(), truth(0), true, Some(Width::Bool));
        self.pending.push(Line(line, start));
        self.searches.guard(line, &mut node, &mut self.pending)?;
        let both = match and {
            true => Stmt::If(node, lines, Vec::new()),
            false => Stmt::If(node, set(), lines),
        };
        self.pending.push(Line(line, both));
        Ok(Guard::Test(
            line,
            Condition(Expr::Name(name), Cmp::Eq, truth(1)),
        ))
    }
}
