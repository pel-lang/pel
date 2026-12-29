use super::{Claim, Condition, Expr, Function, Line, Parser, Stmt};
use crate::model::{Cmp, GHOSTS, STREAMS, WORDS};
use std::collections::BTreeSet;

#[derive(Clone, Default, PartialEq)]
pub(super) struct History {
    words: Vec<String>,
    streams: Vec<String>,
    named: bool,
}

impl History {
    fn has(&self, name: &str) -> bool {
        self.words.iter().chain(&self.streams).any(|n| n == name)
    }
}

pub(crate) fn past(name: &str) -> bool {
    name.starts_with("io.")
}

pub(super) fn found(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Num(_) | Expr::Variant(..) => {}
        Expr::Name(name) | Expr::Length(name) => {
            out.insert(name.clone());
        }
        Expr::Predicate(c) => [&c.0, &c.2].into_iter().for_each(|x| found(x, out)),
        Expr::At(name, x, _) | Expr::Matches(name, x, _) => {
            out.insert(name.clone());
            found(x, out);
        }
        Expr::Old(x) => found(x, out),
        Expr::Spec(_, all) | Expr::Record(_, all) | Expr::Lane(_, all) => {
            all.iter().for_each(|x| found(x, out))
        }
        Expr::Slice(name, a, b) => {
            out.insert(name.clone());
            found(a, out);
            found(b, out);
        }
        Expr::Find(a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => {
            found(a, out);
            found(b, out);
        }
    }
}

impl Claim {
    pub(crate) fn names(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        if let Some((_, lo, hi)) = &self.range {
            found(lo, &mut out);
            found(hi, &mut out);
        }
        for c in self.guards.iter().chain([&self.goal]) {
            found(&c.0, &mut out);
            found(&c.2, &mut out);
        }
        out
    }
}

impl Parser<'_> {
    pub(super) fn chronicle(&mut self) -> Result<(), String> {
        self.pos += 2;
        self.expect("{")?;
        while !self.eat("}") {
            let name = format!("io.{}", self.ident()?);
            if self.history.has(&name) {
                return Err(format!("duplicate field '{name}'"));
            }
            self.expect(":")?;
            if self.eat("[") {
                for token in ["u8", "]"] {
                    self.expect(token)?;
                }
                self.history.streams.push(name);
            } else {
                self.expect("usize")?;
                self.history.words.push(name);
            }
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        let room = (STREAMS - WORDS, (GHOSTS - STREAMS) / 2);
        if self.history.words.len() > room.0 || self.history.streams.len() > room.1 {
            return Err(format!(
                "a history has at most {} numbers and {} slices",
                room.0, room.1
            ));
        }
        Ok(())
    }

    pub(super) fn recalled(&mut self, name: String) -> Result<String, String> {
        if name != "io" || self.token() != "." || self.typed("io").is_some() {
            return Ok(name);
        }
        self.pos += 1;
        let name = format!("io.{}", self.ident()?);
        if !self.history.has(&name) {
            return Err(format!("the history has no '{name}'"));
        }
        if !self.ghost || !self.acting {
            return Err(format!(
                "only a contract of an io function can name '{name}'"
            ));
        }
        self.history.named |= !self.outside;
        Ok(name)
    }

    pub(super) fn remember(&mut self, last: &mut Function) -> Result<(), String> {
        let mut limits = last.requires.iter().filter(|c| recalls(&c.1));
        if let Some((line, _)) = limits.find(|c| !starts(&c.1)) {
            self.pos = self
                .tokens
                .iter()
                .position(|t| t.0 == *line)
                .unwrap_or(self.pos);
            return Err("the 'requires' of a public function can only say that a number of the history starts at 0".into());
        }
        let history = &self.history;
        let duties = last.helpers.iter().filter(|f| f.system.is_some());
        let duty = duties.flat_map(|f| &f.requires).any(|c| recalls(&c.1));
        let kept = history.named || duty;
        let all = last.helpers.iter_mut().filter(|f| f.effects);
        for f in all {
            attach(f, history, kept);
        }
        if last.effects {
            attach(last, history, kept);
        }
        Ok(())
    }
}

fn recalls(claim: &Claim) -> bool {
    claim.names().iter().any(|name| past(name))
}

fn starts(claim: &Claim) -> bool {
    let Condition(name, Cmp::Eq, Expr::Num(0)) = &claim.goal else {
        return false;
    };
    claim.range.is_none() && claim.guards.is_empty() && matches!(name, Expr::Name(_))
}

fn attach(f: &mut Function, history: &History, kept: bool) {
    if kept {
        f.signature.add_history(&history.words, &history.streams);
    }
    if f.system.is_none() {
        return;
    }
    if !kept {
        f.ensures.retain(|c| !recalls(&c.1));
        return;
    }
    let mut named = BTreeSet::new();
    for (_, c) in &f.ensures {
        named.extend(c.names());
    }
    let line = f.system.as_ref().map_or(1, |s| s.line);
    for word in history.words.iter().filter(|w| !named.contains(*w)) {
        let now = Expr::Name(word.clone());
        let goal = Condition(now.clone(), Cmp::Eq, Expr::Old(Box::new(now)));
        f.ensures.push((
            line,
            Claim {
                range: None,
                guards: Vec::new(),
                goal,
            },
        ));
    }
}

pub(crate) fn observed(src: &str, prefixes: bool) -> Result<Function, String> {
    let mut root = super::parse(src)?;
    if !prefixes || !root.effects || !tracked(&root) {
        return Ok(root);
    }
    for f in root.helpers.iter().chain([&root]) {
        if f.requires
            .iter()
            .chain(&f.example)
            .chain(&f.releases)
            .any(|c| recalls(&c.1))
        {
            return Err("a request prefix cannot depend on a history precondition".into());
        }
    }
    if root.ensures.iter().any(|c| recalls(&c.1)) {
        return Err("a request prefix cannot establish a public history postcondition".into());
    }
    for f in root.helpers.iter_mut().filter(|f| f.effects) {
        f.ensures.retain(|c| !recalls(&c.1));
        project(&mut f.body, true)?;
        remove_model(f);
    }
    project(&mut root.body, false)?;
    remove_model(&mut root);
    Ok(root)
}

fn tracked(f: &Function) -> bool {
    !f.signature.words.is_empty() || f.signature.buffers.iter().any(|b| b.stream())
}

fn remove_model(f: &mut Function) {
    f.signature.words.clear();
    f.signature.buffers.retain(|b| !b.stream());
}

fn project(lines: &mut Vec<Line>, helper: bool) -> Result<(), String> {
    let unsupported = "request prefixes do not check explicit history assertions";
    for Line(_, stmt) in lines.iter_mut() {
        match stmt {
            Stmt::If(_, yes, no) => {
                project(yes, helper)?;
                project(no, helper)?;
            }
            Stmt::Loop(body) | Stmt::While(_, body) | Stmt::For(_, _, _, body) => {
                project(body, helper)?
            }
            Stmt::Invariant(all) if helper => all.retain(|c| !recalls(&c.1)),
            Stmt::Invariant(all) if all.iter().any(|c| recalls(&c.1)) => {
                return Err(unsupported.into())
            }
            Stmt::State(all) if all.iter().any(recalls) => return Err(unsupported.into()),
            Stmt::Assert(Condition(x, _, y)) => {
                let mut names = BTreeSet::new();
                found(x, &mut names);
                found(y, &mut names);
                if names.iter().any(|n| past(n)) {
                    return Err(unsupported.into());
                }
            }
            _ => {}
        }
    }
    lines.retain(|Line(_, stmt)| !matches!(stmt, Stmt::Invariant(all) if all.is_empty()));
    Ok(())
}
