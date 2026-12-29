use super::{Claim, Condition, Expr, Guard, Line, Parser, Stmt};
use std::collections::BTreeSet;

type Claims = Vec<(usize, Claim)>;

pub(crate) fn visit(e: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
    match e {
        Expr::Num(_) | Expr::Variant(..) | Expr::Name(_) | Expr::Length(_) => {}
        Expr::Predicate(c) => {
            visit(&mut c.0, f);
            visit(&mut c.2, f);
        }
        Expr::At(_, a, _) | Expr::Matches(_, a, _) | Expr::Old(a) => visit(a, f),
        Expr::Record(_, all) | Expr::Spec(_, all) | Expr::Lane(_, all) => {
            all.iter_mut().for_each(|a| visit(a, f));
        }
        Expr::Find(a, b)
        | Expr::Slice(_, a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => {
            visit(a, f);
            visit(b, f);
        }
    }
    f(e);
}

impl Claim {
    pub(crate) fn each(&mut self, f: &mut impl FnMut(&mut Expr)) {
        for Condition(a, _, b) in self.guards.iter_mut().chain([&mut self.goal]) {
            visit(a, f);
            visit(b, f);
        }
    }

    pub(crate) fn any(&self, mut f: impl FnMut(&Expr) -> bool) -> bool {
        let mut found = false;
        self.clone().each(&mut |e| found |= f(e));
        found
    }

    pub(crate) fn rename(&mut self, from: &str, to: &str) {
        self.each(&mut |e| {
            if matches!(e, Expr::Name(own) if own == from) {
                *e = Expr::Name(to.into());
            }
        });
    }

    pub(crate) fn settle(&mut self, name: &str, value: u64) {
        let mut set = |e: &mut Expr| {
            if matches!(e, Expr::Name(own) if own == name) {
                *e = Expr::Num(value);
            }
        };
        if let Some((_, low, high)) = &mut self.range {
            visit(low, &mut set);
            visit(high, &mut set);
        }
        self.each(&mut set);
    }

    pub(super) fn turns(&self, var: &str, name: &str, low: Expr, high: Expr) -> Self {
        let mut all = self.clone();
        all.rename(var, name);
        all.range = Some((name.into(), low, high));
        all
    }
}

fn leaves(lines: &[Line]) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::Break => true,
        Stmt::If(_, yes, no) => leaves(yes) || leaves(no),
        _ => false,
    })
}

struct Copied {
    names: BTreeSet<String>,
    times: usize,
}

impl Copied {
    fn mark(&self, name: &mut String) {
        if self.names.contains(name.as_str()) {
            name.push_str(&"#".repeat(self.times));
        }
    }

    fn expr(&self, e: &mut Expr) {
        visit(e, &mut |e| match e {
            Expr::Name(own)
            | Expr::Length(own)
            | Expr::At(own, ..)
            | Expr::Matches(own, ..)
            | Expr::Slice(own, ..) => self.mark(own),
            _ => {}
        });
    }

    fn condition(&self, Condition(a, _, b): &mut Condition) {
        self.expr(a);
        self.expr(b);
    }

    fn claim(&self, claim: &mut Claim) {
        if let Some((_, low, high)) = &mut claim.range {
            self.expr(low);
            self.expr(high);
        }
        claim.each(&mut |e| match e {
            Expr::Name(own)
            | Expr::Length(own)
            | Expr::At(own, ..)
            | Expr::Matches(own, ..)
            | Expr::Slice(own, ..) => self.mark(own),
            _ => {}
        });
    }

    fn guard(&self, guard: &mut Guard) {
        match guard {
            Guard::Test(_, c) => self.condition(c),
            Guard::And(a, b) | Guard::Or(a, b) => {
                self.guard(a);
                self.guard(b);
            }
            Guard::Not(a) => self.guard(a),
            Guard::Do(lines, a) => {
                self.lines(lines);
                self.guard(a);
            }
        }
    }

    fn lines(&self, lines: &mut [Line]) {
        for Line(_, stmt) in lines {
            match stmt {
                Stmt::Let(name, e, ..) | Stmt::Set(name, e) => {
                    self.mark(name);
                    self.expr(e);
                }
                Stmt::Snapshot(name, from) => {
                    self.mark(name);
                    self.mark(from);
                }
                Stmt::Write(name, a, b, _) => {
                    self.mark(name);
                    self.expr(a);
                    self.expr(b);
                }
                Stmt::Assert(c) => self.condition(c),
                Stmt::State(all) => all.iter_mut().for_each(|c| self.claim(c)),
                Stmt::Invariant(all) => all.iter_mut().for_each(|(_, c)| self.claim(c)),
                Stmt::Apply(_, args, range) => {
                    args.iter_mut().for_each(|e| self.expr(e));
                    if let Some((_, low, high)) = range {
                        self.expr(low);
                        self.expr(high);
                    }
                }
                Stmt::For(name, low, high, body) => {
                    self.mark(name);
                    self.expr(low);
                    self.expr(high);
                    self.lines(body);
                }
                Stmt::While(super::Pace::Test(c) | super::Pace::Rank(c), body) => {
                    self.condition(c);
                    self.lines(body);
                }
                Stmt::Loop(body) => self.lines(body),
                Stmt::If(guard, yes, no) => {
                    self.guard(guard);
                    self.lines(yes);
                    self.lines(no);
                }
                Stmt::Return(e) => self.expr(e),
                Stmt::Give(all) | Stmt::Call(_, all) => all.iter_mut().for_each(|e| self.expr(e)),
                Stmt::BindCall(name, _, args, _) => {
                    self.mark(name);
                    args.iter_mut().for_each(|e| self.expr(e));
                }
                Stmt::Unpack(names, _, args) => {
                    names.iter_mut().for_each(|(name, _)| self.mark(name));
                    args.iter_mut().for_each(|e| self.expr(e));
                }
                Stmt::Per(_) | Stmt::Level(_) | Stmt::Continue | Stmt::Break | Stmt::Inline(_) => {}
            }
        }
    }
}

pub(crate) fn copied(lines: &[Line], times: usize) -> Vec<Line> {
    let mut names = BTreeSet::new();
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Let(name, ..) | Stmt::Snapshot(name, _) | Stmt::BindCall(name, ..) => {
                names.insert(name.clone());
            }
            Stmt::Unpack(all, ..) => names.extend(all.iter().map(|n| n.0.clone())),
            _ => {}
        }
    }
    names.remove("_");
    let mut all = lines.to_vec();
    Copied { names, times }.lines(&mut all);
    all
}

impl Parser<'_> {
    pub(super) fn about(&mut self, line: usize, text: &str) -> String {
        let at = self.tokens.iter().position(|t| t.0 >= line);
        self.pos = at.unwrap_or(self.pos);
        text.into()
    }

    pub(super) fn each_turn(&mut self) -> Result<Claims, String> {
        let claims = self.claims("ensures")?;
        for (line, claim) in &claims {
            if claim.range.is_some() {
                let text = "'ensures' of a loop speaks about one turn and takes no forall";
                return Err(self.about(*line, text));
            }
            if claim.any(|e| matches!(e, Expr::Name(own) if own.starts_with("result"))) {
                return Err(self.about(*line, "'result' has no meaning in a loop"));
            }
        }
        Ok(claims)
    }

    pub(super) fn kept(
        &mut self,
        (var, low): (&str, &Expr),
        claims: Claims,
        body: &mut Vec<Line>,
    ) -> Result<(), String> {
        let Some((line, _)) = claims.first() else {
            return Ok(());
        };
        if leaves(body) {
            return Err(self.about(*line, "a loop with 'ensures' cannot leave with break"));
        }
        let line = *line;
        let now = Expr::Name(var.into());
        let turn = self.hidden();
        let all = claims.iter().map(|(line, claim)| {
            let all = claim.turns(var, &turn, low.clone(), now.clone());
            (*line, all)
        });
        let all = all.collect::<Claims>();
        match body.first_mut() {
            Some(Line(_, Stmt::Invariant(own))) => own.extend(all),
            _ => body.insert(0, Line(line, Stmt::Invariant(all))),
        }
        Ok(())
    }
}
