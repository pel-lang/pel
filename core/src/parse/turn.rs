use super::{Claim, Condition, Expr, Line, Parser, Stmt};

type Claims = Vec<(usize, Claim)>;

pub(super) fn visit(e: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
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
    pub(super) fn each(&mut self, f: &mut impl FnMut(&mut Expr)) {
        for Condition(a, _, b) in self.guards.iter_mut().chain([&mut self.goal]) {
            visit(a, f);
            visit(b, f);
        }
    }

    pub(super) fn any(&self, mut f: impl FnMut(&Expr) -> bool) -> bool {
        let mut found = false;
        self.clone().each(&mut |e| found |= f(e));
        found
    }

    pub(super) fn rename(&mut self, from: &str, to: &str) {
        self.each(&mut |e| {
            if matches!(e, Expr::Name(own) if own == from) {
                *e = Expr::Name(to.into());
            }
        });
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
