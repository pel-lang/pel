use super::*;
use super::super::{own, Pattern};
use super::super::descriptor::num;

fn load(line: u32, name: &str, at: usize) -> Expr {
    Expr { line, kind: ExprKind::Index(Box::new(var(line, name)), Box::new(num(line, at))) }
}

fn cast(line: u32, value: Expr, name: &str) -> Expr {
    Expr { line, kind: ExprKind::Cast(Box::new(value), name.into()) }
}

fn store(line: u32, at: usize, value: Expr) -> Stmt {
    Stmt { line, kind: StmtKind::Store(own::STATUS.into(), num(line, at), value) }
}

fn arm(line: u32, source: &str, mut body: Vec<Source>, id: usize) -> Res<Vec<Source>> {
    if source == "_" {
        return Err(format!("line {line}: bind the returned owner in both outcome arms"));
    }
    let from = format!("pel__outcome_value_{id}");
    body.insert(0, Source::Move(line, source.into(), from, format!("pel__outcome_bind_{id}")));
    Ok(body)
}

fn identity(line: u32, args: &[Expr]) -> Res<usize> {
    let mut moves = args.iter().filter_map(|a| match &a.kind {
        ExprKind::Call(op, mark) if Pass::of_marker(op) == Some(Pass::Move) => Some(mark),
        _ => None,
    });
    if let Some([_, Expr { kind: ExprKind::Num(pos), .. }]) = moves.next().map(Vec::as_slice) {
        if moves.next().is_none() {
            return Ok(*pos as usize);
        }
    }
    Err(format!("line {line}: an outcome call needs one moved owner"))
}

impl State {
    pub(super) fn return_result(&mut self, line: u32, result: &Expr, out: &mut Vec<Stmt>) -> Res<()> {
        let (name, args) = match &result.kind {
            ExprKind::Call(f, args) => (f, args),
            ExprKind::Make(t, f, args) if t == "Result" => (f, args),
            _ => return Err(format!("line {line}: return Ok(owner) or Err(owner, code)")),
        };
        let (returned, tag, code) = match (name.as_str(), args.as_slice()) {
            ("Ok", [owner]) => (owner, 0, num(line, 0)),
            ("Err", [owner, error]) => {
                self.scalar_value(line, error)?;
                let local = "pel__outcome_code";
                out.push(scalar(line, local.into(), error.clone()));
                (owner, 1, cast(line, var(line, local), "u64"))
            }
            _ => return Err(format!("line {line}: return Ok(owner) or Err(owner, code)")),
        };
        out.push(store(line, 0, num(line, tag)));
        out.push(store(line, 1, code));
        self.give_back(line, returned, out)
    }

    fn error_owner(&self, line: u32) -> Res<String> {
        let (pool, what) = self.give.as_ref().unwrap();
        let mut candidates = self.owners.iter().filter(|o| &o.pool == pool && matches!(o.start.kind, ExprKind::Num(0))
                && self.whole.contains(&o.end) && !o.relocatable);
        Ok(candidates.next().filter(|_| candidates.next().is_none())
                .ok_or_else(|| format!("line {line}: ? needs the current owner of {what} on the error path"))?.name.clone())
    }

    fn view_choice(&mut self, line: u32, f: &str, args: Vec<Expr>, out: &mut Vec<Stmt>) -> Res<super::super::origins::Choice> {
        let choice = self.origins.choice(line, f, args)?;
        for requirement in &choice.requirements {
            let kind = self.code(line, StmtKind::Assert(requirement.clone()))?.0;
            out.push(Stmt { line, kind });
        }
        Ok(choice)
    }

    pub(super) fn propagate_view(&mut self, line: u32, name: String, f: &str, args: Vec<Expr>, out: &mut Vec<Stmt>) -> Res<()> {
        let choice = self.view_choice(line, f, args, out)?;
        let values = if self.bound.contains(own::VALUE_STATUS) {
            vec![choice.code]
        } else if self.give.is_some() && self.bound.contains(own::STATUS) {
            vec![var(line, &self.error_owner(line)?), choice.code]
        } else {
            return Err(format!("line {line}: ? on a fallible view requires a Result return type"));
        };
        let error = Expr { line, kind: ExprKind::Call("Err".into(), values) };
        let early = vec![Source::Code(line, StmtKind::Return(error))];
        let branch = self.code(line, StmtKind::If(choice.failure, early, vec![]))?.0;
        out.push(Stmt { line, kind: branch });
        let binding = self.code(line, StmtKind::Let(false, name, None, choice.borrow))?.0;
        out.push(Stmt { line, kind: binding });
        Ok(())
    }

    pub(super) fn match_view(
        &mut self, line: u32, f: &str, args: Vec<Expr>, arms: Vec<(Pattern, Vec<Source>)>, out: &mut Vec<Stmt>
    ) -> Res<bool> {
        let choice = self.view_choice(line, f, args, out)?;
        let (mut ok, mut err) = (None, None);
        for (pat, mut body) in arms {
            if !pat.of.is_empty() && pat.of != "Result" {
                return Err(format!("line {line}: expected Result variants"));
            }
            let [x] = pat.binds.as_slice() else {
                return Err(format!("line {line}: a view result arm needs one binding"));
            };
            let (arm, ty, init) = match pat.variant.as_str() {
                "Ok" if ok.is_none() && x != "_" => (&mut ok, None, choice.borrow.clone()),
                "Err" if err.is_none() => (&mut err, Some("usize".into()), choice.code.clone()),
                _ => return Err(format!("line {line}: match Ok(view) and Err(code) once each")),
            };
            let name = if x == "_" { "pel__outcome_discard".into() } else { x.clone() };
            body.insert(0, Source::Code(line, StmtKind::Let(false, name, ty, init)));
            *arm = Some(body);
        }
        let (Some(yes), Some(no)) = (err, ok) else {
            return Err(format!("line {line}: handle both Ok and Err"));
        };
        let (kind, live) = self.code(line, StmtKind::If(choice.failure, yes, no))?;
        out.push(Stmt { line, kind });
        Ok(live)
    }

    pub(super) fn propagate(&mut self, line: u32, name: String, call: Expr, out: &mut Vec<Stmt>) -> Res<()> {
        if self.give.is_none() || !self.bound.contains(own::STATUS) {
            return Err(format!("line {line}: ? requires an owning Result return type"));
        }
        let ExprKind::Call(f, mut args) = call.kind else {
            return Err(format!("line {line}: ? needs an outcome call"));
        };
        if args.iter().all(|a| marked(a).is_none()) {
            let owner = self.error_owner(line)?;
            self.value_call(line, name.clone(), f.clone(), args, own::STATUS, out)?;
            self.scalar_outcomes.insert(name, (line, f));
            return self.propagate_failure(line, &owner, out);
        }
        identity(line, &args)?;
        args.push(var(line, own::STATUS));
        self.pass(line, name.clone(), f, args, out)?;
        self.propagate_failure(line, &name, out)
    }

    fn propagate_failure(&self, line: u32, name: &str, out: &mut Vec<Stmt>) -> Res<()> {
        let test = bin(line, "!=", load(line, own::STATUS, 0), num(line, 0));
        let mut failure = self.clone();
        let mut early = vec![];
        failure.give_back(line, &var(line, name), &mut early)?;
        failure.cleanup_return(&mut early)?;
        out.push(Stmt { line, kind: StmtKind::If(test, early, vec![]) });
        Ok(())
    }

    pub(super) fn match_result(
        &mut self, line: u32, f: String, mut args: Vec<Expr>, arms: Vec<(Pattern, Vec<Source>)>, out: &mut Vec<Stmt>,
    ) -> Res<bool> {
        let id = identity(line, &args)?;
        let slot = format!("pel__outcome_slot_{id}");
        let (mut ok, mut err) = (None, None);
        for (pat, body) in arms {
            if !pat.of.is_empty() && pat.of != "Result" {
                return Err(format!("line {line}: expected Result variants"));
            }
            match (pat.variant.as_str(), pat.binds.as_slice()) {
                ("Ok", [x]) if ok.is_none() => ok = Some(arm(line, x, body, id)?),
                ("Err", [x, code]) if err.is_none() && x != code => {
                    let mut body = arm(line, x, body, id)?;
                    if code != "_" {
                        let reason = cast(line, load(line, &slot, 1), "usize");
                        let let_code = StmtKind::Let(false, code.clone(), Some("usize".into()), reason);
                        body.insert(1, Source::Code(line, let_code));
                    }
                    err = Some(body);
                }
                _ => return Err(format!("line {line}: match Ok(owner) and Err(owner, code) once each")),
            }
        }
        let (Some(yes), Some(no)) = (ok, err) else {
            return Err(format!("line {line}: both Ok and Err must handle the returned owner"));
        };
        let (array, _) = self.code(line, StmtKind::Array(slot.clone(), 2, true))?;
        out.push(Stmt { line, kind: array });
        for index in 0..2 {
            out.push(Stmt { line, kind: StmtKind::Store(slot.clone(), num(line, index), num(line, 0)) });
        }
        args.push(var(line, &slot));
        self.pass(line, format!("pel__outcome_value_{id}"), f, args, out)?;
        let test = bin(line, "==", load(line, &slot, 0), num(line, 0));
        let (kind, live) = self.code(line, StmtKind::If(test, yes, no))?;
        out.push(Stmt { line, kind });
        Ok(live)
    }
}

pub(super) fn value_patterns(arms: &[(Pattern, Vec<Source>)], names: &crate::tags::OutcomeNames) -> bool {
    !arms.is_empty() && !names.user_defined(arms.iter().any(|(p, _)| !p.of.is_empty())) && arms.iter().all(|(p, _)| {
        (p.of.is_empty() || p.of == "Result") && matches!(p.variant.as_str(), "Ok" | "Err")
    })
}

impl State {
    pub(super) fn return_value(&mut self, line: u32, result: &Expr, out: &mut Vec<Stmt>) -> Res<()> {
        let (name, args) = match &result.kind {
            ExprKind::Call(f, args) => (f, args),
            ExprKind::Make(t, f, args) if t == "Result" => (f, args),
            _ => return Err(format!("line {line}: return Ok(value) or Err(code)")),
        };
        let (value, tag, code) = match (name.as_str(), args.as_slice()) {
            ("Ok", [value]) => (value.clone(), 0, num(line, 0)),
            ("Err", [error]) => {
                let local = "pel__outcome_code";
                let init = StmtKind::Let(false, local.into(), Some("usize".into()), error.clone());
                out.push(Stmt { line, kind: self.code(line, init)?.0 });
                (num(line, 0), 1, cast(line, var(line, local), "u64"))
            }
            _ => return Err(format!("line {line}: return Ok(value) or Err(code)")),
        };
        for (i, field) in [num(line, tag), code].into_iter().enumerate() {
            out.push(Stmt { line, kind: StmtKind::Store(own::VALUE_STATUS.into(), num(line, i), field) });
        }
        out.push(Stmt { line, kind: self.code(line, StmtKind::Return(value))?.0 });
        Ok(())
    }

    fn value_call(&mut self, line: u32, name: String, f: String, mut args: Vec<Expr>, slot: &str, out: &mut Vec<Stmt>) -> Res<()> {
        if args.iter().any(|a| marked(a).is_some()) {
            return Err(format!("line {line}: a scalar Result call cannot transfer an owner"));
        }
        args.push(var(line, slot));
        let call = Expr { line, kind: ExprKind::Call(f, args) };
        let init = StmtKind::Let(false, name, None, call);
        out.push(Stmt { line, kind: self.code(line, init)?.0 });
        Ok(())
    }

    pub(super) fn propagate_value(&mut self, line: u32, name: String, call: Expr, out: &mut Vec<Stmt>) -> Res<()> {
        let ExprKind::Call(f, args) = call.kind else {
            return Err(format!("line {line}: ? needs a scalar Result call"));
        };
        self.value_call(line, name, f, args, own::VALUE_STATUS, out)?;
        self.records.complete(line)?;
        let test = bin(line, "!=", load(line, own::VALUE_STATUS, 0), num(line, 0));
        let mut early = vec![Stmt { line, kind: StmtKind::Return(num(line, 0)) }];
        self.clone().cleanup_return(&mut early)?;
        out.push(Stmt { line, kind: StmtKind::If(test, early, vec![]) });
        Ok(())
    }

    pub(super) fn match_value(
        &mut self, line: u32, f: String, args: Vec<Expr>, arms: Vec<(Pattern, Vec<Source>)>, out: &mut Vec<Stmt>,
    ) -> Res<bool> {
        let mut id = self.bound.len();
        while self.bound.contains(&format!("pel__outcome_word_{id}")) {
            id += 1;
        }
        let slot = format!("pel__outcome_word_{id}");
        let value = format!("pel__outcome_scalar_{id}");
        let (mut ok, mut err) = (None, None);
        for (pat, mut body) in arms {
            let (arm, binding) = match pat.variant.as_str() {
                "Ok" if ok.is_none() => (&mut ok, var(line, &value)),
                "Err" if err.is_none() => (&mut err, cast(line, load(line, &slot, 1), "usize")),
                _ => return Err(format!("line {line}: match Ok(value) and Err(code) once each")),
            };
            let [x] = pat.binds.as_slice() else {
                return Err(format!("line {line}: each scalar Result arm needs one binding"));
            };
            if x != "_" {
                body.insert(0, Source::Code(line, StmtKind::Let(false, x.clone(), None, binding)));
            }
            *arm = Some(body);
        }
        let (Some(yes), Some(no)) = (ok, err) else {
            return Err(format!("line {line}: handle both Ok and Err"));
        };
        let array = self.code(line, StmtKind::Array(slot.clone(), 2, true))?.0;
        out.push(Stmt { line, kind: array });
        for i in 0..2 {
            out.push(Stmt { line, kind: StmtKind::Store(slot.clone(), num(line, i), num(line, 0)) });
        }
        self.value_call(line, value, f, args, &slot, out)?;
        let test = bin(line, "==", load(line, &slot, 0), num(line, 0));
        let (kind, live) = self.code(line, StmtKind::If(test, yes, no))?;
        out.push(Stmt { line, kind });
        Ok(live)
    }
}
