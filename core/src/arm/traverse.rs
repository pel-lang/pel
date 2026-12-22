use super::{bind, Cmp, Exits, Insn, Model, Outcome, Selection, Test};

type Code = Vec<Insn<usize>>;
type Jump = fn(u32) -> Insn<usize>;

struct Exit<'a> {
    from: usize,
    op: Jump,
    pending: Selection,
    body: &'a Outcome,
}

fn continues(e: &Outcome) -> bool {
    match e {
        Outcome::Next(..) => true,
        Outcome::Case(_, a, b) => continues(a) || continues(b),
        _ => false,
    }
}

impl Selection {
    pub(super) fn conditional(
        &mut self,
        m: &Model,
        t: Test,
        out: &mut Code,
    ) -> Result<(usize, Jump), String> {
        let a = self.compute(m, t.0, out)?;
        let b = self.compute(m, t.2, out)?;
        let (x, y, op): (usize, usize, Jump) = match t.1 {
            Cmp::Eq => (a, b, Insn::Beq),
            Cmp::Ne => (a, b, Insn::Bne),
            Cmp::Ge => (a, b, Insn::Bhs),
            Cmp::Lt => (a, b, Insn::Blo),
            Cmp::Le => (b, a, Insn::Bhs),
            Cmp::Gt => (b, a, Insn::Blo),
        };
        out.push(Insn::Cmp(x, y));
        let i = out.len();
        out.push(op(0));
        Ok((i, op))
    }
    fn iteration<'a>(
        mut self,
        m: &Model,
        e: &'a Outcome,
        out: &mut Code,
        deferred: &mut Vec<Exit<'a>>,
        targets: &mut Exits,
    ) -> Result<(), String> {
        match e {
            Outcome::Next(slots, v) => {
                let writes = if self.order(m, e, out)? {
                    Vec::new()
                } else {
                    self.writes(m, *v, out)?
                };
                let mut pending = Vec::new();
                for (n, &x) in slots.iter().enumerate() {
                    let value = self.compute(m, x, out)?;
                    if value != 8 + n {
                        pending.push((8 + n, value));
                    }
                }
                out.extend(writes);
                while let Some(&(d, src)) = pending
                    .iter()
                    .find(|&&(d, _)| !pending.iter().any(|&(_, r)| r == d))
                {
                    out.push(Insn::Mov(d, src));
                    pending.retain(|&(dst, _)| dst != d);
                }
                while let Some((d, src)) = pending.pop() {
                    let temp = 16 + out.len();
                    out.push(Insn::Mov(temp, d));
                    out.push(Insn::Mov(d, src));
                    for (_, r) in &mut pending {
                        if *r == d {
                            *r = temp;
                        }
                    }
                }
                targets.advance.push(out.len());
                out.push(Insn::Jump(0));
            }
            Outcome::Case(t, a, b) if continues(a) || continues(b) => {
                self.order(m, e, out)?;
                if super::pattern::guard(m, *t) {
                    let mut success = self.clone();
                    let (rejected, _) = success.match_tests(m, t.0, out)?;
                    success.iteration(m, a, out, deferred, targets)?;
                    super::pattern::join(out, rejected);
                    return self.iteration(m, b, out, deferred, targets);
                }
                let (hot, cold, guard) = if continues(a) {
                    (a, b, t.invert())
                } else {
                    (b, a, *t)
                };
                let (from, op) = self.conditional(m, guard, out)?;
                if continues(cold) {
                    self.clone().iteration(m, hot, out, deferred, targets)?;
                    out[from] = op(((out.len() - from) * 4) as u32);
                    self.iteration(m, cold, out, deferred, targets)?;
                } else {
                    deferred.push(Exit {
                        from,
                        op,
                        pending: self.clone(),
                        body: cold,
                    });
                    self.iteration(m, hot, out, deferred, targets)?;
                }
            }
            _ => return self.lower(m, e, out, targets),
        }
        Ok(())
    }
    pub(super) fn traverse(
        self,
        m: &Model,
        length: usize,
        step: &Outcome,
        finish: &Outcome,
        out: &mut Code,
        targets: &mut Exits,
    ) -> Result<(), String> {
        let mut exits = Vec::new();
        let enter = out.len();
        out.push(Insn::Jump(0));
        self.clone().iteration(m, step, out, &mut exits, targets)?;
        bind(out, &mut targets.advance, false);
        out[enter] = Insn::Jump(((out.len() - enter) * 4) as u32);
        out.push(Insn::Cmp(8, length));
        out.push(Insn::Repeat(((out.len() - enter - 1) * 4) as u32));
        let exit_point = out.len();
        self.lower(m, finish, out, targets)?;
        for exit in exits {
            let shared = !m.signature.has_writes() && exit.body == finish;
            let target = if shared { exit_point } else { out.len() };
            out[exit.from] = (exit.op)(((target - exit.from) * 4) as u32);
            if !shared {
                exit.pending.lower(m, exit.body, out, targets)?;
            }
        }
        Ok(())
    }
}
