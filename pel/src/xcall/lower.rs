use super::*;

#[derive(Clone, Copy, PartialEq)]
enum Value {
    Id(usize),
    Imm(u64),
}

#[derive(Clone)]
struct Binding {
    kind: Param,
    words: Vec<Value>,
}

enum Op {
    Call(String),
    Binary(&'static str),
    Return,
}

struct Statement {
    op: Op,
    args: Vec<Value>,
    dest: usize,
}

struct Lower<'a> {
    signatures: &'a Signatures,
    locals: HashMap<String, Binding>,
    last: Vec<usize>,
    statements: Vec<Statement>,
    depth: usize,
}

impl Lower<'_> {
    fn emit(&mut self, op: Op, args: Vec<Value>) -> Value {
        for value in &args {
            if let Value::Id(id) = *value {
                self.last[id] = self.statements.len() + 1;
            }
        }
        let dest = self.last.len();
        self.last.push(0);
        self.statements.push(Statement { op, args, dest });
        Value::Id(dest)
    }

    fn slice(&self, e: &Expr) -> Res<&Binding> {
        if let ExprKind::Var(name) = &e.kind {
            if let Some(b) = self.locals.get(name).filter(|b| b.kind != Param::Word) {
                return Ok(b);
            }
        }
        Err(format!(
            "line {}: x86_calls needs a shared slice argument",
            e.line
        ))
    }

    fn expr(&mut self, e: &Expr) -> Res<Value> {
        let err = |why: &str| format!("line {}: x86_calls {why}", e.line);
        match &e.kind {
            ExprKind::Var(name) => self
                .locals
                .get(name)
                .filter(|b| b.kind == Param::Word)
                .map(|b| b.words[0])
                .ok_or_else(|| err(&format!("needs a scalar value for {name}"))),
            ExprKind::Len(arg) => Ok(self.slice(arg)?.words[1]),
            ExprKind::Num(n) => u64::try_from(*n)
                .map(Value::Imm)
                .map_err(|_| err("literal exceeds 64 bits")),
            ExprKind::Call(name, args) => {
                let sig = self.signatures.get(name).ok_or_else(|| {
                    err(&format!(
                        "requires a nonrecursive compiled callee for {name}"
                    ))
                })?;
                if sig.params.len() != args.len() {
                    return Err(err(&format!("argument count differs for {name}")));
                }
                self.depth = self.depth.max(sig.need);
                let mut values = Vec::new();
                for (param, arg) in sig.params.iter().zip(args) {
                    if *param == Param::Word {
                        values.push(self.expr(arg)?);
                    } else {
                        let src = self.slice(arg)?;
                        if src.kind != *param {
                            return Err(err(&format!("slice element types differ for {name}")));
                        }
                        values.extend_from_slice(&src.words);
                    }
                }
                Ok(self.emit(Op::Call(name.clone()), values))
            }
            ExprKind::Bin(op @ ("+" | "-" | "&" | "|" | "^"), x, y) => {
                let x = self.expr(x)?;
                let y = self.expr(y)?;
                Ok(self.emit(Op::Binary(op), vec![x, y]))
            }
            ExprKind::Cast(x, ty) if ty == "usize" || ty == "u64" => self.expr(x),
            _ => Err(err(
                "needs word expressions, slice lengths or calls in a non-leaf function",
            )),
        }
    }
}

#[derive(Default)]
struct Slots {
    regs: [Option<Value>; 12],
    active: HashMap<usize, u8>,
    count: u8,
    insts: Vec<Inst>,
}

impl Slots {
    fn save(&mut self, id: usize, reg: u8) -> Res<()> {
        let slot = (0..15)
            .find(|i| !self.active.values().any(|s| i == s))
            .ok_or("x86_calls supports up to 15 simultaneously live stack words per caller")?;
        self.count = self.count.max(slot + 1);
        self.active.insert(id, slot);
        self.insts.push(Inst::Save(reg, slot));
        Ok(())
    }

    fn copy_of(&self, value: Value) -> Option<u8> {
        self.regs
            .iter()
            .position(|r| *r == Some(value))
            .map(|i| i as u8)
    }

    fn clear(&mut self, reg: u8, keep: impl Fn(usize) -> bool, pending: &[Value]) -> Res<()> {
        let Some(value @ Value::Id(id)) = self.regs[reg as usize].take() else {
            return Ok(());
        };
        if self.active.contains_key(&id) || self.copy_of(value).is_some() {
            return Ok(());
        }
        if keep(id) || pending.contains(&value) {
            if let Some(tmp) = [10, 11].into_iter().find(|&i| self.regs[i].is_none()) {
                self.insts.push(Inst::Move(tmp as u8, reg));
                self.regs[tmp] = Some(value);
            } else {
                self.save(id, reg)?;
            }
        }
        Ok(())
    }

    fn prepare(&mut self, step: &Statement, keep: impl Fn(usize) -> bool + Copy) -> Res<()> {
        let targets: &[u8] = match &step.op {
            Op::Call(_) => &ARGS,
            Op::Binary(_) => &[0, 2],
            Op::Return => &[0],
        };
        for (i, (&reg, &value)) in targets.iter().zip(&step.args).enumerate() {
            if self.regs[reg as usize] == Some(value) {
                continue;
            }
            self.clear(reg, keep, &step.args[i + 1..])?;
            let load = match self.copy_of(value) {
                Some(src) => Inst::Move(reg, src),
                None => match value {
                    Value::Id(id) => Inst::Fill(
                        reg,
                        *self.active.get(&id).ok_or("missing x86-64 stack value")?,
                    ),
                    Value::Imm(w) => Inst::Literal(reg, w),
                },
            };
            self.insts.push(load);
            self.regs[reg as usize] = Some(value);
        }
        self.active.retain(|&id, _| keep(id));
        match &step.op {
            Op::Call(name) => {
                for i in 0..self.regs.len() {
                    if let Some(Value::Id(id)) = self.regs[i] {
                        if keep(id) && !self.active.contains_key(&id) {
                            self.save(id, i as u8)?;
                        }
                    }
                }
                self.regs.fill(None);
                self.insts.push(Inst::Call(name.clone()));
            }
            Op::Binary(op) => {
                self.clear(0, keep, &[])?;
                self.insts.push(Inst::Binary(op));
            }
            Op::Return => return Ok(()),
        }
        self.regs[0] = Some(Value::Id(step.dest));
        for reg in &mut self.regs {
            if matches!(*reg, Some(Value::Id(i)) if !keep(i)) {
                *reg = None;
            }
        }
        Ok(())
    }
}

pub(super) fn compile(
    f: &FnDef,
    sig: &Signature,
    signatures: &Signatures,
) -> Res<(Vec<Inst>, usize)> {
    let mut plan = Lower {
        signatures,
        locals: HashMap::new(),
        last: vec![],
        statements: vec![],
        depth: 0,
    };
    for ((name, _), &kind) in f.params.iter().zip(&sig.params) {
        let mut words = Vec::new();
        for _ in 0..if kind == Param::Word { 1 } else { 2 } {
            words.push(Value::Id(plan.last.len()));
            plan.last.push(0);
        }
        plan.locals.insert(name.clone(), Binding { kind, words });
    }
    let params = plan.last.len();
    let mut done = false;
    for stmt in f.body.as_deref().unwrap_or_default() {
        if done {
            return Err(format!("line {}: statement after return", stmt.line));
        }
        match &stmt.kind {
            StmtKind::Let(_, name, _, e) | StmtKind::Assign(name, e) => {
                let value = plan.expr(e)?;
                plan.locals.insert(name.clone(), Binding { kind: Param::Word, words: vec![value] });
            }
            StmtKind::Return(e) => {
                let value = plan.expr(e)?;
                plan.emit(Op::Return, vec![value]);
                done = true;
            }
            _ => return Err(format!("line {}: x86_calls needs straight-line bindings and a return in a non-leaf function", stmt.line)),
        }
    }
    if !done {
        return Err("x86_calls needs a return".into());
    }
    let mut slots = Slots::default();
    for (id, &reg) in ARGS.iter().take(params).enumerate() {
        slots.regs[reg as usize] = Some(Value::Id(id));
    }
    for (index, step) in plan.statements.iter().enumerate() {
        slots.prepare(step, |id| plan.last[id] > index + 1)?;
    }
    let frame = 8 + 16 * (slots.count / 2);
    slots.insts.insert(0, Inst::Frame(frame));
    slots.insts.push(Inst::Release(frame));
    slots.insts.push(Inst::Ret);
    Ok((slots.insts, frame as usize + 8 + plan.depth))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plan(signatures: &Signatures) -> Lower<'_> {
        Lower {
            signatures,
            locals: HashMap::new(),
            last: vec![0; ARGS.len()],
            statements: vec![],
            depth: 0,
        }
    }

    fn simulate(plan: Lower<'_>) {
        let mut slots = Slots::default();
        let mut regs = [None; 12];
        let mut stack = [None; 15];
        for (id, reg) in ARGS.iter().enumerate() {
            slots.regs[*reg as usize] = Some(Value::Id(id));
            regs[*reg as usize] = Some(Value::Id(id));
        }
        for (at, step) in plan.statements.iter().enumerate() {
            let start = slots.insts.len();
            slots.prepare(step, |id| plan.last[id] > at + 1).unwrap();
            let mut done = false;
            for op in &slots.insts[start..] {
                assert!(!done);
                match *op {
                    Inst::Move(d, s) => regs[d as usize] = regs[s as usize],
                    Inst::Literal(d, n) => regs[d as usize] = Some(Value::Imm(n)),
                    Inst::Save(r, i) => stack[i as usize] = regs[r as usize],
                    Inst::Fill(r, i) => regs[r as usize] = stack[i as usize],
                    Inst::Call(ref name) => {
                        assert!(matches!(&step.op, Op::Call(target) if target == name));
                        for (&r, &arg) in ARGS.iter().zip(&step.args) {
                            assert!(
                                regs[r as usize] == Some(arg),
                                "wrong call argument at step {at}"
                            );
                        }
                        regs.fill(None);
                        regs[0] = Some(Value::Id(step.dest));
                        done = true;
                    }
                    Inst::Binary(op) => {
                        assert!(matches!(&step.op, Op::Binary(kind) if *kind == op));
                        assert!(regs[0] == Some(step.args[0]) && regs[2] == Some(step.args[1]));
                        regs[0] = Some(Value::Id(step.dest));
                        done = true;
                    }
                    _ => panic!("unexpected operation"),
                }
            }
            if matches!(step.op, Op::Return) {
                assert!(regs[0] == Some(step.args[0]));
                continue;
            }
            assert!(done);
            for (&tag, &slot) in &slots.active {
                assert!(stack[slot as usize] == Some(Value::Id(tag)));
            }
            for (i, v) in slots.regs.iter().enumerate() {
                assert!(v.is_none() || *v == regs[i]);
            }
            for (id, &last) in plan.last[..=step.dest].iter().enumerate() {
                if last > at + 1 {
                    assert!(slots.active.contains_key(&id) || regs.contains(&Some(Value::Id(id))));
                }
            }
        }
    }

    #[test]
    fn all_six_argument_arrangements_with_aliases_and_constants() {
        let signatures = Signatures::new();
        for mut choice in 0..7usize.pow(6) {
            let mut p = plan(&signatures);
            let mut args = Vec::new();
            for _ in 0..ARGS.len() {
                let id = choice % 7;
                choice /= 7;
                args.push(if id < 6 {
                    Value::Id(id)
                } else {
                    Value::Imm(u64::MAX)
                });
            }
            p.emit(Op::Call("first".into()), args);
            let result = p.emit(Op::Call("next".into()), (0..6).map(Value::Id).collect());
            p.emit(Op::Return, vec![result]);
            simulate(p);
        }
    }

    #[test]
    fn live_values_across_calls_spills_and_binary_operations() {
        let signatures = Signatures::new();
        for mut seed in 0..128usize {
            let mut next = |n| {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                (seed >> 12) % n
            };
            let mut p = plan(&signatures);
            for i in 0..160 {
                let call = next(4) == 0;
                let op = if call {
                    Op::Call(format!("callee{i}"))
                } else {
                    Op::Binary(["+", "-", "&", "|", "^"][next(5)])
                };
                let mut values = Vec::new();
                for _ in 0..if call { next(7) } else { 2 } {
                    let id = p.last.len() - 1 - next(p.last.len().min(12));
                    values.push(if next(9) == 0 {
                        Value::Imm(id as u64)
                    } else {
                        Value::Id(id)
                    });
                }
                p.emit(op, values);
            }
            p.emit(Op::Return, vec![Value::Id(p.last.len() - 1)]);
            simulate(p);
        }
    }
}
