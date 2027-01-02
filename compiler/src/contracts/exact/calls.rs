use super::{Checks, Expr, Output, Path, Result, LIMIT, UNSUPPORTED};
use crate::ir::{Actual, End, Graph, Op, Step, WORD};
use crate::tree::{Binary, Type};

pub(super) fn run(
    g: &Graph,
    functions: &[Graph],
    entry: Path,
    out: &mut Output,
    outputs: &[(usize, Expr)],
) -> Result<()> {
    let mut walk = Walk {
        functions,
        outputs,
        remaining: 128,
        stack: Vec::new(),
    };
    walk.body(g, entry, out)?;
    Ok(())
}

struct Walk<'a> {
    functions: &'a [Graph],
    outputs: &'a [(usize, Expr)],
    remaining: usize,
    stack: Vec<super::bounds::Site>,
}

struct Exit {
    guard: Option<Expr>,
    slots: Vec<Option<Expr>>,
    value: Option<Expr>,
    status: Option<Expr>,
}

impl Walk<'_> {
    fn invoke(
        &mut self,
        path: &Path,
        step: &Step,
        at: (usize, usize),
        out: &mut Output,
    ) -> Result<Vec<Path>> {
        let Op::Call(id, args) = &step.op else {
            return Err(UNSUPPORTED);
        };
        let target = self.functions.get(*id).ok_or(UNSUPPORTED)?;
        let sig = &target.sig;
        if !(target.exact_signature(out.checks.is_none())
            || out.checks.is_none()
                && (target.signed_signature()
                    || (target.record_signature() && sig.output.is_none())))
            || target.require_plain_image().is_err()
            || target.contract.selected.is_some()
            || !target.iterations.is_empty()
            || sig.inputs.len() != args.len()
            || step.value.is_some() != sig.result.value().is_some()
            || step.error.is_some() != sig.result.fails()
        {
            return Err(UNSUPPORTED);
        }
        if self.stack.len() >= 8 || target.regs.len() > 512 || target.places.len() > 128 {
            return Err(LIMIT);
        }
        let mut entry = Path::new(target);
        entry.guard = path.guard.clone();
        let mut edits = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            let input = match arg {
                Actual::Value(v)
                    if !sig.by_address[i] && !matches!(sig.inputs[i], Type::View(_, true)) =>
                {
                    path.get(v)?
                }
                Actual::Edit(p) if sig.by_address[i] && sig.inputs[i].number() => {
                    if edits.iter().any(|&(_, prior)| prior == p) {
                        return Err(UNSUPPORTED);
                    }
                    edits.push((i, p));
                    path.slots
                        .get(p)
                        .and_then(Clone::clone)
                        .ok_or(UNSUPPORTED)?
                }
                _ => return Err(UNSUPPORTED),
            };
            entry.slots[i] = Some(input);
        }
        let mut continuations = Vec::new();
        self.stack.push((at.0, at.1, *id));
        let returned = self.body(target, entry, out)?;
        self.stack.pop();
        for done in returned {
            let mut next = path.clone();
            next.guard = done.guard;
            for &(i, p) in &edits {
                next.slots[p] = Some(done.slots[i].clone().ok_or(UNSUPPORTED)?);
            }
            if let Some(slot) = step.value {
                next.values[slot] = done.value;
            }
            if let Some(slot) = step.error {
                next.values[slot] = done.status;
            }
            continuations.push(next);
        }
        Ok(continuations)
    }

    fn complete(
        &self,
        out: &mut Output,
        exits: &mut Vec<Exit>,
        path: Path,
        value: Option<Expr>,
        status: Option<Expr>,
    ) -> Result<()> {
        if self.stack.is_empty() {
            if let Some(checks) = &mut out.checks {
                if status.is_some_and(|s| !matches!(s.term.node, super::Node::Literal(n) if n != 0))
                {
                    checks.success.push(super::bounds::Exit {
                        guard: path.guard.map(|g| g.term),
                        value: value.map(|v| v.term),
                    });
                }
                return Ok(());
            }
            path.returns(out, value, status, self.outputs)
        } else {
            exits.push(Exit {
                guard: path.guard,
                slots: path.slots,
                value,
                status,
            });
            Ok(())
        }
    }

    fn body(&mut self, g: &Graph, entry: Path, out: &mut Output) -> Result<Vec<Exit>> {
        let sig = &g.sig;
        let mut work = vec![(0, 0, entry)];
        let mut exits = Vec::new();
        let mut returns = 0;
        'next: while let Some((index, at, mut path)) = work.pop() {
            if path.impossible {
                continue;
            }
            self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
            if returns >= 32 {
                return Err(LIMIT);
            }
            let block = &g.blocks[index];
            let checked = match block.end {
                End::Branch(test, yes, no) => crate::ir::checked_success(block, test)
                    .filter(|s| !matches!(s.op, Op::Call(..)))
                    .map(|s| (s, yes, no)),
                _ => None,
            };
            let n = block.steps.len() - if checked.is_some() { 3 } else { 0 };
            for (i, step) in block.steps[..n].iter().enumerate().skip(at) {
                if let Op::Publish(values) = &step.op {
                    if !self.stack.is_empty()
                        || i + 1 != n
                        || !matches!(block.end, End::Return(None, None))
                    {
                        return Err(UNSUPPORTED);
                    }
                    super::boundary::publish(g, &path, out, values)?;
                    returns += 1;
                    continue 'next;
                }
                if matches!(step.op, Op::Call(..)) {
                    let next = self.invoke(&path, step, (index, i), out)?;
                    work.extend(next.into_iter().rev().map(|p| (index, i + 1, p)));
                    continue 'next;
                }
                if step.error.is_some() {
                    return Err(UNSUPPORTED);
                }
                if let Op::Guard(v) = step.op {
                    if !self.stack.is_empty() {
                        path.require(out, path.get(v)?)?;
                        continue;
                    }
                }
                path.step(g, step, out)?;
            }
            if let Some((step, yes, no)) = checked {
                let fail = &g.blocks[no];
                let ty = g.regs[step.value.ok_or(UNSUPPORTED)?].ty;
                let supported = match step.op {
                    Op::Binary(
                        Binary::Add
                        | Binary::Sub
                        | Binary::Mul
                        | Binary::Div
                        | Binary::Mod
                        | Binary::Shl
                        | Binary::Shr,
                        _,
                        _,
                    ) => ty == WORD,
                    Op::Locate(..) | Op::Fits(_) => true,
                    Op::Convert(_) | Op::Signed(..) => out.checks.is_none(),
                    _ => false,
                };
                let status = step.error.ok_or(UNSUPPORTED)?;
                if !supported || g.regs[status].ty != WORD {
                    return Err(UNSUPPORTED);
                }
                let propagates =
                    fail.steps.is_empty() && matches!(fail.end, End::Fail(v) if v == status);
                if propagates && !sig.result.fails() {
                    path.step(g, step, out)?;
                    work.push((yes, 0, path));
                } else {
                    let caught = matches!(fail.steps.as_slice(), [Step { op: Op::Bind(_, v), error: None, value: None, .. }] if *v == status)
                        && matches!(fail.end, End::Jump(_));
                    if !propagates && !caught {
                        return Err(UNSUPPORTED);
                    }
                    let mut failed = Vec::new();
                    path.value(
                        g,
                        step,
                        &mut Checks::Recover {
                            status,
                            failed: &mut failed,
                        },
                    )?;
                    if let Some(checks) = &mut out.checks {
                        checks.record(&self.stack, status, failed.iter().all(|p| p.impossible));
                    }
                    if failed.is_empty() {
                        return Err(UNSUPPORTED);
                    }
                    path.values[status] = Some(Expr::word(0));
                    work.push((yes, 0, path));
                    work.extend(failed.into_iter().rev().map(|p| (no, 0, p)));
                }
                continue;
            }
            match block.end {
                End::Jump(next) => work.push((next, 0, path)),
                End::Branch(test, yes, no) => {
                    let guard = path.get(test)?;
                    let mut other = path.clone();
                    other.enter(guard.opposite())?;
                    path.enter(guard)?;
                    work.push((no, 0, other));
                    work.push((yes, 0, path));
                }
                End::Return(value, status) => {
                    if value.is_some() != sig.result.value().is_some()
                        || status.is_some() != sig.result.fails()
                    {
                        return Err(UNSUPPORTED);
                    }
                    let value = value.map(|v| path.get(v)).transpose()?;
                    let status = status.map(|e| path.get(e)).transpose()?;
                    self.complete(out, &mut exits, path, value, status)?;
                    returns += 1;
                }
                End::Fail(code) if sig.result.fails() => {
                    let value = sig.result.value().map(|_| Expr::word(0));
                    let code = path.get(code)?;
                    self.complete(out, &mut exits, path, value, Some(code))?;
                    returns += 1;
                }
                _ => return Err(UNSUPPORTED),
            }
        }
        if returns == 0 {
            return Err(UNSUPPORTED);
        }
        Ok(exits)
    }
}
