use super::super::descriptor::{num, Field};
use super::*;
use std::cell::Cell;
use std::rc::Rc;

type RefId = Rc<Cell<usize>>;

#[derive(Clone, Default)]
pub(super) struct Views {
    next: RefId,
    loop_empty: BTreeSet<String>,
}

impl Views {
    fn id(&self) -> usize {
        let id = self.next.get();
        self.next.set(id + 1);
        id
    }

    fn fresh(&self, line: u32, f: &Field, old: bool, out: &mut Vec<Stmt>) -> Res<Expr> {
        if old {
            return Err(format!("line {line}: read old({}) in a contract or invariant", f.path));
        }
        let id = self.id();
        let used = format!("pel__view_{id}_used");
        let view = format!("pel__view_{id}");
        out.push(scalar(line, used.clone(), f.word(line, 1, false)));
        let source = f.storage.clone().unwrap();
        let part = ExprKind::Part(source, Box::new(num(line, 0)), Box::new(var(line, &used)), false);
        out.push(Stmt { line, kind: StmtKind::Let(false, view.clone(), None, Expr { line, kind: part }) });
        Ok(var(line, &view))
    }
}

impl State {
    pub(super) fn enter_fields(&mut self) {
        self.views.loop_empty.clone_from(&self.records.empty);
    }

    pub(super) fn check_fields(&self, line: u32) -> Res<()> {
        if self.views.loop_empty != self.records.empty {
            return Err(format!("line {line}: loop must preserve the filled owner fields"));
        }
        Ok(())
    }

    fn take_field(&mut self, line: u32, name: &str, path: &str, scratch: &str, out: &mut Vec<Stmt>) -> Res<()> {
        let field = self.records.field(path).unwrap().clone();
        let pool = field.storage.clone().ok_or_else(|| format!("line {line}: {path} does not hold an owner"))?;
        if !self.records.empty.insert(path.to_string()) {
            return Err(format!("line {line}: {path} is empty after move"));
        }
        out.push(Stmt { line, kind: StmtKind::Call("#take_field".into(), vec![var(line, &pool)]) });
        self.adopt(line, name.to_owned(), pool, field.word(line, 1, false), true, scratch, out)
    }

    fn put_field(&mut self, line: u32, path: &str, value: &Expr, out: &mut Vec<Stmt>) -> Res<()> {
        let field = self.records.field(path).unwrap().clone();
        let owner = match &value.kind {
            ExprKind::Call(op, args) if op == Pass::Move.marker() => match args.as_slice() {
                [Expr { kind: ExprKind::Var(name), .. }, Expr { kind: ExprKind::Num(_), .. }] => name,
                _ => return Err(format!("line {line}: invalid move into {path}")),
            },
            _ => return Err(format!("line {line}: refill {path} with move and its original owner")),
        };
        if !self.records.empty.remove(path) {
            return Err(format!("line {line}: cannot overwrite the live owner in {path}"));
        }
        let (data, header, slot) = (field.storage.clone().unwrap(), field.header.clone(), field.slot + 1);
        let (_, taken) = self.consume(line, owner, None, out)?;
        let length = taken.length.ok_or_else(|| format!("line {line}: {owner} is not a buffer"))?;
        if data != taken.pool || taken.relocatable || !self.whole.contains(&taken.end) || !matches!(taken.start.kind, ExprKind::Num(0)) {
            return Err(format!("line {line}: {owner} must still own the original storage of {path}"));
        }
        out.push(Stmt { line, kind: StmtKind::Store(header, num(line, slot), var(line, &length)) });
        Ok(())
    }

    fn field_range(&self, e: &mut Expr, out: &mut Vec<Stmt>) -> Res<bool> {
        let line = e.line;
        let ExprKind::Part(path, lo, hi, _) = &mut e.kind else { return Ok(false) };
        let Some(field) = self.records.field(path) else { return Ok(false) };
        if field.arena() || field.storage.is_none() {
            return Err(format!("line {line}: {path} is not an owned buffer field"));
        }
        if self.records.empty.contains(path) {
            return Err(format!("line {line}: {path} is empty after move"));
        }
        for bound in [&mut **lo, &mut **hi] {
            let value = self.records.expression(bound, &mut |a, f, old| self.views.fresh(a.line, f, old, out), true)?;
            self.scalar_value(line, &value)?;
            if matches!(value.kind, ExprKind::Num(_) | ExprKind::Var(_)) {
                *bound = value;
            } else {
                let name = format!("pel__view_{}_bound", self.views.id());
                out.push(scalar(line, name.clone(), value));
                *bound = var(line, &name);
            }
        }
        let fits = bin(line, "<=", (**hi).clone(), field.word(line, 1, false));
        out.push(Stmt { line, kind: StmtKind::Assert(fits) });
        *path = field.storage.clone().unwrap();
        Ok(true)
    }

    pub(super) fn fields(&mut self, source: &mut Source, out: &mut Vec<Stmt>) -> Res<bool> {
        if let Source::Reserve(a, Request::Receive(_), _) = source {
            let ExprKind::Call(_, args) = &a.request.kind else {
                return Err(format!("line {}: expected an allocation call", a.line));
            };
            let mut found = args.iter().filter_map(|e| match &e.kind {
                ExprKind::Var(x) if self.records.arena(x).is_some() => Some(x),
                _ => None,
            });
            a.pool = found.next().ok_or_else(|| format!("line {}: an allocation call needs an arena argument", a.line))?.clone();
            if found.next().is_some() {
                return Err(format!("line {}: use one arena in an allocation call", a.line));
            }
        }
        if self.records.values.is_empty() {
            return Ok(false);
        }
        if let Source::Code(_, StmtKind::Let(_, _, _, e)) = source {
            if self.field_range(e, out)? {
                return Ok(false);
            }
        }
        let records = &self.records;
        let mut access = |e: &Expr, f: &Field, old| self.views.fresh(e.line, f, old, out);
        let mut replace = |e: &mut Expr| -> Res<()> {
            *e = records.expression(e, &mut access, true)?;
            Ok(())
        };
        match source {
            Source::Move(line, name, path, scratch) if records.field(path).is_some() => {
                if records.arena(path).is_some() {
                    return Err(format!("line {line}: cannot move an arena parameter"));
                }
                self.take_field(*line, name, path, scratch, out)?;
                return Ok(true);
            }
            Source::Cleanup(pending) => {
                for (reference, arg) in &mut pending.args {
                    if !*reference {
                        replace(arg)?;
                    }
                }
            }
            Source::Adopt(_, _, _, e, ..) | Source::Propagate(_, _, e) => replace(e)?,
            Source::Reserve(a, step, _) => {
                replace(&mut a.request)?;
                match step {
                    Request::Buffer(e) | Request::Arena(e) => replace(e)?,
                    Request::Window(args) => {
                        replace(&mut args.0)?;
                        replace(&mut args.1)?;
                    }
                    _ => {}
                }
            }
            Source::Update(change) => {
                replace(&mut change.value)?;
                if let Change::Extend(ext) = &mut change.change {
                    match ext {
                        Extension::Within(end) => replace(end)?,
                        Extension::Slice(Some(span)) => {
                            replace(&mut span.0)?;
                            replace(&mut span.1)?;
                        }
                        _ => {}
                    }
                }
            }
            Source::Code(line, kind) => {
                use StmtKind::*;
                match kind {
                    Assign(path, value) if records.field(path).is_some() && records.arena(path).is_none() => {
                        let field = records.field(path).unwrap();
                        if field.storage.is_some() {
                            self.put_field(*line, path, value, out)?;
                            return Ok(true);
                        }
                        replace(value)?;
                        *kind = Store(field.header.clone(), num(*line, field.slot), value.clone());
                    }
                    Let(_, name, _, _) | Assign(name, _) | Array(name, ..) if records.record(name).is_some() => {
                        return Err(format!("line {line}: cannot replace the owner record {name}"));
                    }
                    Store(path, _, _) if records.field(path).is_some() || records.record(path).is_some() => {
                        return Err(format!("line {line}: move the buffer out of {path} before writing it"));
                    }
                    Let(_, _, _, e) | Assign(_, e) | If(e, ..) | Match(e, _) => replace(e)?,
                    Return(e) => {
                        records.complete(*line)?;
                        replace(e)?;
                    }
                    ReturnUnit => records.complete(*line)?,
                    Store(_, i, e) => {
                        replace(i)?;
                        replace(e)?;
                    }
                    Assert(e) => *e = records.contract(e)?,
                    While(c, inv, measure, _) => {
                        *c = records.expression(c, &mut |e, _, _| {
                            Err(format!("line {}: read the buffer through a local owner in a loop condition", e.line))
                        }, false)?;
                        for fact in inv {
                            *fact = records.contract(fact)?;
                        }
                        *measure = records.contract(measure)?;
                    }
                    Call(_, args) => *args = records.arguments(args, &mut access)?,
                    Break | Array(..) => {}
                }
            }
            _ => {}
        }
        Ok(false)
    }
}
