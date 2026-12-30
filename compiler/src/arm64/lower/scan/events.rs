use super::super::super::machine::*;
use super::super::{single, target, Location, Writer};
use super::{Other, Position, Scan};
use crate::ir::{checked_success, End, Graph, Op, Slot, Value, WORD};
use crate::range::transfer::Scalar;
use crate::tree::{Binary, Type, WordOp};
use std::collections::{BTreeMap, BTreeSet};

struct Plan {
    base: Arg,
    length: Arg,
    key: Arg,
    action: Label,
    current: Value,
    outputs: BTreeSet<Slot>,
    tally: Option<(Slot, bool)>,
}

fn counter(g: &Graph, action: Label, next: Label) -> Option<(Slot, bool)> {
    let b = &g.blocks[action];
    let [x, y, sum, rest @ ..] = b.steps.as_slice() else {
        return None;
    };
    let (slot, a, one) = match (&x.op, &y.op) {
        (&Op::Load(p), Op::Constant(1)) => (p, x.value?, y.value?),
        (Op::Constant(1), &Op::Load(p)) => (p, y.value?, x.value?),
        _ => return None,
    };
    let Op::Binary(op, l, r) = sum.op else {
        return None;
    };
    if g.places[slot].ty != WORD || !((l, r) == (a, one) || (l, r) == (one, a)) {
        return None;
    }
    let (steps, exit, checked) = match (op, b.end) {
        (Binary::Add, End::Branch(test, yes, _))
            if rest.len() == 2 && checked_success(b, test).is_some() =>
        {
            let bind = &g.blocks[yes];
            (&bind.steps[..], bind.end, true)
        }
        (Binary::Word(WordOp::WrapAdd), _) if sum.error.is_none() => (rest, b.end, false),
        _ => return None,
    };
    let [bind] = steps else { return None };
    let End::Jump(to) = exit else { return None };
    let result = sum.value?;
    (matches!(bind.op, Op::Bind(p,v) if (p,v)==(slot,result))
        && crate::range::scan::skips(g, to, next))
    .then_some((slot, checked))
}

struct Carry {
    bits: Reg,
    origin: Reg,
    consume: Label,
    weights: Arg,
}

enum Work {
    Add(Slot),
    Act(Carry),
}

struct Windows {
    resume: Reg,
    high: Arg,
    cc: Cc,
    work: Work,
}

impl Writer<'_, '_> {
    fn event_plan(&self, scan: Scan, head: Label) -> Option<Plan> {
        let it = scan.iteration;
        let action = scan.action?;
        if !scan.masked()
            || !matches!(scan.left.at.index, Position::Current)
            || head <= it.enter
            || self.continuations.contains_key(&head)
            || !matches!(self.locations[it.cursor], Location::Local(_))
        {
            return None;
        }
        let Location::Local([base, length]) = self.locations[scan.left.at.storage] else {
            return None;
        };
        let Other::Scalar(key) = scan.right else {
            return None;
        };
        let (key, changing) = match key {
            Scalar::Literal(n) => (Num(n), None),
            Scalar::Slot(p) => {
                let Location::Local([x, _]) = self.locations[p] else {
                    return None;
                };
                (x, Some(p))
            }
        };
        let g = self.g;
        let header = &g.blocks[head];
        let End::Branch(_, yes, exit) = header.end else {
            return None;
        };
        let read = header.steps.first()?;
        let current = read.value?;
        if yes != it.first
            || !matches!(read.op,Op::Load(p) if p==it.cursor)
            || !matches!(g.blocks[it.next].end,End::Jump(to) if to==head)
        {
            return None;
        }
        let mut todo = vec![action];
        let mut seen = BTreeSet::new();
        let mut loads = BTreeMap::new();
        let mut cells = BTreeMap::new();
        let mut writes = Vec::new();
        while let Some(at) = todo.pop() {
            if !seen.insert(at) || at == exit || at == it.next {
                continue;
            }
            if at == head || at == it.first || at == it.enter {
                return None;
            }
            let b = &g.blocks[at];
            for step in &b.steps {
                match step.op {
                    Op::Constant(_)
                    | Op::Len(_)
                    | Op::Fits(_)
                    | Op::Not(_)
                    | Op::Read(..)
                    | Op::Binary(..) => {}
                    Op::Load(p) => {
                        loads.insert(step.value?, p);
                    }
                    Op::Bind(p, _)
                        if p != it.cursor
                            && Some(p) != changing
                            && g.places[p].ty.scalar()
                            && matches!(self.locations[p], Location::Local(_)) => {}
                    Op::Locate(view, _, access) => {
                        if access.write {
                            cells.insert(step.value?, view);
                        }
                    }
                    Op::Write(cell, _, _) => writes.push(cell),
                    _ => return None,
                }
            }
            match b.end {
                End::Jump(to) => todo.push(to),
                End::Branch(_, a, b) => todo.extend([a, b]),
                End::Return(..) | End::Fail(_) => {}
                End::Open => return None,
            }
        }
        if !seen.contains(&it.next) {
            return None;
        }
        let mut outputs = BTreeSet::new();
        for cell in writes {
            let &p = loads.get(cells.get(&cell)?)?;
            let place = &g.places[p];
            if place.address.is_some() || place.home.is_some() || place.parent.is_some() {
                return None;
            }
            match (place.ty, self.locations[p]) {
                (Type::View(u, true), Location::Local(_))
                | (Type::Buffer(u), Location::Memory(_))
                    if u.integer() => {}
                _ => return None,
            }
            outputs.insert(p);
        }
        let tally = counter(g, action, it.next);
        Some(Plan {
            base,
            length,
            key,
            action,
            current,
            outputs,
            tally,
        })
    }

    fn event_window(&mut self, plan: &Plan, windows: &Windows, rest: Label, wide: bool) -> Label {
        let step = if wide { 64 } else { 16 };
        let resume = windows.resume;
        let offset = self.b.math(Alu::Sub, windows.high, Num(step - 1));
        let bound = self.b.value(Expr::Select(
            Test(Cc::Hs, windows.high, Num(step)),
            offset,
            Num(0),
            Alternative::Same,
        ));
        let before = self.b.at;
        let from = self.b.block();
        self.b.at = from;
        self.guard(Test(Cc::Lo, Var(resume), bound), rest);
        let base = self.b.index(plan.base, Var(resume), 1);
        let key = plan.key;
        let cc = windows.cc;
        match &windows.work {
            Work::Add(p) => {
                let hits = self.b.value(Expr::Tally {
                    base,
                    key,
                    cc,
                    wide,
                });
                let old = self.read(*p)[0];
                let sum = self.b.math(Alu::Add, old, hits);
                self.store(*p, single(sum));
                self.b
                    .set(resume, Expr::Math(Alu::Add, Var(resume), Num(step)));
                self.b.end(Exit::Jump(from));
            }
            Work::Act(w) => {
                self.b.set(
                    w.bits,
                    Expr::Bitmap {
                        base,
                        key,
                        weights: w.weights,
                        cc,
                        wide,
                    },
                );
                self.b.set(w.origin, Expr::Copy(Var(resume)));
                self.b
                    .set(resume, Expr::Math(Alu::Add, Var(resume), Num(step)));
                self.b
                    .end(Exit::If(Test(Cc::Ne, Var(w.bits), Num(0)), w.consume, from));
            }
        }
        self.b.at = before;
        from
    }

    pub(super) fn events(&mut self, scan: Scan, fallback: Label) -> bool {
        let Some(plan) = self.event_plan(scan, fallback) else {
            return false;
        };
        let it = scan.iteration;
        let (lo, hi) = (self.v(it.low), self.v(it.high));
        let head = fallback;
        let fallback = self.b.block();
        let allowed = self.b.reg();
        self.b.set(allowed, Expr::Copy(Num(0)));
        self.guard(Test(Cc::Lo, lo, hi), fallback);
        let span = self.b.math(Alu::Sub, hi, lo);
        self.guard(Test(Cc::Hs, span, Num(16)), fallback);
        if !scan.left.in_bounds {
            self.guard(Test(Cc::Ls, hi, plan.length), fallback);
        }
        if matches!(plan.key, Var(_)) {
            self.guard(Test(Cc::Ls, plan.key, Num(255)), fallback);
        }
        for &p in &plan.outputs {
            let [out, n] = self.read(p);
            let Type::View(u, _) = self.g.view(p) else {
                unreachable!()
            };
            let stride = u.width() as u64;
            let bytes = if stride == 1 {
                n
            } else {
                self.guard(Test(Cc::Ls, n, Num(u64::MAX / stride)), fallback);
                self.b
                    .math(Alu::Lsl, n, Num(stride.trailing_zeros() as u64))
            };
            let a = self.b.math(Alu::Sub, out, plan.base);
            let b = self.b.math(Alu::Sub, plan.base, out);
            self.guard(Test(Cc::Hs, a, hi), fallback);
            self.guard(Test(Cc::Hs, b, bytes), fallback);
        }
        if let Some((p, true)) = plan.tally {
            let remaining = self.b.math(Alu::Sub, Num(u64::MAX), span);
            let current = self.read(p)[0];
            self.guard(Test(Cc::Ls, current, remaining), fallback);
        }
        self.b.set(allowed, Expr::Copy(hi));
        self.b.end(Exit::Jump(fallback));
        self.b.at = fallback;
        let resume = self.b.reg();
        self.b.set(resume, Expr::Copy(lo));
        let work = match plan.tally {
            Some((p, _)) => Work::Add(p),
            None => {
                let bits = self.b.reg();
                let origin = self.b.reg();
                self.b.set(bits, Expr::Copy(Num(0)));
                self.b.set(origin, Expr::Copy(Num(0)));
                let weights = self.b.value(Expr::Copy(Num(0x8040201008040201)));
                Work::Act(Carry {
                    bits,
                    origin,
                    weights,
                    consume: self.b.block(),
                })
            }
        };
        let windows = Windows {
            resume,
            high: Var(allowed),
            cc: scan.active,
            work,
        };
        let rest = self.b.block();
        let narrow = self.event_window(&plan, &windows, rest, false);
        let full = self.event_window(&plan, &windows, narrow, true);
        self.b.end(Exit::Jump(full));
        self.b.at = rest;
        self.store(it.cursor, single(Var(resume)));
        if let Work::Act(w) = windows.work {
            let scalar = self.b.block();
            self.continuations.insert(head, scalar);
            self.b
                .set(resume, Expr::Math(Alu::Add, Var(resume), Num(1)));
            self.b.end(Exit::Jump(scalar));
            self.b.blocks[head].end = Exit::If(Test(Cc::Ne, Var(w.bits), Num(0)), w.consume, full);
            self.b.at = w.consume;
            let least = self.b.value(Expr::Trailing(Var(w.bits)));
            let position = self.b.math(Alu::Add, Var(w.origin), least);
            self.store(it.cursor, single(position));
            self.b
                .set(target(self.v(plan.current)), Expr::Copy(position));
            let clear = self.b.math(Alu::Sub, Var(w.bits), Num(1));
            self.b.set(w.bits, Expr::Math(Alu::And, Var(w.bits), clear));
            self.b.end(Exit::Jump(plan.action));
        } else {
            self.b.end(Exit::Jump(head));
        }
        true
    }
}
