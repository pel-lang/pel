use super::{allocate, machine::*, simplify};
use std::collections::VecDeque;

const SIGN: u64 = 1 << 63;
const LIMIT: usize = 40;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Span {
    lo: u64,
    hi: u64,
}

impl Span {
    const FULL: Self = Self {
        lo: 0,
        hi: u64::MAX,
    };

    fn intersect(self, rhs: Self) -> Option<Self> {
        let lo = self.lo.max(rhs.lo);
        let hi = self.hi.min(rhs.hi);
        (lo <= hi).then_some(Self { lo, hi })
    }

    fn excluding(self, rhs: Self) -> Self {
        if rhs.lo != rhs.hi || self.lo == self.hi {
            return self;
        }
        Self {
            lo: self.lo + u64::from(self.lo == rhs.lo),
            hi: self.hi - u64::from(self.hi == rhs.lo),
        }
    }

    fn union(self, rhs: Self, widen: bool) -> Self {
        Self {
            lo: if widen && rhs.lo < self.lo {
                0
            } else {
                self.lo.min(rhs.lo)
            },
            hi: if widen && rhs.hi > self.hi {
                u64::MAX
            } else {
                self.hi.max(rhs.hi)
            },
        }
    }

    fn flip(self) -> Self {
        if (self.lo ^ self.hi) >= SIGN {
            Self::FULL
        } else {
            Self {
                lo: self.lo ^ SIGN,
                hi: self.hi ^ SIGN,
            }
        }
    }

    fn proves(self, c: Cc, other: Self) -> bool {
        match c {
            Cc::Lo | Cc::Lt => self.hi < other.lo,
            Cc::Ls | Cc::Le => self.hi <= other.lo,
            Cc::Hi | Cc::Gt => self.lo > other.hi,
            Cc::Hs | Cc::Ge => self.lo >= other.hi,
            Cc::Eq => self.lo == other.hi && self.hi == other.lo,
            Cc::Ne => self.lo > other.hi || self.hi < other.lo,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Range {
    unsigned: Span,
    signed: Span,
}

impl Range {
    const FULL: Self = Self {
        unsigned: Span::FULL,
        signed: Span::FULL,
    };

    fn unsigned(lo: u64, hi: u64) -> Self {
        let unsigned = Span { lo, hi };
        Self {
            unsigned,
            signed: unsigned.flip(),
        }
    }

    fn signed(bytes: usize) -> Self {
        let magnitude = 1 << (bytes * 8 - 1);
        Self {
            unsigned: Span::FULL,
            signed: Span {
                lo: SIGN - magnitude,
                hi: SIGN + (magnitude - 1),
            },
        }
    }

    fn intersect(self, other: Self) -> Option<Self> {
        let u = self.unsigned.intersect(other.unsigned)?;
        let s = self.signed.intersect(other.signed)?;
        Some(Self {
            unsigned: u.intersect(s.flip())?,
            signed: s.intersect(u.flip())?,
        })
    }

    fn fits_signed(self, bytes: usize) -> bool {
        let limit = Self::signed(bytes).signed;
        self.signed.lo >= limit.lo && self.signed.hi <= limit.hi
    }

    fn union(self, other: Self, widen: bool) -> Self {
        Self {
            unsigned: self.unsigned.union(other.unsigned, widen),
            signed: self.signed.union(other.signed, widen),
        }
    }

    fn math(self, kind: Alu, other: Self) -> Self {
        let a = self.unsigned;
        let b = other.unsigned;
        match kind {
            Alu::And => Self::unsigned(0, a.hi.min(b.hi)),
            Alu::Add if a.hi.checked_add(b.hi).is_some() => {
                Self::unsigned(a.lo + b.lo, a.hi + b.hi)
            }
            Alu::Sub if a.lo >= b.hi => Self::unsigned(a.lo - b.hi, a.hi - b.lo),
            Alu::Mul if a.hi.checked_mul(b.hi).is_some() => {
                Self::unsigned(a.lo * b.lo, a.hi * b.hi)
            }
            Alu::High => Self::unsigned(0, ((u128::from(a.hi) * u128::from(b.hi)) >> 64) as u64),
            Alu::Lsr if b.hi < 64 => Self::unsigned(a.lo >> b.hi, a.hi >> b.lo),
            Alu::Lsl if b.hi < 64 && a.hi <= u64::MAX >> b.hi => {
                Self::unsigned(a.lo << b.lo, a.hi << b.hi)
            }
            _ => Self::FULL,
        }
    }
}

#[derive(Clone, Default)]
struct Facts {
    values: Vec<(Reg, Range)>,
    order: Vec<(Reg, Cc, Reg)>,
    table: Option<Table>,
}

#[derive(Clone, Copy, Debug)]
struct Table {
    base: Reg,
    length: Reg,
    width: usize,
}

impl Table {
    fn access(self, addr: Address, width: usize) -> Option<Arg> {
        if width != self.width {
            return None;
        }
        match addr {
            Index(Var(base), index, shift)
                if base == self.base && 1usize.checked_shl(shift.into()) == Some(width) =>
            {
                Some(index)
            }
            Offset(Var(base), off) if base == self.base && off.is_multiple_of(width) => {
                Some(Num((off / width) as u64))
            }
            _ => None,
        }
    }

    fn index(self, facts: &Facts, addr: Address, width: usize) -> bool {
        self.access(addr, width)
            .is_some_and(|k| facts.holds(Test(Cc::Lo, k, Var(self.length))))
    }
}

impl Facts {
    fn get(&self, a: Arg) -> Range {
        match a {
            Num(n) => Range::unsigned(n, n),
            Var(r) => self
                .values
                .iter()
                .find(|(d, _)| r == *d)
                .map_or(Range::FULL, |p| p.1),
            _ => Range::FULL,
        }
    }

    fn set(&mut self, r: Reg, value: Range) {
        if let Some((_, v)) = self.values.iter_mut().find(|(d, _)| r == *d) {
            *v = value;
        } else if value != Range::FULL && self.values.len() < LIMIT {
            self.values.push((r, value));
        }
    }

    fn forget(&mut self, r: Reg) {
        self.values.retain(|&(d, _)| d != r);
        self.order.retain(|&(a, _, b)| a != r && b != r);
    }

    fn relation(&self, x: Reg, y: Reg) -> Option<Cc> {
        self.order
            .iter()
            .find_map(|&(a, c, b)| (a == x && b == y).then_some(c))
    }

    fn record(&mut self, x: Reg, c: Cc, y: Reg) {
        debug_assert!(matches!(c, Cc::Lo | Cc::Ls));
        if let Some((_, prior, _)) = self.order.iter_mut().find(|(a, _, b)| *a == x && *b == y) {
            if c == Cc::Lo {
                *prior = c;
            }
        } else if self.order.len() < LIMIT {
            self.order.push((x, c, y));
        }
    }

    fn holds(&self, Test(c, a, b): Test) -> bool {
        if a == b {
            return c.test(0, 0);
        }
        if let (Var(x), Var(y)) = (a, b) {
            if self.relation(x, y).and_then(|known| c.assuming(known)) == Some(true)
                || self
                    .relation(y, x)
                    .and_then(|known| c.swap().assuming(known))
                    == Some(true)
            {
                return true;
            }
        }
        let (x, y) = (self.get(a), self.get(b));
        match c {
            Cc::Lt | Cc::Le | Cc::Gt | Cc::Ge => x.signed.proves(c, y.signed),
            Cc::Eq | Cc::Ne => x.signed.proves(c, y.signed) || x.unsigned.proves(c, y.unsigned),
            _ => x.unsigned.proves(c, y.unsigned),
        }
    }

    fn test(&self, t @ Test(c, a, b): Test) -> Option<bool> {
        if self.holds(t) {
            Some(true)
        } else if self.holds(Test(c.invert(), a, b)) {
            Some(false)
        } else {
            None
        }
    }

    fn restrict(&mut self, c: Cc, x: Arg, y: Arg) -> Option<()> {
        let Var(r) = x else { return Some(()) };
        let current = self.get(x);
        let other = self.get(y);
        let mut limit = Range::FULL;
        match c {
            Cc::Eq => limit = other,
            Cc::Ne => {
                limit.unsigned = current.unsigned.excluding(other.unsigned);
                limit.signed = current.signed.excluding(other.signed);
            }
            Cc::Lo | Cc::Ls => {
                limit.unsigned.hi = other.unsigned.hi.saturating_sub(u64::from(c == Cc::Lo))
            }
            Cc::Hi | Cc::Hs => {
                limit.unsigned.lo = other.unsigned.lo.saturating_add(u64::from(c == Cc::Hi))
            }
            Cc::Lt | Cc::Le => {
                limit.signed.hi = other.signed.hi.saturating_sub(u64::from(c == Cc::Lt))
            }
            Cc::Gt | Cc::Ge => {
                limit.signed.lo = other.signed.lo.saturating_add(u64::from(c == Cc::Gt))
            }
        }
        self.set(r, current.intersect(limit)?);
        Some(())
    }

    fn assume(&mut self, Test(c, a, b): Test) -> Option<()> {
        self.restrict(c, a, b)?;
        self.restrict(c.swap(), b, a)?;
        if let (Var(x), Var(y)) = (a, b) {
            match c {
                Cc::Lo | Cc::Ls => self.record(x, c, y),
                Cc::Hi | Cc::Hs => self.record(y, c.swap(), x),
                _ => {}
            }
        }
        Some(())
    }

    fn value(&self, expr: Expr) -> Range {
        match expr {
            Expr::Copy(a) => self.get(a),
            Expr::Materialize(n) => Range::unsigned(n, n),
            Expr::Trailing(_) | Expr::Leading(_) => Range::unsigned(0, 64),
            Expr::Load(_, w @ (1 | 2 | 4)) => Range::unsigned(0, (1 << (w * 8)) - 1),
            Expr::Extend(_, w @ (1 | 2 | 4)) => Range::signed(w),
            Expr::Flag(_, n) => Range::unsigned(0, n),
            Expr::Select(_, a, b, Alternative::Same) => self.get(a).union(self.get(b), false),
            Expr::Math(kind, a, b) => self.get(a).math(kind, self.get(b)),
            _ => Range::FULL,
        }
    }

    fn step(&mut self, op: &Inst) -> Option<Expr> {
        let Inst::Set(d, expr) = *op else {
            op.defs(|r| self.forget(r));
            return None;
        };
        let replacement = match expr {
            Expr::Extend(a, w @ (1 | 2 | 4)) if self.get(a).fits_signed(w) => Some(a),
            Expr::Math(Alu::And, a, Num(mask))
                if self.get(a).unsigned.hi <= mask && mask & mask.wrapping_add(1) == 0 =>
            {
                Some(a)
            }
            Expr::Flag(test, n) => self.test(test).map(|yes| Num(if yes { n } else { 0 })),
            Expr::Select(test, a, b, Alternative::Same) => {
                self.test(test).map(|yes| if yes { a } else { b })
            }
            _ => None,
        }
        .map(Expr::Copy);
        let result = replacement.unwrap_or(expr);
        let range = self.value(result);
        let limit = match result {
            Expr::Load(addr, width) => self
                .table
                .filter(|t| t.index(self, addr, width))
                .map(|t| t.length),
            Expr::Math(Alu::Sub, Var(r), n)
                if d != r && self.get(n).unsigned.lo > 0 && self.holds(Test(Cc::Ls, n, Var(r))) =>
            {
                Some(r)
            }
            _ => None,
        };
        self.forget(d);
        self.set(d, range);
        if let Some(r) = limit {
            self.record(d, Cc::Lo, r);
            for i in 0..self.order.len() {
                let (a, _, b) = self.order[i];
                if a == r {
                    self.record(d, Cc::Lo, b);
                }
            }
        }
        if let Expr::Copy(Var(r)) = result {
            for i in 0..self.order.len() {
                let (a, c, b) = self.order[i];
                if a == r {
                    self.record(d, c, b);
                } else if b == r {
                    self.record(a, c, d);
                }
            }
        }
        replacement
    }

    fn join(&mut self, incoming: &Self, widen: bool) -> bool {
        let mut changed = false;
        self.values.retain_mut(|&mut (r, ref mut v)| {
            let next = v.union(incoming.get(Var(r)), widen);
            changed |= next != *v;
            *v = next;
            next != Range::FULL
        });
        let count = self.order.len();
        self.order.retain_mut(|&mut (a, ref mut c, b)| {
            let Some(other) = incoming.relation(a, b) else {
                return false;
            };
            if *c == Cc::Lo && other == Cc::Ls {
                *c = other;
                changed = true;
            }
            true
        });
        changed || count != self.order.len()
    }
}

pub(super) fn rewrite(body: &Body) -> Option<Body> {
    if body.registers > 2048
        || body.blocks.len() > 384
        || body.blocks.iter().map(|b| b.ops.len()).sum::<usize>() > 1536
    {
        return None;
    }
    let mut trial = body.clone();
    let entry = indexed(&mut trial).or_else(|| analyze(&mut trial, None))?;
    let mut changed = false;
    for (b, input) in trial.blocks.iter_mut().zip(entry) {
        let Some(mut facts) = input else { continue };
        for op in &mut b.ops {
            if let Some(replacement) = facts.step(op) {
                let Inst::Set(_, expr) = op else {
                    unreachable!()
                };
                *expr = replacement;
                changed = true;
            }
        }
        if let Exit::If(t, yes, no) = b.end {
            if let Some(result) = facts.test(t) {
                b.end = Exit::Jump(if result { yes } else { no });
                changed = true;
            }
        }
    }
    if changed {
        simplify::run(&mut trial);
    }
    changed.then_some(trial)
}

fn indexed(body: &mut Body) -> Option<Vec<Option<Facts>>> {
    if body.fresh.is_empty() {
        return None;
    }
    let tables = body
        .fresh
        .iter()
        .filter_map(|slot| {
            Some(Table {
                base: body.params[slot.pointer]?,
                length: body.params[slot.length]?,
                width: slot.width,
            })
        })
        .collect::<Vec<_>>();
    let order = body.order();
    let ops = order.iter().flat_map(|&i| &body.blocks[i].ops);
    if ops.clone().any(|op| match op {
        Inst::Call(..) => true,
        Inst::Set(r, _) => tables.iter().any(|t| t.base == *r || t.length == *r),
        _ => false,
    }) {
        return None;
    }
    let &table = tables.iter().find(|t| {
        ops.clone()
            .any(|op| matches!(*op,Inst::Set(_,Expr::Load(addr,w)) if t.access(addr,w).is_some()))
    })?;
    let entry = analyze(body, Some(table))?;
    for (b, input) in body.blocks.iter().zip(&entry) {
        let Some(mut facts) = input.clone() else {
            continue;
        };
        for op in &b.ops {
            if let Inst::Store(addr, width, value) = *op {
                let owner = tables.iter().find(|t| t.index(&facts, addr, width))?;
                if owner.base == table.base && !facts.holds(Test(Cc::Lo, value, Var(table.length)))
                {
                    return None;
                }
            }
            facts.step(op);
        }
    }
    Some(entry)
}

fn analyze(body: &mut Body, table: Option<Table>) -> Option<Vec<Option<Facts>>> {
    let live = allocate::discard_unused(body);
    let mut entry = vec![None; body.blocks.len()];
    let mut initial = Facts {
        table,
        ..Facts::default()
    };
    for (r, bits) in body.params.iter().zip(body.input_bits) {
        if let Some(d) = *r {
            initial.set(d, Range::unsigned(0, u64::MAX >> (64 - bits)));
        }
    }
    entry[0] = Some(initial);
    let mut visits = vec![0; entry.len()];
    let mut active = vec![false; entry.len()];
    let mut work = VecDeque::from([0]);
    let mut budget = 16_384usize;
    while let Some(i) = work.pop_front() {
        active[i] = false;
        visits[i] += 1;
        let b = &body.blocks[i];
        budget = budget.checked_sub(1 + b.ops.len())?;
        let mut facts = entry[i].as_ref()?.clone();
        for op in &b.ops {
            facts.step(op);
        }
        let mut send = |target: Label, mut state: Facts| {
            let changed = if let Some(old) = &mut entry[target] {
                old.join(&state, visits[target] >= 3)
            } else {
                state.values.retain(|(r, _)| live[target].contains(r));
                state
                    .order
                    .retain(|(a, _, b)| live[target].contains(a) && live[target].contains(b));
                entry[target] = Some(state);
                true
            };
            if changed && !active[target] {
                active[target] = true;
                work.push_back(target);
            }
        };
        match b.end {
            Exit::Jump(target) => send(target, facts),
            Exit::If(t @ Test(c, a, b), yes, no) => {
                let result = facts.test(t);
                if result != Some(false) {
                    let mut pass = facts.clone();
                    if pass.assume(t).is_some() {
                        send(yes, pass);
                    }
                }
                if result != Some(true) && facts.assume(Test(c.invert(), a, b)).is_some() {
                    send(no, facts);
                }
            }
            _ => {}
        }
    }
    Some(entry)
}

#[cfg(test)]
mod tests;
