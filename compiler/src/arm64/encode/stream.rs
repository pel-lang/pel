use super::super::machine::*;
use std::collections::BTreeSet;

const WIDTH: Arg = Num(Probe::MASK_BYTES as u64);
const _: () = assert!(Probe::MASK_BYTES == 16);

struct Graph<'a> {
    body: &'a Body,
    pred: Vec<Vec<Label>>,
    order: Vec<Label>,
}

impl<'a> Graph<'a> {
    fn new(body: &'a Body) -> Self {
        let order = body.order();
        let mut pred = vec![Vec::new(); body.blocks.len()];
        for &from in &order {
            for to in body.blocks[from].end.targets() {
                pred[to].push(from);
            }
        }
        Self { body, pred, order }
    }

    fn parent(&self, label: Label) -> Option<Label> {
        let [before] = self.pred[label][..] else {
            return None;
        };
        Some(before)
    }

    fn other(&self, label: Label, given: Label) -> Option<Label> {
        let [a, b] = self.pred[label][..] else {
            return None;
        };
        match (a == given, b == given) {
            (true, false) => Some(b),
            (false, true) => Some(a),
            _ => None,
        }
    }

    fn update(&self, id: Label, to: Label, r: Reg, value: Arg) -> bool {
        let block = &self.body.blocks[id];
        block.end == Exit::Jump(to) && block.ops == [Inst::Set(r, Expr::Copy(value))]
    }
}

struct Plan {
    entry: Label,
    header: Label,
    out: Option<Label>,
    tail: Label,
    input: Reg,
    scalar: Label,
    success: Label,
    action: Label,
    result: Reg,
    after: Reg,
    latch: Label,
    inner: BTreeSet<Label>,
    start: Reg,
    phi: Reg,
    key: Arg,
    cc: Cc,
    cursor: Reg,
    base: Arg,
    high: Arg,
    stores: bool,
}

impl Graph<'_> {
    fn analyze(&self, vector: Label) -> Option<Plan> {
        use Alu::{Add, Lsr, Sub};
        use Expr::{Copy, Math};
        use Inst::Set;
        let blocks = &self.body.blocks;
        let [Set(index, Copy(Var(group))), Set(ptr, Expr::Pointer(Index(base, at, 0))), Set(mask, Expr::Probe(probe))] =
            blocks[vector].ops[..]
        else {
            return None;
        };
        if !probe.masked
            || !probe.scalar
            || probe.width != 1
            || at != Var(index)
            || probe.a != Var(ptr)
        {
            return None;
        }
        let Exit::If(Test(Cc::Eq, bits, Num(0)), advance, hit) = blocks[vector].end else {
            return None;
        };
        let [Set(t, Expr::Trailing(m)), Set(skip, Math(Lsr, x, Num(2))), Set(found, Math(Add, y, z)), Set(input, Copy(w))] =
            blocks[hit].ops[..]
        else {
            return None;
        };
        if (bits, m, x, y, z, w)
            != (
                Var(mask),
                Var(mask),
                Var(t),
                Var(index),
                Var(skip),
                Var(found),
            )
        {
            return None;
        }
        let Exit::Jump(tail) = blocks[hit].end else {
            return None;
        };
        let [Set(cursor, Copy(v))] = blocks[tail].ops[..] else {
            return None;
        };
        let Exit::If(Test(Cc::Lo, c, high), scalar, done) = blocks[tail].end else {
            return None;
        };
        if v != Var(input) || c != Var(cursor) {
            return None;
        }
        let [Set(byte, Expr::Load(addr, 1))] = blocks[scalar].ops[..] else {
            return None;
        };
        if addr != Index(base, c, 0) {
            return None;
        }
        let Exit::If(Test(mut cc, l, r), yes, no) = blocks[scalar].end else {
            return None;
        };
        if (l, r) == (probe.b, Var(byte)) {
            cc = cc.swap();
        } else if (l, r) != (Var(byte), probe.b) {
            return None;
        }
        let (success, miss) = if cc == probe.cc {
            (yes, no)
        } else if cc == probe.cc.invert() {
            (no, yes)
        } else {
            return None;
        };
        let [Set(next, Math(Add, from, Num(1))), Set(dest, Copy(n))] = blocks[miss].ops[..] else {
            return None;
        };
        if (from, dest, n) != (c, input, Var(next)) || blocks[miss].end != Exit::Jump(tail) {
            return None;
        }
        let [Set(a, Copy(src)), Set(result, Copy(tmp))] = blocks[success].ops[..] else {
            return None;
        };
        if (src, tmp) != (c, Var(a)) || self.parent(success)? != scalar {
            return None;
        }
        let Exit::If(Test(Cc::Eq | Cc::Hs, ret, limit), out, action) = blocks[success].end else {
            return None;
        };
        if (ret, limit, out) != (Var(result), high, done) || self.parent(action)? != success {
            return None;
        }
        let Set(after, Math(Add, value, Num(1))) = *blocks[action].ops.first()? else {
            return None;
        };
        if value != ret {
            return None;
        }

        let [Set(j, Math(Add, i, WIDTH))] = blocks[advance].ops[..] else {
            return None;
        };
        let Exit::If(Test(Cc::Ls, new, stop), again, rest) = blocks[advance].end else {
            return None;
        };
        if (i, new) != (Var(index), Var(j))
            || !self.update(again, vector, group, new)
            || !self.update(rest, tail, input, new)
        {
            return None;
        }
        let setup = self.other(vector, again)?;
        let [Set(last, Math(Sub, end, WIDTH)), Set(seed, Copy(Var(start)))] = blocks[setup].ops[..]
        else {
            return None;
        };
        if (stop, end, seed) != (Var(last), high, group) || blocks[setup].end != Exit::Jump(vector)
        {
            return None;
        }

        let mut inner =
            BTreeSet::from([vector, advance, hit, again, rest, tail, scalar, miss, setup]);
        let mut gate = setup;
        let mut size = self.parent(gate)?;
        match probe.b {
            Num(n) if n <= 255 => {}
            Var(_) => {
                let Exit::If(Test(Cc::Ls, key, Num(255)), ok, fail) = blocks[size].end else {
                    return None;
                };
                if !blocks[size].ops.is_empty()
                    || key != probe.b
                    || ok != setup
                    || !self.update(fail, tail, input, Var(start))
                {
                    return None;
                }
                inner.extend([size, fail]);
                gate = size;
                size = self.parent(gate)?;
            }
            _ => return None,
        }
        let [Set(count, Math(Sub, end, lo))] = blocks[size].ops[..] else {
            return None;
        };
        let Exit::If(Test(Cc::Hs, diff, WIDTH), full, short) = blocks[size].end else {
            return None;
        };
        if (end, lo, diff, full) != (high, Var(start), Var(count), gate)
            || !self.update(short, tail, input, lo)
        {
            return None;
        }
        inner.extend([size, short]);
        let header = self.parent(size)?;
        let Exit::If(test, yes, out) = blocks[header].end else {
            return None;
        };
        if test != Test(Cc::Lo, lo, high)
            || yes != size
            || inner.contains(&out)
            || inner.contains(&done)
            || [header, success, action].contains(&0)
        {
            return None;
        }
        let mut edge = None;
        for op in &blocks[header].ops {
            let Set(d, Copy(x)) = *op else { return None };
            if d == start && edge.replace(x).is_some() {
                return None;
            }
        }
        let Var(phi) = edge? else { return None };
        let latch = *self.pred[header]
            .iter()
            .find(|&&p| blocks[p].ops.contains(&Set(phi, Copy(Var(after)))))?;
        let entry = self.other(header, latch)?;
        if blocks[entry].end != Exit::Jump(header) || blocks[latch].end != Exit::Jump(header) {
            return None;
        }
        let mut plan = Plan {
            entry,
            header,
            out: (out != done).then_some(out),
            tail,
            input,
            scalar,
            success,
            action,
            result,
            after,
            latch,
            inner,
            start,
            phi,
            key: probe.b,
            cc: probe.cc,
            cursor,
            base,
            high,
            stores: false,
        };
        plan.stores = self.check(&plan)?;
        Some(plan)
    }

    fn cycle(&self, p: &Plan) -> Option<BTreeSet<Label>> {
        let inner = &p.inner;
        let mut cycle = BTreeSet::new();
        let mut todo = vec![p.latch];
        while let Some(i) = todo.pop() {
            if i == p.success || !cycle.insert(i) {
                continue;
            }
            if i == 0 || i == p.header || inner.contains(&i) {
                return None;
            }
            todo.extend(&self.pred[i]);
        }
        if !cycle.contains(&p.action) || cycle.contains(&p.entry) {
            return None;
        }
        for &i in inner {
            if i == 0
                || self.pred[i]
                    .iter()
                    .any(|&j| j != p.header && !inner.contains(&j))
            {
                return None;
            }
        }
        Some(cycle)
    }

    fn check(&self, p: &Plan) -> Option<bool> {
        let blocks = &self.body.blocks;
        let inner = &p.inner;
        let cycle = self.cycle(p)?;
        let mut private = BTreeSet::new();
        for &i in inner {
            for op in &blocks[i].ops {
                op.defs(|r| {
                    private.insert(r);
                });
            }
        }
        let mut stores = false;
        for &i in &self.order {
            let inside = inner.contains(&i);
            let mut invalid = false;
            let uses = |x: Arg| matches!(x,Var(r) if private.contains(&r));
            for op in &blocks[i].ops {
                if cycle.contains(&i) {
                    match op {
                        Inst::Call(..) => return None,
                        Inst::Store(Offset(Stack(base), off), width, _)
                            if base.checked_add(*off)?.checked_add(*width)? <= self.body.frame =>
                        {
                            stores = true
                        }
                        Inst::Store(..) => return None,
                        _ => {}
                    }
                }
                op.defs(|reg| {
                    if inside || cycle.contains(&i) || i == p.header || i == p.success {
                        invalid |= [p.base, p.high, p.key].contains(&Var(reg));
                    }
                    invalid |= !inside && private.contains(&reg);
                    if reg == p.phi && i != p.entry {
                        invalid |=
                            i != p.latch || *op != Inst::Set(p.phi, Expr::Copy(Var(p.after)));
                    }
                    invalid |= reg == p.after && (i != p.action || op != &blocks[p.action].ops[0])
                        || reg == p.result && i != p.success
                        || reg == p.start && i != p.header;
                });
                if !inside {
                    op.clone().visit(&mut |x| {
                        invalid |= uses(*x) && !(i == p.success && *x == Var(p.cursor));
                    });
                }
            }
            if !inside {
                blocks[i].end.clone().visit(&mut |x| invalid |= uses(*x));
            }
            if invalid {
                return None;
            }
        }
        Some(stores)
    }
}

struct Windows {
    origin: Reg,
    resume: Reg,
    bits: Reg,
    weights: Arg,
    high: Arg,
    consume: Label,
}

impl Plan {
    fn available(&self, b: &mut Body) -> Arg {
        let mut high = self.high;
        if self.stores {
            let after = b.math(Alu::Sub, self.base, Stack(0));
            let before = b.math(Alu::Sub, Stack(0), self.base);
            let x = b.value(Expr::Flag(Test(Cc::Lo, after, Num(b.frame as u64)), 1));
            let y = b.value(Expr::Flag(Test(Cc::Lo, before, self.high), 1));
            let overlap = b.math(Alu::Or, x, y);
            high = b.value(Expr::Select(
                Test(Cc::Eq, overlap, Num(0)),
                high,
                Num(0),
                Alternative::Same,
            ));
        }
        if matches!(self.key, Var(_)) {
            high = b.value(Expr::Select(
                Test(Cc::Ls, self.key, Num(255)),
                high,
                Num(0),
                Alternative::Same,
            ));
        }
        high
    }

    fn window(&self, b: &mut Body, w: &Windows, wide: bool, rest: Label) -> Label {
        let step = if wide { 64 } else { 16 };
        b.at = self.entry;
        let last = b.math(Alu::Sub, w.high, Num(step - 1));
        let limit = b.value(Expr::Select(
            Test(Cc::Hs, w.high, Num(step)),
            last,
            Num(0),
            Alternative::Same,
        ));
        let check = b.block();
        let load = b.block();
        b.blocks[check].end = Exit::If(Test(Cc::Lo, Var(w.resume), limit), load, rest);
        b.at = load;
        let base = b.index(self.base, Var(w.resume), 1);
        b.set(
            w.bits,
            Expr::Bitmap {
                base,
                key: self.key,
                cc: self.cc,
                weights: w.weights,
                wide,
            },
        );
        b.set(w.origin, Expr::Copy(Var(w.resume)));
        b.set(w.resume, Expr::Math(Alu::Add, Var(w.resume), Num(step)));
        b.end(Exit::If(
            Test(Cc::Ne, Var(w.bits), Num(0)),
            w.consume,
            check,
        ));
        check
    }

    fn install(self, b: &mut Body) {
        let saved = b.at;
        b.at = self.entry;
        let w = Windows {
            bits: b.reg(),
            origin: b.reg(),
            resume: b.reg(),
            weights: b.value(Expr::Copy(Num(0x8040201008040201))),
            high: self.available(b),
            consume: b.block(),
        };
        b.set(w.bits, Expr::Copy(Num(0)));
        b.set(w.origin, Expr::Copy(Num(0)));
        b.set(w.resume, Expr::Copy(Var(self.phi)));
        let rest = b.block();
        b.at = rest;
        b.set(self.input, Expr::Copy(Var(w.resume)));
        b.end(Exit::Jump(self.tail));
        let guard = if let Some(out) = self.out {
            let guard = b.block();
            b.blocks[guard].end = Exit::If(Test(Cc::Lo, Var(self.start), self.high), rest, out);
            guard
        } else {
            rest
        };
        let small = self.window(b, &w, false, guard);
        let full = self.window(b, &w, true, small);
        let initial = b.blocks[self.header].ops.clone();
        b.blocks[self.entry].ops.extend(initial);
        b.blocks[self.entry].end = Exit::Jump(full);
        b.blocks[self.header].end = Exit::If(Test(Cc::Ne, Var(w.bits), Num(0)), w.consume, full);
        b.at = w.consume;
        let offset = b.value(Expr::Trailing(Var(w.bits)));
        b.set(self.cursor, Expr::Math(Alu::Add, Var(w.origin), offset));
        let cleared = b.math(Alu::Sub, Var(w.bits), Num(1));
        b.set(w.bits, Expr::Math(Alu::And, Var(w.bits), cleared));
        b.end(Exit::Jump(self.success));
        let fallback = b.block();
        let Exit::If(_, ref mut yes, ref mut no) = b.blocks[self.scalar].end else {
            unreachable!()
        };
        if *yes == self.success {
            *yes = fallback
        } else {
            *no = fallback
        }
        b.at = fallback;
        b.set(w.resume, Expr::Math(Alu::Add, Var(self.cursor), Num(1)));
        b.end(Exit::Jump(self.success));
        b.blocks[self.success].end = Exit::Jump(self.action);
        if let Exit::If(test, safe, _) = b.blocks[self.action].end {
            if test == Test(Cc::Hs, Var(self.after), Var(self.result)) {
                b.blocks[self.action].end = Exit::Jump(safe);
            }
        }
        b.at = saved;
    }
}

pub(super) fn run(body: &mut Body) {
    let mut heads = body
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(i, b)| {
            matches!(
                b.ops.last(),
                Some(Inst::Set(_, Expr::Probe(Probe { masked: true, .. })))
            )
            .then_some(i)
        })
        .collect::<Vec<_>>()
        .into_iter()
        .peekable();
    while heads.peek().is_some() {
        let graph = Graph::new(body);
        let Some(plan) = heads.find_map(|i| graph.analyze(i)) else {
            break;
        };
        plan.install(body);
    }
}
