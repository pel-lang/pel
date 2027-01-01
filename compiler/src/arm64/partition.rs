use super::machine::*;
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
enum Scalar {
    Input,
    Literal(u64),
}

struct Interval {
    low: u64,
    high: u64,
}

impl Interval {
    fn compare(&mut self, op: Cc, a: Scalar, b: Scalar) -> bool {
        use Scalar::*;
        match (a, b) {
            (Literal(x), Literal(y)) => op.test(x, y),
            (Input, Input) => op.test(0, 0),
            (Literal(_), Input) => self.compare(op.swap(), b, a),
            (Input, Literal(k)) => {
                if matches!(op, Cc::Lt | Cc::Le | Cc::Gt | Cc::Ge) && self.low < 1 << 63 {
                    self.high = self.high.min(i64::MAX as u64);
                }
                if self.low < k {
                    self.high = self.high.min(k - 1);
                } else if self.low == k {
                    self.high = self.low;
                }
                op.test(self.low, k)
            }
        }
    }

    fn cover(&self, mut visit: impl FnMut(u64, u64) -> bool) -> bool {
        let mut start = self.low as u128;
        let end = self.high as u128 + 1;
        while start < end {
            let bits = start.trailing_zeros().min((end - start).ilog2());
            let next = start + (1u128 << bits);
            if !visit(start as u64, (next - 1) as u64) {
                return false;
            }
            start = next;
        }
        true
    }
}

fn charge(left: &mut usize, cost: usize) -> Option<()> {
    let enough = cost <= *left;
    *left = left.saturating_sub(cost);
    enough.then_some(())
}

struct Segment {
    range: Interval,
    end: Exit,
}

struct Context<'a> {
    body: &'a Body,
    live: &'a [BTreeSet<Reg>],
    input: Reg,
}

impl Context<'_> {
    fn follow(&self, id: Label, range: &mut Interval) -> Option<Exit> {
        let block = &self.body.blocks[id];
        if block.ops.len() > 16 {
            return None;
        }
        let mut assigned = Vec::new();
        let read = |vars: &[(Reg, Scalar)], a| match a {
            Num(n) => Some(Scalar::Literal(n)),
            Var(r) if r == self.input => Some(Scalar::Input),
            Var(r) => vars.iter().rev().find(|(d, _)| *d == r).map(|&(_, v)| v),
            _ => None,
        };
        for op in &block.ops {
            let Inst::Set(r, expr) = *op else {
                return None;
            };
            if r == self.input || block.end.targets().any(|j| self.live[j].contains(&r)) {
                return None;
            }
            let value = |a| read(&assigned, a);
            let x = match expr {
                Expr::Copy(a) => value(a)?,
                Expr::Flag(Test(c, a, b), k) => {
                    Scalar::Literal(if range.compare(c, value(a)?, value(b)?) {
                        k
                    } else {
                        0
                    })
                }
                Expr::Select(Test(c, a, b), x, y, Alternative::Same) => {
                    value(if range.compare(c, value(a)?, value(b)?) {
                        x
                    } else {
                        y
                    })?
                }
                _ => return None,
            };
            assigned.push((r, x));
        }
        match &block.end {
            Exit::If(Test(c, a, b), yes, no) => Some(Exit::Jump(
                if range.compare(*c, read(&assigned, *a)?, read(&assigned, *b)?) {
                    *yes
                } else {
                    *no
                },
            )),
            Exit::Return(args) => {
                let mut values = Vec::new();
                for &a in args {
                    let Scalar::Literal(n) = read(&assigned, a)? else {
                        return None;
                    };
                    values.push(Num(n));
                }
                Some(Exit::Return(values))
            }
            term => Some(term.clone()),
        }
    }

    fn partition(
        &self,
        root: Label,
        test: (Cc, u64),
        yes: Label,
        no: Label,
        budget: &mut usize,
    ) -> Option<Vec<Segment>> {
        let mut pieces: Vec<Segment> = Vec::new();
        let mut low = 0;
        let mut advanced = false;
        for _ in 0..32 {
            let mut range = Interval {
                low,
                high: u64::MAX,
            };
            let mut end = Exit::Jump(
                if range.compare(test.0, Scalar::Input, Scalar::Literal(test.1)) {
                    yes
                } else {
                    no
                },
            );
            let mut hops = 0;
            while let Exit::Jump(to) = end {
                if to == root || hops >= 16 {
                    return None;
                }
                let block = &self.body.blocks[to];
                charge(budget, 1 + block.ops.len())?;
                let Some(next) = self.follow(to, &mut range) else {
                    break;
                };
                advanced |= matches!(block.end, Exit::If(..)) || !block.ops.is_empty();
                end = next;
                hops += 1;
            }
            let high = range.high;
            if let Some(last) = pieces.last_mut().filter(|s| s.end == end) {
                last.range.high = high;
            } else {
                pieces.push(Segment { range, end });
            }
            if high == u64::MAX {
                return advanced.then_some(pieces);
            }
            low = high + 1;
        }
        None
    }
}

#[derive(Clone, Copy)]
struct TestSet {
    mask: u64,
    low: u64,
    high: u64,
}

impl TestSet {
    fn cost(self) -> usize {
        1 + usize::from(self.mask != u64::MAX)
            + usize::from(self.low != self.high && self.low != 0 && self.high != u64::MAX)
    }

    fn covers(self, range: &Interval, positive: bool) -> bool {
        if self.mask == u64::MAX {
            return if positive {
                self.low <= range.low && range.high <= self.high
            } else {
                self.high < range.low || range.high < self.low
            };
        }
        range.cover(|a, b| {
            let (l, h) = (a & self.mask, b & self.mask);
            if positive {
                self.low <= l && h <= self.high
            } else {
                h < self.low || self.high < l
            }
        })
    }

    fn emit(self, body: &mut Body, arg: Reg) -> Test {
        let x = if self.mask == u64::MAX {
            Var(arg)
        } else {
            body.math(Alu::And, Var(arg), Num(self.mask))
        };
        match (self.low, self.high) {
            (l, h) if l == h => Test(Cc::Eq, x, Num(l)),
            (0, h) => Test(Cc::Ls, x, Num(h)),
            (l, u64::MAX) => Test(Cc::Hs, x, Num(l)),
            (l, h) => Test(Cc::Ls, body.math(Alu::Sub, x, Num(l)), Num(h - l)),
        }
    }
}

#[derive(Clone, Copy)]
struct Gate {
    set: TestSet,
    invert: bool,
}

impl Gate {
    fn emit(self, body: &mut Body, x: Reg) -> Test {
        let mut t = self.set.emit(body, x);
        if self.invert {
            t.0 = t.0.invert();
        }
        t
    }
}

struct Action {
    gate: Gate,
    yes: usize,
    no: usize,
}

fn actions(pieces: &[Segment]) -> Vec<Action> {
    let mut actions: Vec<Action> = Vec::new();
    let mut add = |set: TestSet| {
        let mut accept = 0;
        let mut reject = 0;
        for (i, s) in pieces.iter().enumerate() {
            if set.covers(&s.range, true) {
                accept |= 1 << i;
            }
            if set.covers(&s.range, false) {
                reject |= 1 << i;
            }
        }
        if accept == 0 || reject == 0 {
            return;
        }
        for (yes, no, invert) in [(accept, reject, false), (reject, accept, true)] {
            let next = Action {
                gate: Gate { set, invert },
                yes,
                no,
            };
            if let Some(old) = actions.iter_mut().find(|a| a.yes == yes && a.no == no) {
                if old.gate.set.cost() > set.cost() {
                    *old = next;
                }
            } else {
                actions.push(next);
            }
        }
    };
    for (i, s) in pieces.iter().enumerate() {
        let a = &s.range;
        let mut varying = 0;
        for t in &pieces[i..] {
            let b = &t.range;
            add(TestSet {
                mask: u64::MAX,
                low: a.low,
                high: b.high,
            });
            if t.end == s.end && a.low != b.low {
                varying |= (a.low ^ b.low) & (a.high ^ b.high);
                let mask = !varying;
                let low = a.low & mask;
                let high = a.high & mask;
                if varying != 0 && low <= high {
                    add(TestSet { mask, low, high });
                }
            }
        }
    }
    actions
}

struct Plan {
    tests: Vec<(Gate, Exit)>,
    tail: Exit,
}

impl Plan {
    fn check(&self, pieces: &[Segment]) -> bool {
        'next: for piece in pieces {
            for (gate, yes) in &self.tests {
                if gate.set.covers(&piece.range, !gate.invert) {
                    if piece.end != *yes {
                        return false;
                    }
                    continue 'next;
                }
                if !gate.set.covers(&piece.range, gate.invert) {
                    return false;
                }
            }
            if self.tail != piece.end {
                return false;
            }
        }
        true
    }
}

fn plan(pieces: &[Segment], budget: &mut usize) -> Option<Plan> {
    if !(2..=10).contains(&pieces.len()) {
        return None;
    }
    let all = (1usize << pieces.len()) - 1;
    let choices = actions(pieces);
    charge(budget, all * choices.len())?;
    let first = |bits: usize| bits.trailing_zeros() as usize;
    let mut equal = vec![0; pieces.len()];
    for (i, a) in pieces.iter().enumerate() {
        for (j, b) in pieces.iter().enumerate() {
            if a.end == b.end {
                equal[i] |= 1usize << j;
            }
        }
    }
    let same = |bits: usize| bits & !equal[first(bits)] == 0;
    let mut best = vec![(usize::MAX, None); all + 1];
    for remaining in 1..=all {
        if same(remaining) {
            best[remaining].0 = 0;
            continue;
        }
        for (i, a) in choices.iter().enumerate() {
            let yes = remaining & a.yes;
            let no = remaining & a.no;
            if (yes | no) != remaining || yes == 0 || no == 0 || !same(yes) {
                continue;
            }
            let score = best[no].0.saturating_add(1 + a.gate.set.cost());
            if score < best[remaining].0 {
                best[remaining] = (score, Some(i));
            }
        }
    }
    let mut remaining = all;
    let mut tests = Vec::new();
    while !same(remaining) {
        let rule = &choices[best[remaining].1?];
        tests.push((rule.gate, pieces[first(remaining & rule.yes)].end.clone()));
        remaining &= rule.no;
    }
    let result = Plan {
        tests,
        tail: pieces[first(remaining)].end.clone(),
    };
    result.check(pieces).then_some(result)
}

fn destination(body: &mut Body, end: Exit) -> Label {
    if let Exit::Jump(i) = end {
        return i;
    }
    if let Some(i) = body
        .blocks
        .iter()
        .position(|b| b.ops.is_empty() && b.end == end)
    {
        return i;
    }
    let next = body.block();
    body.blocks[next].end = end;
    next
}

fn replace(body: &mut Body, id: Label, arg: Reg, mut plan: Plan) {
    body.at = id;
    let Some((last, yes)) = plan.tests.pop() else {
        body.end(plan.tail);
        return;
    };
    for (gate, end) in plan.tests {
        let test = gate.emit(body, arg);
        let to = destination(body, end);
        let next = body.block();
        body.end(Exit::If(test, to, next));
        body.at = next;
    }
    let test = last.emit(body, arg);
    let no = plan.tail;
    if let (Exit::Return(a), Exit::Return(b)) = (&yes, &no) {
        if a.len() == b.len() && a.iter().zip(b).filter(|(x, y)| x != y).count() == 1 {
            let result = a
                .iter()
                .zip(b)
                .map(|(&x, &y)| match (x, y) {
                    _ if x == y => x,
                    (Num(k), Num(0)) => body.value(Expr::Flag(test, k)),
                    (Num(0), Num(k)) => {
                        body.value(Expr::Flag(Test(test.0.invert(), test.1, test.2), k))
                    }
                    _ => body.value(Expr::Select(test, x, y, Alternative::Same)),
                })
                .collect();
            body.end(Exit::Return(result));
            return;
        }
    }
    let yes = destination(body, yes);
    let no = destination(body, no);
    body.end(Exit::If(test, yes, no));
}

pub(super) fn rewrite(body: &Body) -> Option<Body> {
    if body.blocks.len() > 384 || body.registers > 2048 {
        return None;
    }
    let mut roots = body
        .order()
        .into_iter()
        .filter_map(|root| {
            let Exit::If(Test(c, a, b), yes, no) = body.blocks[root].end else {
                return None;
            };
            let (r, c, k) = match (a, b) {
                (Var(r), Num(k)) => (r, c, k),
                (Num(k), Var(r)) => (r, c.swap(), k),
                _ => return None,
            };
            Some((root, r, c, k, yes, no))
        })
        .peekable();
    roots.peek()?;
    let mut proposed = body.clone();
    let live = super::allocate::discard_unused(&mut proposed);
    let mut budget = 2048;
    let mut states = 65536;
    let mut changed = false;
    for (root, input, c, k, yes, no) in roots {
        let ctx = Context {
            body,
            live: &live,
            input,
        };
        if let Some(plan) = ctx
            .partition(root, (c, k), yes, no, &mut budget)
            .and_then(|pieces| plan(&pieces, &mut states))
        {
            replace(&mut proposed, root, input, plan);
            changed = true;
        }
        if budget == 0 || states == 0 {
            break;
        }
    }
    proposed.at = body.at;
    changed.then_some(proposed)
}
