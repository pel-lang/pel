use super::{facts::Facts, Insn, Key, Reg, Selection};
use crate::model::{Cmp, Id, Model, Outcome, Test, Value, Version, Width, REGISTERS};

#[derive(Clone, Copy)]
struct Span {
    low: u64,
    high: u64,
}

fn literal(m: &Model, x: Id) -> Option<u64> {
    match m.value(x) {
        Value::Num(n) | Value::Variant(_, n) => Some(n),
        _ => None,
    }
}

fn test(m: &Model, Test(a, op, b): Test) -> Option<(Id, Cmp, u64)> {
    match (literal(m, a), literal(m, b)) {
        (None, Some(n)) => Some((a, op, n)),
        (Some(n), None) => Some((b, op.reverse(), n)),
        _ => None,
    }
}

impl Span {
    fn halves(self, op: Cmp, n: u64) -> Option<[(bool, Span); 2]> {
        let (cut, first) = match op {
            Cmp::Lt | Cmp::Ge => (n, op == Cmp::Lt),
            Cmp::Le | Cmp::Gt => (n.checked_add(1)?, op == Cmp::Le),
            Cmp::Eq | Cmp::Ne if n == self.low => (n.checked_add(1)?, op == Cmp::Eq),
            Cmp::Eq | Cmp::Ne if n == self.high => (n, op == Cmp::Ne),
            _ => return None,
        };
        (self.low < cut && cut <= self.high).then(|| {
            [
                (
                    first,
                    Span {
                        low: self.low,
                        high: cut - 1,
                    },
                ),
                (
                    !first,
                    Span {
                        low: cut,
                        high: self.high,
                    },
                ),
            ]
        })
    }

    fn partition(
        self,
        m: &Model,
        facts: &Facts,
        key: Id,
        e: &Outcome,
        cuts: &mut Vec<(u64, Id)>,
        depth: usize,
    ) -> Option<()> {
        match e {
            Outcome::Case(c, yes, no) => {
                let (x, op, n) = test(m, *c)?;
                if x != key {
                    return None;
                }
                for (pass, span) in self.halves(op, n)? {
                    let arm = if pass { yes } else { no };
                    span.partition(m, facts, key, arm, cuts, depth.checked_sub(1)?)?;
                }
            }
            Outcome::Return(value, Version::Entry) => {
                Path::Range(key, self).result(m, facts, *value)?;
                if cuts.last().is_none_or(|pair| pair.1 != *value) {
                    cuts.push((self.low, *value));
                }
            }
            _ => return None,
        }
        Some(())
    }
}

fn argument(m: &Model, id: Id) -> Option<(Reg, u64)> {
    let Value::Argument(slot) = m.value(id) else {
        return None;
    };
    let width = m.signature.scalar(slot)?;
    if slot >= REGISTERS || !matches!(width, Width::Word | Width::Byte | Width::Half | Width::Long)
    {
        return None;
    }
    Some((slot as Reg, width.most(&m.enums)))
}

#[derive(Clone, Copy)]
enum Path {
    Range(Id, Span),
    Ordered(Id, Id),
}

impl Path {
    fn result(self, m: &Model, facts: &Facts, id: Id) -> Option<()> {
        let bounds = self.value(m, facts, id, REGISTERS)?;
        (bounds.high <= m.result.most(&m.enums)).then_some(())
    }

    fn value(self, m: &Model, facts: &Facts, id: Id, depth: usize) -> Option<Span> {
        let sub = |x| self.value(m, facts, x, depth.checked_sub(1)?);
        let (low, high) = match m.value(id) {
            Value::Num(n) | Value::Variant(_, n) => (n, n),
            Value::Argument(_) => {
                let (_, top) = argument(m, id)?;
                let (lo, hi) = facts.bounds(id);
                let mut span = Span {
                    low: lo,
                    high: hi.min(top),
                };
                if let Self::Range(key, within) = self {
                    if id == key {
                        span.low = span.low.max(within.low);
                        span.high = span.high.min(within.high);
                    }
                }
                (span.low, span.high)
            }
            Value::Plus(x, y) => {
                let (a, b) = (sub(x)?, sub(y)?);
                (a.low.checked_add(b.low)?, a.high.checked_add(b.high)?)
            }
            Value::Minus(x, y) => {
                let (a, b) = (sub(x)?, sub(y)?);
                let low = if matches!(self, Self::Ordered(u,v) if x == v && y == u) {
                    a.low.saturating_sub(b.high)
                } else {
                    a.low.checked_sub(b.high)?
                };
                (low, a.high.checked_sub(b.low)?)
            }
            Value::Times(x, y) if literal(m, x).is_some() || literal(m, y).is_some() => {
                let (a, b) = (sub(x)?, sub(y)?);
                (a.low.checked_mul(b.low)?, a.high.checked_mul(b.high)?)
            }
            _ => return None,
        };
        (low <= high).then_some(Span { low, high })
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Predicate {
    Range { key: Reg, low: u16, count: u16 },
    Order(Reg, Reg),
}

impl Predicate {
    fn plan(m: &Model, e: &Outcome) -> Option<(Self, Id, Id)> {
        let Outcome::Case(c, yes, no) = e else {
            return None;
        };
        let facts = Facts::entry(m);
        if let Some((key, _, _)) = test(m, *c) {
            let (slot, high) = argument(m, key)?;
            let mut cuts = Vec::new();
            Span { low: 0, high }.partition(m, &facts, key, e, &mut cuts, 3)?;
            let (lo, hi, yes, no) = match cuts[..] {
                [(0, a), (high, b)] => (0, high, a, b),
                [(0, a), (low, b), (high, c)] if a == c => (low, high, b, a),
                _ => return None,
            };
            if lo >= 4096 || hi - lo >= 4096 {
                return None;
            }
            return Some((
                Self::Range {
                    key: slot,
                    low: lo as u16,
                    count: (hi - lo) as u16,
                },
                yes,
                no,
            ));
        }
        let (Outcome::Return(yes, Version::Entry), Outcome::Return(no, Version::Entry)) =
            (&**yes, &**no)
        else {
            return None;
        };
        let Test(a, op, b) = *c;
        let (x, y) = match op {
            Cmp::Lt | Cmp::Ge => (a, b),
            Cmp::Gt | Cmp::Le => (b, a),
            _ => return None,
        };
        let (lt, ge) = if matches!(op, Cmp::Lt | Cmp::Gt) {
            (*yes, *no)
        } else {
            (*no, *yes)
        };
        let (left, right) = (argument(m, x)?.0, argument(m, y)?.0);
        Path::Ordered(x, y).result(m, &facts, lt)?;
        Path::Ordered(y, x).result(m, &facts, ge)?;
        Some((Self::Order(left, right), lt, ge))
    }
}

pub(crate) fn arithmetic(op: Insn) -> Option<(Reg, [Option<Reg>; 2])> {
    use Insn::*;
    match op {
        Add(d, n, m) | Along(d, n, m, 1..=15) | Mul(d, n, m) | Sub(d, n, m) => {
            Some((d, [Some(n), Some(m)]))
        }
        Addi(d, n, _) | Subi(d, n, _) => Some((d, [Some(n), None])),
        Movz(d, _) => Some((d, [None, None])),
        _ => None,
    }
}

fn scale(d: Reg, scratch: Reg, x: Reg, factor: u16) -> Option<(Option<Insn>, Insn)> {
    let combine = |dst, a, b, k| match k {
        0 => Insn::Add(dst, a, b),
        _ => Insn::Along(dst, a, b, k),
    };
    let shift = |a, b| {
        let n = factor.checked_sub(a)?;
        (n.is_multiple_of(b) && (n / b).is_power_of_two()).then(|| (n / b).trailing_zeros() as u8)
    };
    if let Some(k) = shift(1, 1) {
        return Some((None, combine(d, x, x, k)));
    }
    for k in 0..16 {
        let part = 1 + (1u16 << k);
        if part >= factor {
            break;
        }
        for (a, n, b, m) in [
            (1, x, part, scratch),
            (part, scratch, 1, x),
            (part, scratch, part, scratch),
        ] {
            if let Some(by) = shift(a, b) {
                return Some((Some(combine(scratch, x, x, k)), combine(d, n, m, by)));
            }
        }
    }
    None
}

fn products(code: &mut Vec<Insn>, results: [Reg; 2]) {
    for i in (0..code.len().saturating_sub(1)).rev() {
        let (Insn::Movz(temp, k), Insn::Mul(d, a, b)) = (code[i], code[i + 1]) else {
            continue;
        };
        let x = match (a == temp, b == temp) {
            (true, false) => b,
            (false, true) => a,
            _ => continue,
        };
        if results.contains(&temp)
            || code[i + 2..]
                .iter()
                .any(|&op| arithmetic(op).is_none_or(|(_, read)| read.contains(&Some(temp))))
        {
            continue;
        }
        if let Some((first, last)) = scale(d, temp, x, k) {
            code[i + 1] = last;
            if let Some(first) = first {
                code[i] = first;
            } else {
                code.remove(i);
            }
        }
    }
}

fn work(code: &[Insn]) -> Option<usize> {
    let mut total = 0;
    for (i, op) in code.iter().enumerate() {
        total += match op {
            Insn::Bne(n) | Insn::Beq(n) | Insn::Bhs(n) | Insn::Blo(n) => {
                let to = i + (*n / 4) as usize;
                if to <= i {
                    return None;
                }
                let one = work(code.get(i + 1..)?)?;
                let two = work(code.get(to..)?)?;
                return Some(total + 3 + (one + two).div_ceil(2));
            }
            Insn::Ret => return Some(total + 1),
            Insn::Mul(..) => 2,
            _ => 1,
        };
    }
    None
}

pub(super) fn select(m: &Model, e: &Outcome, branched: &[Insn]) -> Option<Vec<Insn>> {
    if !m.stores.is_empty()
        || !m.signature.buffers.is_empty()
        || m.signature.slots() > REGISTERS
        || m.signature.shaded()
    {
        return None;
    }
    let (predicate, yes, no) = Predicate::plan(m, e)?;
    let mut pending = Vec::new();
    let mut values = Selection {
        values: Default::default(),
        pack: true,
        written: None,
    };
    let mut code = Vec::new();
    match predicate {
        Predicate::Order(x, y) => code.push(Insn::Cmp(x, y)),
        Predicate::Range { key, low, count } => {
            let mut checked = key;
            if low != 0 {
                checked = REGISTERS as Reg;
                code.push(Insn::Subi(checked, key, low));
                values
                    .values
                    .insert(Key::Decrement(key as usize, low), REGISTERS);
            }
            code.push(Insn::Cmpi(checked, count));
        }
    }
    let mut next = |id| match literal(m, id) {
        Some(0) => Some(None),
        _ => values.compute(m, id, &mut pending).ok().map(Some),
    };
    let (yes, no) = (next(yes)?, next(no)?);
    let occupied = code.len() - 1;
    if pending.len() + occupied > REGISTERS {
        return None;
    }
    let mut regs = (0..16).collect::<Vec<Reg>>();
    let from = (REGISTERS + occupied) as Reg;
    regs.extend(from..from + pending.len() as Reg);
    code.extend(pending.into_iter().map(|op| op.color(&regs)));
    let side = |x: Option<usize>| x.map_or(31, |r| regs[r]);
    let results = [side(yes), side(no)];
    products(&mut code, results);
    code.push(Insn::Select(0, results[0], results[1], 3, false));
    code.push(Insn::Ret);
    if code.len() > branched.len() || work(&code)? >= work(branched)? {
        return None;
    }
    Schedule::read(&code)?;
    Some(code)
}

pub(crate) struct Schedule {
    pub predicate: Predicate,
    pub start: usize,
    pub values: [Reg; 2],
}

impl Schedule {
    pub(crate) fn read(code: &[Insn]) -> Option<Self> {
        let [prefix @ .., Insn::Select(0, a, b, 3, false), Insn::Ret] = code else {
            return None;
        };
        let (predicate, start) = match prefix {
            [Insn::Subi(d, n, lo), Insn::Cmpi(r, len), ..] if d == r && *lo != 0 && *len != 0 => (
                Predicate::Range {
                    key: *n,
                    low: *lo,
                    count: *len,
                },
                2,
            ),
            [Insn::Cmpi(n, len), ..] if *len != 0 => (
                Predicate::Range {
                    key: *n,
                    low: 0,
                    count: *len,
                },
                1,
            ),
            [Insn::Cmp(n, m), ..] => (Predicate::Order(*n, *m), 1),
            _ => return None,
        };
        if [a, b].iter().any(|&&r| r > 15 && r != 31)
            || prefix.len() - start > REGISTERS
            || !prefix[start..].iter().all(|&op| arithmetic(op).is_some())
        {
            return None;
        }
        Some(Self {
            predicate,
            start,
            values: [*a, *b],
        })
    }
}
