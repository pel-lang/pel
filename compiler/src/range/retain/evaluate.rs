use super::{checked, direct, guards, BYTE, LANE, VIEW};
use crate::ir::*;
use crate::tree::{Binary, Type};
use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq)]
enum Datum {
    Number(u64),
    Truth(bool),
    View,
    Length,
    Cursor,
    Count,
    Advanced,
    Source,
    Destination,
    Trap,
}

use Datum::*;

impl Datum {
    fn number(self) -> Option<u64> {
        match self {
            Number(n) => Some(n),
            _ => None,
        }
    }

    fn binary(self, op: Binary, other: Self, ty: Type) -> Option<Self> {
        use Binary::*;
        if ty == Type::Bool {
            let cmp = Comparison::from_binary(op)?;
            return Some(Truth(match (self, other) {
                (Number(a), Number(b)) => cmp.test(a, b),
                (Truth(a), Truth(b)) if matches!(op, Eq | Ne) => cmp.test(a.into(), b.into()),
                _ => return None,
            }));
        }
        if ty != WORD {
            return None;
        }
        if op == Add && matches!((self, other), (Count, Number(1)) | (Number(1), Count)) {
            return Some(Advanced);
        }
        let (a, b) = (self.number()?, other.number()?);
        let result = match op {
            Add => a.checked_add(b),
            Sub => a.checked_sub(b),
            Mul => a.checked_mul(b),
            Div => a.checked_div(b),
            Mod => a.checked_rem(b),
            Shl => (b < 64 && a <= u64::MAX >> b).then(|| a << b),
            Shr => (b < 64).then(|| a >> b),
            Band => Some(a & b),
            Bor => Some(a | b),
            Xor => Some(a ^ b),
            Word(op) => Some(op.evaluate(a, b)),
            _ => return None,
        };
        Some(result.map_or(Trap, Number))
    }
}

struct State<'a> {
    g: &'a Graph,
    count: Option<Slot>,
    slots: Vec<Option<Datum>>,
    values: Vec<Option<Datum>>,
    read: bool,
    stored: Option<u8>,
}

impl State<'_> {
    fn get(&self, v: Value) -> Option<Datum> {
        *self.values.get(v)?
    }

    fn bind(&mut self, p: Slot, v: Value) -> Option<Datum> {
        let place = self.g.places.get(p)?;
        let ty = self.g.regs.get(v)?.ty;
        let value = self.get(v)?;
        if !place.ty.scalar()
            || ty != place.ty
                && !(ty.number() && place.ty.number() && ty.maximum() <= place.ty.maximum())
        {
            return None;
        }
        match self.slots[p] {
            Some(Count) if Some(p) == self.count && value == Advanced && self.stored.is_some() => {}
            None => {}
            Some(_) if Some(p) != self.count && place.mutable => {}
            _ => return None,
        }
        self.slots[p] = Some(value);
        Some(value)
    }

    fn step(&mut self, s: &Step, input: Option<u8>) -> Option<Datum> {
        match s.op {
            Op::Bind(p, v) if s.value.is_none() => return self.bind(p, v),
            Op::Write(cell, LANE, v)
                if s.value.is_none()
                    && (self.read || self.count.is_none())
                    && self.stored.is_none()
                    && self.get(cell)? == Destination
                    && self.g.regs.get(v)?.ty == BYTE =>
            {
                let value = self.get(v)?;
                self.stored = Some(u8::try_from(value.number()?).ok()?);
                return Some(value);
            }
            _ => {}
        }
        let id = s.value?;
        let reg = self.g.regs.get(id)?;
        let ty = reg.ty;
        let value = match s.op {
            Op::Constant(n) if ty.number() && n <= ty.maximum() => Number(n),
            Op::Constant(n) if ty == Type::Bool && n <= 1 => Truth(n != 0),
            Op::Load(p) if self.g.places.get(p)?.ty == ty && (p != 0 || reg.from == Some(0)) => {
                self.slots[p]?
            }
            Op::Len(v) if self.get(v)? == View && ty == WORD => Length,
            Op::Locate(v, i, access)
                if self.get(v)? == View
                    && access.extent == 1
                    && reg.from == Some(0)
                    && ty == Type::Cell(LANE.unit, access.write)
                    && self.stored.is_none() =>
            {
                match (access.write, self.get(i)?) {
                    (false, Cursor) => Source,
                    (true, Count) if self.count.is_some() => Destination,
                    (true, Cursor) if self.count.is_none() => Destination,
                    _ => return None,
                }
            }
            Op::Read(cell, LANE)
                if ty == BYTE && self.get(cell)? == Source && self.stored.is_none() =>
            {
                self.read = true;
                Number(input?.into())
            }
            Op::Fits(v) if ty.number() && self.g.regs.get(v)?.ty.maximum() > ty.maximum() => {
                let n = self.get(v)?.number()?;
                if n <= ty.maximum() {
                    Number(n)
                } else {
                    Trap
                }
            }
            Op::Not(v) if ty == Type::Bool => {
                let Truth(b) = self.get(v)? else {
                    return None;
                };
                Truth(!b)
            }
            Op::Zeros(op, v) if ty == WORD => Number(op.evaluate(self.get(v)?.number()?)),
            Op::Binary(op, a, b) => self.get(a)?.binary(op, self.get(b)?, ty)?,
            _ => return None,
        };
        self.values[id] = Some(value);
        Some(value)
    }
}

type Body<'a> = Vec<Option<(&'a [Step], End)>>;

fn header(g: &Graph, it: Iteration) -> Option<Label> {
    let End::Jump(head) = g.blocks.get(it.enter)?.end else {
        return None;
    };
    let [index, test] = g.blocks.get(head)?.steps.as_slice() else {
        return None;
    };
    let [one, add, _] = g.blocks.get(it.next)?.steps.as_slice() else {
        return None;
    };
    if g.places.get(it.cursor)?.ty != WORD
        || g.places[it.cursor].mutable
        || g.regs.get(test.value?)?.ty != Type::Bool
        || g.regs.get(index.value?)?.ty != WORD
        || g.regs.get(one.value?)?.ty != WORD
        || g.regs.get(add.value?)?.ty != WORD
    {
        return None;
    }
    Some(head)
}

fn body<'a>(
    g: &'a Graph,
    it: Iteration,
    exit: Label,
    guards: &BTreeSet<Label>,
) -> Option<Body<'a>> {
    use Binary::*;
    let head = header(g, it)?;
    let mut defined = vec![false; g.regs.len()];
    let mut plan = vec![None; g.blocks.len()];
    for (at, b) in g.blocks.iter().enumerate() {
        if b.unwind.is_some() || b.steps.len() > 64 {
            return None;
        }
        for v in b
            .steps
            .iter()
            .flat_map(|s| s.value.into_iter().chain(s.error))
        {
            if std::mem::replace(defined.get_mut(v)?, true) {
                return None;
            }
        }
        if [it.enter, head, it.next, exit].contains(&at)
            || guards.contains(&at)
            || matches!(b.end, End::Fail(_))
        {
            continue;
        }
        let (steps, end) = match b.end {
            End::Branch(test, pass, fail) if checked_success(b, test).is_some() => {
                let (prefix, _) = checked(g, b, test, fail)?;
                (&b.steps[..=prefix.len()], End::Jump(pass))
            }
            End::Jump(_) | End::Branch(..) => (b.steps.as_slice(), b.end),
            _ => return None,
        };
        for (j, s) in steps.iter().enumerate() {
            let fallible = match s.op {
                Op::Fits(_)
                | Op::Locate(..)
                | Op::Binary(Add | Sub | Mul | Div | Mod | Shl | Shr, ..) => true,
                Op::Bind(..)
                | Op::Write(_, LANE, _)
                | Op::Read(_, LANE)
                | Op::Load(_)
                | Op::Len(_)
                | Op::Constant(_)
                | Op::Not(_)
                | Op::Zeros(..)
                | Op::Binary(..) => false,
                _ => return None,
            };
            if fallible != s.error.is_some()
                || fallible != (steps.len() < b.steps.len() && j + 1 == steps.len())
            {
                return None;
            }
        }
        plan[at] = Some((steps, end));
    }
    for &(_, end) in plan.iter().flatten() {
        let valid = |to| to == it.next || plan.get(to).is_some_and(Option::is_some);
        match end {
            End::Jump(to) if valid(to) => {}
            End::Branch(_, yes, no) if valid(yes) && valid(no) => {}
            _ => return None,
        }
    }
    Some(plan)
}

fn initial(g: &Graph, it: Iteration, count: Option<Slot>) -> Option<State<'_>> {
    let mut state = State {
        g,
        count,
        slots: vec![None; g.places.len()],
        values: vec![None; g.regs.len()],
        read: false,
        stored: None,
    };
    state.slots[0] = Some(View);
    for s in &g.blocks[it.enter].steps {
        if s.error.is_some()
            || matches!(s.op, Op::Bind(p, _) if Some(p) != count && g.places.get(p)?.mutable)
            || !matches!(
                s.op,
                Op::Constant(_) | Op::Len(_) | Op::Load(_) | Op::Bind(..)
            )
        {
            return None;
        }
        state.step(s, None)?;
    }
    if state.get(it.low)? != Number(0)
        || state.get(it.high)? != Length
        || state.slots[it.cursor]? != Number(0)
    {
        return None;
    }
    state.slots[it.cursor] = Some(Cursor);
    if let Some(p) = count {
        if g.places.get(p)?.ty != WORD || !g.places[p].mutable || state.slots[p]? != Number(0) {
            return None;
        }
        state.slots[p] = Some(Count);
    }
    Some(state)
}

pub(super) fn full_range(g: &Graph, it: Iteration) -> Option<Label> {
    let head = header(g, it)?;
    initial(g, it, None)?;
    Some(head)
}

fn returns_length(state: &mut State, exit: Label) -> Option<()> {
    let block = state.g.blocks.get(exit)?;
    let End::Return(Some(v), None) = block.end else {
        return None;
    };
    for s in &block.steps {
        if s.error.is_some() || !matches!(s.op, Op::Load(_) | Op::Len(_)) {
            return None;
        }
        state.step(s, None)?;
    }
    (state.get(v)? == Length && state.g.regs.get(v)?.ty == WORD).then_some(())
}

pub(super) fn table(
    g: &Graph,
    it: Iteration,
    exit: Label,
    count: Option<Slot>,
) -> Option<[Option<u8>; 256]> {
    if g.regs.len() > 512
        || g.blocks.len() > 128
        || g.places.len() > 128
        || (0..g.places.len()).any(|p| direct(g, p).is_none())
        || g.require_plain_image().is_err()
        || g.places.first()?.ty != VIEW
        || g.places[0].mutable
    {
        return None;
    }
    let mut checks = BTreeSet::new();
    let admitted = if count.is_none() {
        guards::domain(g, it, &mut checks)?
    } else {
        [true; 256]
    };
    let plan = body(g, it, exit, &checks)?;
    let mut state = initial(g, it, count)?;
    if count.is_none() {
        if !plan
            .iter()
            .flatten()
            .any(|(steps, _)| steps.iter().any(|s| matches!(s.op, Op::Write(_, LANE, _))))
        {
            return None;
        }
        returns_length(&mut state, exit)?;
    }
    let initial = state.slots.clone();
    let mut result = [None; 256];
    'byte: for input in 0..=u8::MAX {
        if !admitted[usize::from(input)] {
            continue;
        }
        state.slots.copy_from_slice(&initial);
        state.values.fill(None);
        state.read = false;
        state.stored = None;
        let mut at = it.first;
        for _ in 0..plan.len() {
            if at == it.next {
                break;
            }
            let (steps, end) = (*plan.get(at)?)?;
            for s in steps {
                if state.step(s, Some(input))? == Trap {
                    if count.is_some() {
                        return None;
                    }
                    continue 'byte;
                }
            }
            at = match end {
                End::Jump(to) => to,
                End::Branch(test, yes, no) => match state.get(test)? {
                    Truth(true) => yes,
                    Truth(false) => no,
                    _ => return None,
                },
                _ => return None,
            };
        }
        if at != it.next {
            return None;
        }
        if let Some(p) = count {
            let expected = if state.stored.is_some() {
                Advanced
            } else {
                Count
            };
            if !state.read || state.slots[p]? != expected {
                return None;
            }
        } else if state.stored.is_none() {
            return None;
        }
        result[usize::from(input)] = state.stored;
    }
    Some(result)
}
