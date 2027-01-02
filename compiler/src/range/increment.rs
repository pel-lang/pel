use super::scan::skips;
use super::transfer::Scalar;
use crate::ir::*;
use crate::tree::{Binary, WordOp};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct Addition<'a> {
    pub slot: Slot,
    pub prefix: &'a [Step],
    pub overflow: Option<(Label, Value)>,
    operands: [Value; 2],
}

impl<'a> Addition<'a> {
    pub fn at(g: &'a Graph, action: Label, next: Label) -> Option<Self> {
        let block = g.blocks.get(action)?;
        let (prefix, sum, bind, to, overflow) = match block.end {
            End::Branch(test, pass, fail) => {
                let sum = checked_success(block, test)?;
                let success = g.blocks.get(pass)?;
                let ([bind], End::Jump(to)) = (success.steps.as_slice(), success.end) else {
                    return None;
                };
                (
                    &block.steps[..block.steps.len() - 3],
                    sum,
                    bind,
                    to,
                    Some((fail, sum.error?)),
                )
            }
            End::Jump(to) => {
                let [prefix @ .., sum, bind] = block.steps.as_slice() else {
                    return None;
                };
                (prefix, sum, bind, to, None)
            }
            _ => return None,
        };
        let Op::Binary(op, a, b) = sum.op else {
            return None;
        };
        let Op::Bind(slot, result) = bind.op else {
            return None;
        };
        let expected = if overflow.is_some() {
            Binary::Add
        } else {
            Binary::Word(WordOp::WrapAdd)
        };
        if op != expected
            || sum.error.is_some() != overflow.is_some()
            || bind.error.is_some()
            || bind.value.is_some()
            || sum.value != Some(result)
            || g.regs.get(result)?.ty != WORD
            || g.places.get(slot)?.ty != WORD
            || !skips(g, to, next)
        {
            return None;
        }
        Some(Self {
            slot,
            prefix,
            overflow,
            operands: [a, b],
        })
    }

    fn amount(&self, read: impl Fn(Value) -> Option<Scalar>) -> Option<u64> {
        match self.operands.map(read) {
            [Some(Scalar::Literal(n)), Some(Scalar::Slot(p))]
            | [Some(Scalar::Slot(p)), Some(Scalar::Literal(n))]
                if p == self.slot =>
            {
                Some(n)
            }
            _ => None,
        }
    }

    pub fn by_one(&self, read: impl Fn(Value) -> Option<Scalar>) -> bool {
        self.amount(read) == Some(1)
    }
}

pub(super) fn increment(
    g: &Graph,
    update: &Addition<'_>,
    locals: &mut BTreeSet<Slot>,
    maximum: u8,
) -> Option<u8> {
    let mut bindings = BTreeMap::new();
    let mut values = BTreeMap::new();
    for s in update.prefix {
        if s.error.is_some() {
            return None;
        }
        let value = match s.op {
            Op::Constant(n) if n > 0 && n <= u64::from(maximum) => Scalar::Literal(n),
            Op::Load(p) if p == update.slot => Scalar::Slot(p),
            Op::Load(p) => *bindings.get(&p)?,
            Op::Bind(p, v) => {
                let local = g.places.get(p)?;
                if p == update.slot
                    || p < g.sig.inputs.len()
                    || local.mutable
                    || local.ty != WORD
                    || local.parent.is_some()
                    || local.address.is_some()
                    || local.home.is_some()
                    || local.reborrow.is_some()
                    || s.value.is_some()
                    || !locals.insert(p)
                {
                    return None;
                }
                bindings.insert(p, *values.get(&v)?);
                continue;
            }
            _ => return None,
        };
        let v = s.value?;
        if g.regs.get(v)?.ty != WORD || values.insert(v, value).is_some() {
            return None;
        }
    }
    u8::try_from(update.amount(|v| values.get(&v).copied())?).ok()
}

pub(crate) fn counter(g: &Graph, action: Label, next: Label) -> Option<(Slot, bool)> {
    let update = Addition::at(g, action, next)?;
    let mut locals = BTreeSet::new();
    increment(g, &update, &mut locals, 1)?;
    let block = &g.blocks[action];
    let pass = match block.end {
        End::Branch(_, pass, _) => Some(pass),
        _ => None,
    };
    let values: BTreeSet<_> = block
        .steps
        .iter()
        .flat_map(|step| step.value.into_iter().chain(step.error))
        .collect();
    if escapes(
        g,
        |p| locals.contains(&p),
        &values,
        |i| i == action || Some(i) == pass,
        |i, v| Some((i, v)) == update.overflow,
    ) {
        return None;
    }
    Some((update.slot, update.overflow.is_some()))
}

pub(super) fn escapes(
    g: &Graph,
    slot: impl Fn(Slot) -> bool + Copy,
    values: &BTreeSet<Value>,
    inside: impl Fn(Label) -> bool,
    failure: impl Fn(Label, Value) -> bool,
) -> bool {
    let value = |v| values.contains(&v);
    if g.alternatives
        .values()
        .flatten()
        .any(|edge| slot(edge.parent) || edge.via.is_some_and(value))
    {
        return true;
    }
    if g.places.iter().any(|p| {
        p.parent.is_some_and(slot)
            || p.reborrow.is_some_and(value)
            || p.address.is_some_and(|(v, _)| value(v))
            || p.home.is_some_and(|(s, _)| slot(s))
    }) {
        return true;
    }
    g.blocks.iter().enumerate().any(|(i, b)| {
        if inside(i) {
            return false;
        }
        let used = b.unwind.is_some_and(slot)
            || match b.end {
                End::Fail(v) => value(v) && !failure(i, v),
                End::Branch(v, ..) => value(v),
                End::Return(v, e) => v.is_some_and(value) || e.is_some_and(value),
                End::Open | End::Jump(_) => false,
            };
        used || b.steps.iter().any(|s| match &s.op {
            Op::Constant(_) | Op::Bytes(_) => false,
            Op::Load(p)
            | Op::Project(p)
            | Op::LocalArray(p, _)
            | Op::New(p)
            | Op::Vacant(p)
            | Op::Adopt(p)
            | Op::Drop(p)
            | Op::Release(p) => slot(*p),
            Op::Install(p, q) | Op::Move(p, q) | Op::Take(p, q) => slot(*p) || slot(*q),
            Op::Bind(p, v) | Op::Resize(p, v) => slot(*p) || value(*v),
            Op::Len(v)
            | Op::LeView(v)
            | Op::Read(v, _)
            | Op::Fits(v)
            | Op::Convert(v)
            | Op::Not(v)
            | Op::Zeros(_, v)
            | Op::Guard(v)
            | Op::Assert(v) => value(*v),
            Op::Input(x, y)
            | Op::Output(x, y)
            | Op::Binary(_, x, y)
            | Op::Signed(_, x, y)
            | Op::Locate(x, y, _)
            | Op::Write(x, _, y) => value(*x) || value(*y),
            Op::Part(x, y, z) => value(*x) || value(*y) || value(*z),
            Op::Call(_, args) | Op::Foreign(args) => args.iter().any(|arg| match *arg {
                Actual::Value(v) => value(v),
                Actual::Out(p) | Actual::Edit(p) | Actual::Transfer(p) => slot(p),
            }),
            Op::Publish(args) => args.iter().any(|arg| match *arg {
                Payload::Value(v) => value(v),
                Payload::Owner(p) => slot(p),
            }),
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skipped_definitions_are_local_and_precede_their_uses() {
        let mut m = crate::build(
            "pub fn count(data:&[u8])->usize {
                let mut n=0;
                for i in 0..data.len() {
                    if data[i]==10 {let previous=n; let unit=1; n=previous+unit;}
                }
                return n;
            }",
        )
        .unwrap();
        let g = &mut m.graphs[0];
        let it = g.iterations[0];
        let slot = g.places.iter().position(|p| p.name == "previous").unwrap();
        let (action, def, v) = g
            .blocks
            .iter()
            .enumerate()
            .find_map(|(at, b)| {
                b.steps.iter().enumerate().find_map(|(i, s)| match s.op {
                    Op::Bind(p, v) if p == slot => Some((at, i, v)),
                    _ => None,
                })
            })
            .unwrap();
        let load = g.blocks[action]
            .steps
            .iter()
            .position(|s| matches!(s.op,Op::Load(p) if p==slot))
            .unwrap();
        let accepted = |g: &Graph| counter(g, action, it.next).is_some();
        assert!(accepted(g));
        g.blocks[action].steps.swap(def, load);
        assert!(!accepted(g));
        g.blocks[action].steps.swap(def, load);
        let End::Branch(_, _, fail) = g.blocks[action].end else {
            panic!()
        };
        for at in [it.enter, it.next, fail] {
            let original = g.blocks[at].end;
            g.blocks[at].end = End::Return(Some(v), None);
            assert!(!accepted(g));
            g.blocks[at].end = original;
        }
        assert!(accepted(g));
        let exit = g
            .blocks
            .iter_mut()
            .find(|b| matches!(b.end, End::Return(..)))
            .unwrap();
        exit.steps[0].op = Op::Load(slot);
        assert!(!accepted(g));
    }
}
