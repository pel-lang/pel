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
        let block = &g.blocks[action];
        let (prefix, sum, bind, to, overflow) = match block.end {
            End::Branch(test, pass, fail) => {
                let sum = checked_success(block, test)?;
                let success = &g.blocks[pass];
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
            || g.regs[result].ty != WORD
            || g.places[slot].ty != WORD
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

    pub fn by_one(&self, read: impl Fn(Value) -> Option<Scalar>) -> bool {
        matches!(self.operands.map(read),
            [Some(Scalar::Literal(1)), Some(Scalar::Slot(p))]
            | [Some(Scalar::Slot(p)), Some(Scalar::Literal(1))] if p == self.slot)
    }
}

pub(crate) fn counter(g: &Graph, action: Label, next: Label) -> Option<(Slot, bool)> {
    let update = Addition::at(g, action, next)?;
    let mut locals = BTreeMap::new();
    let mut values = BTreeMap::new();
    for s in update.prefix {
        if s.error.is_some() {
            return None;
        }
        let value = match s.op {
            Op::Constant(1) => Scalar::Literal(1),
            Op::Load(p) if p == update.slot => Scalar::Slot(p),
            Op::Load(p) => *locals.get(&p)?,
            Op::Bind(p, v) => {
                let local = &g.places[p];
                if p == update.slot
                    || p < g.sig.inputs.len()
                    || local.mutable
                    || local.ty != WORD
                    || local.parent.is_some()
                    || local.address.is_some()
                    || local.home.is_some()
                    || local.reborrow.is_some()
                    || s.value.is_some()
                    || locals.insert(p, *values.get(&v)?).is_some()
                {
                    return None;
                }
                continue;
            }
            _ => return None,
        };
        let v = s.value?;
        if g.regs[v].ty != WORD || values.insert(v, value).is_some() {
            return None;
        }
    }
    if !update.by_one(|v| values.get(&v).copied()) {
        return None;
    }
    if escapes(g, action, &locals, update.overflow) {
        return None;
    }
    Some((update.slot, update.overflow.is_some()))
}

fn escapes(
    g: &Graph,
    action: Label,
    locals: &BTreeMap<Slot, Scalar>,
    overflow: Option<(Label, Value)>,
) -> bool {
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
    let slot = |p| locals.contains_key(&p);
    let value = |v| values.contains(&v);
    if g.places.iter().any(|p| {
        p.parent.is_some_and(slot)
            || p.reborrow.is_some_and(value)
            || p.address.is_some_and(|(v, _)| value(v))
            || p.home.is_some_and(|(s, _)| slot(s))
    }) {
        return true;
    }
    g.blocks.iter().enumerate().any(|(i, b)| {
        if i == action || Some(i) == pass {
            return false;
        }
        let used = match b.end {
            End::Fail(v) => value(v) && Some((i, v)) != overflow,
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
            Op::Install(p, q) | Op::Move(p, q) => slot(*p) || slot(*q),
            Op::Bind(p, v) | Op::Resize(p, v) => slot(*p) || value(*v),
            Op::Len(v)
            | Op::LeView(v)
            | Op::Read(v, _)
            | Op::Fits(v)
            | Op::Not(v)
            | Op::Zeros(_, v)
            | Op::Guard(v)
            | Op::Assert(v) => value(*v),
            Op::Input(x, y)
            | Op::Output(x, y)
            | Op::Binary(_, x, y)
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
