use super::predicate;
use crate::ir::{Actual, Block, End, Graph, Op};
use crate::tree::{Effects, ResultType, Type, Unit};
use std::collections::BTreeMap;

pub(crate) const VIEW: Type = Type::View(Unit::BYTE, false);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Lane {
    mask: u8,
    value: u8,
}

impl Lane {
    fn exact(set: [bool; 256]) -> Option<Self> {
        let first = set.iter().position(|&v| v)? as u8;
        let mut mask = u8::MAX;
        for (x, &yes) in set.iter().enumerate() {
            if yes {
                mask &= !(x as u8 ^ first);
            }
        }
        let value = first & mask;
        set.iter()
            .enumerate()
            .all(|(x, &yes)| yes == (x as u8 & mask == value))
            .then_some(Self { mask, value })
    }
}

#[derive(Default)]
pub(crate) struct Literals {
    lanes: BTreeMap<(usize, usize, u8), Option<Lane>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Key {
    pub(crate) width: usize,
    pub(crate) mask: u64,
    pub(crate) value: u64,
}

impl Literals {
    pub(crate) fn accepted(
        &mut self,
        functions: &[Graph],
        id: usize,
        fixed: usize,
        bytes: &[u8],
    ) -> Option<Key> {
        let g = functions.get(id)?;
        if !(1..=8).contains(&bytes.len()) {
            return None;
        }
        let mut mask = 0;
        let mut value = 0;
        for (i, &byte) in bytes.iter().enumerate() {
            if self.lanes.len() >= 512 {
                return None;
            }
            let lane = (*self
                .lanes
                .entry((id, fixed, byte))
                .or_insert_with(|| Lane::exact(predicate::accepts(g, fixed, byte)?)))?;
            mask |= u64::from(lane.mask) << (8 * i);
            value |= u64::from(lane.value) << (8 * i);
        }
        Some(Key {
            width: bytes.len(),
            mask,
            value,
        })
    }
}

fn constant(g: &Graph, block: &Block, ty: Type) -> Option<u64> {
    let [s] = block.steps.as_slice() else {
        return None;
    };
    let (Op::Constant(n), End::Return(Some(v), None)) = (&s.op, block.end) else {
        return None;
    };
    let source = g.regs.get(v)?.ty;
    (s.value == Some(v)
        && s.error.is_none()
        && (ty == source || (ty.number() && source.number() && source.maximum() <= ty.maximum()))
        && *n <= ty.maximum())
    .then_some(*n)
}

pub(crate) fn cases(
    g: &Graph,
    mut visit: impl FnMut(usize, usize, &[u8], u64) -> Option<()>,
) -> Option<u64> {
    let ResultType::Value(result) = g.sig.result else {
        return None;
    };
    if g.sig.inputs != [VIEW]
        || g.sig.by_address != [false]
        || g.sig.parameters.len() != 1
        || g.sig.parameters[0].ty != VIEW
        || !result.scalar()
        || g.sig.effects != Effects::Pure
        || g.sig.output.is_some()
        || g.sig.cleanup.is_some()
        || g.interface.is_some()
        || g.body.0 != 0
        || g.contract.selected.is_some()
        || !g.input_checks.is_empty()
        || !g.cleanup.is_empty()
        || !g.iterations.is_empty()
    {
        return None;
    }
    let mut at = 0;
    let mut count = 0;
    loop {
        let block = g.blocks.get(at)?;
        if let Some(value) = constant(g, block, result) {
            return Some(value);
        }
        count += 1;
        if count > 64 {
            return None;
        }
        let start = if at == 0 { g.body.1 } else { 0 };
        let [a, b, call] = block.steps.get(start..)? else {
            return None;
        };
        let (Op::Call(id, args), End::Branch(v, yes, no)) = (&call.op, block.end) else {
            return None;
        };
        let [Actual::Value(left), Actual::Value(right)] = args.as_slice() else {
            return None;
        };
        if call.error.is_some()
            || call.value != Some(v)
            || g.regs.get(v)?.ty != Type::Bool
            || a.error.is_some()
            || b.error.is_some()
            || a.value != Some(*left)
            || b.value != Some(*right)
            || g.regs.get(*left)?.ty != VIEW
            || g.regs.get(*right)?.ty != VIEW
        {
            return None;
        }
        let (fixed, literal) = match (&a.op, &b.op) {
            (Op::Load(0), Op::Bytes(x)) => (1, x),
            (Op::Bytes(x), Op::Load(0)) => (0, x),
            _ => return None,
        };

        let answer = constant(g, g.blocks.get(yes)?, result)?;
        visit(*id, fixed, literal.as_slice(), answer)?;
        at = no;
    }
}

#[test]
fn only_exact_bit_constraints_are_usable() {
    for mask in 0u8..=255 {
        for value in 0u8..=255 {
            if value & mask != value {
                continue;
            }
            let table = std::array::from_fn(|x| x as u8 & mask == value);
            assert_eq!(Lane::exact(table), Some(Lane { mask, value }));
        }
    }
    assert_eq!(Lane::exact([false; 256]), None);
    assert_eq!(Lane::exact(std::array::from_fn(|x| x < 7)), None);
    assert_eq!(
        Lane::exact(std::array::from_fn(|x| [0, 1, 2, 7].contains(&x))),
        None
    );
}
