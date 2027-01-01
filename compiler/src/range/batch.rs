use super::inputs::{immutable, reusable};
use super::sequence::{lookups, Lookup};
use super::transfer::Scalar;
use crate::ir::*;
use crate::tree::{Binary, Endian, Type};

#[derive(Clone, Copy)]
pub(crate) struct Queries {
    pub storage: Slot,
    pub ordinal: Value,
    pub width: usize,
    pub shift: u32,
}

struct Values<'a> {
    g: &'a Graph,
    ops: Vec<Option<&'a Step>>,
}

impl<'a> Values<'a> {
    fn new(g: &'a Graph) -> Self {
        let mut ops = vec![None; g.regs.len()];
        for s in g.blocks.iter().flat_map(|b| &b.steps) {
            if let Some(v) = s.value {
                ops[v] = Some(s);
            }
        }
        Self { g, ops }
    }

    fn op(&self, v: Value) -> Option<&'a Op> {
        Some(&self.ops[v]?.op)
    }

    fn bind(&self, p: Slot) -> Option<Value> {
        let place = &self.g.places[p];
        if p < self.g.sig.inputs.len()
            || place.mutable
            || place.address.is_some()
            || place.home.is_some()
        {
            return None;
        }
        let mut writes = self
            .g
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter_map(|s| match s.op {
                Op::Bind(q, v) if q == p => Some(v),
                _ => None,
            });
        let v = writes.next()?;
        writes.next().is_none().then_some(v)
    }

    fn input(&self, v: Value) -> Option<Slot> {
        let &Op::Load(p) = self.op(v)? else {
            return None;
        };
        immutable(self.g, p).then_some(p)
    }

    fn queries(&self, v: Value) -> Option<Queries> {
        let v = match *self.op(v)? {
            Op::Load(p) => self.bind(p)?,
            _ => v,
        };
        let &Op::Read(cell, lane) = self.op(v)? else {
            return None;
        };
        let &Op::Locate(view, index, f) = self.op(cell)? else {
            return None;
        };
        let storage = self.input(view)?;
        let Type::View(unit, false) = self.g.sig.inputs[storage] else {
            return None;
        };
        let width = lane.unit.width();
        if f.write
            || !lane.unit.unsigned()
            || lane.offset != 0
            || lane.order == Some(Endian::Big)
            || f.extent * unit.width() != width
            || self.ops[cell]?.error.is_none()
        {
            return None;
        }
        let ordinal = if f.extent == 1 {
            index
        } else {
            let &Op::Binary(Binary::Mul, x, y) = self.op(index)? else {
                return None;
            };
            if self.ops[index]?.error.is_none() || self.g.regs[index].ty != WORD {
                return None;
            }
            match (self.op(x)?, self.op(y)?) {
                (&Op::Constant(n), _) if n == f.extent as u64 => y,
                (_, &Op::Constant(n)) if n == f.extent as u64 => x,
                _ => return None,
            }
        };
        let &Op::Load(cursor) = self.op(ordinal)? else {
            return None;
        };
        if !self.g.iterations.iter().any(|it| it.cursor == cursor) {
            return None;
        }
        Some(Queries {
            storage,
            ordinal,
            width,
            shift: f.extent.trailing_zeros(),
        })
    }
}

pub(crate) fn nested(g: &Graph, op: Lookup) -> Option<Queries> {
    let Scalar::Slot(p) = op.needle else {
        return None;
    };
    if !op.full || op.start != Some(0) || !immutable(g, op.table) {
        return None;
    }
    let values = Values::new(g);
    values.queries(values.bind(p)?)
}

fn projection(g: &Graph) -> Option<Lookup> {
    let [it] = g.iterations[..] else {
        return None;
    };
    if g.body != (it.enter, 0)
        || g.input_checks.is_empty()
        || g.contract.pre.len() != g.input_checks.len()
    {
        return None;
    }
    let scans = super::scan::collect(g);
    let op = *lookups(g, &scans).get(&it.enter)?;
    let Scalar::Slot(p) = op.needle else {
        return None;
    };
    if !op.returns_index || !immutable(g, p) {
        return None;
    }
    let init = &g.blocks[it.enter];
    if !init.steps.iter().all(|s| {
        s.error.is_none()
            && match s.op {
                Op::Load(_) | Op::Len(_) | Op::Constant(_) => true,
                Op::Bind(q, v) => q == it.cursor && v == it.low,
                _ => false,
            }
    }) {
        return None;
    }
    Some(op)
}

pub(crate) fn call(m: &Module, g: &Graph, at: (Label, usize)) -> Option<(Lookup, Queries, Value)> {
    if g.iterations.is_empty() {
        return None;
    }
    let Op::Call(id, args) = &g.blocks[at.0].steps[at.1].op else {
        return None;
    };
    let callee = &m.graphs[*id];
    let mut op = projection(callee)?;
    let Scalar::Slot(p) = op.needle else {
        return None;
    };
    let Actual::Value(key) = args[p] else {
        return None;
    };
    let Actual::Value(table) = args[op.table] else {
        return None;
    };
    let values = Values::new(g);
    let queries = values.queries(key)?;
    op.table = values.input(table)?;
    if !super::inputs::stable(g, Some(*id)) {
        return None;
    }
    let known = reusable(m, g, at, *id);
    (known.len() == callee.input_checks.len()).then_some((op, queries, key))
}
