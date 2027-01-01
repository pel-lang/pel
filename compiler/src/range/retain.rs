mod evaluate;
mod guards;

use super::classify::{checked, direct, unit_stride, Region};
use super::increment::{increment, Addition};
use super::scan::skips;
use super::transfer::Scalar;
use crate::ir::*;
use crate::tree::{Effects, ResultType, Type, Unit};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Retain {
    pub storage: Slot,
    pub cursor: Slot,
    pub count: Slot,
    pub low: Value,
    pub high: Value,
    pub load: Value,
    pub comparison: Comparison,
    pub key: Scalar,
    pub store: Label,
    pub exit: Label,
}

#[derive(Clone, Copy)]
enum Term {
    View(Slot),
    Cursor,
    Count(Slot),
    Cell,
    Byte(Value),
    Key(Scalar),
    Test(Value, Comparison, Scalar),
}

enum Access {
    Read(Label),
    Write(Label, Value, Slot),
}

#[derive(Default)]
struct Body {
    storage: Option<Slot>,
    region: Region,
    locals: BTreeMap<Slot, Term>,
    values: BTreeMap<Value, Term>,
}

const VIEW: Type = Type::View(Unit::BYTE, true);
const BYTE: Type = Type::Number(Unit::BYTE);
const LANE: Lane = Lane {
    unit: Unit::BYTE,
    offset: 0,
    order: None,
};

impl Body {
    fn steps(&mut self, g: &Graph, steps: &[Step]) -> Option<()> {
        for s in steps {
            if s.error.is_some() {
                return None;
            }
            if let Op::Bind(p, v) = s.op {
                let place = g.places.get(p)?;
                let term = *self.values.get(&v)?;
                if s.value.is_some()
                    || p < g.sig.inputs.len()
                    || place.mutable
                    || place.ty != g.regs.get(v)?.ty
                    || !matches!(term, Term::Byte(_) | Term::Test(..) | Term::Key(_))
                    || !self.region.locals.insert(p)
                    || self.locals.insert(p, term).is_some()
                {
                    return None;
                }
                continue;
            }
            let v = s.value?;
            let ty = g.regs.get(v)?.ty;
            let term = match s.op {
                Op::Load(p) if g.places.get(p)?.ty == ty => match ty {
                    VIEW if g.sig.inputs.get(p) == Some(&VIEW)
                        && !g.places[p].mutable
                        && g.regs[v].from == Some(p) =>
                    {
                        Term::View(p)
                    }
                    _ if ty.number()
                        && g.sig.inputs.get(p) == Some(&ty)
                        && !g.places[p].mutable =>
                    {
                        Term::Key(Scalar::Slot(p))
                    }
                    WORD if p >= g.sig.inputs.len() && g.places[p].mutable => Term::Count(p),
                    _ => *self.locals.get(&p)?,
                },
                Op::Read(cell, lane)
                    if lane == LANE
                        && ty == BYTE
                        && matches!(self.values.get(&cell)?, Term::Cell) =>
                {
                    Term::Byte(v)
                }
                Op::Constant(n) if ty.number() && n <= ty.maximum() => {
                    Term::Key(Scalar::Literal(n))
                }
                Op::Binary(op, a, b) if ty == Type::Bool => {
                    let op = Comparison::from_binary(op)?;
                    match (*self.values.get(&a)?, *self.values.get(&b)?) {
                        (Term::Byte(x), Term::Key(key)) => Term::Test(x, op, key),
                        (Term::Key(key), Term::Byte(x)) => Term::Test(x, op.swap(), key),
                        _ => return None,
                    }
                }
                Op::Not(x) if ty == Type::Bool => {
                    let Term::Test(byte, op, n) = *self.values.get(&x)? else {
                        return None;
                    };
                    Term::Test(byte, op.invert(), n)
                }
                _ => return None,
            };
            self.values.insert(v, term);
        }
        Some(())
    }

    fn access(&mut self, g: &Graph, at: Label) -> Option<Access> {
        let block = self.region.block(g, at)?;
        let End::Branch(test, pass, fail) = block.end else {
            return None;
        };
        let (prefix, step) = checked(g, block, test, fail)?;
        self.steps(g, prefix)?;
        let Op::Locate(view, index, access) = step.op else {
            return None;
        };
        let Term::View(storage) = *self.values.get(&view)? else {
            return None;
        };
        let cell = step.value?;
        let reg = g.regs.get(cell)?;
        if access.extent != 1
            || *self.storage.get_or_insert(storage) != storage
            || reg.ty != Type::Cell(Unit::BYTE, access.write)
            || reg.from != Some(storage)
        {
            return None;
        }
        self.region.failures.insert((fail, step.error?));
        match (access.write, *self.values.get(&index)?) {
            (false, Term::Cursor) => {
                self.values.insert(cell, Term::Cell);
                Some(Access::Read(pass))
            }
            (true, Term::Count(slot)) => Some(Access::Write(pass, cell, slot)),
            _ => None,
        }
    }

    fn update(
        &mut self,
        g: &Graph,
        store: Label,
        next: Label,
        cell: Value,
        count: Slot,
    ) -> Option<()> {
        let block = self.region.block(g, store)?;
        let End::Branch(test, pass, fail) = block.end else {
            return None;
        };
        checked(g, block, test, fail)?;
        self.region.block(g, pass)?;
        let mut update = Addition::at(g, store, next)?;
        let (write, rest) = update.prefix.split_first()?;
        let Op::Write(target, lane, value) = write.op else {
            return None;
        };
        if write.value.is_some()
            || write.error.is_some()
            || target != cell
            || lane != LANE
            || !matches!(self.values.get(&value)?, Term::Byte(_))
            || update.slot != count
        {
            return None;
        }
        update.prefix = rest;
        increment(g, &update, &mut self.region.locals, 1)?;
        self.region.failures.insert(update.overflow?);
        Some(())
    }
}

pub(crate) fn analyze(g: &Graph, it: Iteration) -> Option<Retain> {
    let exit = unit_stride(g, it)?;
    let cursor = g.places.get(it.cursor)?;
    if cursor.ty != WORD
        || cursor.mutable
        || it.cursor < g.sig.inputs.len()
        || (0..g.places.len()).any(|p| direct(g, p).is_none())
        || g.blocks.iter().any(|b| b.unwind.is_some())
    {
        return None;
    }
    let mut body = Body::default();
    body.locals.insert(it.cursor, Term::Cursor);
    let Access::Read(branch) = body.access(g, it.first)? else {
        return None;
    };
    let block = body.region.block(g, branch)?;
    body.steps(g, &block.steps)?;
    let End::Branch(test, yes, no) = block.end else {
        return None;
    };
    let Term::Test(load, op, key) = *body.values.get(&test)? else {
        return None;
    };
    let (comparison, action) = match (skips(g, yes, it.next), skips(g, no, it.next)) {
        (false, true) => (op, yes),
        (true, false) => (op.invert(), no),
        _ => return None,
    };
    let access = match body.access(g, action)? {
        Access::Read(reload) => body.access(g, reload)?,
        write => write,
    };
    let Access::Write(store, cell, count) = access else {
        return None;
    };
    body.update(g, store, it.next, cell, count)?;
    if body.region.escapes(g) {
        return None;
    }
    Some(Retain {
        storage: body.storage?,
        cursor: it.cursor,
        count,
        low: it.low,
        high: it.high,
        load,
        comparison,
        key,
        store,
        exit,
    })
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Initial {
    Input,
    Length,
    Zero,
}

fn full_range(g: &Graph, filter: Retain) -> Option<()> {
    let entry = g.blocks.first()?;
    if entry.steps.len() > 64 {
        return None;
    }
    let mut slots = BTreeMap::from([(filter.storage, Initial::Input)]);
    let mut values = BTreeMap::new();
    for s in &entry.steps {
        if s.error.is_some() {
            return None;
        }
        if let Op::Bind(p, v) = s.op {
            if s.value.is_some()
                || g.places.get(p)?.ty != WORD
                || g.regs.get(v)?.ty != WORD
                || slots.insert(p, *values.get(&v)?).is_some()
            {
                return None;
            }
            continue;
        }
        let v = s.value?;
        let ty = g.regs.get(v)?.ty;
        let term = match s.op {
            Op::Constant(0) if ty == WORD => Initial::Zero,
            Op::Load(p) if g.places.get(p)?.ty == ty => *slots.get(&p)?,
            Op::Len(input) if ty == WORD && values.get(&input) == Some(&Initial::Input) => {
                Initial::Length
            }
            _ => return None,
        };
        if values.insert(v, term).is_some() {
            return None;
        }
    }
    (slots.get(&filter.count) == Some(&Initial::Zero)
        && values.get(&filter.low) == Some(&Initial::Zero)
        && values.get(&filter.high) == Some(&Initial::Length))
    .then_some(())
}

fn slice_loop(g: &Graph) -> Option<Iteration> {
    let [it] = g.iterations[..] else {
        return None;
    };
    if g.interface.is_some()
        || !g.cleanup.is_empty()
        || g.sig.cleanup.is_some()
        || g.sig.effects != Effects::Pure
        || g.sig.inputs != [VIEW]
        || g.sig.by_address != [false]
        || g.sig.parameters.len() != 1
        || g.sig.parameters[0].ty != VIEW
        || g.sig.output.is_some()
        || g.sig.result != ResultType::Value(WORD)
    {
        return None;
    }
    Some(it)
}

fn single_input(g: &Graph) -> Option<Iteration> {
    let it = slice_loop(g)?;
    (it.enter == 0 && g.body == (0, 0) && g.contract.pre.is_empty() && g.input_checks.is_empty())
        .then_some(it)
}

fn returned(g: &Graph, exit: Label) -> Option<Slot> {
    let exit = g.blocks.get(exit)?;
    let ([read], End::Return(Some(v), None)) = (exit.steps.as_slice(), exit.end) else {
        return None;
    };
    let Op::Load(slot) = read.op else {
        return None;
    };
    (read.error.is_none() && read.value == Some(v) && g.regs.get(v)?.ty == WORD).then_some(slot)
}

pub(crate) fn transducer(g: &Graph) -> Option<[Option<u8>; 256]> {
    let it = single_input(g)?;
    let exit = unit_stride(g, it)?;
    evaluate::table(g, it, exit, Some(returned(g, exit)?))
}

pub(crate) fn mapping(g: &Graph) -> Option<[Option<u8>; 256]> {
    let it = slice_loop(g)?;
    let exit = unit_stride(g, it)?;
    evaluate::table(g, it, exit, None)
}

pub(crate) fn leaf(g: &Graph) -> Option<(Comparison, u8)> {
    let it = single_input(g)?;
    let filter = analyze(g, it)?;
    full_range(g, filter)?;
    if returned(g, filter.exit)? != filter.count {
        return None;
    }
    let op = filter.comparison;
    let Scalar::Literal(literal) = filter.key else {
        return None;
    };
    Some(match u8::try_from(literal) {
        Ok(key) => (op, key),
        Err(_) if op.test(0, literal) => (Comparison::Hs, 0),
        Err(_) => (Comparison::Lo, 0),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_loop_shape_identifies_operands_and_rejects_escaping_values() {
        let mut m = crate::build(
            "pub fn copy(data:&mut[u8], lo:usize, hi:usize, start:usize)->usize {
                let mut n=start;
                for k in lo..hi {
                    let c=data[k];
                    if 171 <= c {continue;}
                    data[n]=c;
                    n=n+1;
                }
                return n;
            }",
        )
        .unwrap();
        let g = &mut m.graphs[0];
        let it = g.iterations[0];
        let filter = analyze(g, it).unwrap();
        assert_eq!(g.places[filter.storage].name, "data");
        assert_eq!(g.places[filter.count].name, "n");
        assert_eq!(g.places[filter.cursor].name, "k");
        assert_eq!((filter.low, filter.high), (it.low, it.high));
        assert_eq!(filter.comparison, Comparison::Lo);
        assert_eq!(filter.key, Scalar::Literal(171));
        assert!(g
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .any(|s| s.value == Some(filter.load) && matches!(s.op, Op::Read(_, LANE))));
        assert!(matches!(
            g.blocks[filter.store].steps[0].op,
            Op::Write(_, LANE, _)
        ));
        let exit = unit_stride(g, it).unwrap();
        let original = g.blocks[exit].end;
        g.blocks[exit].end = End::Return(Some(filter.load), None);
        assert_eq!(analyze(g, it), None);
        g.blocks[exit].end = original;
        g.blocks[it.next].steps[0].op = Op::Constant(2);
        assert_eq!(analyze(g, it), None);
        g.blocks[it.next].steps[0].op = Op::Constant(1);
        assert_eq!(analyze(g, it), Some(filter));
        assert!(crate::contracts::exact_result(g, 0).is_err());
    }
}

#[cfg(test)]
mod transducer_tests;

#[cfg(test)]
mod mapping_tests;
