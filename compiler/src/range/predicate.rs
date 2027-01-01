use super::classify::{checked, direct, unit_stride, Region};
use crate::ir::*;
use crate::tree::{Binary, Effects, ResultType, Type, Unit, WordOp};

#[cfg(test)]
mod tests;

const VIEW: Type = Type::View(Unit::BYTE, false);
const BYTE: Type = Type::Number(Unit::BYTE);
const LANE: Lane = Lane {
    unit: Unit::BYTE,
    offset: 0,
    order: None,
};
const MAX_VALUES: usize = 96;

#[derive(Clone, Copy)]
enum Term {
    View(Slot),
    Length(Slot),
    SameLength(bool),
    Index,
    Cell(Slot),
    Number(usize),
    Test(Comparison, usize, usize),
}

enum Word {
    Literal(u64),
    Input(Slot),
    And(usize, usize),
    Or(usize, usize),
    Xor(usize, usize),
    Operation(WordOp, usize, usize),
}

#[derive(Default)]
struct Predicate {
    words: Vec<Word>,
    tests: Vec<(Comparison, usize, usize)>,
}

impl Predicate {
    fn number(&mut self, word: Word) -> Term {
        let id = self.words.len();
        self.words.push(word);
        Term::Number(id)
    }

    fn table(&self, fixed: usize, byte: u8) -> [bool; 256] {
        let mut values = [0; MAX_VALUES];
        std::array::from_fn(|other| {
            for (id, word) in self.words.iter().enumerate() {
                values[id] = match *word {
                    Word::Input(p) if p == fixed => u64::from(byte),
                    Word::Input(_) => other as u64,
                    Word::Literal(n) => n,
                    Word::And(x, y) => values[x] & values[y],
                    Word::Or(x, y) => values[x] | values[y],
                    Word::Xor(x, y) => values[x] ^ values[y],
                    Word::Operation(op, x, y) => op.evaluate(values[x], values[y]),
                };
            }
            self.tests
                .iter()
                .all(|&(cmp, x, y)| cmp.test(values[x], values[y]))
        })
    }
}

struct Path<'a> {
    g: &'a Graph,
    region: Region,
    visited: usize,
    slots: Vec<Option<Term>>,
    values: Vec<Option<Term>>,
    read: u8,
    predicate: Predicate,
}

impl<'a> Path<'a> {
    fn block(&mut self, at: Label) -> Option<&'a Block> {
        let block = self.region.block(self.g, at)?;
        self.visited += 1;
        Some(block)
    }

    fn get(&self, v: Value) -> Option<Term> {
        *self.values.get(v)?
    }

    fn binary(&mut self, op: Binary, x: Value, y: Value, ty: Type) -> Option<Term> {
        match (self.get(x)?, self.get(y)?) {
            (Term::Length(a), Term::Length(b)) if a != b && ty == Type::Bool => match op {
                Binary::Eq | Binary::Ne => Some(Term::SameLength(op == Binary::Eq)),
                _ => None,
            },
            (Term::Number(a), Term::Number(b)) if ty == Type::Bool => {
                Some(Term::Test(Comparison::from_binary(op)?, a, b))
            }
            (Term::Number(a), Term::Number(b)) if ty == WORD => {
                Some(self.predicate.number(match op {
                    Binary::Band => Word::And(a, b),
                    Binary::Bor => Word::Or(a, b),
                    Binary::Xor => Word::Xor(a, b),
                    Binary::Word(op) => Word::Operation(op, a, b),
                    _ => return None,
                }))
            }
            _ => None,
        }
    }

    fn steps(&mut self, steps: &[Step]) -> Option<()> {
        for s in steps {
            if s.error.is_some() {
                return None;
            }
            if let Op::Bind(p, v) = s.op {
                let ty = self.g.places.get(p)?.ty;
                let source = self.g.regs.get(v)?.ty;
                if s.value.is_some()
                    || !ty.scalar()
                    || ty != source && !(ty == WORD && source == BYTE)
                    || self.slots[p].is_some()
                {
                    return None;
                }
                self.slots[p] = Some(self.get(v)?);
                continue;
            }
            let v = s.value?;
            let reg = self.g.regs.get(v)?;
            let ty = reg.ty;
            self.values[v] = Some(match s.op {
                Op::Load(p)
                    if self.g.places.get(p)?.ty == ty && reg.from == (ty == VIEW).then_some(p) =>
                {
                    self.slots[p]?
                }
                Op::Constant(n)
                    if matches!(ty, Type::Number(u) if u.unsigned()) && n <= ty.maximum() =>
                {
                    self.predicate.number(Word::Literal(n))
                }
                Op::Len(x) if ty == WORD => {
                    let Term::View(p) = self.get(x)? else {
                        return None;
                    };
                    Term::Length(p)
                }
                Op::Read(cell, LANE) if ty == BYTE => {
                    let Term::Cell(p) = self.get(cell)? else {
                        return None;
                    };
                    self.read |= 1 << p;
                    self.predicate.number(Word::Input(p))
                }
                Op::Binary(op, x, y) => self.binary(op, x, y, ty)?,
                Op::Not(x) if ty == Type::Bool => match self.get(x)? {
                    Term::SameLength(eq) => Term::SameLength(!eq),
                    Term::Test(cmp, a, b) => Term::Test(cmp.invert(), a, b),
                    _ => return None,
                },
                _ => return None,
            });
        }
        Some(())
    }

    fn length_gate(&mut self, it: Iteration) -> Option<()> {
        let entry = self.block(0)?;
        let End::Branch(test, yes, no) = entry.end else {
            return None;
        };
        self.steps(&entry.steps)?;
        let Term::SameLength(eq) = self.get(test)? else {
            return None;
        };
        let (enter, reject) = if eq { (yes, no) } else { (no, yes) };
        if enter != it.enter || !returns(self.g, self.block(reject)?, false) {
            return None;
        }
        Some(())
    }

    fn loop_bounds(&mut self, it: Iteration) -> Option<()> {
        let exit = unit_stride(self.g, it)?;
        let enter = self.block(it.enter)?;
        let End::Jump(head) = enter.end else {
            return None;
        };
        let [index, test] = self.block(head)?.steps.as_slice() else {
            return None;
        };
        let [one, add, _] = self.block(it.next)?.steps.as_slice() else {
            return None;
        };
        self.steps(enter.steps.split_last()?.1)?;
        let Term::Number(low) = self.get(it.low)? else {
            return None;
        };
        if !matches!(self.predicate.words[low], Word::Literal(0))
            || !matches!(self.get(it.high)?, Term::Length(_))
            || self.g.places.get(it.cursor)?.ty != WORD
            || self.slots[it.cursor].is_some()
            || self.g.regs.get(it.low)?.ty != WORD
            || self.g.regs.get(index.value?)?.ty != WORD
            || self.g.regs.get(test.value?)?.ty != Type::Bool
            || self.g.regs.get(one.value?)?.ty != WORD
            || self.g.regs.get(add.value?)?.ty != WORD
            || !returns(self.g, self.block(exit)?, true)
        {
            return None;
        }
        self.slots[it.cursor] = Some(Term::Index);
        Some(())
    }

    fn locate(&mut self, s: &Step) -> Option<()> {
        let Op::Locate(view, index, access) = s.op else {
            return None;
        };
        let Term::View(p) = self.get(view)? else {
            return None;
        };
        let v = s.value?;
        let reg = self.g.regs.get(v)?;
        if access.write
            || access.extent != 1
            || reg.ty != Type::Cell(Unit::BYTE, false)
            || reg.from != Some(p)
            || !matches!(self.get(index)?, Term::Index)
        {
            return None;
        }
        self.values[v] = Some(Term::Cell(p));
        Some(())
    }

    fn body(mut self, it: Iteration) -> Option<Predicate> {
        let mut at = it.first;
        while at != it.next {
            let block = self.block(at)?;
            at = match block.end {
                End::Jump(to) => {
                    self.steps(&block.steps)?;
                    to
                }
                End::Branch(test, pass, fail) if checked_success(block, test).is_some() => {
                    let (prefix, s) = checked(self.g, block, test, fail)?;
                    self.block(fail)?;
                    self.steps(prefix)?;
                    self.locate(s)?;
                    pass
                }
                End::Branch(test, yes, no) => {
                    self.steps(&block.steps)?;
                    let Term::Test(cmp, a, b) = self.get(test)? else {
                        return None;
                    };
                    let (accept, reject, cmp) = if returns(self.g, self.g.blocks.get(yes)?, false) {
                        (no, yes, cmp.invert())
                    } else {
                        (yes, no, cmp)
                    };
                    if !returns(self.g, self.block(reject)?, false) {
                        return None;
                    }
                    self.predicate.tests.push((cmp, a, b));
                    accept
                }
                _ => return None,
            }
        }
        (self.visited == self.g.blocks.len() && self.read == 3 && !self.predicate.tests.is_empty())
            .then_some(self.predicate)
    }
}

fn returns(g: &Graph, b: &Block, truth: bool) -> bool {
    let ([s], End::Return(Some(v), None)) = (b.steps.as_slice(), b.end) else {
        return false;
    };
    matches!(s.op, Op::Constant(n) if n == u64::from(truth))
        && s.value == Some(v)
        && s.error.is_none()
        && g.regs.get(v).is_some_and(|r| r.ty == Type::Bool)
}

fn analyze(g: &Graph) -> Option<Predicate> {
    let [it] = g.iterations[..] else { return None };
    if g.blocks.len() > 24
        || g.places.len() > 16
        || g.regs.len() > MAX_VALUES
        || g.sig.inputs != [VIEW, VIEW]
        || g.sig.by_address != [false, false]
        || g.sig.parameters.len() != 2
        || g.sig.parameters.iter().any(|p| {
            p.ty != VIEW
                || !p.groups.is_empty()
                || !matches!(p.leaves.as_slice(), [leaf] if leaf.ty == VIEW && !leaf.address)
        })
        || g.sig.result != ResultType::Value(Type::Bool)
        || g.sig.effects != Effects::Pure
        || g.sig.output.is_some()
        || g.sig.cleanup.is_some()
        || g.interface.is_some()
        || !g.cleanup.is_empty()
        || g.body != (0, 0)
        || !g.contract.pre.is_empty()
        || g.contract.selected.is_some()
        || !g.input_checks.is_empty()
        || g.local_bytes != 0
        || g.require_plain_image().is_err()
    {
        return None;
    }
    for p in 0..g.places.len() {
        if direct(g, p)?.mutable {
            return None;
        }
    }
    let mut path = Path {
        g,
        region: Region::default(),
        visited: 0,
        slots: vec![None; g.places.len()],
        values: vec![None; g.regs.len()],
        read: 0,
        predicate: Predicate::default(),
    };
    for p in 0..2 {
        if g.places.get(p)?.ty != VIEW {
            return None;
        }
        path.slots[p] = Some(Term::View(p));
    }
    path.length_gate(it)?;
    path.loop_bounds(it)?;
    path.body(it)
}

pub(crate) fn accepts(g: &Graph, fixed: usize, byte: u8) -> Option<[bool; 256]> {
    if fixed > 1 {
        return None;
    }
    Some(analyze(g)?.table(fixed, byte))
}

pub(crate) struct ByteComparison {
    pub cmp: Comparison,
    pub masks: [Vec<(Binary, u8)>; 2],
}

impl Predicate {
    fn projection(&self, mut value: usize) -> Option<(Slot, Vec<(Binary, u8)>)> {
        let mut masks = Vec::new();
        loop {
            let (op, a, b) = match self.words[value] {
                Word::Input(p) => {
                    masks.reverse();
                    return Some((p, masks));
                }
                Word::And(a, b) => (Binary::Band, a, b),
                Word::Or(a, b) => (Binary::Bor, a, b),
                Word::Xor(a, b) => (Binary::Xor, a, b),
                _ => return None,
            };
            let (inner, byte) = match (&self.words[a], &self.words[b]) {
                (Word::Literal(k), _) => (b, *k),
                (_, Word::Literal(k)) => (a, *k),
                _ => return None,
            };
            let mask = u8::try_from(byte).ok()?;
            if !matches!(
                (op, mask),
                (Binary::Band, 255) | (Binary::Bor | Binary::Xor, 0)
            ) {
                masks.push((op, mask));
            }
            value = inner;
        }
    }
}

pub(crate) fn comparison(g: &Graph) -> Option<ByteComparison> {
    let predicate = analyze(g)?;
    let [(cmp, x, y)] = predicate.tests[..] else {
        return None;
    };
    let (a, left) = predicate.projection(x)?;
    let (b, right) = predicate.projection(y)?;
    let (cmp, masks) = match (a, b) {
        (0, 1) => (cmp, [left, right]),
        (1, 0) => (cmp.swap(), [right, left]),
        _ => return None,
    };
    Some(ByteComparison { cmp, masks })
}
