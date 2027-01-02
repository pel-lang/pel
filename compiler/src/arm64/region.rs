mod memory;

use super::machine::*;
pub(super) use memory::{forward, joined};
use std::collections::{BTreeMap, BTreeSet};

const AVAILABLE: usize = 40;

#[derive(Clone, Default, PartialEq, Eq)]
struct Word {
    offset: u64,
    terms: BTreeMap<Reg, u64>,
}

impl Word {
    fn register(r: Reg) -> Self {
        Self {
            offset: 0,
            terms: BTreeMap::from([(r, 1)]),
        }
    }

    fn combine(&self, other: &Self, factor: u64) -> Option<Self> {
        let mut out = self.clone();
        out.offset = out.offset.wrapping_add(other.offset.wrapping_mul(factor));
        for (&reg, &k) in &other.terms {
            let old = out.terms.entry(reg).or_default();
            *old = old.wrapping_add(k.wrapping_mul(factor));
            if *old == 0 {
                out.terms.remove(&reg);
            }
        }
        (out.terms.len() <= 6).then_some(out)
    }

    fn math(op: Alu, left: &Self, right: &Self) -> Option<Self> {
        match op {
            Alu::Add => left.combine(right, 1),
            Alu::Sub => left.combine(right, u64::MAX),
            Alu::Mul if left.terms.is_empty() => Self::default().combine(right, left.offset),
            Alu::Mul if right.terms.is_empty() => Self::default().combine(left, right.offset),
            Alu::Lsl if right.terms.is_empty() && right.offset < 64 => {
                Self::default().combine(left, 1 << right.offset)
            }
            _ => None,
        }
    }

    fn compact(&self) -> Option<Expr> {
        let mut terms = self.terms.iter().map(|(&r, &k)| (Var(r), k));
        let Some((x, a)) = terms.next() else {
            return Some(Expr::Copy(Num(self.offset)));
        };
        let c = self.offset;
        if let Some((y, b)) = terms.next() {
            if c != 0 || terms.next().is_some() {
                return None;
            }
            return match (a, b) {
                (1, 1) => Some(Expr::Math(Alu::Add, x, y)),
                (1, u64::MAX) => Some(Expr::Math(Alu::Sub, x, y)),
                (u64::MAX, 1) => Some(Expr::Math(Alu::Sub, y, x)),
                _ => None,
            };
        }
        match (a, c) {
            (1, 0) => Some(Expr::Copy(x)),
            (1, _) if c <= c.wrapping_neg() => Some(Expr::Math(Alu::Add, x, Num(c))),
            (1, _) => Some(Expr::Math(Alu::Sub, x, Num(c.wrapping_neg()))),
            (u64::MAX, _) => Some(Expr::Math(Alu::Sub, Num(c), x)),
            (_, 0) if a.is_power_of_two() => {
                Some(Expr::Math(Alu::Lsl, x, Num(a.trailing_zeros().into())))
            }
            _ => None,
        }
    }
}

#[derive(Clone, Default)]
struct Available(BTreeMap<Reg, Word>);

impl Available {
    fn read(&mut self, x: Arg, stable: &[bool]) -> Option<Word> {
        match x {
            Num(offset) => Some(Word {
                offset,
                ..Default::default()
            }),
            Var(r) if stable[r] => {
                Some(self.0.entry(r).or_insert_with(|| Word::register(r)).clone())
            }
            _ => None,
        }
    }

    fn equate(&mut self, a: Arg, b: Arg, stable: &[bool]) -> Option<()> {
        let left = self.read(a, stable)?;
        let right = self.read(b, stable)?;
        let delta = left.combine(&right, u64::MAX)?;
        let (&pivot, &sign) = delta
            .terms
            .iter()
            .find(|(_, k)| matches!(**k, 1 | u64::MAX))?;
        for word in self.0.values_mut() {
            if let Some(&k) = word.terms.get(&pivot) {
                let Some(next) = word.combine(&delta, sign.wrapping_mul(k).wrapping_neg()) else {
                    self.0.clear();
                    return None;
                };
                *word = next;
            }
        }
        Some(())
    }

    fn find(&self, word: &Word) -> Option<Expr> {
        if let Some((&r, _)) = self.0.iter().rev().find(|(_, known)| *known == word) {
            return Some(Expr::Copy(Var(r)));
        }
        word.compact()
    }

    fn update(&mut self, op: &mut Inst, stable: &[bool]) -> bool {
        if self.0.len() >= AVAILABLE || matches!(op, Inst::Call(..)) {
            self.0.clear();
        }
        let Inst::Set(d, expr) = op else {
            return false;
        };
        if !stable[*d] || self.0.contains_key(d) {
            self.0.clear();
            return false;
        }
        let Expr::Math(kind, a, b) = *expr else {
            return false;
        };
        if !matches!(kind, Alu::Add | Alu::Sub | Alu::Mul | Alu::Lsl) {
            return false;
        }
        let (Some(x), Some(y)) = (self.read(a, stable), self.read(b, stable)) else {
            return false;
        };
        let Some(word) = Word::math(kind, &x, &y) else {
            return false;
        };
        let new = self.find(&word);
        self.0.insert(*d, word);
        if let Some(value) = new {
            if value != *expr && !(kind == Alu::Add && value == Expr::Math(Alu::Add, b, a)) {
                *expr = value;
                return true;
            }
        }
        false
    }
}

pub(super) fn addresses(body: &Body) -> Option<Body> {
    if body.blocks.len() > 384 || body.registers > 2048 {
        return None;
    }
    let mut changed = None;
    let mut pointers = Vec::<(Reg, Arg, Arg, u8)>::new();
    for (i, block) in body.blocks.iter().enumerate() {
        if !block
            .ops
            .iter()
            .any(|op| matches!(op, Inst::Set(_, Expr::Pointer(Index(..)))))
        {
            continue;
        }
        let used = block
            .ops
            .iter()
            .filter_map(|op| match *op {
                Inst::Set(_, Expr::Load(Offset(Var(r), _), _))
                | Inst::Store(Offset(Var(r), _), ..) => Some(r),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        if used.is_empty() {
            continue;
        }
        pointers.clear();
        for (j, op) in block.ops.iter().enumerate() {
            if let Inst::Set(r, _) = *op {
                pointers.retain(|&(d, a, b, _)| r != d && Var(r) != a && Var(r) != b);
            }
            let addr = match *op {
                Inst::Call(..) => {
                    pointers.clear();
                    continue;
                }
                Inst::Set(d, Expr::Pointer(Index(a, b, s)))
                    if used.contains(&d) && Var(d) != a && Var(d) != b =>
                {
                    if pointers.len() == AVAILABLE {
                        pointers.clear();
                    }
                    pointers.push((d, a, b, s));
                    continue;
                }
                Inst::Set(_, Expr::Load(addr, _)) | Inst::Store(addr, ..) => addr,
                _ => continue,
            };
            let (key, offset) = match addr {
                Index(..) => (addr, 0),
                Offset(Var(r), off) => {
                    let Some(&(_, a, b, s)) = pointers.iter().find(|(d, ..)| *d == r) else {
                        continue;
                    };
                    (Index(a, b, s), off)
                }
                _ => continue,
            };
            if let Some(&(d, ..)) = pointers.iter().find(|&&(_, a, b, s)| Index(a, b, s) == key) {
                let replacement = Offset(Var(d), offset);
                if addr != replacement {
                    let out = changed.get_or_insert_with(|| body.clone());
                    match &mut out.blocks[i].ops[j] {
                        Inst::Set(_, Expr::Load(to, _)) | Inst::Store(to, ..) => *to = replacement,
                        _ => unreachable!(),
                    }
                }
            }
        }
    }
    changed
}

fn paths<State: Clone + Default>(
    body: &Body,
    mut visit: impl FnMut(&mut State, Label, &mut Block, &[bool]) -> bool,
    mut edge: impl FnMut(&mut State, &Exit, Label, &[bool]),
) -> Option<Body> {
    if body.registers > 2048 || body.blocks.len() > 384 {
        return None;
    }
    let order = body.order();
    let mut writes = vec![0; body.registers];
    let mut incoming = vec![0; body.blocks.len()];
    for &r in body.params.iter().flatten() {
        writes[r] += 1;
    }
    let mut count = 0;
    for &i in &order {
        let block = &body.blocks[i];
        count += block.ops.len();
        if count > 1536 {
            return None;
        }
        for target in block.end.targets() {
            incoming[target] += 1;
        }
        for op in &block.ops {
            op.defs(|r| writes[r] += 1);
        }
    }
    let stable = writes.into_iter().map(|n| n == 1).collect::<Vec<_>>();
    let mut proposed = body.clone();
    let mut facts = vec![None; body.blocks.len()];
    let mut changed = false;
    for i in order {
        let mut state: State = facts[i].take().unwrap_or_default();
        let block = &mut proposed.blocks[i];
        changed |= visit(&mut state, i, block, &stable);
        for target in block.end.targets() {
            if target == 0 || incoming[target] != 1 {
                continue;
            }
            let mut next = state.clone();
            edge(&mut next, &block.end, target, &stable);
            facts[target] = Some(next);
        }
    }
    changed.then_some(proposed)
}

pub(super) fn rewrite(body: &Body) -> Option<Body> {
    paths(
        body,
        |state: &mut Available, _, block, stable| {
            let mut changed = false;
            for op in &mut block.ops {
                changed |= state.update(op, stable);
            }
            changed
        },
        |state, end, target, stable| {
            if let Exit::If(Test(Cc::Eq, a, b), to, _) | Exit::If(Test(Cc::Ne, a, b), _, to) = *end
            {
                if to == target {
                    state.equate(a, b, stable);
                }
            }
        },
    )
}

#[test]
fn shared_addresses_keep_memory_operations_and_depend_on_all_three_registers() {
    let addr = Index(Var(0), Var(1), 3);
    let mut body = Body::new("transfer", false);
    body.registers = 6;
    body.blocks[0].ops = vec![
        Inst::Set(2, Expr::Pointer(addr)),
        Inst::Set(3, Expr::Load(addr, 8)),
        Inst::Set(4, Expr::Load(Offset(Var(2), 8), 8)),
        Inst::Store(addr, 8, Var(4)),
        Inst::Set(5, Expr::Pointer(addr)),
        Inst::Store(Offset(Var(5), 8), 8, Var(3)),
        Inst::Set(3, Expr::Load(addr, 8)),
        Inst::Store(Index(Var(0), Var(1), 2), 4, Var(3)),
    ];
    let proposal = addresses(&body).unwrap();
    let mut expected = body.clone();
    let ops = &mut expected.blocks[0].ops;
    ops[1] = Inst::Set(3, Expr::Load(Offset(Var(2), 0), 8));
    ops[3] = Inst::Store(Offset(Var(2), 0), 8, Var(4));
    ops[5] = Inst::Store(Offset(Var(2), 8), 8, Var(3));
    ops[6] = ops[1].clone();
    assert_eq!(proposal, expected);
    for barrier in [
        Inst::Set(0, Expr::Copy(Var(3))),
        Inst::Set(1, Expr::Copy(Var(3))),
        Inst::Set(2, Expr::Copy(Var(3))),
        Inst::Call("update".into(), vec![], vec![], 8, None),
    ] {
        body.blocks[0].ops = vec![
            Inst::Set(2, Expr::Pointer(addr)),
            Inst::Set(3, Expr::Load(Offset(Var(2), 8), 8)),
            barrier,
            Inst::Store(addr, 8, Var(3)),
        ];
        assert!(addresses(&body).is_none());
    }
}
