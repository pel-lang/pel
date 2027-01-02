use super::{paths, Available, Word, AVAILABLE};
use crate::arm64::machine::*;
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, PartialEq, Eq)]
enum Location {
    Frame(usize),
    Computed(Word),
}

impl Location {
    fn depends_on(&self, r: Reg) -> bool {
        matches!(self, Self::Computed(word) if word.terms.contains_key(&r))
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Cell {
    address: Location,
    width: usize,
    value: Expr,
}

impl Cell {
    fn disjoint(&self, address: &Location, width: usize) -> bool {
        let (a, b) = match (&self.address, address) {
            (Location::Frame(a), Location::Frame(b)) => (*a as u64, *b as u64),
            (Location::Computed(a), Location::Computed(b)) if a.terms == b.terms => {
                (a.offset, b.offset)
            }
            _ => return false,
        };
        a.wrapping_sub(b) >= width as u64 && b.wrapping_sub(a) >= self.width as u64
    }
}

#[derive(Clone, Default)]
struct Memory {
    words: Available,
    cells: Vec<Cell>,
    aliases: Vec<(Reg, Arg)>,
    conversions: Vec<(Expr, Reg)>,
}

impl Memory {
    fn address(&mut self, addr: Address, stable: &[bool]) -> Option<Word> {
        let (base, index, scale) = match addr {
            Offset(base, step) => (base, Num(step as u64), 1),
            Index(base, index, shift) => (base, index, 1u64.checked_shl(shift.into())?),
        };
        let a = self.words.read(base, stable)?;
        let b = self.words.read(index, stable)?;
        a.combine(&b, scale)
    }

    fn location(&mut self, addr: Address, stable: &[bool]) -> Option<Location> {
        match addr {
            Offset(Stack(base), delta) => base.checked_add(delta).map(Location::Frame),
            _ => self.address(addr, stable).map(Location::Computed),
        }
    }

    fn stored(&self, width: usize, value: Arg, stable: &[bool]) -> Option<Expr> {
        if !matches!(width, 1 | 2 | 4 | 8) || matches!(value, Var(r) if !stable[r]) {
            return None;
        }
        let mask = u64::MAX >> (64 - width * 8);
        if let Num(n) = value {
            return Some(Expr::Copy(Num(n & mask)));
        }
        let fits = width == 8
            || self
                .cells
                .iter()
                .any(|c| c.width <= width && c.value == Expr::Copy(value));
        Some(if fits {
            Expr::Copy(value)
        } else {
            Expr::Math(Alu::And, value, Num(mask))
        })
    }

    fn store(&mut self, addr: Address, width: usize, value: Arg, stable: &[bool]) {
        let Some(address) = self.location(addr, stable) else {
            self.cells.clear();
            return;
        };
        let saved = self.stored(width, value, stable);
        self.cells.retain(|c| c.disjoint(&address, width));
        if let Some(value) = saved {
            self.cells.push(Cell {
                address,
                width,
                value,
            });
        }
    }

    fn rename(&self, arg: &mut Arg) {
        if let Var(r) = *arg {
            if let Some(&(_, other)) = self.aliases.iter().find(|(d, _)| r == *d) {
                *arg = other;
            }
        }
    }

    fn update(&mut self, op: &mut Inst, stable: &[bool]) -> Option<Reg> {
        if self.words.0.len() + self.cells.len() + self.aliases.len() + self.conversions.len()
            >= AVAILABLE
        {
            *self = Self::default();
        }
        let mut renamed = false;
        op.visit(&mut |a| {
            let old = *a;
            self.rename(a);
            renamed |= *a != old;
        });
        let (dst, expr) = match op {
            Inst::Set(d, expr) if stable[*d] && !self.words.0.contains_key(d) => (*d, expr),
            Inst::Store(addr, width, value) => {
                self.store(*addr, *width, *value, stable);
                return None;
            }
            Inst::Set(..) | Inst::Call(..) => {
                *self = Self::default();
                return None;
            }
        };
        let word = match *expr {
            Expr::Load(addr, width @ (1 | 2 | 4 | 8)) => {
                let address = self.location(addr, stable)?;
                if let Some(cell) = self
                    .cells
                    .iter_mut()
                    .find(|c| c.address == address && c.width == width)
                {
                    *expr = cell.value;
                    if let Expr::Copy(value) = *expr {
                        self.aliases.push((dst, value));
                    } else {
                        cell.value = Expr::Copy(Var(dst));
                    }
                    return Some(dst);
                }
                self.cells.push(Cell {
                    address,
                    width,
                    value: Expr::Copy(Var(dst)),
                });
                return None;
            }
            Expr::Extend(Var(r), _) | Expr::Reverse(Var(r), _) if stable[r] => {
                if let Some(&(_, prior)) =
                    self.conversions.iter().find(|(e, _)| renamed && e == expr)
                {
                    *expr = Expr::Copy(Var(prior));
                    self.aliases.push((dst, Var(prior)));
                } else {
                    self.conversions.push((*expr, dst));
                }
                return None;
            }
            Expr::Copy(arg) => self.words.read(arg, stable)?,
            Expr::Pointer(addr) => self.address(addr, stable)?,
            Expr::Math(kind @ (Alu::Add | Alu::Sub | Alu::Mul | Alu::Lsl), a, b) => {
                let x = self.words.read(a, stable)?;
                let y = self.words.read(b, stable)?;
                Word::math(kind, &x, &y)?
            }
            _ => return None,
        };
        self.words.0.insert(dst, word);
        None
    }
}

struct Joins {
    incoming: Vec<usize>,
    repeated: Vec<bool>,
}

fn entries(body: &Body, stable: &[bool], joins: &Joins) -> Option<Vec<Option<Vec<Cell>>>> {
    let mut entry = vec![None; body.blocks.len()];
    entry[0] = Some(Vec::<Cell>::new());
    let mut work = VecDeque::from([0]);
    let mut active = vec![false; body.blocks.len()];
    let mut budget = 16_384usize;
    while let Some(i) = work.pop_front() {
        active[i] = false;
        let block = &body.blocks[i];
        budget = budget.checked_sub(1 + block.ops.len())?;
        let mut cells = entry[i].clone()?;
        let mut mem = Memory::default();
        for op in &block.ops {
            match *op {
                Inst::Call(..) => cells.clear(),
                Inst::Store(addr, w, _) => {
                    if cells.is_empty() {
                        continue;
                    }
                    let address = mem.location(addr, stable);
                    cells.retain(|c| address.as_ref().is_some_and(|a| c.disjoint(a, w)));
                }
                Inst::Set(d, e) => {
                    cells.retain(|c| !c.address.depends_on(d) && c.value != Expr::Copy(Var(d)));
                    let Expr::Load(addr, width @ (1 | 2 | 4 | 8)) = e else {
                        continue;
                    };
                    if !joins.repeated[d] || !stable[d] || cells.len() >= AVAILABLE {
                        continue;
                    }
                    let Some(address) = mem.location(addr, stable) else {
                        continue;
                    };
                    if !address.depends_on(d)
                        && !cells
                            .iter()
                            .any(|c| c.address == address && c.width == width)
                    {
                        cells.push(Cell {
                            address,
                            width,
                            value: Expr::Copy(Var(d)),
                        });
                    }
                }
            }
        }
        for target in block.end.targets() {
            if let Some(old) = &mut entry[target] {
                let before = old.len();
                old.retain(|c| cells.contains(c));
                if before == old.len() {
                    continue;
                }
            } else {
                entry[target] = Some(cells.clone());
            }
            if !std::mem::replace(&mut active[target], true) {
                work.push_back(target);
            }
        }
    }
    for (state, &incoming) in entry.iter_mut().zip(&joins.incoming) {
        if incoming <= 1 {
            *state = None;
        }
    }
    Some(entry)
}

pub(in crate::arm64) fn forward(body: &Body) -> Option<(Body, BTreeSet<(Label, Reg)>)> {
    if !body.blocks.iter().any(|b| {
        b.ops
            .iter()
            .any(|op| matches!(op, Inst::Set(_, Expr::Load(..))))
    }) {
        return None;
    }
    rewrite(body, None)
}

pub(in crate::arm64) fn joined(body: &Body) -> Option<(Body, BTreeSet<(Label, Reg)>)> {
    if body.blocks.len() > 384
        || body.registers > 2048
        || !body.blocks.iter().any(|b| matches!(b.end, Exit::If(..)))
    {
        return None;
    }
    let mut seen = vec![Vec::<(Label, Address, usize, Reg)>::new(); body.registers];
    let mut incoming = vec![0; body.blocks.len()];
    let mut repeated = vec![false; body.registers];
    let mut budget = 1536usize;
    for i in body.order() {
        let b = &body.blocks[i];
        budget = budget.checked_sub(b.ops.len())?;
        for target in b.end.targets() {
            incoming[target] += 1;
        }
        for op in &b.ops {
            let Inst::Set(d, Expr::Load(addr, width)) = *op else {
                continue;
            };
            let (Offset(Var(base), _) | Index(Var(base), _, _)) = addr else {
                continue;
            };
            let prior = &mut seen[base];
            if let Some(&(j, _, _, r)) = prior.iter().find(|&&(_, a, w, _)| addr == a && width == w)
            {
                if j != i {
                    repeated[r] = true;
                    repeated[d] = true;
                }
            } else if prior.len() < AVAILABLE {
                prior.push((i, addr, width, d));
            }
        }
    }
    if !repeated.contains(&true) || !incoming.iter().any(|&n| n > 1) {
        return None;
    }
    rewrite(body, Some(Joins { incoming, repeated }))
}

fn rewrite(body: &Body, joins: Option<Joins>) -> Option<(Body, BTreeSet<(Label, Reg)>)> {
    let mut removed = BTreeSet::new();
    let mut merged = None;
    let proposal = paths(
        body,
        |state: &mut Memory, label, block, stable| {
            if let Some(plan) = &joins {
                if label == 0 {
                    merged = entries(body, stable, plan);
                }
                if let Some(cells) = merged.as_mut().and_then(|v| v[label].take()) {
                    state.cells = cells;
                }
                if state.cells.is_empty() && state.aliases.is_empty() {
                    return false;
                }
            }
            let before = removed.len();
            for op in &mut block.ops {
                if let Some(dst) = state.update(op, stable) {
                    removed.insert((label, dst));
                }
            }
            block.end.visit(&mut |a| state.rename(a));
            removed.len() != before
        },
        |_, _, _, _| {},
    )?;
    Some((proposal, removed))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_join_requires_the_same_read_on_every_path() {
        let mut b = Body::new("field", false);
        let base = b.argument();
        let other = b.argument();
        let first = b.load(base, 8, 4);
        let change = b.block();
        let done = b.block();
        b.end(Exit::If(Test(Cc::Eq, first, Num(0)), change, done));
        b.at = change;
        b.store(base, 0, 8, Num(3));
        b.end(Exit::Jump(done));
        b.at = done;
        let later = b.load(base, 8, 4);
        b.end(Exit::Return(vec![later]));
        assert!(forward(&b).is_none());
        let (trial, removed) = joined(&b).unwrap();
        assert_eq!(removed, BTreeSet::from([(done, 3)]));
        assert_eq!(trial.blocks[done].end, Exit::Return(vec![first]));
        for barrier in [
            Inst::Store(Offset(base, 7), 2, Num(9)),
            Inst::Store(Offset(other, 0), 1, Num(2)),
            Inst::Store(Offset(Stack(0), 0), 8, Num(3)),
            Inst::Call("edit".into(), vec![base], vec![], 1, None),
            Inst::Set(0, Expr::Copy(other)),
            Inst::Set(2, Expr::Copy(Num(0))),
        ] {
            let mut changed = b.clone();
            changed.blocks[change].ops[0] = barrier;
            assert!(joined(&changed).is_none());
        }
        let read = b.blocks[0].ops.pop().unwrap();
        b.blocks[0].end = Exit::If(Test(Cc::Eq, other, Num(0)), change, done);
        b.blocks[change].ops.push(read);
        assert!(joined(&b).is_none());
    }

    #[test]
    fn a_backedge_can_revoke_an_indexed_read() {
        let mut b = Body::new("loop", false);
        let base = b.argument();
        let index = b.argument();
        let n = b.argument();
        let address = Index(base, index, 2);
        let first = b.value(Expr::Load(address, 4));
        let head = b.block();
        let step = b.block();
        let done = b.block();
        b.end(Exit::Jump(head));
        b.at = head;
        b.end(Exit::If(Test(Cc::Eq, n, Num(0)), done, step));
        b.at = step;
        b.set(2, Expr::Math(Alu::Sub, n, Num(1)));
        b.end(Exit::Jump(head));
        b.at = done;
        let last = b.value(Expr::Load(address, 4));
        b.end(Exit::Return(vec![first, last]));
        let dead = b.block();
        b.blocks[dead]
            .ops
            .push(Inst::Set(50, Expr::Load(Offset(Var(51), 0), 4)));
        let (trial, removed) = joined(&b).unwrap();
        assert_eq!(removed, BTreeSet::from([(done, 4)]));
        assert_eq!(trial.blocks[done].end, Exit::Return(vec![first; 2]));
        for op in [
            Inst::Set(1, Expr::Math(Alu::Add, index, Num(1))),
            Inst::Store(address, 4, Num(7)),
            Inst::Call("change".into(), vec![base], vec![], 1, None),
        ] {
            let mut changed = b.clone();
            changed.blocks[step].ops.push(op);
            assert!(joined(&changed).is_none());
        }
        for (addr, width) in [(address, 2), (Index(base, index, 1), 4)] {
            b.blocks[done].ops[0] = Inst::Set(4, Expr::Load(addr, width));
            assert!(joined(&b).is_none());
        }
    }

    #[test]
    fn overlapping_and_unknown_writes_kill_prior_reads() {
        for (offset, width, disjoint) in [
            (0, 4, true),
            (1, 4, false),
            (4, 2, false),
            (7, 2, false),
            (8, 8, true),
            (usize::MAX, 8, false),
        ] {
            let mut b = Body::new("record", false);
            let base = b.argument();
            let first = b.load(base, 4, 4);
            b.store(base, offset, width, Num(7));
            let second = b.load(base, 4, 4);
            b.end(Exit::Return(vec![first, second]));
            assert_eq!(forward(&b).is_some(), disjoint, "{offset} {width}");
        }
        let mut b = Body::new("alias", false);
        let base = b.argument();
        let other = b.argument();
        let first = b.load(base, 0, 8);
        let later = b.load(base, 0, 8);
        b.end(Exit::Return(vec![first, later]));
        assert!(forward(&b).is_some());
        for barrier in [
            Inst::Store(Offset(other, 0), 8, Num(17)),
            Inst::Store(Offset(Stack(0), 0), 1, Num(0)),
            Inst::Call("change".into(), vec![base], vec![], 1, None),
            Inst::Set(0, Expr::Copy(other)),
            Inst::Set(2, Expr::Copy(Num(123))),
        ] {
            let mut trial = b.clone();
            trial.blocks[0].ops.insert(1, barrier);
            assert!(forward(&trial).is_none());
        }
    }

    #[test]
    fn a_frame_reload_uses_the_absolute_byte_offset_and_width() {
        for width in [1, 2, 4, 8] {
            let mut b = Body::new("stored", false);
            let full = b.argument();
            let base = b.space(24);
            let at = b.offset(base, 8);
            b.store(base, 8, width, full);
            b.store(base, 0, 8, Num(37));
            b.store(base, 16, 8, Num(11));
            let v = b.load(at, 0, width);
            b.end(Exit::Return(vec![v]));
            let mask = u64::MAX >> (64 - 8 * width);
            let saved = if width == 8 {
                Expr::Copy(full)
            } else {
                Expr::Math(Alu::And, full, Num(mask))
            };
            let (proposal, removed) = forward(&b).unwrap();
            assert_eq!(removed, BTreeSet::from([(0, 1)]));
            assert_eq!(proposal.blocks[0].ops[3], Inst::Set(1, saved));
            for w in [1, 2, 4, 8] {
                if w == width {
                    continue;
                }
                let mut trial = b.clone();
                trial.blocks[0].ops[3] = Inst::Set(1, Expr::Load(Offset(at, 0), w));
                assert!(forward(&trial).is_none());
            }
        }
    }

    #[test]
    fn changes_to_a_frame_field_kill_the_saved_value() {
        let mut b = Body::new("frame", false);
        let other = b.argument();
        let base = b.space(24);
        let first = b.load(base, 8, 8);
        let second = b.load(base, 8, 8);
        b.end(Exit::Return(vec![first, second]));
        assert!(forward(&b).is_some());
        for barrier in [
            Inst::Store(Offset(Stack(4), 3), 2, Num(1)),
            Inst::Store(Offset(base, 15), 8, Num(2)),
            Inst::Store(Offset(other, 0), 8, Num(3)),
            Inst::Store(Index(base, other, 3), 8, Num(4)),
            Inst::Call("update".into(), vec![base], vec![], 1, None),
        ] {
            let mut trial = b.clone();
            trial.blocks[0].ops.insert(1, barrier);
            assert!(forward(&trial).is_none());
        }
    }

    #[test]
    fn a_reload_uses_only_the_stored_bits() {
        for width in [1, 2, 4, 8] {
            let mut b = Body::new("raw", false);
            let base = b.argument();
            let full = b.argument();
            b.store(base, 0, width, full);
            let narrow = b.load(base, 0, width);
            let second = b.load(base, 0, width);
            b.end(Exit::Return(vec![narrow, second]));
            let (proposal, removed) = forward(&b).unwrap();
            let mask = u64::MAX >> (64 - width * 8);
            let value = if width == 8 {
                Expr::Copy(full)
            } else {
                Expr::Math(Alu::And, full, Num(mask))
            };
            assert_eq!(removed, BTreeSet::from([(0, 2), (0, 3)]));
            assert_eq!(proposal.blocks[0].ops[1], Inst::Set(2, value));
            let result = if width == 8 { full } else { narrow };
            assert_eq!(proposal.blocks[0].end, Exit::Return(vec![result; 2]));
            b.blocks[0].ops[0] = Inst::Store(Offset(base, 0), width, Num(u64::MAX));
            let (proposal, _) = forward(&b).unwrap();
            assert_eq!(proposal.blocks[0].end, Exit::Return(vec![Num(mask); 2]));
        }
    }

    #[test]
    fn only_matching_addresses_and_widths_on_a_single_path_reuse_a_read() {
        let mut b = Body::new("paths", false);
        let base = b.argument();
        let index = b.argument();
        let checked = b.block();
        let join = b.block();
        let addr = b.index(base, index, 4);
        let first = b.load(addr, 0, 4);
        b.end(Exit::If(Test(Cc::Eq, first, Num(0)), checked, join));
        b.at = checked;
        let copy = b.value(Expr::Load(Index(base, index, 2), 4));
        b.value(Expr::Load(Index(base, index, 0), 4));
        b.load(addr, 0, 8);
        b.store(base, 0, 8, copy);
        b.end(Exit::Jump(join));
        b.at = join;
        let merged = b.load(addr, 0, 4);
        b.end(Exit::Return(vec![first, merged]));
        let (proposal, removed) = forward(&b).unwrap();
        assert_eq!(removed, BTreeSet::from([(checked, 4)]));
        assert_eq!(
            proposal.blocks[checked].ops[3],
            Inst::Store(Offset(base, 0), 8, first)
        );
        assert_eq!(
            proposal.blocks[checked].ops[1..3],
            b.blocks[checked].ops[1..3]
        );
        assert_eq!(proposal.blocks[join], b.blocks[join]);
        b.blocks[join].end = Exit::Jump(checked);
        assert!(forward(&b).is_none());
    }
}
