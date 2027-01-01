use super::{paths, Available, Word, AVAILABLE};
use crate::arm64::machine::*;
use std::collections::BTreeSet;

#[derive(Clone)]
struct Cell {
    address: Word,
    width: usize,
    value: Expr,
}

impl Cell {
    fn disjoint(&self, address: &Word, width: usize) -> bool {
        self.address.terms == address.terms
            && self.address.offset.wrapping_sub(address.offset) >= width as u64
            && address.offset.wrapping_sub(self.address.offset) >= self.width as u64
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
        let Some(address) = self.address(addr, stable) else {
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
                let address = self.address(addr, stable)?;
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

pub(in crate::arm64) fn forward(body: &Body) -> Option<(Body, BTreeSet<(Label, Reg)>)> {
    if !body.blocks.iter().any(|b| {
        b.ops
            .iter()
            .any(|op| matches!(op, Inst::Set(_, Expr::Load(..))))
    }) {
        return None;
    }
    let mut removed = BTreeSet::new();
    let proposal = paths(
        body,
        |state: &mut Memory, label, block, stable| {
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
