use super::{
    load_constant,
    rooms::{self, Order},
    End, Flow, Insn, Item, Reg, Segment, Table, Term, Turned,
};
use crate::arm::Mesh;
use std::collections::BTreeMap;

const BANKS: usize = 4;

fn extract(values: &[u16], key: Reg) -> Option<Vec<Insn>> {
    let base = *values.iter().min()?;
    let high = *values.iter().max()?;
    if base == high {
        return Some(vec![Insn::Movz(0, base)]);
    }
    std::iter::once(0)
        .chain((base != 0).then_some(base))
        .filter_map(|low| encode_map(values, key, low, high))
        .min_by_key(Vec::len)
}

fn encode_map(values: &[u16], key: Reg, low: u16, high: u16) -> Option<Vec<Insn>> {
    let bits = 16 - (high - low).leading_zeros();
    let per = 64 / bits as usize;
    if values.len() > BANKS * per {
        return None;
    }
    let mut regs = (1..16).filter(|&r| r != key);
    let shift = if bits == 1 { key } else { regs.next()? };
    let mut code = Vec::new();
    if bits > 1 && bits.is_power_of_two() {
        let by = bits.trailing_zeros() as u8;
        code.push(Insn::Field(shift, key, 64 - by, 63 - by));
    } else if (bits - 1).is_power_of_two() {
        let by = (bits - 1).trailing_zeros() as u8;
        code.push(Insn::Blend(Mesh::Add, shift, key, key, false, by));
    } else if bits > 1 {
        code.push(Insn::Movz(shift, bits as u16));
        code.push(Insn::Mul(shift, key, shift));
    }
    let mut banks = Vec::new();
    for (j, chunk) in values.chunks(per).enumerate() {
        let at = j * per;
        let mut bank = 0;
        for (k, &value) in chunk.iter().enumerate() {
            bank |= u64::from(value - low).rotate_left((at + k) as u32 * bits);
        }
        let reg = regs.next()?;
        load_constant(&mut code, reg, bank);
        banks.push((at as u16, reg));
    }
    while banks.len() > 1 {
        let mut rest = Vec::new();
        for pair in banks.chunks(2) {
            let (low, left) = pair[0];
            if let Some(&(cut, right)) = pair.get(1) {
                code.push(Insn::Cmpi(key, cut));
                code.push(Insn::Select(left, right, left, 2, false));
            }
            rest.push((low, left));
        }
        banks = rest;
    }
    let (_, bank) = banks[0];
    let rotate = 0x9ac02c00 | u32::from(shift) << 16 | u32::from(bank) << 5 | u32::from(bank);
    code.push(Insn::Plain(rotate));
    code.push(Insn::Field(0, bank, 0, bits as u8 - 1));
    if low >= 4096 {
        code.push(Insn::Movz(bank, low));
        code.push(Insn::Add(0, 0, bank));
    } else if low != 0 {
        code.push(Insn::Addi(0, 0, low));
    }
    Some(code)
}

impl Flow {
    fn scalar_result(&self, k: usize) -> Option<(Term, u16)> {
        let block = &self.blocks[k];
        if block
            .items
            .iter()
            .any(|item| matches!(item, Item::Write(_) | Item::Lane(_) | Item::Test(_)))
        {
            return None;
        }
        let End::Return(_, terms) = &block.end else {
            return None;
        };
        let &[x] = terms.as_slice() else {
            return None;
        };
        Some((x, u16::try_from(self.number(x)?).ok()?))
    }

    pub(in crate::flow) fn has_finite_map(&self) -> bool {
        if self.order.len() < 2 * rooms::LEAST || !rooms::wanted() {
            return false;
        }
        let Some(table) = self.mapping(self.order[0], |_| true) else {
            return false;
        };
        let values = table
            .choices
            .iter()
            .map(|&(_, k)| self.scalar_result(k).map(|(_, n)| n));
        values
            .collect::<Option<Vec<_>>>()
            .is_some_and(|values| extract(&values, 0).is_some())
    }

    pub(super) fn pack_table(
        &self,
        root: usize,
        at: usize,
        table: &Table,
        order: &Order,
        segments: &mut BTreeMap<usize, Segment>,
    ) -> Option<()> {
        let leaves = table.leaves();
        let first = at + 1 + table.links.len();
        let ends = order.placed.get(first..first + leaves.len())?;
        if leaves != ends || !leaves.iter().all(|to| order.inside.contains(to)) {
            return None;
        }
        let mut results = BTreeMap::new();
        for &k in &leaves {
            let (x, value) = self.scalar_result(k)?;
            let segment = &segments[&k];
            if !segment.entry.is_empty() || segment.code != [Insn::Movz(0, value), Insn::Ret] {
                return None;
            }
            results.insert(k, (x, value));
        }
        let root_code = &segments[&root].code;
        let [prefix @ .., Insn::Cmpi(key, count), Insn::Bhs(other), Insn::Base(..), Insn::Hop(..), Insn::Leap(_)] =
            root_code.as_slice()
        else {
            return None;
        };
        let mut key = *key;
        let mut code = prefix.to_vec();
        if let Some(&(_, value)) = results.get(&table.other.1) {
            if key == 0 {
                key = 1;
                code.push(Insn::Mov(key, 0));
            }
            code.push(Insn::Movz(0, value));
        }
        code.push(Insn::Cmpi(key, *count));
        code.push(Insn::Bhs(*other));
        let values = table
            .choices
            .iter()
            .map(|pair| results[&pair.1].1)
            .collect::<Vec<_>>();
        let packed = extract(&values, key)?;
        let shifted = match packed.first()? {
            Insn::Blend(_, _, _, _, right, by) => Some((
                code.len(),
                Turned {
                    right: *right,
                    by: *by,
                    cut: false,
                    first: false,
                },
            )),
            _ => None,
        };
        code.extend(packed);
        if code.len() + 1 >= root_code.len() + table.choices.len() * 2 {
            return None;
        }
        let last = *leaves.last()?;
        let head = segments.get_mut(&root)?;
        head.table.as_mut()?.packed = true;
        head.turns.extend(shifted);
        head.code = code;
        for (&k, &(term, _)) in &results {
            let end = segments.get_mut(&k).expect("return segment");
            end.entry.insert(term, 0);
            end.code.clear();
            if k == last {
                end.code.push(Insn::Ret);
            } else {
                end.epilogue = Some(last);
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arm::scalar::Scalar;

    fn execute(code: &[Insn], key: Reg, index: usize) -> u64 {
        let mut regs = [0; 16];
        regs[key as usize] = index as u64;
        let mut carry = false;
        for &op in code {
            let read = |r: Reg| regs[r as usize];
            let (d, result) = match op {
                Insn::Movz(d, n) => (d, u64::from(n)),
                Insn::Movk(d, i, n) => {
                    let mask = !(65535u64 << (16 * i));
                    (d, (read(d) & mask) | u64::from(n) << (16 * i))
                }
                Insn::Fill(d, n) => (d, n),
                Insn::Field(d, r, 0, last) => (d, read(r) & (u64::MAX >> (63 - last))),
                Insn::Field(d, r, n, last) if n == last + 1 => (d, read(r) << (64 - n)),
                Insn::Blend(Mesh::Add, d, a, b, false, by) => (d, read(a) + (read(b) << by)),
                Insn::Add(d, a, b) => (d, read(a) + read(b)),
                Insn::Addi(d, a, n) => (d, read(a) + u64::from(n)),
                Insn::Mul(d, a, b) => (d, read(a) * read(b)),
                Insn::Cmpi(a, n) => {
                    carry = read(a) >= u64::from(n);
                    continue;
                }
                Insn::Select(d, a, b, 2, false) => (d, read(if carry { a } else { b })),
                Insn::Plain(_) => {
                    let Some(Scalar::Two(true, 11, d, a, b)) = op.scalar() else {
                        panic!("unexpected rotation {op:?}");
                    };
                    (d, read(a).rotate_right(read(b) as u32))
                }
                _ => panic!("unexpected packed instruction {op:?}"),
            };
            regs[d as usize] = result;
        }
        regs[0]
    }

    #[test]
    fn every_field_fits_even_when_a_result_straddles_bit_zero() {
        for bits in 1..=16 {
            let mask = u16::MAX >> (16 - bits);
            let per = 64 / bits;
            let mut values = (0..BANKS * per)
                .map(|i| (i as u16).wrapping_mul(0x41a7) & mask)
                .collect::<Vec<_>>();
            values[1] = mask;
            for key in [0, 1, 2, 15] {
                for size in [per, per + 1, 3 * per, values.len()] {
                    let fields = &values[..size];
                    let code = extract(fields, key).unwrap();
                    for (i, &n) in fields.iter().enumerate() {
                        assert_eq!(execute(&code, key, i), u64::from(n), "{bits} bits at {i}");
                    }
                }
            }
            values.push(0);
            assert!(extract(&values, 0).is_none());
        }
    }

    #[test]
    fn choosing_the_origin_prices_the_extra_addition() {
        for low in [0, 47, 65528] {
            let values = (0..39).map(|i| low + i % 8).collect::<Vec<_>>();
            let code = extract(&values, 7).unwrap();
            for (i, &n) in values.iter().enumerate() {
                assert_eq!(execute(&code, 7, i), u64::from(n));
            }
        }
        assert_eq!(extract(&[5000; 20], 2).unwrap(), [Insn::Movz(0, 5000)]);
    }
}
