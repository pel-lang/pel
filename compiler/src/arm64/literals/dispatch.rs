use super::{Alu, Arg, Body, Cc, Exit, Expr, Graph, Key, Literals, Module, Num, Test};
use crate::arm64::machine::{Alternative, Label};
use crate::object::{Object, Symbol};
use crate::range::literals::cases;
use std::collections::{BTreeMap, BTreeSet};

struct Bucket {
    key: Key,
    answers: BTreeMap<u64, u64>,
}

pub(in crate::arm64) struct Dispatch {
    groups: Vec<Bucket>,
    expanded: BTreeSet<String>,
    otherwise: u64,
}

impl Literals {
    pub(in crate::arm64) fn dispatch(
        &mut self,
        module: &Module,
        g: &Graph,
        keep: &[String],
    ) -> Option<Dispatch> {
        if g.body != (0, 0) || !g.contract.pre.is_empty() {
            return None;
        }
        let mut groups = BTreeMap::new();
        let mut expanded = BTreeSet::new();
        let mut count = 0;
        let otherwise = cases(g, |id, fixed, literal, answer| {
            let name = module.graphs.get(id)?.symbol();
            if keep.iter().any(|n| n == name) {
                return None;
            }
            let key = self.key(module, id, fixed, literal)?;
            let bucket = groups.entry(key.width).or_insert_with(|| Bucket {
                key,
                answers: BTreeMap::new(),
            });
            if bucket.key.mask != key.mask {
                return None;
            }
            bucket.answers.entry(key.value).or_insert(answer);
            expanded.insert(name.to_owned());
            count += 1;
            Some(())
        })?;
        if count < 3 {
            return None;
        }
        let mut groups = groups.into_values().collect::<Vec<_>>();
        groups.sort_by_key(|g| std::cmp::Reverse(g.answers.len()));
        Some(Dispatch {
            groups,
            expanded,
            otherwise,
        })
    }
}

impl Dispatch {
    pub(in crate::arm64) fn emit(
        self,
        original: &mut Body,
        image: &mut Object,
        expanded: &mut BTreeSet<String>,
    ) {
        if original.params.len() != 2 || original.input_bits != [64; 8] || original.frame != 0 {
            return;
        }
        let mut b = Body::new(&original.name, original.public);
        let base = b.argument();
        let length = b.argument();
        let miss = b.block();
        b.blocks[miss].end = Exit::Return(vec![Num(self.otherwise)]);
        let mut groups = self.groups.into_iter().peekable();
        while let Some(group) = groups.next() {
            let read = b.block();
            let rest = if groups.peek().is_some() {
                b.block()
            } else {
                miss
            };
            b.end(Exit::If(
                Test(Cc::Eq, length, Num(group.key.width as u64)),
                read,
                rest,
            ));
            b.at = read;
            let word = group.key.load(&mut b, base);
            let entries = group.answers.into_iter().collect::<Vec<_>>();
            if let Some(table) = Table::new(&entries, group.key.width, self.otherwise) {
                table.emit(&mut b, image, word, self.otherwise);
            } else {
                decisions(&mut b, word, &entries, miss);
            }
            b.at = rest;
        }
        b.at = 0;
        *original = b;
        expanded.extend(self.expanded);
    }
}

fn decisions(b: &mut Body, word: Arg, entries: &[(u64, u64)], miss: Label) {
    let mid = entries.len() / 2;
    let (key, result) = entries[mid];
    let found = b.block();
    let rest = if entries.len() == 1 { miss } else { b.block() };
    b.end(Exit::If(Test(Cc::Eq, word, Num(key)), found, rest));
    b.blocks[found].end = Exit::Return(vec![Num(result)]);
    if entries.len() == 1 {
        return;
    }
    b.at = rest;
    if entries.len() == 2 {
        decisions(b, word, &entries[..mid], miss);
        return;
    }
    let less = b.block();
    let more = b.block();
    b.end(Exit::If(Test(Cc::Lo, word, Num(key)), less, more));
    b.at = less;
    decisions(b, word, &entries[..mid], miss);
    b.at = more;
    decisions(b, word, &entries[mid + 1..], miss);
}

#[derive(Clone, Copy)]
struct Index {
    offset: u32,
    scale: u64,
    slots: usize,
}

impl Index {
    fn position(self, word: u64) -> usize {
        (word.wrapping_mul(self.scale) >> self.offset) as usize & (self.slots - 1)
    }

    fn emit(self, b: &mut Body, word: Arg) -> Arg {
        let mut input = word;
        if self.scale != 1 {
            input = b.math(Alu::Mul, word, Num(self.scale));
        }
        if self.offset != 0 {
            input = b.math(Alu::Lsr, input, Num(self.offset.into()));
        }
        if self.offset + self.slots.ilog2() == 64 {
            input
        } else {
            b.math(Alu::And, input, Num((self.slots - 1) as u64))
        }
    }

    fn find(entries: &[(u64, u64)], bits: u32, slots: usize) -> Option<Self> {
        let top = bits.checked_sub(slots.ilog2())?;
        let direct = (0..=top).map(|offset| Self {
            offset,
            slots,
            scale: 1,
        });
        let scaled = (1..=512u128).map(|i| Self {
            offset: top,
            slots,
            scale: ((i << bits) / 513) as u64 | 1,
        });
        direct.chain(scaled).find(|i| i.distinct(entries))
    }

    fn distinct(self, entries: &[(u64, u64)]) -> bool {
        let mut taken = [0u64; 4];
        for &(key, _) in entries {
            let at = self.position(key);
            let bits = &mut taken[at / 64];
            let single = 1u64 << (at % 64);
            if *bits & single != 0 {
                return false;
            }
            *bits |= single;
        }
        true
    }
}

struct Table {
    index: Index,
    narrow: bool,
    data: Vec<u8>,
}

impl Table {
    fn new(entries: &[(u64, u64)], width: usize, other: u64) -> Option<Self> {
        if !(6..=64).contains(&entries.len()) {
            return None;
        }
        let limit = entries.len().next_power_of_two();
        let bits = (8 * width) as u32;
        let index = [limit, 2 * limit, 4 * limit]
            .into_iter()
            .take_while(|&n| n <= 4 * entries.len())
            .find_map(|slots| Index::find(entries, bits, slots))?;
        let mut list = vec![(0, other); index.slots];
        for &(key, result) in entries {
            list[index.position(key)] = (key, result);
        }
        let narrow = list
            .iter()
            .all(|&(key, result)| (key | result) <= u32::MAX as u64);
        let mut data = Vec::with_capacity(list.len() * if narrow { 8 } else { 16 });
        for (key, result) in list {
            if narrow {
                data.extend((key as u32).to_le_bytes());
                data.extend((result as u32).to_le_bytes());
            } else {
                data.extend(key.to_le_bytes());
                data.extend(result.to_le_bytes());
            }
        }
        Some(Self {
            index,
            narrow,
            data,
        })
    }

    fn emit(self, b: &mut Body, image: &mut Object, word: Arg, other: u64) {
        let offset = image.data.len().next_multiple_of(8);
        let id = image.constants.len();
        image.constants.push(Symbol {
            name: format!("pel.bytes.{id}"),
            offset,
            size: self.data.len(),
            public: false,
        });
        image.data.resize(offset, 0);
        image.data.extend(self.data);
        let base = b.value(Expr::Static(id));
        let position = self.index.emit(b, word);
        let at = b.index(base, position, if self.narrow { 8 } else { 16 });
        let first = b.load(at, 0, 8);
        let (key, answer) = if self.narrow {
            (
                b.math(Alu::And, first, Num(u32::MAX as u64)),
                b.math(Alu::Lsr, first, Num(32)),
            )
        } else {
            (first, b.load(at, 8, 8))
        };
        let result = b.value(Expr::Select(
            Test(Cc::Eq, word, key),
            answer,
            Num(other),
            Alternative::Same,
        ));
        b.end(Exit::Return(vec![result]));
    }
}

#[cfg(test)]
mod tests;
