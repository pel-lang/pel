use super::increment::{counter, escapes, increment, Addition};
use super::scan::skips;
use crate::ir::*;
use crate::tree::{Binary, Type, Unit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Selection {
    pub storage: Slot,
    pub action: Label,
    pub members: [u64; 4],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Weighted {
    pub storage: Slot,
    pub slot: Slot,
    pub increments: [u8; 256],
}

type Members = [u64; 4];

enum Predicate {
    Branch(Members, Label, Label),
    Store(Slot, Members, Label),
}

#[derive(Clone, Copy)]
enum Term {
    View,
    Index,
    Cell,
    Byte,
    Literal(u64),
    Test(Members),
}

#[derive(Clone, Default)]
struct Scope {
    values: BTreeMap<Value, Term>,
    locals: BTreeMap<Slot, Term>,
}

impl Scope {
    fn test(&self, v: Value) -> Option<Members> {
        match self.values.get(&v)? {
            Term::Test(bits) => Some(*bits),
            _ => None,
        }
    }

    fn compare(&self, op: Comparison, x: Value, y: Value) -> Option<Term> {
        let (op, literal) = match (self.values.get(&x)?, self.values.get(&y)?) {
            (Term::Byte, Term::Literal(n)) => (op, *n),
            (Term::Literal(n), Term::Byte) => (op.swap(), *n),
            _ => return None,
        };
        let mut bits = [0; 4];
        for b in 0..256 {
            if op.test(b as u64, literal) {
                bits[b / 64] |= 1 << (b % 64);
            }
        }
        Some(Term::Test(bits))
    }
}

pub(super) fn direct(g: &Graph, p: Slot) -> Option<&Place> {
    let place = g.places.get(p)?;
    (place.address.is_none()
        && place.parent.is_none()
        && !g.alternatives.contains_key(&p)
        && place.home.is_none()
        && place.reborrow.is_none()
        && !g.sig.by_address.get(p).copied().unwrap_or(false))
    .then_some(place)
}

#[derive(Default)]
pub(super) struct Region {
    storage: Option<Slot>,
    blocks: BTreeSet<Label>,
    pub(super) locals: BTreeSet<Slot>,
    values: BTreeSet<Value>,
    pub(super) failures: BTreeSet<(Label, Value)>,
}

impl Region {
    pub(super) fn block<'a>(&mut self, g: &'a Graph, at: Label) -> Option<&'a Block> {
        let b = g.blocks.get(at)?;
        if self.blocks.len() >= 64
            || !self.blocks.insert(at)
            || b.unwind.is_some()
            || b.steps.len() > 64
        {
            return None;
        }
        for v in b
            .steps
            .iter()
            .flat_map(|s| s.value.into_iter().chain(s.error))
        {
            if self.values.len() >= 256 || !self.values.insert(v) {
                return None;
            }
        }
        Some(b)
    }

    fn steps(&mut self, g: &Graph, cursor: Slot, scope: &mut Scope, steps: &[Step]) -> Option<()> {
        for s in steps {
            if s.error.is_some() {
                return None;
            }
            if let Op::Bind(p, v) = s.op {
                let place = direct(g, p)?;
                let term = *scope.values.get(&v)?;
                if s.value.is_some()
                    || p == cursor
                    || p < g.sig.inputs.len()
                    || place.mutable
                    || !self.locals.insert(p)
                    || !matches!(
                        (term, place.ty),
                        (Term::Byte, Type::Number(_)) | (Term::Test(_), Type::Bool)
                    )
                {
                    return None;
                }
                scope.locals.insert(p, term);
                continue;
            }
            let v = s.value?;
            let ty = g.regs.get(v)?.ty;
            let term = match s.op {
                Op::Load(p) if p == cursor && ty == WORD => Term::Index,
                Op::Load(p) if ty == Type::View(Unit::BYTE, false) => {
                    let place = direct(g, p)?;
                    if place.ty != ty
                        || place.mutable
                        || g.regs[v].from != Some(p)
                        || *self.storage.get_or_insert(p) != p
                    {
                        return None;
                    }
                    Term::View
                }
                Op::Load(p) if g.places.get(p)?.ty == ty => *scope.locals.get(&p)?,
                Op::Read(cell, lane)
                    if ty == Type::Number(Unit::BYTE)
                        && lane.unit == Unit::BYTE
                        && lane.offset == 0
                        && lane.order.is_none()
                        && matches!(scope.values.get(&cell)?, Term::Cell) =>
                {
                    Term::Byte
                }
                Op::Constant(n) if ty.number() && n <= ty.maximum() => Term::Literal(n),
                Op::Binary(op, x, y) if ty == Type::Bool => {
                    scope.compare(Comparison::from_binary(op)?, x, y)?
                }
                Op::Not(x) if ty == Type::Bool => Term::Test(scope.test(x)?.map(|m| !m)),
                _ => return None,
            };
            scope.values.insert(v, term);
        }
        Some(())
    }

    fn predicate(
        &mut self,
        g: &Graph,
        it: Iteration,
        mut at: Label,
        scope: &mut Scope,
    ) -> Option<Predicate> {
        loop {
            let block = self.block(g, at)?;
            let steps = block.steps.as_slice();
            let End::Branch(test, yes, no) = block.end else {
                let End::Jump(to) = block.end else {
                    return None;
                };
                let (slot, v, prefix) = binding(steps)?;
                self.steps(g, it.cursor, scope, prefix)?;
                return Some(Predicate::Store(slot, scope.test(v)?, to));
            };
            if let Some((prefix, step)) = checked(g, block, test, no) {
                let Op::Locate(view, i, access) = step.op else {
                    return None;
                };
                self.steps(g, it.cursor, scope, prefix)?;
                let cell = step.value?;
                if access.write
                    || access.extent != 1
                    || !matches!(scope.values.get(&view)?, Term::View)
                    || !matches!(scope.values.get(&i)?, Term::Index)
                    || g.regs.get(cell)?.ty != Type::Cell(Unit::BYTE, false)
                    || g.regs[cell].from != self.storage
                {
                    return None;
                }
                self.failures.insert((no, step.error?));
                scope.values.insert(cell, Term::Cell);
                at = yes;
                continue;
            }
            if let Some((p, v, prefix)) = binding(steps) {
                let place = direct(g, p)?;
                if v != test
                    || p < g.sig.inputs.len()
                    || place.ty != Type::Bool
                    || !place.mutable
                    || !place.name.is_empty()
                    || !self.locals.insert(p)
                {
                    return None;
                }
                self.steps(g, it.cursor, scope, prefix)?;
                let left = scope.test(test)?;
                let loads = |label: Label| {
                    g.blocks
                        .get(label)
                        .and_then(|b| b.steps.first())
                        .is_some_and(|s| matches!(s.op, Op::Load(dest) if dest == p))
                };
                let (or, dest, rhs) = match (loads(yes), loads(no)) {
                    (true, false) => (true, yes, no),
                    (false, true) => (false, no, yes),
                    _ => return None,
                };
                let Predicate::Store(slot, right, to) =
                    self.predicate(g, it, rhs, &mut scope.clone())?
                else {
                    return None;
                };
                if slot != p || to != dest {
                    return None;
                }
                let combined = std::array::from_fn(|i| {
                    if or {
                        left[i] | right[i]
                    } else {
                        left[i] & right[i]
                    }
                });
                scope.locals.insert(p, Term::Test(combined));
                at = dest;
                continue;
            }
            self.steps(g, it.cursor, scope, steps)?;
            return Some(Predicate::Branch(scope.test(test)?, yes, no));
        }
    }

    fn path(
        &mut self,
        g: &Graph,
        it: Iteration,
        at: Label,
        mut scope: Scope,
        active: Members,
        result: &mut Option<Weighted>,
    ) -> Option<()> {
        if skips(g, at, it.next) {
            return Some(());
        }
        if let Some(update) = Addition::at(g, at, it.next) {
            let block = self.block(g, at)?;
            let End::Branch(test, pass, fail) = block.end else {
                return None;
            };
            checked(g, block, test, fail)?;
            self.block(g, pass)?;
            self.failures.insert(update.overflow?);
            let slot = update.slot;
            if slot == it.cursor || !direct(g, slot)?.mutable {
                return None;
            }
            let amount = increment(g, &update, &mut self.locals, u8::MAX)?;
            let table = result.get_or_insert(Weighted {
                storage: self.storage?,
                slot,
                increments: [0; 256],
            });
            if table.slot != slot {
                return None;
            }
            for (b, weight) in table.increments.iter_mut().enumerate() {
                if active[b / 64] & (1 << (b % 64)) != 0 {
                    *weight = amount;
                }
            }
            return Some(());
        }
        let Predicate::Branch(bits, yes, no) = self.predicate(g, it, at, &mut scope)? else {
            return None;
        };
        let take = std::array::from_fn(|i| active[i] & bits[i]);
        let skip = std::array::from_fn(|i| active[i] & !bits[i]);
        self.path(g, it, yes, scope.clone(), take, result)?;
        self.path(g, it, no, scope, skip, result)
    }

    pub(super) fn escapes(&self, g: &Graph) -> bool {
        escapes(
            g,
            |p| self.locals.contains(&p),
            &self.values,
            |at| self.blocks.contains(&at),
            |at, status| self.failures.contains(&(at, status)),
        )
    }
}

pub(super) fn checked<'a>(
    g: &Graph,
    block: &'a Block,
    test: Value,
    fail: Label,
) -> Option<(&'a [Step], &'a Step)> {
    let step = checked_success(block, test)?;
    let [prefix @ .., _, zero, eq] = block.steps.as_slice() else {
        return None;
    };
    let status = step.error?;
    let failed = g.blocks.get(fail)?;
    if g.regs.get(status)?.ty != WORD
        || g.regs.get(zero.value?)?.ty != WORD
        || g.regs.get(test)?.ty != Type::Bool
        || zero.error.is_some()
        || eq.error.is_some()
        || !failed.steps.is_empty()
        || !matches!(failed.end, End::Fail(v) if v == status)
    {
        return None;
    }
    Some((prefix, step))
}

fn binding(steps: &[Step]) -> Option<(Slot, Value, &[Step])> {
    let (step, prefix) = steps.split_last()?;
    match step.op {
        Op::Bind(p, v) if step.value.is_none() && step.error.is_none() => Some((p, v, prefix)),
        _ => None,
    }
}

pub(crate) fn unit_stride(g: &Graph, it: Iteration) -> Option<Label> {
    let enter = g.blocks.get(it.enter)?;
    let (cursor, low, _) = binding(&enter.steps)?;
    let End::Jump(head) = enter.end else {
        return None;
    };
    let header = g.blocks.get(head)?;
    let End::Branch(value, first, exit) = header.end else {
        return None;
    };
    let next = g.blocks.get(it.next)?;
    let (dest, inc, steps) = binding(&next.steps)?;
    let ([read, test], [one, add]) = (header.steps.as_slice(), steps) else {
        return None;
    };
    let i = read.value?;
    let unit = one.value?;
    (cursor == it.cursor
        && low == it.low
        && dest == cursor
        && header.unwind.is_none()
        && next.unwind.is_none()
        && [read, test, one, add].iter().all(|s| s.error.is_none())
        && matches!(read.op, Op::Load(p) if p == cursor)
        && matches!(test.op, Op::Binary(Binary::Lt, x, y) if x == i && y == it.high)
        && test.value == Some(value)
        && first == it.first
        && matches!(one.op, Op::Constant(1))
        && matches!(add.op, Op::Binary(Binary::Add, x, y) if x == i && y == unit)
        && add.value == Some(inc)
        && matches!(next.end, End::Jump(to) if to == head))
    .then_some(exit)
}

pub(crate) fn weighted(g: &Graph, it: Iteration) -> Option<Weighted> {
    let cursor = direct(g, it.cursor)?;
    if cursor.ty != WORD || cursor.mutable {
        return None;
    }
    unit_stride(g, it)?;
    let mut region = Region::default();
    let mut result = None;
    region.path(
        g,
        it,
        it.first,
        Scope::default(),
        [u64::MAX; 4],
        &mut result,
    )?;
    if region.escapes(g)
        || region
            .failures
            .iter()
            .any(|&(at, _)| g.blocks[at].unwind.is_some())
    {
        return None;
    }
    result
}

pub(crate) fn classify(g: &Graph, it: Iteration) -> Option<Selection> {
    let cursor = direct(g, it.cursor)?;
    if cursor.ty != WORD || cursor.mutable {
        return None;
    }
    let mut region = Region::default();
    let Predicate::Branch(bits, yes, no) =
        region.predicate(g, it, it.first, &mut Scope::default())?
    else {
        return None;
    };
    let (members, action) = match (skips(g, yes, it.next), skips(g, no, it.next)) {
        (false, true) => (bits, yes),
        (true, false) => (bits.map(|m| !m), no),
        _ => return None,
    };
    let block = g.blocks.get(action)?;
    if block.unwind.is_some() || block.steps.len() > 64 {
        return None;
    }
    if let End::Branch(test, pass, fail) = block.end {
        checked(g, block, test, fail)?;
        if g.blocks.get(pass)?.unwind.is_some() {
            return None;
        }
    }
    let (slot, _) = counter(g, action, it.next)?;
    if slot == it.cursor || !direct(g, slot)?.mutable || region.escapes(g) {
        return None;
    }
    Some(Selection {
        storage: region.storage?,
        action,
        members,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(body: &str) -> Graph {
        crate::build(&format!(
            "pub fn count(data:&[u8],other:&[u8],lo:usize,hi:usize,start:usize)->usize {{
                let mut n=start;
                for i in lo..hi {{ {body} }}
                return n;
            }}"
        ))
        .unwrap()
        .graphs
        .remove(0)
    }

    fn check(body: &str, checked: bool, expected: impl Fn(u8) -> bool) {
        let g = graph(body);
        let it = g.iterations[0];
        let selected = classify(&g, it).unwrap_or_else(|| panic!("{body}"));
        assert_eq!(g.places[selected.storage].name, "data");
        let (slot, overflow) = counter(&g, selected.action, it.next).unwrap();
        assert_eq!(g.places[slot].name, "n");
        assert_eq!(overflow, checked);
        for b in 0..=u8::MAX {
            let word = selected.members[usize::from(b / 64)];
            assert_eq!((word >> (b % 64)) & 1 != 0, expected(b), "{body}, byte {b}");
        }
    }

    fn check_weights(body: &str, expected: impl Fn(u8) -> u8) {
        let g = graph(body);
        let it = g.iterations[0];
        let table = weighted(&g, it).unwrap_or_else(|| panic!("{body}"));
        assert_eq!(g.places[table.storage].name, "data");
        assert_eq!(g.places[table.slot].name, "n");
        for x in 0..=u8::MAX {
            assert_eq!(
                table.increments[usize::from(x)],
                expected(x),
                "{body}, byte {x}"
            );
        }
    }

    #[test]
    fn ordered_arms_partition_all_bytes() {
        check_weights(
            "let x=data[i]; let special=x==3 || (63<=x && x<=65) || x==192;
             if special {n=n+1;} else if x<128 {n=17+n;}
             else if x!=255 {continue;} else {n=n+255;}",
            |x| match x {
                3 | 63..=65 | 192 => 1,
                0..=127 => 17,
                255 => 255,
                _ => 0,
            },
        );
        check_weights(
            "if data[i]<16 || data[i]==127 {continue;}
             if !(data[i]>=128 && data[i]<256) {let step=9; let old=n; n=step+old;}
             else if data[i]==255 {n=n+4;}",
            |x| match x {
                16..=126 => 9,
                255 => 4,
                _ => 0,
            },
        );
        check_weights(
            "let x=data[i]; if x>=64 {
                if x==128 || x==191 {n=n+6;} else {n=n+3;}
             } else if x!=0 {n=n+7; continue;}",
            |x| match x {
                0 => 0,
                1..=63 => 7,
                128 | 191 => 6,
                _ => 3,
            },
        );
        check_weights(
            "if data[i]==256 || data[i]>=18446744073709551615 {n=n+8;} else {n=n+2;}",
            |_| 2,
        );
    }

    #[test]
    fn weights_require_one_checked_constant_update_per_path() {
        for body in [
            "if data[i]==1 {n=n+0;}",
            "if data[i]==1 {n=n+256;}",
            "if data[i]==1 {n=n+hi;}",
            "if data[i]==1 {n=lo+3;}",
            "if data[i]==1 {n=n-1;}",
            "if data[i]==1 {n=n.wrapping_add(3);} else {n=n+3;}",
            "if data[i]==1 {n=n+3; n=n+4;}",
            "if data[i]==1 {n=n+3;} n=n+1;",
            "if data[i]==1 {n=n+3;} else if other[i]==2 {n=n+4;}",
            "if data[i]==1 {n=n+3;} else if data[lo]==2 {n=n+4;}",
            "if data[i]==1 {n=n+3;} else if data[i]==lo {n=n+4;}",
            "if data[i]<256 || 1/lo==0 {n=n+5;}",
            "if data[i]==1 {n=n+3;} else {break;}",
            "if data[i]==1 {n=n+3;} else {return n;}",
            "if data[i]==1 {n=n+3;} else {let unused=hi/lo;}",
        ] {
            let g = graph(body);
            assert_eq!(weighted(&g, g.iterations[0]), None, "{body}");
        }
        let g = crate::build(
            "pub fn count(data:&[u8])->usize {
                let mut a=0; let mut b=0;
                for i in 0..data.len() {
                    if data[i]==0 {a=a+2;} else {b=b+3;}
                }
                return a+b;
            }",
        )
        .unwrap()
        .graphs
        .remove(0);
        assert_eq!(weighted(&g, g.iterations[0]), None);
    }

    #[test]
    fn weighted_updates_preserve_failures_locals_and_the_back_edge() {
        let mut g = graph("let x=data[i]; if x==0 || x==255 {let old=n; n=old+7;} else {n=n+3;}");
        let it = g.iterations[0];
        let table = weighted(&g, it).unwrap();
        let old = g.places.iter().position(|p| p.name == "old").unwrap();
        let exit = g
            .blocks
            .iter()
            .position(|b| matches!(b.end, End::Return(..)))
            .unwrap();
        let (action, update) = (0..g.blocks.len())
            .find_map(|at| {
                let update = Addition::at(&g, at, it.next)?;
                Some((at, update))
            })
            .unwrap();
        let (fail, status) = update.overflow.unwrap();
        let End::Branch(_, pass, _) = g.blocks[action].end else {
            panic!()
        };
        let (slot, sum, _) = binding(&g.blocks[pass].steps).unwrap();
        let End::Jump(join) = g.blocks[pass].end else {
            panic!()
        };
        assert_eq!(slot, table.slot);
        for op in [
            Op::Load(old),
            Op::Foreign(vec![Actual::Value(sum)]),
            Op::Guard(status),
        ] {
            g.blocks[exit].steps.push(Step {
                line: 1,
                op,
                value: None,
                error: None,
            });
            assert_eq!(weighted(&g, it), None);
            g.blocks[exit].steps.pop();
        }
        for at in [it.first, action, pass, fail, join, it.next] {
            g.blocks[at].steps.push(Step {
                line: 1,
                op: Op::Guard(it.low),
                value: None,
                error: None,
            });
            assert_eq!(weighted(&g, it), None);
            g.blocks[at].steps.pop();
        }
        g.blocks[fail].end = End::Fail(sum);
        assert_eq!(weighted(&g, it), None);
        g.blocks[fail].end = End::Fail(status);
        g.blocks[it.next].steps[0].op = Op::Constant(2);
        assert_eq!(weighted(&g, it), None);
        g.blocks[it.next].steps[0].op = Op::Constant(1);
        g.places[slot].home = Some((old, 0));
        assert_eq!(weighted(&g, it), None);
        g.places[slot].home = None;
        assert_eq!(weighted(&g, it), Some(table));
    }

    #[test]
    fn short_circuit_membership_uses_the_full_literal_and_current_byte() {
        check("let x=data[i]; if x==10 || x==255 {n=n+1;}", true, |x| {
            x == 10 || x == 255
        });
        check("if data[i]>=63 && data[i]<=128 {n=1+n;}", true, |x| {
            (63..=128).contains(&x)
        });
        check(
            "if 9>data[i] || data[i]>=21 {continue;} n=n+1;",
            true,
            |x| (9..21).contains(&x),
        );
        check(
            "let x=data[i]; if !(x!=0 && (64>x || 128<=x)) {n=n.wrapping_add(1);}",
            false,
            |x| x == 0 || (64..128).contains(&x),
        );
        check(
            "if data[i]==256 || 18446744073709551615<=data[i] {n=n+1;}",
            true,
            |_| false,
        );
        check("if data[i]<256 {n=n+1;}", true, |_| true);
        check(
            "let x=data[i]; let hit=(65<=x && x<=90) || (97<=x && x<=122);
             if !hit {continue;} n=n+1;",
            true,
            |x| x.is_ascii_alphabetic(),
        );
        check(
            "if data[i]==32 || 9==data[i] || data[i]==10 || 13==data[i] {n=n+1;}",
            true,
            |x| matches!(x, 9 | 10 | 13 | 32),
        );
    }

    #[test]
    fn unrelated_effects_failures_and_nonliteral_terms_are_rejected() {
        for body in [
            "if data[i]==1 || other[i]==2 {n=n+1;}",
            "if data[i+1]==1 {n=n+1;}",
            "if data[i]==1 || data[lo]==2 {n=n+1;}",
            "if data[i]==1 && data[i]==hi {n=n+1;}",
            "if data[i]<256 || 1/lo==1 {n=n+1;}",
            "let mut x=data[i]; if x==1 {n=n+1;}",
            "n=n+1; if data[i]==1 {n=n+1;}",
            "if data[i]==1 {n=n+2;}",
            "if data[i]==1 {n=n+1;} else {n=n+1;}",
            "if data[i]==1 {n=n+1;} else {break;}",
            "if data[i]==1 {continue;} return n;",
        ] {
            let g = graph(body);
            assert_eq!(classify(&g, g.iterations[0]), None, "{body}");
        }
    }

    #[test]
    fn skipped_values_and_local_bindings_cannot_escape() {
        let mut g = graph("let x=data[i]; if x==7 || x==9 {n=n+1;}");
        let it = g.iterations[0];
        let selected = classify(&g, it).unwrap();
        g.sig.by_address[selected.storage] = true;
        assert_eq!(classify(&g, it), None);
        g.sig.by_address[selected.storage] = false;
        let byte = g.places.iter().position(|p| p.name == "x").unwrap();
        let temp = g
            .places
            .iter()
            .position(|p| p.name.is_empty() && p.ty == Type::Bool)
            .unwrap();
        let read = g
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .find_map(|s| match s.op {
                Op::Bind(p, v) if p == byte => Some(v),
                _ => None,
            })
            .unwrap();
        for op in [
            Op::Load(byte),
            Op::Load(temp),
            Op::Foreign(vec![Actual::Value(read)]),
        ] {
            g.blocks[it.next].steps.push(Step {
                line: 1,
                op,
                value: None,
                error: None,
            });
            assert_eq!(classify(&g, it), None);
            g.blocks[it.next].steps.pop();
        }
        g.places[byte].home = Some((temp, 0));
        assert_eq!(classify(&g, it), None);
        g.places[byte].home = None;
        g.places[selected.storage].reborrow = Some(read);
        assert_eq!(classify(&g, it), None);
        g.places[selected.storage].reborrow = None;
        let (slot, _) = counter(&g, selected.action, it.next).unwrap();
        g.places[slot].address = Some((read, 0));
        assert_eq!(classify(&g, it), None);
        g.places[slot].address = None;
        assert_eq!(classify(&g, it), Some(selected));
    }

    #[test]
    fn checked_read_shape_and_short_circuit_join_are_required() {
        let mut g = graph("if data[i]==1 || data[i]==2 {n=n+1;}");
        let it = g.iterations[0];
        let selected = classify(&g, it).unwrap();
        let End::Branch(_, left, fail) = g.blocks[it.first].end else {
            panic!()
        };
        let End::Branch(_, join, right) = g.blocks[left].end else {
            panic!()
        };
        let End::Branch(_, read, _) = g.blocks[right].end else {
            panic!()
        };
        g.blocks[read].steps.insert(
            0,
            Step {
                op: Op::Guard(it.low),
                line: 1,
                value: None,
                error: None,
            },
        );
        assert_eq!(classify(&g, it), None);
        g.blocks[read].steps.remove(0);
        let original = g.blocks[read].end;
        g.blocks[read].end = End::Jump(it.next);
        assert_eq!(classify(&g, it), None);
        g.blocks[read].end = original;
        let original = g.blocks[join].end;
        g.blocks[join].end = End::Jump(it.first);
        assert_eq!(classify(&g, it), None);
        g.blocks[join].end = original;
        let original = g.blocks[fail].end;
        g.blocks[fail].end = End::Jump(selected.action);
        assert_eq!(classify(&g, it), None);
        g.blocks[fail].end = original;
        let i = g.blocks[right]
            .steps
            .iter()
            .position(|s| matches!(s.op, Op::Locate(..)))
            .unwrap();
        for (write, extent) in [(true, 1), (false, 2), (false, 1)] {
            let Op::Locate(_, _, access) = &mut g.blocks[right].steps[i].op else {
                panic!()
            };
            *access = Footprint { write, extent };
            assert_eq!(classify(&g, it).is_some(), !write && extent == 1);
        }
        let Op::Read(_, lane) = &mut g.blocks[read].steps[0].op else {
            panic!()
        };
        lane.offset = 1;
        assert_eq!(classify(&g, it), None);
    }
}
