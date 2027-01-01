use super::act::Act;
use super::{Cmp, Fact, Logic, Node, State, Term, Walk};
use crate::arm::scalar::{At, Group, Scalar, Second};
use crate::arm::{Double, Reg, Single, Trio, Vector};
use crate::model::{Region, Size};
use std::collections::BTreeSet;

const HALF: i64 = 8;

fn double(size: Size) -> Option<Size> {
    match size {
        Size::Byte => Some(Size::Half),
        Size::Half => Some(Size::Word),
        Size::Word => Some(Size::Double),
        _ => None,
    }
}

impl Walk<'_> {
    pub(super) fn quads(
        &mut self,
        at: usize,
        (size, load, regs): (Size, bool, [Option<Reg>; 2]),
        (n, place): (Reg, At),
        state: &mut State,
        memory: &mut Option<Term>,
    ) -> Result<(), String> {
        let (from, next, mut plan) = self.reached(at, n, place, state)?;
        let step = size.bytes().cast_signed();
        for (r, more) in regs.into_iter().flatten().zip([0, step]) {
            let spot = self.shifted(from, more);
            let (region, index) = self.spot(spot)?;
            if load {
                let own = memory.filter(|_| self.law.signature.writes(region));
                let own = own.unwrap_or_else(|| self.flow.term(Node::Memory));
                let read = self.flow.term(Node::Load(own, region, index, size));
                let made = match size {
                    Size::Quad => read,
                    _ => self.lane_of(Act::Join, size, &[read]),
                };
                self.flow.wide.insert(made);
                state.insert(r, made);
                plan.push(read);
                continue;
            }
            let old = memory.ok_or("a store without a memory".to_string())?;
            let value = self.held(state, r, at)?;
            let node = match size {
                Size::Quad => self.quad_store(at, (old, region, index), value)?,
                _ => {
                    let low = self.lower(value);
                    self.known_store(Node::Store(old, region, index, low, size))
                }
            };
            *memory = Some(node);
            plan.push(node);
        }
        if let Some(next) = next {
            state.insert(n, next);
        }
        self.plan.insert(at, plan);
        Ok(())
    }

    pub(super) fn store_lane(
        &mut self,
        at: usize,
        lane: u8,
        [t, n, by]: [Reg; 3],
        state: &mut State,
        memory: &mut Option<Term>,
    ) -> Result<(), String> {
        let base = self.held(state, n, at)?;
        let from = self.stripped(base);
        let (region, index) = self.spot(from)?;
        let old = memory.ok_or("a store without a memory".to_string())?;
        let vector = self.held(state, t, at)?;
        let lane = self.flow.constant(u64::from(lane));
        let x = self.lane_of(Act::At, Size::Double, &[vector, lane]);
        let offset = if by == 31 {
            self.flow.constant(8)
        } else {
            self.held(state, by, at)?
        };
        let moved = match self.flow.number(offset) {
            Some(k) => self.shifted(from, k.cast_signed()),
            None => self.flow.term(Node::Add(from, offset)),
        };
        let next = self.bounded(moved);
        let stored = self.known_store(Node::Store(old, region, index, x, Size::Double));
        self.plan.insert(at, vec![next, stored]);
        state.insert(n, next);
        *memory = Some(stored);
        Ok(())
    }

    fn reached(
        &mut self,
        at: usize,
        n: Reg,
        place: At,
        state: &State,
    ) -> Result<(Term, Option<Term>, Vec<Term>), String> {
        let from = self.held(state, n, at)?;
        let from = self.stripped(from);
        let mut plan = Vec::new();
        let mut next = None;
        let from = match place {
            At::Near(way, by) => {
                let moved = self.shifted(from, by.cast_signed());
                let (spot, moved) = match way {
                    0 => (moved, None),
                    1 => (moved, Some(moved)),
                    _ => (from, Some(self.bounded(moved))),
                };
                plan.extend(moved);
                next = moved;
                spot
            }
            At::Far(m, wide, up) => {
                let own = state.clone();
                let get = move |walk: &Self, r: Reg| walk.held(&own, r, at);
                plan = self.second(true, Second::Wide(m, wide, up), true, &get)?;
                self.flow.term(Node::Add(from, plan[0]))
            }
        };
        Ok((from, next, plan))
    }

    pub(super) fn group(
        &mut self,
        at: usize,
        group: Group,
        (n, place): (Reg, At),
        state: &mut State,
        memory: Option<Term>,
    ) -> Result<(), String> {
        let (from, next, mut plan) = self.reached(at, n, place, state)?;
        let zero = self.flow.constant(0);
        let part = if group.mixed || group.whole {
            Size::Quad
        } else {
            Size::Double
        };
        let mut read = Vec::new();
        for k in 0..group.bytes() / part.bytes() {
            let spot = self.shifted(from, (k * part.bytes()).cast_signed());
            let (region, index) = self.spot(spot)?;
            let own = memory.filter(|_| self.law.signature.writes(region));
            let own = own.unwrap_or_else(|| self.flow.term(Node::Memory));
            let one = self.flow.term(Node::Load(own, region, index, part));
            if part == Size::Quad {
                self.flow.wide.insert(one);
            }
            read.push(one);
        }
        plan.extend(read.iter().copied());
        let made = match (group.mixed, group.count) {
            (false, _) if part == Size::Quad => read,
            (false, _) => {
                let each = read.into_iter();
                let each = each.map(|x| self.lane_of(Act::Join, Size::Double, &[x, zero]));
                each.collect()
            }
            (true, count) => {
                let one = |k: usize| read.get(k).copied().unwrap_or(zero);
                let mut pair = |a: Term, b: Term| {
                    [Act::Even, Act::Odd].map(|act| match a == zero {
                        true => zero,
                        false => self.lane_of(act, group.size, &[a, b]),
                    })
                };
                let [even, odd] = pair(one(0), one(1));
                if count == 2 {
                    vec![even, odd]
                } else {
                    let [high, other] = pair(one(2), one(3));
                    let ([a, c], [b, d]) = (pair(even, high), pair(odd, other));
                    vec![a, b, c, d]
                }
            }
        };
        plan.extend(made.iter().copied());
        for (r, x) in group.regs().zip(made) {
            state.insert(r, x);
        }
        if let Some(next) = next {
            state.insert(n, next);
        }
        self.plan.insert(at, plan);
        Ok(())
    }

    fn quad_store(
        &mut self,
        at: usize,
        (old, region, index): (Term, Region, Term),
        value: Term,
    ) -> Result<Term, String> {
        let whole = Node::Store(old, region, index, value, Size::Quad);
        if self.flow.bare || self.flow.ids.contains_key(&whole) {
            return Ok(self.flow.term(whole));
        }
        let [low, high] = self.halves(value, at)?;
        let low = Node::Store(old, region, index, low, Size::Double);
        let low = self.known_store(low);
        let next = self.shifted(index, HALF);
        Ok(self.known_store(Node::Store(low, region, next, high, Size::Double)))
    }

    fn lower(&mut self, x: Term) -> Term {
        if let Node::Lane(Act::Join, Size::Double, [low, ..]) = self.flow.node(x) {
            return low;
        }
        let zero = self.flow.constant(0);
        self.lane_of(Act::At, Size::Double, &[x, zero])
    }

    pub(super) fn below(&mut self, x: Term) -> Term {
        let (low, zero) = (self.lower(x), self.flow.constant(0));
        self.lane_of(Act::Join, Size::Double, &[low, zero])
    }

    fn sources(&mut self, x: Term) -> BTreeSet<usize> {
        let mut all = Vec::new();
        self.flow.subterms(x, &mut all);
        let all = all.into_iter().filter_map(|x| match self.flow.node(x) {
            Node::Load(_, region, ..) => Some(region.0),
            _ => None,
        });
        all.collect()
    }

    fn reversed(&mut self, logic: Logic, a: Term, b: Term) -> bool {
        let own = [a, b].map(|x| self.sources(x));
        if own[0] == own[1] {
            return false;
        }
        let mut found = (false, false);
        let all = self.flow.nodes.iter().filter_map(|node| match node {
            &Node::Bits(op, x, y) if op == logic => Some([x, y]),
            _ => None,
        });
        for [x, y] in all.collect::<Vec<_>>() {
            let [x, y] = [x, y].map(|x| self.sources(x));
            found.0 |= x == own[0] && y == own[1];
            found.1 |= x == own[1] && y == own[0];
        }
        found == (false, true)
    }

    pub(super) fn inverted_bits(&mut self, at: usize, value: Term) -> Term {
        let Node::Sub(top, word) = self.flow.node(value) else {
            return value;
        };
        let Node::Lane(Act::Bits, Size::Byte, [mask, ..]) = self.flow.node(word) else {
            return value;
        };
        if self.flow.number(top) != Some(u64::MAX) {
            return value;
        }
        let opposite = self.lane_of(Act::Equal, Size::Byte, &[mask]);
        let packed = self.lane_of(Act::Bits, Size::Byte, &[opposite]);
        self.step_proofs.insert(
            at,
            vec![(Fact(value, Cmp::Eq, packed), "apply inverse_bits".into())],
        );
        packed
    }

    pub(super) fn packed(
        &mut self,
        at: usize,
        step: Scalar,
        state: &mut State,
    ) -> Result<Option<usize>, String> {
        let (d, x, count) = match step {
            Scalar::Packed(t, n) => {
                let Some(
                    Scalar::Single(Single::Out(Size::Double, d, from))
                    | Scalar::Lanes(Vector::Take(Size::Double, d, from, 0)),
                ) = self.steps.get(at + 1).copied()
                else {
                    return Ok(None);
                };
                if from != t || d == 31 {
                    return Ok(None);
                }
                let mask = self.held(state, n, at)?;
                let Node::Lane(_, size, _) = self.flow.node(mask) else {
                    return Ok(None);
                };
                if size == Size::Quad || crate::flow::solve::lane::masked(self.flow, mask).is_none()
                {
                    return Ok(None);
                }
                let word = self.lane_of(Act::Bits, size, &[mask]);
                state.remove(&t);
                (d, word, 2)
            }
            Scalar::One(true, 0, d, n) if d < 31 && n < 31 => {
                let bits = self.held(state, n, at)?;
                let Node::Lane(Act::Bits, size, [mask, ..]) = self.flow.node(bits) else {
                    return Ok(None);
                };
                let rest = [
                    Scalar::One(true, 4, d, d),
                    Scalar::Field(true, 2, d, d, 2 + size as u8, 63),
                ];
                if self.steps.get(at + 1..at + 3) != Some(&rest) {
                    return Ok(None);
                }
                let first = self.lane_of(Act::First, size, &[mask]);
                (d, first, 3)
            }
            _ => return Ok(None),
        };
        self.made.insert(at, x);
        state.insert(d, x);
        Ok(Some(count))
    }

    fn grain(&self, x: Term) -> Option<Size> {
        match self.flow.node(x) {
            Node::Lane(_, size, _) => Some(size),
            Node::Load(_, region, _, Size::Quad) => {
                let stride = self.law.signature.unit(region).stride;
                let all = [Size::Byte, Size::Half, Size::Word, Size::Double];
                all.into_iter().find(|size| size.bytes() == stride)
            }
            _ => None,
        }
    }

    fn lane_of(&mut self, act: Act, size: Size, given: &[Term]) -> Term {
        let zero = self.flow.constant(0);
        let all = [0, 1, 2].map(|k| given.get(k).copied().unwrap_or(zero));
        let made = self.flow.term(Node::Lane(act, size, all));
        if act.wide() {
            self.flow.wide.insert(made);
        } else if let Ok(most) = u64::try_from(act.most(size)) {
            let most = self.flow.constant(most);
            self.known.push(Fact(made, Cmp::Le, most));
        }
        made
    }

    fn grown(&mut self, size: Size, high: bool, x: Term) -> Term {
        let step = 8 * size.bytes();
        let same = |x: u64| {
            let own = x & u64::MAX >> (64 - step);
            let all = (0..64).step_by(step as usize);
            (all.fold(0, |all, by| all | own << by) == x).then_some(own)
        };
        let number = |x: Term| self.flow.number(x);
        let all = match self.flow.node(x) {
            Node::Lane(Act::Spread, own, [a, ..]) if own == size => number(a),
            Node::Lane(Act::Join, Size::Double, [a, b, _]) if !high && number(b) == Some(0) => {
                number(a).and_then(same)
            }
            _ => None,
        };
        if let (Some(all), Some(wide)) = (all, double(size)) {
            let all = self.flow.constant(all);
            return self.lane_of(Act::Spread, wide, &[all]);
        }
        let zero = self.flow.constant(0);
        let none = self.lane_of(Act::Spread, size, &[zero]);
        let act = if high { Act::ZipHigh } else { Act::ZipLow };
        self.lane_of(act, size, &[x, none])
    }

    pub(super) fn single(&mut self, at: usize, op: Single, state: &State) -> Result<Term, String> {
        let [zero, one, ones] = [0, 1, 255].map(|n| self.flow.constant(n));
        let get = |r: Reg| self.held(state, r, at);
        Ok(match op {
            Single::Not(whole, _, n) => {
                let x = get(n)?;
                let ones = self.lane_of(Act::Spread, Size::Byte, &[ones]);
                let made = self.lane_of(Act::Sub, Size::Byte, &[ones, x]);
                match whole {
                    true => made,
                    false => self.below(made),
                }
            }
            Single::Neg(size, _, n) => {
                let x = get(n)?;
                let zero = self.lane_of(Act::Spread, size, &[zero]);
                self.lane_of(Act::Sub, size, &[zero, x])
            }
            Single::Cnt(_, n) => {
                let a = get(n)?;
                self.lane_of(Act::Cnt, Size::Byte, &[a])
            }
            Single::Orr(size, d, x) => {
                let a = get(d)?;
                let x = self.flow.constant(x);
                let b = self.lane_of(Act::Spread, size, &[x]);
                self.lane_of(Act::Or, Size::Byte, &[a, b])
            }
            Single::Halves(_, n) => {
                let x = get(n)?;
                let low = self.lower(x);
                let high = match self.flow.node(x) {
                    Node::Lane(Act::Join, Size::Double, [_, high, _]) => high,
                    _ => self.lane_of(Act::At, Size::Double, &[x, one]),
                };
                let sum = self.paired(Node::Add, low, high);
                let sum = self.cut(true, sum);
                self.lane_of(Act::Join, Size::Double, &[sum, zero])
            }
            Single::Fixed(size, true, _, x) => {
                let x = self.flow.constant(x);
                self.lane_of(Act::Spread, size, &[x])
            }
            Single::Fixed(size, false, _, x) => {
                let step = 8 * size.bytes() as usize;
                let x = (0..64).step_by(step).fold(0, |all, by| all | x << by);
                let x = self.flow.constant(x);
                self.lane_of(Act::Join, Size::Double, &[x, zero])
            }
            Single::Long(op, size, high, [d, n, m]) => {
                let (a, b) = (get(n)?, get(m)?);
                let old = (op == Double::Gather).then(|| get(d)).transpose()?;
                let wide = double(size).ok_or("a lane without a wide one".to_string())?;
                let right = self.grown(size, high, b);
                let left = match op {
                    Double::Onto => a,
                    _ => self.grown(size, high, a),
                };
                match (op, old) {
                    (Double::Sum | Double::Onto, _) => self.lane_of(Act::Add, wide, &[left, right]),
                    (_, None) => self.lane_of(Act::Mul, wide, &[left, right]),
                    (_, Some(old)) => {
                        let part = self.lane_of(Act::Mul, wide, &[left, right]);
                        self.lane_of(Act::Add, wide, &[old, part])
                    }
                }
            }
            Single::Narrow(turned, size, high, [d, n, m]) => {
                let (a, b) = (get(n)?, get(m)?);
                let old = high.then(|| get(d)).transpose()?;
                let wide = double(size).ok_or("a lane without a wide one".to_string())?;
                let mut sum = match self.flow.node(b) {
                    Node::Lane(Act::Spread, _, [x, ..]) if turned && x == zero => a,
                    _ => self.lane_of(Act::Add, wide, &[a, b]),
                };
                if turned {
                    let half = self.flow.constant(1 << (8 * size.bytes() - 1));
                    let half = self.lane_of(Act::Spread, wide, &[half]);
                    sum = self.lane_of(Act::Add, wide, &[sum, half]);
                }
                let low = match old.map(|x| self.flow.node(x)) {
                    None => None,
                    Some(Node::Lane(Act::Odd, own, [low, none, _])) if own == size && none == zero => Some(low),
                    _ => return Err(format!("the word at byte {} fills the upper half of a vector whose lower half was not made in the same way", 4 * at)),
                };
                match low {
                    None => self.lane_of(Act::Odd, size, &[sum, zero]),
                    Some(low) => self.lane_of(Act::Odd, size, &[low, sum]),
                }
            }
            Single::Grow(size, high, shift, _, n) => {
                let x = get(n)?;
                let none = self.lane_of(Act::Spread, size, &[zero]);
                let act = if high { Act::ZipHigh } else { Act::ZipLow };
                let z = self.lane_of(act, size, &[x, none]);
                if shift == 0 {
                    z
                } else {
                    let wide = double(size).ok_or("a lane without a wide one")?;
                    self.lane_of(Act::Left(shift), wide, &[z])
                }
            }
            Single::Out(size, _, n) => {
                let x = get(n)?;
                self.lane_of(Act::At, size, &[x, zero])
            }
            Single::In(_, n) => {
                let x = get(n)?;
                self.lane_of(Act::Join, Size::Double, &[x, zero])
            }
            Single::Set(d, n) => {
                let (x, old) = (get(n)?, get(d)?);
                let high = self.lane_of(Act::At, Size::Double, &[old, one]);
                self.lane_of(Act::Join, Size::Double, &[x, high])
            }
        })
    }

    pub(super) fn lanes(&mut self, at: usize, op: Vector, state: &State) -> Result<Term, String> {
        let get = |r: Reg| self.held(state, r, at);
        Ok(match op {
            Vector::Three(op, size, d, n, m) => {
                let (a, b) = (get(n)?, get(m)?);
                let act = match op {
                    Trio::Or if n == m => return Ok(a),
                    Trio::AddMul | Trio::SubMul => {
                        let own = get(d)?;
                        let part = self.lane_of(Act::Mul, size, &[a, b]);
                        let act = if op == Trio::AddMul {
                            Act::Add
                        } else {
                            Act::Sub
                        };
                        return Ok(self.lane_of(act, size, &[own, part]));
                    }
                    Trio::Pick => {
                        let mask = get(d)?;
                        return Ok(self.lane_of(Act::Select, size, &[mask, a, b]));
                    }
                    Trio::Add => Act::Add,
                    Trio::Sub => Act::Sub,
                    Trio::Mul => Act::Mul,
                    Trio::Equal => Act::Equal,
                    Trio::Above => Act::Above,
                    Trio::Least => Act::Least,
                    Trio::Max => Act::Max,
                    Trio::Min => Act::Min,
                    Trio::And => Act::And,
                    Trio::Or => Act::Or,
                    Trio::Xor => Act::Xor,
                    Trio::Even => Act::Even,
                    Trio::Odd => Act::Odd,
                    Trio::ZipLow => Act::ZipLow,
                    Trio::ZipHigh => Act::ZipHigh,
                    Trio::Look => Act::Look,
                    Trio::Pairs => Act::Pairs,
                    Trio::Ushl => Act::Ushl,
                };
                let size = match op {
                    Trio::And | Trio::Or | Trio::Xor => {
                        self.grain(a).or_else(|| self.grain(b)).unwrap_or(size)
                    }
                    _ => size,
                };
                let logic = match op {
                    Trio::And => Some(Logic::And),
                    Trio::Or => Some(Logic::Or),
                    Trio::Xor => Some(Logic::Xor),
                    _ => None,
                };
                let turned = logic.is_some_and(|logic| self.reversed(logic, a, b));
                let (a, b) = if turned { (b, a) } else { (a, b) };
                self.lane_of(act, size, &[a, b])
            }
            Vector::Table(count @ 2..=4, _, n, m) => {
                let end = n + Reg::from(count);
                if end > crate::arm::HIGH {
                    return Err(format!(
                        "the table at byte {} wraps from v31 to v0, which is not supported",
                        4 * at
                    ));
                }
                let index = get(m)?;
                let tables = (n..end).map(get).collect::<Result<Vec<_>, _>>()?;
                let mut made = self.lane_of(Act::Look, Size::Byte, &[tables[0], index]);
                for (j, &table) in tables.iter().enumerate().skip(1) {
                    let offset = self.flow.constant(16 * j as u64);
                    let shift = self.lane_of(Act::Spread, Size::Byte, &[offset]);
                    let part = self.lane_of(Act::Sub, Size::Byte, &[index, shift]);
                    let read = self.lane_of(Act::Look, Size::Byte, &[table, part]);
                    made = self.lane_of(Act::Or, Size::Byte, &[made, read]);
                }
                self.flow.lookups.insert(made, (tables, index));
                made
            }
            Vector::Spread(size, _, n) => {
                let x = get(n)?;
                let bits = 8 * size.bytes() as u8;
                let x = if size == Size::Double {
                    x
                } else {
                    self.part(x, 0, bits)
                };
                self.lane_of(Act::Spread, size, &[x])
            }
            Vector::Sum(size, _, n) | Vector::AddAcross(size, _, n) => {
                let x = get(n)?;
                let sum = self.lane_of(Act::Sum, size, &[x]);
                let low = if matches!(op, Vector::Sum(..)) {
                    sum
                } else {
                    let limit = self
                        .flow
                        .constant(u64::try_from(size.limit()).map_err(|_| crate::VECTORS)?);
                    self.flow.term(Node::Mod(sum, limit))
                };
                self.lane_of(Act::Join, Size::Double, &[low])
            }
            Vector::Largest(size, _, n) => {
                let x = get(n)?;
                let low = self.lane_of(Act::Largest, size, &[x]);
                self.lane_of(Act::Join, Size::Double, &[low])
            }
            Vector::Take(size, _, n, i) => {
                let x = get(n)?;
                if let Node::Lane(Act::Join, Size::Double, [low, high, _]) = self.flow.node(x) {
                    if i == 0 && self.flow.number(high) == Some(0) {
                        let fits = match self.flow.node(low) {
                            Node::Mod(_, cap) => {
                                self.flow.number(cap).map(u128::from) == Some(size.limit())
                            }
                            Node::Lane(Act::Sum, from, _) => Act::Sum.most(from) < size.limit(),
                            _ => false,
                        };
                        if fits {
                            return Ok(low);
                        }
                    }
                }
                let i = self.flow.constant(i.into());
                self.lane_of(Act::At, size, &[x, i])
            }
            Vector::Left(size, _, n, k) => {
                let x = get(n)?;
                if k == 0 {
                    x
                } else {
                    self.lane_of(Act::Left(k), size, &[x])
                }
            }
            Vector::Right(size, _, n, k) => {
                let x = get(n)?;
                self.lane_of(Act::Right(k), size, &[x])
            }
            _ => return Err(format!("the word at byte {} has no reading here", 4 * at)),
        })
    }

    fn halves(&mut self, x: Term, at: usize) -> Result<[Term; 2], String> {
        let Node::Load(from, region, index, Size::Quad) = self.flow.node(x) else {
            return Err(format!(
                "byte {} stores a vector that the source does not store at this place",
                4 * at
            ));
        };
        let next = self.shifted(index, HALF);
        Ok([index, next].map(|i| {
            let node = Node::Load(from, region, i, Size::Double);
            self.flow.term(node)
        }))
    }
}
