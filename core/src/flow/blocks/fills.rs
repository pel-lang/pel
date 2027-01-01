use super::{Cmp, End, Fact, Flow, Item, Licence, Node, Reason, Region, Size, Term};
use crate::flow::{lane::Step, solve::SPLITS, Block, Claim};
use crate::model::Unit;
use std::collections::BTreeMap;

const STRAIGHT: u64 = 32;
const BATCH: u64 = 8;

struct Span {
    offset: Term,
    value: Term,
    first: Term,
    end: Term,
}

#[derive(Clone, Copy)]
enum Plan {
    Straight(u64),
    Groups(u64),
    Guarded,
}

struct Fill {
    outer: usize,
    body: usize,
    after: usize,
    region: Region,
    spans: Vec<Span>,
    gaps: Vec<(Term, Term)>,
    first: Term,
    end: Term,
    plan: Plan,
    bounds: Vec<(Licence, Fact)>,
    checks: Vec<(usize, Reason, Fact)>,
}

#[derive(Clone, Copy)]
enum Position {
    Offset(Term),
    Index(Term),
}

struct Group {
    initial: Term,
    limit: Term,
    step: Term,
    test: Fact,
    index: Term,
    position: Position,
}

impl Flow {
    fn word_index(&self, at: Term) -> Option<Term> {
        let Node::Mul(x, scale) = self.node(at) else {
            return None;
        };
        (self.number(scale) == Some(8)).then_some(x)
    }

    fn displacement(&self, index: Term, own: Term) -> Option<Term> {
        match self.node(index) {
            _ if index == own => self.ids.get(&Node::Num(0)).copied(),
            Node::Add(x, n) if x == own => Some(n),
            Node::Add(n, x) if x == own => Some(n),
            _ => None,
        }
    }

    fn fill_bound(&self, known: &[Fact], fill: &mut Fill, kind: Licence, goal: Fact) -> Option<()> {
        if !self.grants(kind, known, goal) {
            return None;
        }
        if (kind != Licence::Order || goal.0 != goal.2) && !fill.bounds.contains(&(kind, goal)) {
            fill.bounds.push((kind, goal));
        }
        Some(())
    }

    fn fill_invariant(
        &self,
        header: usize,
        c: &Claim,
        known: &[Fact],
        fill: &mut Fill,
    ) -> Option<()> {
        let h = &self.blocks[header];
        let own = h.rank?.1;
        if c.is_plain() {
            let Fact(a, op, b) = c.goal;
            let (x, y) = match op {
                Cmp::Le => (a, b),
                Cmp::Ge => (b, a),
                _ => return None,
            };
            return ((x == fill.first && y == own) || (x == own && y == fill.end)).then_some(());
        }
        let Fact(x, Cmp::Eq, value) = c.goal else {
            return None;
        };
        let Node::Load(mem, region, at, Size::Double) = self.node(x) else {
            return None;
        };
        let index = self.word_index(at)?;
        if h.memory != Some(mem) || region != fill.region {
            return None;
        }
        let Some((p, start, end)) = c.bound else {
            let j = match c.guards[..] {
                [Fact(j, Cmp::Lt, hi)] if hi == own && self.number(fill.first) == Some(0) => j,
                [Fact(lo, Cmp::Le, k), Fact(j, Cmp::Lt, hi)]
                    if lo == fill.first && k == j && hi == own =>
                {
                    j
                }
                _ => return None,
            };
            return (self.lasting(header, j)
                && !self.read_in(j)
                && fill
                    .spans
                    .iter()
                    .any(|s| value == s.value && self.displacement(index, j) == Some(s.offset)))
            .then_some(());
        };
        let j = *self.ids.get(&Node::Param(p))?;
        if let Node::Load(old, dest, off, Size::Double) = self.node(value) {
            if self.node(old) != Node::Memory || dest != region || off != at || index != j {
                return None;
            }
            let (lo, hi) = match c.guards[..] {
                [] => (start, end),
                [Fact(lo, Cmp::Le, k)] if k == j && self.number(start) == Some(0) => (lo, end),
                [Fact(k, Cmp::Lt, hi)] if k == j && self.lasting(header, end) => (start, hi),
                _ => return None,
            };
            if !self.lasting(header, hi) || self.read_in(hi) {
                return None;
            }
            if !self.lasting(header, lo) {
                let offset = self.displacement(lo, own)?;
                return (fill.spans.len() == 1 && fill.spans[0].offset == offset).then_some(());
            }
            if self.read_in(lo) {
                return None;
            }
            for k in 0..fill.spans.len() {
                let span = &fill.spans[k];
                let before = Fact(hi, Cmp::Le, span.first);
                let after = Fact(span.end, Cmp::Le, lo);
                let fact = if self.entails(known, before) {
                    before
                } else {
                    after
                };
                self.fill_bound(known, fill, Licence::Order, fact)?;
            }
            return Some(());
        }
        let absolute = |s: &Span| {
            index == j
                && (start == s.first || self.displacement(start, fill.first) == Some(s.offset))
                && self.displacement(end, own) == Some(s.offset)
        };
        let relative = |s: &Span| {
            start == fill.first && end == own && self.displacement(index, j) == Some(s.offset)
        };
        (c.guards.is_empty()
            && fill
                .spans
                .iter()
                .any(|s| value == s.value && (absolute(s) || relative(s))))
        .then_some(())
    }

    fn fill_shape(&mut self, header: usize) -> Option<Fill> {
        let zero = self.constant(0);
        let h = &self.blocks[header];
        let End::Branch(test @ Fact(own, Cmp::Lt, end), body, after) = h.end else {
            return None;
        };
        let [outer, back] = h.entries[..] else {
            return None;
        };
        let [counter] = h.params[..] else {
            return None;
        };
        let End::Jump(to, args) = &self.blocks[outer].end else {
            return None;
        };
        let [first] = args[..] else {
            return None;
        };
        let b = &self.blocks[body];
        let End::Jump(again, args) = &b.end else {
            return None;
        };
        let [next] = args[..] else {
            return None;
        };
        let mut mem = h.memory?;
        if *to != header
            || *again != header
            || back != body
            || self.node(own) != Node::Param(counter)
            || self.number(self.displacement(next, own)?)? != 1
            || self.node(mem) != Node::Param(h.fresh?)
            || h.left != Some(mem)
            || h.rank != Some((end, own))
            || !h.items.is_empty()
            || h.endless
            || !h.state.is_empty()
            || !b.state.is_empty()
            || !b.cases.is_empty()
            || !b.needs.is_empty()
            || h.above != Some(outer)
            || b.above != Some(header)
            || b.loops != h.loops
            || b.memory != Some(mem)
            || b.entries != [header]
            || b.via != Some(test)
            || !b.stated.is_empty()
            || !b.params.is_empty()
            || b.fresh.is_some()
            || self.blocks[after].entries != [header]
            || self.blocks[after].via != Some(test.invert())
        {
            return None;
        }
        self.blocks[outer].left?;
        let fixed = |x| self.lasting(header, x) && !self.read_in(x);
        if !fixed(first) || !fixed(end) {
            return None;
        }
        let mut writes = Vec::new();
        let mut additions = Vec::new();
        let mut checks = Vec::new();
        let mut accesses = Vec::new();
        let mut invariants = Vec::new();
        let mut region = None;
        for item in &b.items {
            match *item {
                Item::Write(x) => {
                    let Node::Store(before, dest, at, value, Size::Double) = self.node(x) else {
                        return None;
                    };
                    let index = self.word_index(at)?;
                    let offset = self.displacement(index, own)?;
                    if writes.len() == 2
                        || mem != before
                        || dest != *region.get_or_insert(dest)
                        || self.unit(dest) != Unit::of(Size::Double)
                        || !fixed(offset)
                        || !fixed(value)
                        || !matches!(
                            self.node(value),
                            Node::Num(_) | Node::Arg(_) | Node::Param(_)
                        )
                    {
                        return None;
                    }
                    writes.push((index, offset, value));
                    mem = x;
                }
                Item::Need(line, Reason::Invariant, ref claim) => {
                    invariants.push((line, claim.clone()));
                }
                Item::Need(_, Reason::Progress, ref claim)
                    if claim.is_plain() && claim.goal == Fact(own, Cmp::Lt, next) => {}
                Item::Need(line, reason @ (Reason::Addition | Reason::Narrowing), ref claim)
                    if claim.is_plain() =>
                {
                    let Fact(x, Cmp::Le, max) = claim.goal else {
                        return None;
                    };
                    if self.number(max)? != u64::MAX {
                        return None;
                    }
                    if reason == Reason::Addition && !fixed(x) {
                        additions.push(x);
                    } else {
                        checks.push((line, reason, claim.goal));
                    }
                }
                Item::Need(_, Reason::Access, ref claim) if claim.is_plain() => {
                    let Fact(x, Cmp::Lt, length) = claim.goal else {
                        return None;
                    };
                    accesses.push((x, length));
                }
                _ => return None,
            }
        }
        let region = region?;
        if b.left != Some(mem)
            || checks.iter().any(|&(_, reason, fact)| {
                !writes.iter().any(|&(_, offset, value)| {
                    let checked = if reason == Reason::Addition {
                        offset
                    } else {
                        value
                    };
                    checked == fact.0
                })
            })
            || additions
                .iter()
                .any(|&x| x != next && !writes.iter().any(|w| w.0 == x))
        {
            return None;
        }
        let map = BTreeMap::from([(counter, next), (h.fresh?, mem)]);
        let stated = h.stated.clone();
        if invariants.len() != stated.len()
            || !invariants
                .into_iter()
                .zip(&stated)
                .all(|(step, (line, claim))| step == (*line, self.replace_claim(claim, &map)))
        {
            return None;
        }
        let length = self.length(region);
        if !accesses
            .into_iter()
            .eq(writes.iter().map(|w| (w.0, length)))
        {
            return None;
        }
        let spans: Vec<_> = writes
            .into_iter()
            .map(|(_, offset, value)| Span {
                offset,
                value,
                first: self.term(Node::Add(first, offset)),
                end: self.term(Node::Add(end, offset)),
            })
            .collect();
        let plan = self.fill_plan(first, end, &spans)?;
        let mut fill = Fill {
            outer,
            body,
            after,
            region,
            spans,
            gaps: Vec::new(),
            first,
            end,
            plan,
            bounds: Vec::new(),
            checks,
        };
        let known = self.known_at(outer);
        self.fill_ranges(&mut fill, zero, &known)?;
        for (_, claim) in &stated {
            self.fill_invariant(header, claim, &known, &mut fill)?;
        }
        Some(fill)
    }

    fn fill_plan(&self, first: Term, end: Term, spans: &[Span]) -> Option<Plan> {
        let Some(limit) = self.number(end) else {
            return Some(Plan::Guarded);
        };
        limit.checked_mul(8)?;
        for span in spans {
            if let Some(offset) = self.number(span.offset) {
                limit.checked_add(offset)?.checked_mul(8)?;
            }
        }
        let Some(start) = self.number(first) else {
            return Some(Plan::Guarded);
        };
        let count = limit.checked_sub(start)?;
        if count < 2 {
            return None;
        }
        let near = spans
            .iter()
            .all(|s| self.number(s.end).is_none_or(|n| n <= 64));
        if near && count - 1 <= SPLITS as u64 && count * spans.len() as u64 <= STRAIGHT {
            Some(Plan::Straight(count))
        } else {
            (count >= 2 * BATCH).then_some(Plan::Groups(count))
        }
    }

    fn fill_ranges(&mut self, fill: &mut Fill, zero: Term, known: &[Fact]) -> Option<()> {
        let length = self.length(fill.region);
        if matches!(fill.plan, Plan::Guarded) {
            self.fill_bound(
                known,
                fill,
                Licence::Order,
                Fact(fill.first, Cmp::Le, fill.end),
            )?;
        }
        if let [a, b] = fill.spans.as_slice() {
            let before = Fact(a.end, Cmp::Le, b.first);
            let after = Fact(b.end, Cmp::Le, a.first);
            let (low, high, fact) = if self.entails(known, before) {
                (a, b, before)
            } else {
                (b, a, after)
            };
            fill.gaps
                .extend([(zero, low.first), (low.end, high.first), (high.end, length)]);
            self.fill_bound(known, fill, Licence::Order, fact)?;
        } else {
            let span = &fill.spans[0];
            fill.gaps.extend([(zero, span.first), (span.end, length)]);
        }
        for k in 0..fill.spans.len() {
            let stop = fill.spans[k].end;
            self.fill_bound(known, fill, Licence::Writable, Fact(stop, Cmp::Le, length))?;
        }
        Some(())
    }

    fn fill_summary(&mut self, header: usize, fill: &Fill) {
        let h = &self.blocks[header];
        if !h.stated.is_empty() {
            return;
        }
        let region = fill.region;
        let memory = h.memory.expect("a loop memory");
        let entry = self.blocks[fill.outer].left.expect("an entry memory");
        let line = h.line;
        let own = h.rank.expect("an induction variable").1;
        let asked = self
            .ensures
            .iter()
            .chain(&self.asked)
            .filter_map(|claim| {
                let Fact(x, Cmp::Eq, value) = claim.goal else {
                    return None;
                };
                claim.bound?;
                let Node::Load(_, r, _, Size::Double) = self.node(x) else {
                    return None;
                };
                (r == region).then_some(value)
            })
            .collect::<Vec<_>>();
        let mut ranges = Vec::new();
        for span in &fill.spans {
            if asked.contains(&span.value) {
                let end = self.term(Node::Add(own, span.offset));
                ranges.push((span.first, end, Some(span.value)));
            }
        }
        let frame = self.node(entry) == Node::Memory && asked.iter().any(|&x| {
            matches!(self.node(x), Node::Load(m, r, _, Size::Double) if r == region && m == entry)
        });
        if frame {
            ranges.extend(
                fill.gaps
                    .iter()
                    .filter(|(a, b)| a != b)
                    .map(|&(a, b)| (a, b, None)),
            );
        }
        if ranges.is_empty() {
            return;
        }
        for (start, end, value) in ranges {
            let j = self.params;
            self.params += 1;
            let index = self.term(Node::Param(j));
            let at = self.scaled(index, self.unit(region));
            let load = self.term(Node::Load(memory, region, at, Size::Double));
            let value =
                value.unwrap_or_else(|| self.term(Node::Load(entry, region, at, Size::Double)));
            let claim = Claim {
                bound: Some((j, start, end)),
                guards: Vec::new(),
                goal: Fact(load, Cmp::Eq, value),
            };
            self.blocks[header].stated.push((line, claim));
        }
        if matches!(fill.plan, Plan::Guarded) {
            let End::Jump(_, args) = &self.blocks[fill.body].end else {
                unreachable!()
            };
            self.establish_invariants(fill.body, header, &args.clone());
        }
    }

    fn fill_words(&mut self, k: usize, fill: &Fill, position: Position, count: u64) {
        let mut mem = self.blocks[k].left.expect("the current memory");
        for &(line, reason, fact) in &fill.checks {
            self.blocks[k]
                .items
                .push(Item::Need(line, reason, fact.into()));
        }
        for span in &fill.spans {
            let word = self.unit(fill.region);
            let base = match position {
                Position::Index(i) => {
                    let index = self.term(Node::Add(i, span.offset));
                    self.scaled(index, word)
                }
                Position::Offset(bytes) => {
                    let first = self.scaled(span.first, word);
                    self.term(Node::Add(bytes, first))
                }
            };
            let paired = count - count % 2;
            let address = if paired != 0 && self.number(base).is_none() {
                let root = self.term(Node::Arg(fill.region.0));
                let ptr = self.term(Node::Add(root, base));
                let (step, by) = self.address_step(base);
                self.spots.insert(ptr, (root, step, by));
                Some(ptr)
            } else {
                None
            };
            for j in 0..count {
                let off = self.constant(j * 8);
                let at = self.term(Node::Add(base, off));
                mem = self.term(Node::Store(mem, fill.region, at, span.value, Size::Double));
                if let Some(ptr) = address.filter(|_| j < paired) {
                    self.places.insert(mem, (ptr, Step::Fixed((j * 8) as u16)));
                }
                self.blocks[k].items.push(Item::Write(mem));
            }
        }
        self.blocks[k].left = Some(mem);
    }

    fn group_of(&mut self, group: Term, fill: &Fill) -> Group {
        let width = self.constant(BATCH);
        match fill.plan {
            Plan::Groups(count) => {
                let limit = self.constant(count / BATCH);
                let delta = self.term(Node::Mul(group, width));
                let stride = self.constant(BATCH * 8);
                let bytes = self.term(Node::Mul(group, stride));
                Group {
                    initial: self.constant(0),
                    limit,
                    step: self.constant(1),
                    test: Fact(group, Cmp::Lt, limit),
                    index: self.term(Node::Add(delta, fill.first)),
                    position: Position::Offset(bytes),
                }
            }
            Plan::Guarded => {
                let rest = self.term(Node::Sub(fill.end, group));
                Group {
                    initial: fill.first,
                    limit: fill.end,
                    step: width,
                    test: Fact(rest, Cmp::Ge, width),
                    index: group,
                    position: Position::Index(group),
                }
            }
            Plan::Straight(_) => unreachable!(),
        }
    }

    fn fill_groups(
        &mut self,
        header: usize,
        fill: &Fill,
        top: usize,
        order: &mut Vec<usize>,
    ) -> (usize, Term) {
        let line = self.blocks[header].line;
        let (q, r) = (self.params, self.params + 1);
        self.params += 2;
        let group = self.term(Node::Param(q));
        let memory = self.term(Node::Param(r));
        let Group {
            initial,
            limit,
            step,
            test,
            index,
            position,
        } = self.group_of(group, fill);
        let h = &self.blocks[header];
        let map = BTreeMap::from([
            (h.params[0], index),
            (h.fresh.expect("the loop memory"), memory),
        ]);
        let around = self.blocks[fill.outer].loops.clone();
        let started = initial == fill.first && self.number(initial) != Some(0);
        let b = &mut self.blocks[top];
        b.loops.push(top);
        b.fresh = Some(r);
        b.memory = Some(memory);
        b.left = Some(memory);
        b.params.push(q);
        b.rank = Some((limit, group));
        b.stated.push((line, Fact(group, Cmp::Le, limit).into()));
        if started {
            b.stated.push((line, Fact(initial, Cmp::Le, group).into()));
        }
        for (line, c) in self.blocks[header].stated.clone() {
            let claim = self.replace_claim(&c, &map);
            if !self.blocks[top]
                .stated
                .iter()
                .any(|(_, prior)| *prior == claim)
            {
                self.blocks[top].stated.push((line, claim));
            }
        }
        self.settle(fill.outer, top, vec![initial]);
        let (inside, tail) = self.halved(top, test, order);
        self.blocks[tail].loops = around;
        self.fill_words(inside, fill, position, BATCH);
        let next = self.term(Node::Add(group, step));
        self.blocks[inside].items.push(Item::Need(
            line,
            Reason::Progress,
            Fact(group, Cmp::Lt, next).into(),
        ));
        self.settle(inside, top, vec![next]);
        self.clean.insert(inside);
        (tail, index)
    }

    pub(super) fn fill_words_in(&mut self, header: usize) -> bool {
        let Some(fill) = self.fill_shape(header) else {
            return false;
        };
        let Fill {
            outer,
            body,
            after,
            end,
            plan,
            ..
        } = fill;
        self.fill_summary(header, &fill);
        let line = self.blocks[header].line;
        for &(kind, fact) in &fill.bounds {
            let reason = if kind == Licence::Writable {
                Reason::Access
            } else {
                Reason::Assertion
            };
            self.blocks[outer]
                .items
                .push(Item::Need(line, reason, fact.into()));
            self.told_of(header, kind, fact);
        }
        let around = self.blocks[outer].loops.clone();
        let memory = self.blocks[outer].left;
        let block = Block {
            line,
            above: Some(outer),
            loops: around.clone(),
            memory,
            left: memory,
            ..Block::default()
        };
        let top = if matches!(plan, Plan::Guarded) {
            self.blocks.push(block);
            self.blocks.len() - 1
        } else {
            self.order.retain(|&k| k != body);
            self.blocks[body] = block;
            body
        };
        let mut order = vec![top];
        let zero = self.constant(0);
        let (tail, stop) = match plan {
            Plan::Straight(count) => {
                self.settle(outer, top, vec![]);
                self.fill_words(top, &fill, Position::Offset(zero), count);
                (top, end)
            }
            Plan::Guarded => self.fill_groups(header, &fill, top, &mut order),
            Plan::Groups(count) => {
                let (tail, at) = self.fill_groups(header, &fill, top, &mut order);
                let rest = count % BATCH;
                let filled = count - rest;
                let done = self.constant(filled);
                let stop = self.term(Node::Add(fill.first, done));
                self.blocks[tail].items.push(Item::Need(
                    line,
                    Reason::Assertion,
                    Fact(at, Cmp::Eq, stop).into(),
                ));
                if rest != 0 {
                    let bytes = self.constant(filled * 8);
                    self.fill_words(tail, &fill, Position::Offset(bytes), rest);
                }
                (tail, end)
            }
        };
        let batch = match plan {
            Plan::Straight(count) => count,
            _ => BATCH,
        };
        if matches!(plan, Plan::Guarded) {
            let h = &mut self.blocks[header];
            h.entries.retain(|&k| k != outer);
            h.above = Some(tail);
            if fill.spans.len() == 1 {
                self.vector_loops.insert(
                    top,
                    super::VectorLoop {
                        outer,
                        header,
                        index: 0,
                    },
                );
            }
        } else {
            let own = self.blocks[header].rank.expect("an induction variable").1;
            let h = &mut self.blocks[header];
            h.entries.clear();
            h.above = Some(outer);
            h.rank = None;
            h.loops = around;
            h.end = End::Jump(after, vec![]);
            h.stated.push((line, Fact(own, Cmp::Eq, end).into()));
            self.blocks[after].via = None;
        }
        self.settle(tail, header, vec![stop]);
        let at = self
            .order
            .iter()
            .position(|&k| k == header)
            .expect("placed");
        self.order.splice(at..at, order);
        self.licences
            .push(format!("{line}\tpaired stores\t{batch} words per range\n"));
        true
    }
}
