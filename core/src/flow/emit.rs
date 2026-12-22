use super::{End, Fact, Flow, Item, Logic, Node, Term};
use crate::arm::Insn;
use crate::model::Cmp;
use std::collections::{BTreeMap, BTreeSet};

type Reg = u8;

#[derive(Default)]
pub(super) struct Segment {
    pub code: Vec<Insn>,
    pub entry: BTreeMap<Term, Reg>,
    pub offset: usize,
}

pub(super) struct Code {
    pub segments: BTreeMap<usize, Segment>,
    pub size: usize,
    pub base: usize,
    pub linked: bool,
    pub touched: BTreeSet<Reg>,
}

struct Plan {
    computed: Vec<Term>,
    live: BTreeSet<Term>,
}

struct Machine {
    held: BTreeMap<Term, Reg>,
    uses: BTreeMap<Term, usize>,
    keep: BTreeSet<Term>,
    avoid: BTreeMap<Term, BTreeSet<Reg>>,
    code: Vec<Insn>,
}

impl Machine {
    fn alive(&self, x: Term) -> bool {
        self.keep.contains(&x) || self.uses.get(&x).is_some_and(|&n| n > 0)
    }

    fn free(&self, x: Term) -> Result<Reg, String> {
        let busy = self
            .held
            .iter()
            .filter(|(&x, _)| self.alive(x))
            .map(|(_, &r)| r)
            .collect::<BTreeSet<_>>();
        (0..16)
            .find(|r| !busy.contains(r) && !self.avoids(x, *r))
            .ok_or_else(|| "register pressure exceeds the available registers".into())
    }

    fn avoids(&self, x: Term, r: Reg) -> bool {
        self.avoid.get(&x).is_some_and(|a| a.contains(&r))
    }

    fn hold(&mut self, x: Term, r: Reg) {
        self.held.retain(|_, held| *held != r);
        self.held.insert(x, r);
    }

    fn used(&mut self, x: Term) {
        if let Some(n) = self.uses.get_mut(&x) {
            *n -= 1;
        }
    }
}

fn load_constant(code: &mut Vec<Insn>, d: Reg, n: u64) {
    code.push(Insn::Movz(d, n as u16));
    for lane in 1..4 {
        let part = (n >> (16 * lane)) as u16;
        if part != 0 {
            code.push(Insn::Movk(d, lane, part));
        }
    }
}

impl Flow {
    fn small(&self, x: Term) -> Option<u16> {
        self.number(x).filter(|&n| n < 4096).map(|n| n as u16)
    }

    fn operands(&self, x: Term) -> Vec<Term> {
        match self.node(x) {
            Node::Num(_)
            | Node::Arg(_)
            | Node::Param(_)
            | Node::Answer
            | Node::Memory
            | Node::After
            | Node::Link
            | Node::Spec(..)
            | Node::Decide(..) => Vec::new(),
            Node::Load(_, region, index, _) => {
                let base = self.ids[&Node::Arg(region.0)];
                vec![base, index]
            }
            Node::Store(_, region, index, value, _) => {
                let base = self.ids[&Node::Arg(region.0)];
                vec![base, index, value]
            }
            Node::Pow2(_) => Vec::new(),
            Node::Div(a, b) => match self.node(b) {
                Node::Num(n) if super::exponent(n).is_some() => vec![a],
                Node::Pow2(b) => vec![a, b],
                _ => vec![a, b],
            },
            Node::Mod(a, _) => vec![a],
            Node::Bits(_, a, b) => vec![a, b],
            Node::Wrap(x) => match self.node(x) {
                Node::Mul(a, b) => match self.node(b) {
                    Node::Num(_) => vec![a],
                    Node::Pow2(b) => vec![a, b],
                    _ => vec![a, b],
                },
                _ => vec![x],
            },
            Node::Add(a, b) | Node::Sub(a, b) if self.small(b).is_some() => vec![a],
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => vec![a, b],
        }
    }

    fn roots(&self, k: usize) -> Vec<Term> {
        match &self.blocks[k].end {
            End::Open => Vec::new(),
            End::Return(_, x) => {
                let link = self.ids.get(&Node::Link).copied();
                std::iter::once(*x).chain(link).collect()
            }
            End::Branch(Fact(a, _, b), _, _) => vec![*a, *b],
            End::Jump(_, args) | End::Call(_, args, _) => args.clone(),
        }
    }

    fn schedule(&self, x: Term, have: &BTreeSet<Term>, out: &mut Vec<Term>) {
        if out.contains(&x) || have.contains(&x) {
            return;
        }
        if matches!(self.node(x), Node::Arg(_) | Node::Param(_) | Node::Link) {
            return;
        }
        for y in self.operands(x) {
            self.schedule(y, have, out);
        }
        out.push(x);
    }

    fn wanted(&self) -> BTreeSet<Term> {
        let mut out = BTreeSet::new();
        let mut stack = Vec::new();
        for &k in &self.order {
            stack.extend(self.roots(k));
            stack.extend(self.blocks[k].items.iter().filter_map(|item| match item {
                Item::Write(x) => Some(*x),
                _ => None,
            }));
        }
        while let Some(x) = stack.pop() {
            if out.insert(x) {
                stack.extend(self.operands(x));
            }
        }
        out
    }

    fn plans(&self) -> BTreeMap<usize, Plan> {
        let wanted = self.wanted();
        let writing = self
            .blocks
            .iter()
            .any(|b| b.items.iter().any(|i| matches!(i, Item::Write(_))));
        let mut plans = BTreeMap::<usize, Plan>::new();
        for &k in &self.order {
            let mut have = BTreeSet::new();
            let mut at = self.blocks[k].above;
            while let Some(j) = at {
                have.extend(
                    plans[&j]
                        .computed
                        .iter()
                        .filter(|&&x| self.number(x).is_none()),
                );
                at = self.blocks[j].above;
            }
            let mut computed = Vec::new();
            for item in self.blocks[k].items.iter().filter(|_| writing) {
                match *item {
                    Item::Write(x) => self.schedule(x, &have, &mut computed),
                    Item::Typed(x, _)
                        if wanted.contains(&x) && matches!(self.node(x), Node::Load(..)) =>
                    {
                        self.schedule(x, &have, &mut computed);
                    }
                    _ => {}
                }
            }
            for x in self.roots(k) {
                let direct = matches!(
                    self.blocks[k].end,
                    End::Jump(..) | End::Call(..) | End::Return(..)
                );
                if direct && self.number(x).is_some() {
                    continue;
                }
                self.schedule(x, &have, &mut computed);
            }
            plans.insert(
                k,
                Plan {
                    computed,
                    live: BTreeSet::new(),
                },
            );
        }
        loop {
            let mut changed = false;
            for &k in self.order.iter().rev() {
                let plan = &plans[&k];
                let mut live = self.leaving(k, &plans);
                live.extend(self.roots(k));
                for &x in &plan.computed {
                    live.extend(self.operands(x));
                }
                for x in &plan.computed {
                    live.remove(x);
                }
                live.retain(|&x| self.number(x).is_none());
                if live != plan.live {
                    plans.get_mut(&k).unwrap().live = live;
                    changed = true;
                }
            }
            if !changed {
                return plans;
            }
        }
    }

    fn leaving(&self, k: usize, plans: &BTreeMap<usize, Plan>) -> BTreeSet<Term> {
        let mut out = BTreeSet::new();
        for to in self.blocks[k].targets() {
            out.extend(plans[&to].live.iter().copied().filter(
                |&x| !matches!(self.node(x), Node::Param(p) if self.blocks[to].params.contains(&p)),
            ));
        }
        out
    }

    fn hazards(
        &self,
        plans: &BTreeMap<usize, Plan>,
        callees: &[&BTreeSet<Reg>],
    ) -> BTreeMap<Term, BTreeSet<Reg>> {
        let mut out = BTreeMap::<Term, BTreeSet<Reg>>::new();
        for &k in &self.order {
            let End::Call(index, args, _) = &self.blocks[k].end else {
                continue;
            };
            for x in self.leaving(k, plans) {
                let own = out.entry(x).or_default();
                own.extend(callees[*index]);
                own.insert(30);
                let taken = args.iter().enumerate().filter(|(_, &y)| y != x);
                own.extend(taken.map(|(j, _)| j as Reg));
            }
        }
        out
    }

    pub(super) fn emit(&mut self, callees: &[&BTreeSet<Reg>]) -> Result<Code, String> {
        for region in (0..8).map(crate::model::Region) {
            self.term(Node::Arg(region.0));
        }
        let linked = self.blocks.iter().any(|b| matches!(b.end, End::Call(..)));
        if linked {
            self.term(Node::Link);
        }
        let plans = self.plans();
        let avoid = self.hazards(&plans, callees);
        let mut ends = BTreeMap::<usize, BTreeMap<Term, Reg>>::new();
        let mut homes = BTreeMap::<usize, Reg>::new();
        let mut segments = BTreeMap::new();
        for (at, &k) in self.order.iter().enumerate() {
            let next = self.order.get(at + 1).copied();
            let mut entry = BTreeMap::new();
            for &x in &plans[&k].live {
                let reg = match self.node(x) {
                    Node::Param(p) if self.blocks[k].params.contains(&p) => homes.get(&p),
                    Node::Arg(slot) if self.blocks[k].above.is_none() => {
                        entry.insert(x, slot as Reg);
                        continue;
                    }
                    Node::Link if self.blocks[k].above.is_none() => {
                        entry.insert(x, 30);
                        continue;
                    }
                    _ => self.blocks[k].above.and_then(|j| ends[&j].get(&x)),
                };
                entry.insert(x, *reg.ok_or("missing register for a live value")?);
            }
            let mut m = Machine {
                held: entry.clone(),
                uses: BTreeMap::new(),
                keep: self.leaving(k, &plans),
                avoid: avoid.clone(),
                code: Vec::new(),
            };
            for x in plans[&k]
                .computed
                .iter()
                .flat_map(|&x| self.operands(x))
                .chain(self.roots(k))
            {
                *m.uses.entry(x).or_default() += 1;
            }
            let mut homed = entry.clone();
            if self.blocks[k].above.is_none() {
                for (&x, r) in &mut homed {
                    if m.avoids(x, *r) {
                        let d = m.free(x)?;
                        m.code.push(Insn::Mov(d, *r));
                        m.hold(x, d);
                        *r = d;
                    }
                }
            }
            for &x in &plans[&k].computed {
                self.compute(&mut m, x)?;
            }
            self.leave(&mut m, k, next, &plans, &mut homes)?;
            let mut after = m.held;
            after.retain(|x, _| m.keep.contains(x));
            for (&x, &r) in &homed {
                if m.keep.contains(&x) {
                    after.insert(x, r);
                }
            }
            ends.insert(k, after);
            segments.insert(
                k,
                Segment {
                    code: m.code,
                    entry,
                    offset: 0,
                },
            );
        }
        let mut size = 0;
        for k in &self.order {
            let segment = segments.get_mut(k).unwrap();
            segment.offset = size;
            size += 4 * segment.code.len();
        }
        if size > 4096 * 4 {
            return Err("too many machine instructions".into());
        }
        let starts = segments
            .iter()
            .map(|(&k, s)| (k, s.offset))
            .collect::<BTreeMap<_, _>>();
        for segment in segments.values_mut() {
            for (i, op) in segment.code.iter_mut().enumerate() {
                let at = segment.offset + 4 * i;
                let resolve = |to: u32| {
                    let to = starts[&(to as usize)];
                    if to > at {
                        Ok((to - at) as u32)
                    } else {
                        Err((at - to) as u32)
                    }
                };
                *op = match *op {
                    Insn::Jump(to) => resolve(to).map_or_else(Insn::Back, Insn::Jump),
                    Insn::Blo(to) => resolve(to).map_or_else(Insn::Repeat, Insn::Blo),
                    Insn::Bhs(to) => resolve(to).map_or_else(Insn::RepeatHs, Insn::Bhs),
                    Insn::Bne(to) => Insn::Bne(resolve(to).map_err(|_| "unsupported loop test")?),
                    Insn::Beq(to) => Insn::Beq(resolve(to).map_err(|_| "unsupported loop test")?),
                    op => op,
                };
            }
        }
        let mut touched = BTreeSet::from([0]);
        for segment in segments.values() {
            touched.extend(segment.code.iter().filter_map(|op| op.written()));
        }
        for block in &self.blocks {
            if let End::Call(index, ..) = block.end {
                touched.extend(callees[index]);
            }
        }
        touched.retain(|&r| r < 16);
        Ok(Code {
            segments,
            size,
            base: 0,
            linked,
            touched,
        })
    }

    fn compute(&self, m: &mut Machine, x: Term) -> Result<(), String> {
        if m.held.contains_key(&x) {
            return Ok(());
        }
        let operands = self.operands(x);
        let regs = operands
            .iter()
            .map(|y| m.held.get(y).copied().ok_or("missing operand register"))
            .collect::<Result<Vec<_>, _>>()?;
        for &y in &operands {
            m.used(y);
        }
        if let Node::Store(.., size) = self.node(x) {
            m.code.push(Insn::Store(regs[2], regs[0], regs[1], size));
            return Ok(());
        }
        let d = m.free(x)?;
        match self.node(x) {
            Node::Num(n) => load_constant(&mut m.code, d, n),
            Node::Load(.., size) => m.code.push(Insn::Load(d, regs[0], regs[1], size)),
            Node::Add(_, b) => m.code.push(match self.small(b) {
                Some(n) => Insn::Addi(d, regs[0], n),
                None => Insn::Add(d, regs[0], regs[1]),
            }),
            Node::Sub(_, b) => m.code.push(match self.small(b) {
                Some(n) => Insn::Subi(d, regs[0], n),
                None => Insn::Sub(d, regs[0], regs[1]),
            }),
            Node::Mul(..) => m.code.push(Insn::Mul(d, regs[0], regs[1])),
            Node::Div(_, b) => m.code.push(match self.node(b) {
                Node::Num(n) if super::exponent(n).is_some() => {
                    Insn::Field(d, regs[0], super::exponent(n).unwrap(), 63)
                }
                Node::Pow2(_) => Insn::Lsrv(d, regs[0], regs[1]),
                _ => Insn::Div(d, regs[0], regs[1]),
            }),
            Node::Mod(_, b) => {
                let n = self.number(b).and_then(super::exponent);
                let n = n.ok_or("unsupported remainder")?;
                m.code.push(Insn::Field(d, regs[0], 0, n - 1));
            }
            Node::Bits(op, ..) => m.code.push(match op {
                Logic::And => Insn::And(d, regs[0], regs[1]),
                Logic::Or => Insn::Or(d, regs[0], regs[1]),
                Logic::Xor => Insn::Xor(d, regs[0], regs[1]),
            }),
            Node::Wrap(x) => {
                let Node::Mul(_, b) = self.node(x) else {
                    return Err("unsupported wrapping operation".into());
                };
                m.code.push(match self.node(b) {
                    Node::Num(n) => {
                        let n = super::exponent(n).ok_or("unsupported wrapping operation")?;
                        Insn::Field(d, regs[0], 64 - n, 63 - n)
                    }
                    _ => Insn::Lslv(d, regs[0], regs[1]),
                });
            }
            Node::Pow2(_) => return Err("a power has no direct machine code".into()),
            Node::Arg(_) | Node::Param(_) => return Err("missing register for an input".into()),
            Node::Store(..) | Node::Memory | Node::After | Node::Link => {
                return Err("memory has no register".into())
            }
            Node::Answer | Node::Spec(..) | Node::Decide(..) => {
                return Err("a specification function has no machine code".into())
            }
        }
        m.hold(x, d);
        Ok(())
    }

    fn leave(
        &self,
        m: &mut Machine,
        k: usize,
        next: Option<usize>,
        plans: &BTreeMap<usize, Plan>,
        homes: &mut BTreeMap<usize, Reg>,
    ) -> Result<(), String> {
        match &self.blocks[k].end {
            End::Open => return Err("missing return on this path".into()),
            End::Call(index, args, to) => {
                let kept = m.keep.iter().filter_map(|x| m.held.get(x).copied());
                let mut taken = kept.collect::<BTreeSet<_>>();
                let mut pending = Vec::new();
                let mut constants = Vec::new();
                for (j, &x) in args.iter().enumerate() {
                    let j = j as Reg;
                    taken.insert(j);
                    match self.number(x) {
                        Some(n) => constants.push((j, n)),
                        None if m.held[&x] != j => pending.push((j, m.held[&x])),
                        None => {}
                    }
                }
                shuffle(m, pending, constants, &taken)?;
                homes.extend(self.blocks[*to].params.iter().map(|&p| (p, 0)));
                m.code.push(Insn::Call(*index as u32));
                if Some(*to) != next {
                    return Err("a call must continue in the next block".into());
                }
            }
            End::Return(_, x) => {
                if let Some(link) = self.ids.get(&Node::Link) {
                    let r = m.held[link];
                    if r != 30 {
                        m.code.push(Insn::Mov(30, r));
                    }
                }
                if let Some(n) = self.number(*x) {
                    load_constant(&mut m.code, 0, n);
                } else {
                    let r = m.held[x];
                    if r != 0 {
                        m.code.push(Insn::Mov(0, r));
                    }
                }
                m.code.push(Insn::Ret);
            }
            End::Branch(Fact(a, op, b), yes, no) => {
                let (yes, no, op) = if Some(*yes) == next {
                    (*no, *yes, op.invert())
                } else {
                    (*yes, *no, *op)
                };
                let (ra, rb) = (m.held[a], m.held[b]);
                let to = yes as u32;
                let (compare, jump) = match op {
                    Cmp::Lt => (Insn::Cmp(ra, rb), Insn::Blo(to)),
                    Cmp::Ge => (Insn::Cmp(ra, rb), Insn::Bhs(to)),
                    Cmp::Gt => (Insn::Cmp(rb, ra), Insn::Blo(to)),
                    Cmp::Le => (Insn::Cmp(rb, ra), Insn::Bhs(to)),
                    Cmp::Eq => (Insn::Cmp(ra, rb), Insn::Beq(to)),
                    Cmp::Ne => (Insn::Cmp(ra, rb), Insn::Bne(to)),
                };
                m.code.extend([compare, jump]);
                if Some(no) != next {
                    m.code.push(Insn::Jump(no as u32));
                }
            }
            End::Jump(to, args) => {
                self.moves(m, *to, args, plans, homes)?;
                if Some(*to) != next {
                    m.code.push(Insn::Jump(*to as u32));
                }
            }
        }
        Ok(())
    }

    fn moves(
        &self,
        m: &mut Machine,
        to: usize,
        args: &[Term],
        plans: &BTreeMap<usize, Plan>,
        homes: &mut BTreeMap<usize, Reg>,
    ) -> Result<(), String> {
        let target = &self.blocks[to];
        let wanted = |p: usize| {
            self.ids
                .get(&Node::Param(p))
                .is_some_and(|x| plans[&to].live.contains(x))
        };
        let mut taken = m
            .keep
            .iter()
            .filter_map(|x| m.held.get(x).copied())
            .collect::<BTreeSet<_>>();
        taken.extend(target.params.iter().filter_map(|p| homes.get(p)));
        for (&p, x) in target.params.iter().zip(args) {
            if homes.contains_key(&p) || !wanted(p) {
                continue;
            }
            let own = self.ids[&Node::Param(p)];
            let mine = m
                .held
                .get(x)
                .copied()
                .filter(|&r| !taken.contains(&r) && !m.avoids(own, r));
            if let Some(r) = mine {
                homes.insert(p, r);
                taken.insert(r);
            }
        }
        for (&p, _) in target.params.iter().zip(args) {
            if homes.contains_key(&p) || !wanted(p) {
                continue;
            }
            let busy = args
                .iter()
                .filter_map(|x| m.held.get(x).copied())
                .collect::<BTreeSet<_>>();
            let own = self.ids[&Node::Param(p)];
            let r = (0..16)
                .filter(|&r| !taken.contains(&r) && !m.avoids(own, r))
                .min_by_key(|r| (busy.contains(r), *r))
                .ok_or("register pressure exceeds the available registers")?;
            homes.insert(p, r);
            taken.insert(r);
        }
        let mut pending = Vec::new();
        let mut constants = Vec::new();
        for (&p, &x) in target.params.iter().zip(args) {
            if !wanted(p) {
                continue;
            }
            match self.number(x) {
                Some(n) => constants.push((homes[&p], n)),
                None => {
                    let r = m.held[&x];
                    if r != homes[&p] {
                        pending.push((homes[&p], r));
                    }
                }
            }
        }
        shuffle(m, pending, constants, &taken)
    }
}

fn shuffle(
    m: &mut Machine,
    mut pending: Vec<(Reg, Reg)>,
    constants: Vec<(Reg, u64)>,
    taken: &BTreeSet<Reg>,
) -> Result<(), String> {
    while !pending.is_empty() {
        let ready = pending
            .iter()
            .position(|&(d, _)| !pending.iter().any(|&(_, s)| s == d));
        if let Some(i) = ready {
            let (d, s) = pending.swap_remove(i);
            m.code.push(Insn::Mov(d, s));
        } else {
            let from = pending[0].1;
            let mut avoid = taken.iter().copied().collect::<Vec<_>>();
            avoid.extend(pending.iter().flat_map(|&(d, s)| [d, s]));
            let spare = (0..16)
                .find(|r| !avoid.contains(r))
                .ok_or("register pressure exceeds the available registers")?;
            m.code.push(Insn::Mov(spare, from));
            for (_, s) in &mut pending {
                if *s == from {
                    *s = spare;
                }
            }
        }
    }
    for (d, n) in constants {
        load_constant(&mut m.code, d, n);
    }
    Ok(())
}

pub(super) fn layout(parts: &mut [super::Part]) -> Result<(), String> {
    let mut size = 0;
    let mut bases = vec![0; parts.len()];
    for (index, part) in parts.iter().enumerate().rev() {
        bases[index] = size;
        size += part.code.size;
    }
    if size > 4096 * 4 {
        return Err("too many machine instructions".into());
    }
    for (index, part) in parts.iter_mut().enumerate() {
        part.code.base = bases[index];
        part.code.size = size;
        for segment in part.code.segments.values_mut() {
            segment.offset += bases[index];
            for (i, op) in segment.code.iter_mut().enumerate() {
                if let Insn::Call(to) = op {
                    *to = (bases[*to as usize] - segment.offset - 4 * i) as u32;
                }
            }
        }
    }
    Ok(())
}
