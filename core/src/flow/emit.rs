use super::{End, Fact, Flow, Item, Logic, Node, Term};
use crate::arm::{input, Insn, HIGH, SLOT};
use crate::model::{Cmp, Size};
use std::collections::{BTreeMap, BTreeSet};

type Reg = u8;

#[derive(Default)]
pub(super) struct Segment {
    pub code: Vec<Insn>,
    pub entry: BTreeMap<Term, Reg>,
    pub offset: usize,
    pub jumped: Option<usize>,
    pub wraps: BTreeSet<usize>,
    pub back: BTreeMap<Term, (usize, Reg)>,
}

pub(super) struct Code {
    pub placed: Vec<usize>,
    pub segments: BTreeMap<usize, Segment>,
    pub size: usize,
    pub base: usize,
    pub linked: bool,
    pub touched: BTreeSet<Reg>,
    pub kept: Vec<Reg>,
    pub left: BTreeMap<usize, Reg>,
}

const SKIP: u32 = u32::MAX;
const CODE: usize = 1 << 20;

struct Near<'a> {
    next: Option<usize>,
    spots: &'a BTreeMap<usize, usize>,
}

struct Plan {
    computed: Vec<Term>,
    live: BTreeSet<Term>,
}

enum Stop {
    Full(Vec<Term>),
    Other(String),
}

impl From<String> for Stop {
    fn from(text: String) -> Self {
        Stop::Other(text)
    }
}

impl From<&str> for Stop {
    fn from(text: &str) -> Self {
        Stop::Other(text.into())
    }
}

fn slots() -> impl Iterator<Item = Reg> {
    let low = (SLOT..SLOT + 8).chain(SLOT + 16..HIGH);
    low.chain(HIGH..HIGH + 8).chain(HIGH + 16..HIGH + 32)
}

fn lost(r: Reg) -> Option<Reg> {
    (SLOT..HIGH).contains(&r).then_some(r + HIGH - SLOT)
}

struct Limits<'a> {
    file: Reg,
    spilled: &'a BTreeSet<Term>,
    fixed: Option<Term>,
    prefer: &'a BTreeMap<Term, BTreeSet<Reg>>,
    reuse: &'a BTreeMap<Term, BTreeSet<Reg>>,
}

impl Limits<'_> {
    fn order(&self, x: Term) -> Vec<Reg> {
        let has =
            |of: &BTreeMap<Term, BTreeSet<Reg>>, r| of.get(&x).is_some_and(|s| s.contains(&r));
        let mut out = slots().collect::<Vec<_>>();
        out.sort_by_key(|&r| (!has(self.prefer, r), !has(self.reuse, r)));
        out
    }
}

fn returned(code: &Code, args: &[Term], x: Term) -> Option<(usize, Reg)> {
    let mut own = args.iter().enumerate().filter(|a| *a.1 == x);
    own.find_map(|(j, _)| code.left.get(&j).map(|&r| (j, r)))
}

fn intact(code: &Code, args: &[Term], x: Term, r: Reg) -> bool {
    let mut other = args.iter().enumerate().filter(|a| *a.1 != x);
    let taken = |j: usize| input(j) == r || lost(input(j)) == Some(r);
    !code.touched.contains(&r) && !other.any(|(j, _)| taken(j))
}

struct Machine<'a> {
    limits: &'a Limits<'a>,
    copies: BTreeMap<Term, Reg>,
    pins: BTreeSet<Reg>,
    held: BTreeMap<Term, Reg>,
    uses: BTreeMap<Term, usize>,
    keep: BTreeSet<Term>,
    avoid: BTreeMap<Term, BTreeSet<Reg>>,
    code: Vec<Insn>,
    wraps: BTreeSet<usize>,
}

impl Machine<'_> {
    fn alive(&self, x: Term) -> bool {
        self.keep.contains(&x) || self.uses.get(&x).is_some_and(|&n| n > 0)
    }

    fn busy(&self) -> BTreeSet<Reg> {
        let held = self.held.iter().filter(|(&x, _)| self.alive(x));
        held.map(|(_, &r)| r).collect()
    }

    fn full(&self, x: Term, open: impl Fn(Reg) -> bool) -> Stop {
        let blocked = self
            .held
            .iter()
            .filter(|(&y, &r)| self.alive(y) && open(r) && !self.pins.contains(&r));
        let mut out = blocked.map(|(&y, _)| y).collect::<Vec<_>>();
        let stuck = |y: &Term| self.limits.fixed == Some(*y) || self.limits.spilled.contains(y);
        if out.iter().all(stuck) {
            out.push(x);
        }
        Stop::Full(out)
    }

    fn free(&mut self, x: Term) -> Result<Reg, Stop> {
        let busy = self.busy();
        let brief = self.limits.spilled.contains(&x);
        let open = |r: Reg| r < self.limits.file && (brief || !self.avoids(x, r));
        let cached = self.copies.values().copied().collect::<BTreeSet<_>>();
        let found = (0..self.limits.file)
            .filter(|r| open(*r) && !busy.contains(r) && !self.pins.contains(r))
            .min_by_key(|r| (cached.contains(r), *r));
        let r = found.ok_or_else(|| self.full(x, open))?;
        self.copies.retain(|_, c| *c != r);
        Ok(r)
    }

    fn slot(&self, x: Term) -> Result<Reg, Stop> {
        let busy = self.busy();
        let open = |r: &Reg| {
            let clear = lost(*r).is_none_or(|h| !busy.contains(&h));
            clear && !busy.contains(r) && !self.avoids(x, *r)
        };
        let order = self.limits.order(x).into_iter();
        let mut order = order.filter(|r| *r >= SLOT);
        order
            .find(open)
            .ok_or_else(|| "register pressure exceeds the available registers".into())
    }

    fn avoids(&self, x: Term, r: Reg) -> bool {
        self.avoid.get(&x).is_some_and(|a| a.contains(&r))
    }

    fn hold(&mut self, x: Term, r: Reg) {
        self.held.retain(|_, held| *held != r);
        self.held.insert(x, r);
    }

    fn stash(&mut self, x: Term, from: Reg) -> Result<Reg, Stop> {
        let to = self.slot(x)?;
        self.code.push(Insn::Stash(to, from));
        self.hold(x, to);
        self.copies.insert(x, from);
        Ok(to)
    }

    fn near(&self, x: Term) -> Option<Reg> {
        let copy = self.copies.get(&x);
        copy.or_else(|| self.held.get(&x)).copied()
    }

    fn grab(&mut self, x: Term) -> Result<Reg, Stop> {
        let r = self.near(x).ok_or("missing operand register")?;
        let r = if r < SLOT {
            r
        } else {
            let d = self.free(Term(usize::MAX))?;
            self.code.push(Insn::Recall(d, r));
            self.copies.insert(x, d);
            d
        };
        self.pins.insert(r);
        Ok(r)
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

    fn doublings(&self, x: Term) -> Option<u8> {
        self.number(x).and_then(super::exponent).filter(|&n| n > 0)
    }

    fn element(&self, index: Term, size: Size) -> Option<Term> {
        match self.node(index) {
            Node::Mul(a, n) if size != Size::Byte && self.number(n) == Some(size.bytes()) => {
                Some(a)
            }
            _ => None,
        }
    }

    fn immediate(&self, Fact(a, op, b): Fact) -> Option<(Term, Cmp, u16)> {
        let (a, op, n) = match (self.number(a), self.number(b)) {
            (None, Some(n)) => (a, op, n),
            (Some(n), None) => (b, op.reverse(), n),
            _ => return None,
        };
        let (op, n) = match op {
            Cmp::Gt => (Cmp::Ge, n.checked_add(1)?),
            Cmp::Le => (Cmp::Lt, n.checked_add(1)?),
            _ => (op, n),
        };
        (n < 4096).then_some((a, op, n as u16))
    }

    fn operands(&self, x: Term) -> Vec<Term> {
        match self.node(x) {
            Node::Num(_)
            | Node::Arg(_)
            | Node::Param(_)
            | Node::Answer(_)
            | Node::Memory
            | Node::After
            | Node::Link
            | Node::Spec(..)
            | Node::Decide(..) => Vec::new(),
            Node::Load(_, region, index, size) => {
                let base = self.ids[&Node::Arg(region.0)];
                vec![base, self.element(index, size).unwrap_or(index)]
            }
            Node::Store(_, region, index, value, size) => {
                let base = self.ids[&Node::Arg(region.0)];
                vec![base, self.element(index, size).unwrap_or(index), value]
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
                    Node::Num(n) if super::exponent(n).is_some() => vec![a],
                    Node::Pow2(b) => vec![a, b],
                    _ => vec![a, b],
                },
                Node::Add(a, b) if self.small(b).is_some() => vec![a],
                Node::Add(a, b) => vec![a, b],
                _ => vec![x],
            },
            Node::Add(a, b) | Node::Sub(a, b) if self.small(b).is_some() => vec![a],
            Node::Mul(a, b) if self.doublings(b).is_some() => vec![a],
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => vec![a, b],
        }
    }

    fn roots(&self, k: usize) -> Vec<Term> {
        match &self.blocks[k].end {
            End::Open => Vec::new(),
            End::Return(_, all) => {
                let link = self.ids.get(&Node::Link).copied();
                let carry = self.carry.iter().copied();
                all.iter().copied().chain(link).chain(carry).collect()
            }
            End::Branch(fact, _, _) => match self.immediate(*fact) {
                Some((a, ..)) => vec![a],
                None => vec![fact.0, fact.2],
            },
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
            .any(|b| b.fresh.is_some() || b.items.iter().any(|i| matches!(i, Item::Write(_))));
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
        callees: &[&Code],
    ) -> BTreeMap<Term, BTreeSet<Reg>> {
        let mut out = BTreeMap::<Term, BTreeSet<Reg>>::new();
        for &k in &self.order {
            let End::Call(index, args, _) = &self.blocks[k].end else {
                continue;
            };
            let code = callees[*index];
            let End::Call(_, _, to) = self.blocks[k].end else {
                continue;
            };
            for x in self.leaving(k, plans) {
                let own = out.entry(x).or_default();
                if let Some((_, back)) = returned(code, args, x) {
                    let far = |r: &Reg| (SLOT..HIGH).contains(r) && *r != back;
                    let taken = args.iter().enumerate().filter(|(_, &y)| y != x);
                    own.extend(taken.map(|(j, _)| input(j)).filter(far));
                    own.extend(code.touched.iter().copied().filter(far));
                    own.extend(0..self.blocks[to].params.len() as Reg);
                    continue;
                }
                own.extend(&code.touched);
                own.insert(30);
                let taken = args.iter().enumerate().filter(|(_, &y)| y != x);
                let taken = taken.map(|(j, _)| input(j));
                own.extend(taken.flat_map(|r| [Some(r), lost(r)]).flatten());
            }
        }
        for &x in &self.carry {
            let own = out.entry(x).or_default();
            own.extend(0..self.answers.max(1) as Reg);
        }
        out
    }

    fn cold(&self) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for &k in self.order.iter().rev() {
            if self.blocks[k].targets().iter().all(|to| out.contains(to)) {
                out.insert(k);
            }
        }
        out
    }

    fn landing(&self) -> BTreeSet<usize> {
        let ends = self.blocks.iter().map(|b| &b.end);
        ends.filter_map(|end| match end {
            End::Call(_, _, to) => Some(*to),
            _ => None,
        })
        .collect()
    }

    fn placement(&self) -> Vec<usize> {
        let cold = self.cold();
        let spots = self.order.iter().enumerate().map(|(i, &k)| (k, i));
        let spots = spots.collect::<BTreeMap<_, _>>();
        let mut placed = Vec::new();
        let mut seen = BTreeSet::new();
        let mut pending = Vec::<(bool, bool, usize, usize)>::new();
        let mut at = self.order.first().copied();
        while let Some(k) = at {
            placed.push(k);
            seen.insert(k);
            let block = &self.blocks[k];
            let rare = |to: usize| match block.end {
                End::Branch(Fact(_, op, _), yes, no) => {
                    op == Cmp::Eq && to == yes || op == Cmp::Ne && to == no
                }
                _ => false,
            };
            let mut ahead = block
                .targets()
                .into_iter()
                .filter(|to| !seen.contains(to))
                .map(|to| {
                    let leaves = self.blocks[to].loops.len() < block.loops.len();
                    (cold.contains(&to), leaves || rare(to), spots[&to], to)
                })
                .collect::<Vec<_>>();
            ahead.sort_unstable();
            let follow = ahead.first().copied();
            pending.extend(ahead);
            pending.retain(|p| !seen.contains(&p.3));
            let wait = pending.iter().min().copied();
            at = match follow {
                Some(f) if !f.0 || cold.contains(&k) || matches!(block.end, End::Call(..)) => {
                    Some(f.3)
                }
                _ => wait.map(|w| w.3),
            };
        }
        let landing = self.landing();
        for k in placed.clone() {
            let End::Jump(to, args) = &self.blocks[k].end else {
                continue;
            };
            if landing.contains(&k) || landing.contains(to) {
                continue;
            }
            let plain = args.iter().all(|&x| self.number(x).is_none());
            let spot = |k: usize| placed.iter().position(|&x| x == k);
            let (Some(from), Some(at)) = (spot(k), spot(*to)) else {
                continue;
            };
            if plain && from > at && !self.blocks[k].loops.contains(to) && at > 0 {
                let hollow = |item: &Item| !matches!(item, Item::Write(_));
                if self.blocks[k].items.iter().all(hollow) {
                    placed.remove(from);
                    placed.insert(at, k);
                }
            }
        }
        placed
    }

    pub(super) fn emit(&mut self, callees: &[&Code], private: bool) -> Result<Code, String> {
        for region in (0..crate::model::INPUTS).map(crate::model::Region) {
            self.term(Node::Arg(region.0));
        }
        let linked = self.blocks.iter().any(|b| matches!(b.end, End::Call(..)));
        if linked {
            self.term(Node::Link);
        }
        self.carry.clear();
        if private && linked {
            self.carry = self.carried(callees);
        }
        match self.allocate(callees, private) {
            Err(_) if !self.carry.is_empty() => {
                self.carry.clear();
                self.allocate(callees, private)
            }
            found => found,
        }
    }

    fn carried(&self, callees: &[&Code]) -> BTreeSet<Term> {
        let plans = self.plans();
        let mut out = BTreeSet::new();
        for &k in &self.order {
            let End::Call(index, args, _) = &self.blocks[k].end else {
                continue;
            };
            let past = self.leaving(k, &plans);
            let kept = |x: &Term| past.contains(x) || returned(callees[*index], args, *x).is_some();
            let own = |x: &Term| matches!(self.node(*x), Node::Arg(_));
            out.extend(
                past.iter()
                    .chain(args)
                    .copied()
                    .filter(|x| own(x) && kept(x)),
            );
        }
        out
    }

    fn allocate(&mut self, callees: &[&Code], private: bool) -> Result<Code, String> {
        let plans = self.plans();
        let avoid = self.hazards(&plans, callees);
        let mut prefer = BTreeMap::<Term, BTreeSet<Reg>>::new();
        let mut reuse = BTreeMap::<Term, BTreeSet<Reg>>::new();
        for &k in &self.order {
            if let End::Call(index, args, _) = &self.blocks[k].end {
                for &x in args {
                    let found = returned(callees[*index], args, x);
                    if let Some((_, back)) = found {
                        prefer.entry(x).or_default().insert(back);
                        let high = callees[*index].touched.range(HIGH..);
                        reuse.entry(x).or_default().extend(high);
                    }
                }
            }
        }
        let costs = self.costs(&plans, private);
        let mut spilled = BTreeSet::new();
        loop {
            let limits = Limits {
                file: if private { 15 } else { 16 },
                spilled: &spilled,
                fixed: self.ids.get(&Node::Link).copied().filter(|_| !private),
                prefer: &prefer,
                reuse: &reuse,
            };
            let found = match self.assign(callees, &plans, &avoid, &limits) {
                Ok(code) => return Ok(code),
                Err(Stop::Other(text)) => return Err(text),
                Err(Stop::Full(found)) => found,
            };
            let victim = found
                .into_iter()
                .filter(|x| !spilled.contains(x) && costs.contains_key(x))
                .min_by(|x, y| costs[x].total_cmp(&costs[y]).then(x.cmp(y)));
            let victim = victim.ok_or("register pressure exceeds the available registers")?;
            spilled.insert(victim);
        }
    }

    fn costs(&self, plans: &BTreeMap<usize, Plan>, private: bool) -> BTreeMap<Term, f64> {
        let mut uses = BTreeMap::<Term, f64>::new();
        let mut spans = BTreeMap::<Term, f64>::new();
        for (&k, plan) in plans {
            let weight = 8f64.powi(self.blocks[k].loops.len() as i32);
            let made = plan.computed.iter().copied();
            let read = plan.computed.iter().flat_map(|&x| self.operands(x));
            for x in made.chain(read).chain(self.roots(k)) {
                *uses.entry(x).or_default() += weight;
            }
            for &x in &plan.live {
                *spans.entry(x).or_default() += weight;
                uses.entry(x).or_default();
            }
        }
        uses.into_iter()
            .filter(|&(x, _)| self.number(x).is_none() && (private || self.node(x) != Node::Link))
            .map(|(x, n)| (x, (n + 1.0) / (1.0 + spans.get(&x).copied().unwrap_or(0.0))))
            .collect()
    }

    fn assign(
        &self,
        callees: &[&Code],
        plans: &BTreeMap<usize, Plan>,
        avoid: &BTreeMap<Term, BTreeSet<Reg>>,
        limits: &Limits,
    ) -> Result<Code, Stop> {
        let linked = self.ids.contains_key(&Node::Link);
        let landing = self.landing();
        let mut ends = BTreeMap::<usize, BTreeMap<Term, Reg>>::new();
        let mut homes = BTreeMap::<usize, Reg>::new();
        let mut segments = BTreeMap::new();
        let placed = self.placement();
        let spots = placed.iter().enumerate().map(|(i, &k)| (k, i));
        let spots = spots.collect::<BTreeMap<_, _>>();
        let mut left = BTreeMap::<usize, Reg>::new();
        for &k in &self.order {
            let mut entry = BTreeMap::new();
            let mut back = BTreeMap::new();
            let mut restore = Vec::new();
            let above = self.blocks[k].above.map(|j| &self.blocks[j].end);
            for &x in &plans[&k].live {
                let reg = match self.node(x) {
                    Node::Param(p) if self.blocks[k].params.contains(&p) => homes.get(&p),
                    Node::Arg(slot) if self.blocks[k].above.is_none() => {
                        entry.insert(x, input(slot));
                        continue;
                    }
                    Node::Link if self.blocks[k].above.is_none() => {
                        entry.insert(x, 30);
                        continue;
                    }
                    _ => self.blocks[k].above.and_then(|j| ends[&j].get(&x)),
                };
                let reg = *reg.ok_or("missing register for a live value")?;
                let mut at = reg;
                if let Some(End::Call(index, args, to)) = above {
                    let code = callees[*index];
                    let own = *to == k && !intact(code, args, x, reg);
                    let own = own && args.contains(&x);
                    if let Some((j, r)) = returned(code, args, x).filter(|_| own) {
                        back.insert(x, (j, r));
                        at = r;
                        if r != reg {
                            restore.push((x, reg, r));
                        }
                    }
                }
                entry.insert(x, at);
            }
            let mut m = Machine {
                held: entry.clone(),
                uses: BTreeMap::new(),
                limits,
                copies: BTreeMap::new(),
                pins: BTreeSet::new(),
                keep: self.leaving(k, plans),
                avoid: avoid.clone(),
                code: Vec::new(),
                wraps: BTreeSet::new(),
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
            if !restore.is_empty() {
                let mut taken = entry.values().copied().collect::<BTreeSet<_>>();
                taken.extend(restore.iter().map(|r| r.1));
                let pending = restore.iter().map(|r| (r.1, r.2)).collect();
                for &(x, to, _) in &restore {
                    m.held.remove(&x);
                    homed.insert(x, to);
                }
                m.held.extend(restore.iter().map(|r| (r.0, r.1)));
                shuffle(&mut m, pending, Vec::new(), &taken)?;
            }
            let first = self.blocks[k].above.is_none();
            if first || landing.contains(&k) {
                for (&x, r) in &mut homed {
                    if *r < SLOT && limits.spilled.contains(&x) {
                        *r = m.stash(x, *r)?;
                    }
                }
                for (&x, r) in &mut homed {
                    if *r >= SLOT && m.avoids(x, *r) {
                        let d = m.free(Term(usize::MAX))?;
                        m.code.push(Insn::Recall(d, *r));
                        *r = m.stash(x, d)?;
                    }
                }
                for (&x, r) in &mut homed {
                    if *r < SLOT && m.avoids(x, *r) {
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
            let near = Near {
                next: placed.get(spots[&k] + 1).copied(),
                spots: &spots,
            };
            if matches!(self.blocks[k].end, End::Return(..)) {
                for &x in &self.carry {
                    let Node::Arg(j) = self.node(x) else {
                        return Err("unexpected carried value".into());
                    };
                    let r = *m.held.get(&x).ok_or("missing carried value")?;
                    if left.insert(j, r).is_some_and(|old| old != r) {
                        return Err("a carried value moved".into());
                    }
                }
            }
            let jumped = self.leave(&mut m, k, &near, plans, &mut homes)?;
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
                    jumped,
                    wraps: m.wraps,
                    back,
                },
            );
        }
        for (i, k) in placed.iter().enumerate().rev() {
            let Some(&Insn::Jump(to)) = segments[k].code.last() else {
                continue;
            };
            let near = placed[i + 1..].iter().position(|&x| x == to as usize);
            let empty = |k: &usize| segments[k].code.is_empty();
            if near.is_some_and(|n| placed[i + 1..=i + n].iter().all(empty))
                && matches!(self.blocks[*k].end, End::Jump(..))
            {
                segments.get_mut(k).unwrap().code.pop();
            }
        }
        let mut size = 0;
        for k in &placed {
            let segment = segments.get_mut(k).unwrap();
            segment.offset = size;
            size += 4 * segment.code.len();
        }
        if size > CODE {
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
                    let to = match to {
                        SKIP => at + 8,
                        to => starts[&(to as usize)],
                    };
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
        let results = self.order.iter().map(|&k| match &self.blocks[k].end {
            End::Return(_, all) => all.len() as Reg,
            _ => 1,
        });
        let mut touched = (0..results.max().unwrap_or(1)).collect::<BTreeSet<_>>();
        for segment in segments.values() {
            let written = segment.code.iter().filter_map(|op| op.written());
            touched.extend(written.flat_map(|r| [Some(r), lost(r)]).flatten());
        }
        for block in &self.blocks {
            if let End::Call(index, ..) = block.end {
                touched.extend(&callees[index].touched);
            }
        }
        touched.retain(|&r| !(16..SLOT).contains(&r));
        Ok(Code {
            placed,
            segments,
            size,
            base: 0,
            linked,
            touched,
            kept: Vec::new(),
            left,
        })
    }

    fn compute(&self, m: &mut Machine, x: Term) -> Result<(), Stop> {
        if m.held.contains_key(&x) {
            return Ok(());
        }
        let operands = self.operands(x);
        let regs = operands
            .iter()
            .map(|&y| m.grab(y))
            .collect::<Result<Vec<_>, _>>()?;
        m.pins.clear();
        for &y in &operands {
            m.used(y);
        }
        if let Node::Store(_, _, index, _, size) = self.node(x) {
            m.code.push(match self.element(index, size) {
                Some(_) => Insn::Place(regs[2], regs[0], regs[1], size),
                None => Insn::Store(regs[2], regs[0], regs[1], size),
            });
            return Ok(());
        }
        let d = m.free(x)?;
        match self.node(x) {
            Node::Num(n) => load_constant(&mut m.code, d, n),
            Node::Load(_, _, index, size) => m.code.push(match self.element(index, size) {
                Some(_) => Insn::Fetch(d, regs[0], regs[1], size),
                None => Insn::Load(d, regs[0], regs[1], size),
            }),
            Node::Add(_, b) => m.code.push(match self.small(b) {
                Some(n) => Insn::Addi(d, regs[0], n),
                None => Insn::Add(d, regs[0], regs[1]),
            }),
            Node::Sub(_, b) => m.code.push(match self.small(b) {
                Some(n) => Insn::Subi(d, regs[0], n),
                None => Insn::Sub(d, regs[0], regs[1]),
            }),
            Node::Mul(_, b) => m.code.push(match self.doublings(b) {
                Some(n) => Insn::Field(d, regs[0], 64 - n, 63 - n),
                None => Insn::Mul(d, regs[0], regs[1]),
            }),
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
                let op = match self.node(x) {
                    Node::Mul(_, b) => match self.node(b) {
                        Node::Num(n) if super::exponent(n).is_some() => {
                            let n = n.trailing_zeros() as u8;
                            Insn::Field(d, regs[0], 64 - n, 63 - n)
                        }
                        Node::Pow2(_) => Insn::Lslv(d, regs[0], regs[1]),
                        _ => Insn::Mul(d, regs[0], regs[1]),
                    },
                    Node::Add(_, b) => match self.small(b) {
                        Some(n) => Insn::Addi(d, regs[0], n),
                        None => Insn::Add(d, regs[0], regs[1]),
                    },
                    _ => return Err("unsupported wrapping operation".into()),
                };
                m.wraps.insert(m.code.len());
                m.code.push(op);
            }
            Node::Pow2(_) => return Err("a power has no direct machine code".into()),
            Node::Arg(_) | Node::Param(_) => return Err("missing register for an input".into()),
            Node::Store(..) | Node::Memory | Node::After | Node::Link => {
                return Err("memory has no register".into())
            }
            Node::Answer(_) | Node::Spec(..) | Node::Decide(..) => {
                return Err("a specification function has no machine code".into())
            }
        }
        m.hold(x, d);
        if m.limits.spilled.contains(&x) {
            m.stash(x, d)?;
        }
        Ok(())
    }

    fn leave(
        &self,
        m: &mut Machine,
        k: usize,
        near: &Near,
        plans: &BTreeMap<usize, Plan>,
        homes: &mut BTreeMap<usize, Reg>,
    ) -> Result<Option<usize>, Stop> {
        let next = near.next;
        match &self.blocks[k].end {
            End::Open => return Err("missing return on this path".into()),
            End::Call(index, args, to) => {
                let kept = m.keep.iter().filter_map(|x| m.held.get(x).copied());
                let mut taken = kept.collect::<BTreeSet<_>>();
                let mut pending = Vec::new();
                let mut constants = Vec::new();
                for (j, &x) in args.iter().enumerate() {
                    let j = input(j);
                    taken.insert(j);
                    match self.number(x) {
                        Some(n) => constants.push((j, n)),
                        None => {
                            let r = m.near(x).ok_or("missing operand register")?;
                            if r != j {
                                pending.push((j, r));
                            }
                        }
                    }
                }
                shuffle(m, pending, constants, &taken)?;
                let params = self.blocks[*to].params.iter();
                homes.extend(params.enumerate().map(|(j, &p)| (p, j as Reg)));
                m.code.push(Insn::Call(*index as u32));
                if Some(*to) != next {
                    return Err("a call must continue in the next block".into());
                }
            }
            End::Return(_, all) => {
                if let Some(link) = self.ids.get(&Node::Link) {
                    let r = m.near(*link).ok_or("missing return address")?;
                    if r != 30 {
                        m.code.push(transfer(30, r));
                    }
                }
                let carried = self.carry.iter().filter_map(|x| m.held.get(x).copied());
                let taken = (0..all.len() as Reg).chain(carried).collect();
                let mut pending = Vec::new();
                let mut constants = Vec::new();
                for (j, &x) in all.iter().enumerate() {
                    let j = j as Reg;
                    match self.number(x) {
                        Some(n) => constants.push((j, n)),
                        None => {
                            let r = m.near(x).ok_or("missing operand register")?;
                            if r != j {
                                pending.push((j, r));
                            }
                        }
                    }
                }
                shuffle(m, pending, constants, &taken)?;
                m.code.push(Insn::Ret);
            }
            End::Branch(Fact(a, op, b), yes, no) => {
                let forward = |to: usize| near.spots[&to] > near.spots[&k];
                let (yes, no) = (*yes, *no);
                let flip = match next {
                    Some(n) if n == yes && forward(no) => true,
                    Some(n) if n == no && forward(yes) => false,
                    _ => !forward(yes) && forward(no),
                };
                let (yes, no, op) = match flip {
                    true => (no, yes, op.invert()),
                    false => (yes, no, *op),
                };
                let direct = forward(yes);
                let to = if direct { yes as u32 } else { SKIP };
                let (compare, op) = match self.immediate(Fact(*a, op, *b)) {
                    Some((x, op, n)) => (Insn::Cmpi(m.grab(x)?, n), op),
                    None => {
                        let (ra, rb) = (m.grab(*a)?, m.grab(*b)?);
                        match op {
                            Cmp::Gt => (Insn::Cmp(rb, ra), Cmp::Lt),
                            Cmp::Le => (Insn::Cmp(rb, ra), Cmp::Ge),
                            op => (Insn::Cmp(ra, rb), op),
                        }
                    }
                };
                let jump = match op {
                    Cmp::Lt => Insn::Blo(to),
                    Cmp::Ge => Insn::Bhs(to),
                    Cmp::Eq => Insn::Beq(to),
                    _ => Insn::Bne(to),
                };
                m.code.extend([compare, jump]);
                if Some(no) != next || !direct {
                    m.code.push(Insn::Jump(no as u32));
                }
                if !direct {
                    m.code.push(Insn::Jump(yes as u32));
                }
                return Ok(Some(yes));
            }
            End::Jump(to, args) => {
                self.moves(m, *to, args, plans, homes)?;
                if Some(*to) != next {
                    m.code.push(Insn::Jump(*to as u32));
                }
            }
        }
        Ok(None)
    }

    fn moves(
        &self,
        m: &mut Machine,
        to: usize,
        args: &[Term],
        plans: &BTreeMap<usize, Plan>,
        homes: &mut BTreeMap<usize, Reg>,
    ) -> Result<(), Stop> {
        let target = &self.blocks[to];
        let wanted = |p: usize| {
            self.ids
                .get(&Node::Param(p))
                .is_some_and(|x| plans[&to].live.contains(x))
        };
        let clash = |taken: &BTreeSet<Reg>, homes: &BTreeMap<usize, Reg>, r: Reg| match r {
            HIGH.. => {
                let mut own = target.params.iter().filter_map(|p| homes.get(p));
                own.any(|&h| lost(h) == Some(r))
            }
            _ => lost(r).is_some_and(|h| taken.contains(&h)),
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
            let slot = m.limits.spilled.contains(&own);
            let held = if slot {
                m.held.get(x).copied()
            } else {
                m.near(*x)
            };
            let mine =
                held.filter(|&r| slot == (r >= SLOT) && !taken.contains(&r) && !m.avoids(own, r));
            let mine = mine.filter(|&r| !slot || !clash(&taken, homes, r));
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
            let open = |r: &Reg| !taken.contains(r) && !m.avoids(own, *r);
            let order = |r: &Reg| (busy.contains(r), *r);
            let r = match m.limits.spilled.contains(&own) {
                true => {
                    let order = m.limits.order(own).into_iter().enumerate();
                    order
                        .filter(|(_, r)| open(r) && !clash(&taken, homes, *r))
                        .min_by_key(|(i, r)| (busy.contains(r), *i))
                        .map(|(_, r)| r)
                }
                false => (0..m.limits.file).filter(open).min_by_key(order),
            };
            let r = r.ok_or_else(|| {
                let kept = m.keep.iter().filter(|x| m.held[x] < SLOT).copied();
                let params = target.params.iter().filter(|p| homes.contains_key(p));
                let homed = params.map(|p| self.ids[&Node::Param(*p)]);
                Stop::Full(kept.chain(homed).chain([own]).collect())
            })?;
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
                    let r = m.near(x).ok_or("missing operand register")?;
                    if r != homes[&p] {
                        pending.push((homes[&p], r));
                    }
                }
            }
        }
        shuffle(m, pending, constants, &taken)
    }
}

fn transfer(d: Reg, s: Reg) -> Insn {
    match (d >= SLOT, s >= SLOT) {
        (false, false) => Insn::Mov(d, s),
        (true, _) => Insn::Stash(d, s),
        (false, true) => Insn::Recall(d, s),
    }
}

fn shuffle(
    m: &mut Machine,
    mut pending: Vec<(Reg, Reg)>,
    constants: Vec<(Reg, u64)>,
    taken: &BTreeSet<Reg>,
) -> Result<(), Stop> {
    let file = m.limits.file;
    let full = |m: &Machine| {
        let kept = m.keep.iter().copied();
        Stop::Full(
            kept.filter(|x| m.held.get(x).is_some_and(|&r| r < SLOT))
                .collect(),
        )
    };
    let spare = |pending: &[(Reg, Reg)]| {
        let used = |r: Reg| pending.iter().any(|&(d, s)| d == r || s == r);
        (0..file).find(|&r| !taken.contains(&r) && !used(r))
    };
    while !pending.is_empty() {
        let ready = pending
            .iter()
            .position(|&(d, _)| !pending.iter().any(|&(_, s)| s == d || Some(s) == lost(d)));
        if let Some(i) = ready {
            let (d, s) = pending.swap_remove(i);
            if d >= SLOT && s >= SLOT {
                let by = spare(&pending).ok_or_else(|| full(m))?;
                m.code.extend([Insn::Recall(by, s), Insn::Stash(d, by)]);
            } else {
                m.code.push(transfer(d, s));
            }
        } else {
            let from = pending[0].1;
            let by = spare(&pending).ok_or_else(|| full(m))?;
            m.code.push(transfer(by, from));
            for (_, s) in &mut pending {
                if *s == from {
                    *s = by;
                }
            }
        }
    }
    let (far, direct): (Vec<_>, Vec<_>) = constants.into_iter().partition(|c| c.0 >= SLOT);
    for (d, n) in far {
        let by = spare(&[]).ok_or_else(|| full(m))?;
        load_constant(&mut m.code, by, n);
        m.code.push(Insn::Stash(d, by));
    }
    for (d, n) in direct {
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
    if size > CODE {
        return Err("too many machine instructions".into());
    }
    let codes = parts.iter().flat_map(|p| p.code.segments.values());
    let high = |op: &Insn| matches!(op, Insn::Stash(HIGH.., _));
    if !codes.flat_map(|s| &s.code).any(high) {
        for part in parts.iter_mut() {
            part.code.touched.retain(|&r| r < HIGH);
        }
    }
    let mut wanted = (0..16).collect::<BTreeSet<_>>();
    for part in parts.iter_mut().rev() {
        let kept = wanted.difference(&part.code.touched);
        part.code.kept = kept.copied().collect();
        let used = part.code.touched.iter();
        wanted.extend(used.filter(|&&r| r >= SLOT));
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
