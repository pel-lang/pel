use super::facts::Licence;
use super::{Block, Claim, End, Fact, Flow, Item, Node, Term};
use crate::model::{Cmp, Reason, Region, Size};
use std::collections::BTreeMap;

pub(super) const LANES: u64 = 16;
pub(super) const COMMON: usize = 64;
const CONSTANTS: usize = 4;

const SPREAD: u64 = u64::MAX / 255;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Class {
    pub tests: Vec<(Cmp, u8)>,
    pub keyed: bool,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    pub byte: Term,
    pub wide: Term,
}

type Tests = Vec<(Cmp, u8)>;

pub(super) fn limit((op, n): (Cmp, u8)) -> u8 {
    match op {
        Cmp::Ge => n - 1,
        Cmp::Le => n + 1,
        _ => n,
    }
}

impl Class {
    fn accepts(&self, c: u8) -> bool {
        let test = |&(op, n): &(Cmp, u8)| op.test(u64::from(c), u64::from(n));
        self.tests.iter().all(test)
    }

    fn width(&self) -> usize {
        (0..=255).filter(|&c| self.accepts(c)).count()
    }

    pub fn name(&self) -> String {
        let mut out = "clean".to_string();
        if self.keyed {
            out += "_key";
        }
        for (op, n) in &self.tests {
            let op = match op {
                Cmp::Ne => "ne",
                Cmp::Ge => "ge",
                _ => "le",
            };
            out += &format!("_{op}{n}");
        }
        out
    }

    pub fn applied(&self, key: Option<&str>) -> String {
        match key {
            Some(key) => format!("{} {key}", self.name()),
            None => self.name(),
        }
    }

    pub fn constants(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for &test in &self.tests {
            let n = limit(test);
            if !out.contains(&n) {
                out.push(n);
            }
        }
        out
    }
}

struct Found {
    header: usize,
    last: usize,
    index: usize,
    memory: Term,
    region: Region,
    class: Class,
    key: Option<Term>,
    passed: Vec<Fact>,
}

#[derive(Clone, Debug)]
pub(super) struct Glide {
    pub header: usize,
    pub last: usize,
    pub index: usize,
    pub memory: Term,
    pub region: Region,
    pub high: Term,
    pub class: usize,
    pub key: Option<Key>,
    pub found: Term,
    pub slip: usize,
    pub clean: usize,
}

pub(super) struct Route {
    pub at: usize,
    pub facts: Vec<Fact>,
}

impl Flow {
    fn tested(&self, fact: Fact, index: Term) -> Option<(Term, Region, Tests)> {
        let (x, op, n) = match (self.number(fact.0), self.number(fact.2)) {
            (None, Some(n)) => (fact.0, fact.1, n),
            (Some(n), None) => (fact.2, fact.1.reverse(), n),
            _ => return None,
        };
        let Node::Load(memory, region, at, Size::Byte) = self.node(x) else {
            return None;
        };
        if at != index {
            return None;
        }
        let byte = |n: u64| u8::try_from(n).ok();
        let tests = match op {
            Cmp::Ge if n == 0 => Vec::new(),
            Cmp::Lt if n == 256 => Vec::new(),
            Cmp::Le if n == 255 => Vec::new(),
            Cmp::Ne | Cmp::Ge => vec![(op, byte(n)?)],
            Cmp::Gt => vec![(Cmp::Ge, byte(n + 1)?)],
            Cmp::Lt => vec![(Cmp::Le, byte(n.checked_sub(1)?)?)],
            Cmp::Le => vec![(Cmp::Le, byte(n)?)],
            Cmp::Eq if n == 0 || n >= 255 => return None,
            Cmp::Eq => vec![(Cmp::Ge, byte(n)?), (Cmp::Le, byte(n)?)],
        };
        Some((memory, region, tests))
    }

    fn fixed(&self, header: usize, x: Term) -> bool {
        let inside = self.blocks.iter().filter(|b| b.loops.contains(&header));
        match self.node(x) {
            Node::Arg(_) => true,
            Node::Param(p) => !inside.flat_map(|b| &b.params).any(|&q| q == p),
            _ => false,
        }
    }

    pub(super) fn lasting(&self, header: usize, x: Term) -> bool {
        let inside = self.blocks.iter().filter(|b| b.loops.contains(&header));
        let mut moved = inside.flat_map(|b| b.params.iter().chain(&b.fresh));
        !moved.any(|p| self.free[x.0].contains(p))
    }

    pub(super) fn known_at(&self, header: usize) -> Vec<Fact> {
        let mut known = self.globals.clone();
        known.extend(self.facts_before(header));
        known
    }

    fn keyed(&self, header: usize, fact: Fact, index: Term) -> Option<(Term, Region, Term)> {
        let Fact(a, Cmp::Ne, b) = fact else {
            return None;
        };
        let own = |x: Term| match self.node(x) {
            Node::Load(memory, region, at, Size::Byte) if at == index => Some((memory, region)),
            _ => None,
        };
        let ((memory, region), key) = match (own(a), own(b)) {
            (Some(load), None) => (load, b),
            (None, Some(load)) => (load, a),
            _ => return None,
        };
        let known = self.number(key).is_some();
        (!known && self.lasting(header, key)).then_some((memory, region, key))
    }

    fn glide(&mut self, header: usize, route: &Route) -> Option<Found> {
        let End::Jump(_, args) = self.blocks[route.at].end.clone() else {
            return None;
        };
        let params = self.blocks[header].params.clone();
        let one = self.constant(1);
        let mut moved = None;
        for (i, (&p, &x)) in params.iter().zip(&args).enumerate() {
            let own = self.term(Node::Param(p));
            if x == own {
                continue;
            }
            if moved.is_some() || x != self.term(Node::Add(own, one)) {
                return None;
            }
            moved = Some((i, own));
        }
        let (index, own) = moved?;
        let mut found = None;
        let mut bound = None;
        let mut class = Vec::new();
        let mut key = None;
        let mut passed = Vec::new();
        for &fact in &route.facts {
            if let Some((memory, region, byte)) = self.keyed(header, fact, own) {
                let other = found.is_some_and(|f| f != (memory, region));
                if other || key.is_some_and(|k| k != byte) {
                    return None;
                }
                found = Some((memory, region));
                key = Some(byte);
                passed.push(fact);
                continue;
            }
            if let Some((memory, region, tests)) = self.tested(fact, own) {
                if found.is_some_and(|f| f != (memory, region)) {
                    return None;
                }
                found = Some((memory, region));
                class.extend(tests);
                passed.push(fact);
                continue;
            }
            let high = match fact {
                Fact(a, Cmp::Lt, b) if a == own => b,
                Fact(a, Cmp::Gt, b) if b == own => a,
                _ => return None,
            };
            if bound.is_some_and(|b| b != high) {
                return None;
            }
            bound = Some(high);
        }
        let (memory, region) = found?;
        let length = self.length(region);
        let (high, low) = self.blocks[header].rank?;
        let ranked = low == own && bound == Some(high) && self.lasting(header, high);
        let known = self.known_at(header);
        let ranked = ranked && self.grants(Licence::Readable, &known, Fact(high, Cmp::Le, length));
        let class = Class {
            tests: class,
            keyed: key.is_some(),
        };
        let fits = class.constants().len() <= CONSTANTS;
        let mut rounds = self.blocks[header].entries.iter();
        let inside = |k: &usize| self.blocks[*k].loops.contains(&header);
        let alone = rounds.all(|k| *k == route.at || !inside(k));
        let fits = fits && (alone || key.is_none());
        (ranked && fits && class.width() >= COMMON).then_some(Found {
            header,
            last: route.at,
            index,
            memory,
            region,
            class,
            key,
            passed,
        })
    }

    pub(super) fn routes(&self, header: usize) -> Vec<Route> {
        self.loop_paths(header, false)
    }

    pub(super) fn loop_paths(&self, header: usize, writes: bool) -> Vec<Route> {
        let mut out = Vec::new();
        let mut open = vec![Route {
            at: header,
            facts: Vec::new(),
        }];
        while let Some(route) = open.pop() {
            let block = &self.blocks[route.at];
            let quiet = block
                .items
                .iter()
                .all(|i| !matches!(i, Item::Lane(_)) && (writes || !matches!(i, Item::Write(_))));
            if !quiet || block.loops.last() != Some(&header) || out.len() > 64 {
                continue;
            }
            match &block.end {
                End::Jump(to, _) if *to == header => out.push(route),
                End::Branch(fact, yes, no) => {
                    for (to, fact) in [(*no, fact.invert()), (*yes, *fact)] {
                        let single = self.blocks[to].entries.len() == 1;
                        if single && self.blocks[to].params.is_empty() {
                            let mut facts = route.facts.clone();
                            facts.push(fact);
                            open.push(Route { at: to, facts });
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    fn best_glide(&mut self, header: usize, held: bool) -> Option<Found> {
        let routes = self.routes(header);
        let mut glides = Vec::new();
        for route in &routes {
            glides.extend(self.glide(header, route));
        }
        let kept = |g: &Found| !held || g.key.is_none_or(|key| self.fixed(header, key));
        let glides = glides.into_iter().filter(kept);
        glides.max_by_key(|g| g.class.width())
    }

    pub(super) fn remember_passed(&mut self, header: usize) {
        if let Some(glide) = self.best_glide(header, false) {
            self.remember(&glide);
        }
    }

    pub(super) fn accelerate(&mut self) -> bool {
        let mut found = Vec::new();
        for &k in &self.order.clone() {
            let block = &self.blocks[k];
            if block.rank.is_none() || block.fresh.is_some() || !block.cases.is_empty() {
                continue;
            }
            found.extend(self.best_glide(k, true));
        }
        let mut used = std::collections::BTreeSet::new();
        let mut any = false;
        for glide in &found {
            let mut all = used.clone();
            all.extend(glide.class.constants().into_iter().filter(|&n| n > 0));
            if all.len() <= CONSTANTS {
                used = all;
                any = true;
                self.remember(glide);
                self.widen(glide);
            }
        }
        any
    }

    pub(super) fn fork(&mut self, above: Option<usize>, via: Option<Fact>, like: usize) -> usize {
        let block = Block {
            above,
            via,
            loops: self.blocks[like].loops.clone(),
            memory: self.blocks[like].memory,
            left: self.blocks[like].memory,
            ..Block::default()
        };
        self.blocks.push(block);
        self.blocks.len() - 1
    }

    pub(super) fn establish_invariants(&mut self, from: usize, to: usize, args: &[Term]) {
        let map = self.blocks[to].params.iter().copied();
        let memory = self.blocks[to].fresh.zip(self.blocks[from].left);
        let map = map.zip(args.iter().copied()).chain(memory).collect();
        for (line, claim) in self.blocks[to].stated.clone() {
            let claim = self.replace_claim(&claim, &map);
            let need = Item::Need(line, Reason::Invariant, claim);
            self.blocks[from].items.push(need);
        }
    }

    pub(super) fn settle(&mut self, from: usize, to: usize, args: Vec<Term>) {
        self.establish_invariants(from, to, &args);
        self.blocks[to].entries.push(from);
        self.blocks[from].end = End::Jump(to, args);
    }

    fn sought(&self, h: usize, fact: Fact, own: Term) -> bool {
        let Some((of, op, by)) = [(fact.0, fact.1, fact.2), (fact.2, fact.1.reverse(), fact.0)]
            .into_iter()
            .find(|f| matches!(self.node(f.0), Node::Load(_, _, at, _) if at == own))
        else {
            return false;
        };
        let asks = |claim: &Claim| {
            let ranges = |x: Term| match claim.bound {
                Some((j, ..)) => self.node(x) == Node::Param(j),
                None => {
                    let below = |g: &Fact| g.0 == x && g.1 == Cmp::Lt;
                    x != own && claim.guards.iter().any(below)
                }
            };
            let Fact(a, sign, b) = claim.goal;
            [(a, sign, b), (b, sign.reverse(), a)].iter().any(|f| {
                let loads = match (self.node(f.0), self.node(of)) {
                    (Node::Load(_, r, at, Size::Byte), Node::Load(_, here, ..)) => {
                        r == here && ranges(at)
                    }
                    _ => false,
                };
                loads && f.1 == op && f.2 == by
            })
        };
        let known = self.blocks[h].stated.iter().any(|(_, claim)| asks(claim));
        let items = self.blocks.iter().flat_map(|b| &b.items);
        let mut needs = items.filter_map(|item| match item {
            Item::Need(_, _, claim) => Some(claim),
            _ => None,
        });
        !known && (needs.any(asks) || self.ensures.iter().chain(&self.asked).any(asks))
    }

    fn remember(&mut self, glide: &Found) {
        let h = glide.header;
        let entries = self.blocks[h].entries.clone();
        let inside = |k: &&usize| self.blocks[**k].loops.contains(&h);
        let outer = entries.iter().find(|k| !inside(k)).copied();
        let (Some(outer), [_, _]) = (outer, &entries[..]) else {
            return;
        };
        if !entries.contains(&glide.last) {
            return;
        }
        let params = self.blocks[h].params.clone();
        let own = params[glide.index];
        let still = |x: Term| !self.free[x.0].iter().any(|p| params.contains(p));
        let End::Jump(_, args) = &self.blocks[outer].end else {
            return;
        };
        let low = args[glide.index];
        if !still(glide.memory) || !still(low) {
            return;
        }
        let at = self.term(Node::Param(own));
        for &fact in &glide.passed {
            if !self.sought(h, fact, at) {
                continue;
            }
            let j = self.params;
            self.params += 1;
            let x = self.term(Node::Param(j));
            let claim = Claim {
                bound: Some((j, low, at)),
                guards: Vec::new(),
                goal: self.replace_fact(fact, &BTreeMap::from([(own, x)])),
            };
            for &from in &entries {
                let End::Jump(_, args) = &self.blocks[from].end else {
                    unreachable!("a loop is entered by a jump");
                };
                let map = params.iter().copied().zip(args.iter().copied()).collect();
                let need = self.replace_claim(&claim, &map);
                let need = Item::Need(1, Reason::Invariant, need);
                self.blocks[from].items.push(need);
            }
            self.blocks[h].stated.push((1, claim));
        }
    }

    fn widen(&mut self, glide: &Found) {
        let h = glide.header;
        let params = self.blocks[h].params.clone();
        let own = self.term(Node::Param(params[glide.index]));
        let (high, _) = self.blocks[h].rank.expect("ranked");
        let length = self.length(glide.region);
        let known = self.known_at(h);
        self.told_of(h, Licence::Readable, Fact(high, Cmp::Le, length));
        let order = Fact(own, Cmp::Le, high);
        let safe = self.grants(Licence::Order, &known, order);
        if safe {
            self.told_of(h, Licence::Order, order);
        }
        let top = self.fork(self.blocks[h].above, None, h);
        for block in &mut self.blocks {
            if let Some(at) = block.loops.iter().position(|&x| x == h) {
                block.loops.insert(at, top);
            }
        }
        self.blocks[top].loops.pop();
        let mut map = BTreeMap::new();
        let mut held = Vec::new();
        for &p in &params {
            let q = self.params;
            self.params += 1;
            self.blocks[top].params.push(q);
            let x = self.term(Node::Param(q));
            map.insert(p, x);
            held.push(x);
        }
        for (line, claim) in self.blocks[h].stated.clone() {
            let claim = self.replace_claim(&claim, &map);
            self.blocks[top].stated.push((line, claim));
        }
        let (high, low) = self.blocks[h].rank.expect("ranked");
        let at = held[glide.index];
        let rank = (self.replace(high, &map), self.replace(low, &map));
        self.blocks[top].rank = Some(rank);
        let key = glide.key.map(|byte| {
            let spread = self.constant(SPREAD);
            let whole = self.term(Node::Mul(byte, spread));
            let value = self.term(Node::Wrap(whole));
            let q = self.params;
            self.params += 1;
            let wide = self.term(Node::Param(q));
            self.blocks[top].params.push(q);
            let claim = Fact(wide, Cmp::Eq, value).into();
            self.blocks[top].stated.push((1, claim));
            (Key { byte, wide }, value)
        });
        for from in std::mem::take(&mut self.blocks[h].entries) {
            if from == glide.last {
                self.blocks[h].entries.push(from);
                continue;
            }
            let inside = self.blocks[from].loops.contains(&h);
            let given = key.map(|(key, value)| (if inside { key.wide } else { value }, value));
            if let End::Jump(to, args) = &mut self.blocks[from].end {
                *to = top;
                args.extend(given.map(|g| g.0));
            }
            if let Some((x, value)) = given {
                let need = Item::Need(1, Reason::Invariant, Fact(x, Cmp::Eq, value).into());
                self.blocks[from].items.push(need);
            }
            self.blocks[top].entries.push(from);
        }
        self.blocks[h].above = Some(top);
        let mut order = vec![top];
        let mut from = top;
        let lanes = self.constant(LANES);
        if !safe {
            let fact = Fact(at, Cmp::Le, high);
            from = self.part(from, fact, h, &held, &mut order);
        }
        if let Some((key, _)) = key {
            let edge = self.constant(256);
            let fact = Fact(key.byte, Cmp::Lt, edge);
            if self.grants(Licence::Range, &known, fact) {
                self.told_of(h, Licence::Range, fact);
            } else {
                from = self.part(from, fact, h, &held, &mut order);
            }
        }
        let key = key.map(|k| k.0);
        let rest = self.term(Node::Sub(high, at));
        let fact = Fact(rest, Cmp::Ge, lanes);
        let body = self.part(from, fact, h, &held, &mut order);
        let end = self.term(Node::Add(at, lanes));
        for most in [high, length]
            .into_iter()
            .take(1 + usize::from(high != length))
        {
            let need = Fact(end, Cmp::Le, most);
            self.blocks[body]
                .items
                .push(Item::Need(1, Reason::Access, need.into()));
        }
        let class = match self.classes.iter().position(|c| *c == glide.class) {
            Some(k) => k,
            None => {
                self.classes.push(glide.class.clone());
                self.classes.len() - 1
            }
        };
        let scan = Node::Scan(glide.memory, glide.region, at, class, key);
        let scan = self.term(scan);
        let most = Fact(scan, Cmp::Le, lanes);
        self.blocks[body].items.push(Item::Typed(scan, most));
        let mut past = held.clone();
        past[glide.index] = self.term(Node::Add(at, scan));
        let clean = self.part(body, Fact(scan, Cmp::Eq, lanes), h, &past, &mut order);
        let mut next = held.clone();
        next[glide.index] = end;
        next.extend(key.map(|k| k.wide));
        self.settle(clean, top, next);
        let spot = self.order.iter().position(|&k| k == h).expect("placed");
        self.order.splice(spot..spot, order);
        let End::Branch(_, _, slip) = self.blocks[body].end else {
            unreachable!("a scan ends in a branch");
        };
        let glide = Glide {
            header: h,
            last: glide.last,
            index: glide.index,
            memory: glide.memory,
            region: glide.region,
            high,
            class,
            key,
            found: scan,
            slip,
            clean,
        };
        self.glides.insert(top, glide);
    }

    fn part(
        &mut self,
        from: usize,
        fact: Fact,
        out: usize,
        args: &[Term],
        order: &mut Vec<usize>,
    ) -> usize {
        let yes = self.fork(Some(from), Some(fact), from);
        let no = self.fork(Some(from), Some(fact.invert()), from);
        self.blocks[from].end = End::Branch(fact, yes, no);
        self.blocks[yes].entries.push(from);
        self.blocks[no].entries.push(from);
        order.extend([yes, no]);
        self.settle(no, out, args.to_vec());
        yes
    }
}
