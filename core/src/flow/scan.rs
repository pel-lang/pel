use super::{Block, End, Fact, Flow, Item, Node, Term};
use crate::model::{Cmp, Reason, Region, Size};
use std::collections::BTreeMap;

pub(super) const LANES: u64 = 16;
const COMMON: usize = 64;
const CONSTANTS: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Class(pub Vec<(Cmp, u8)>);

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
        self.0.iter().all(test)
    }

    fn width(&self) -> usize {
        (0..=255).filter(|&c| self.accepts(c)).count()
    }

    pub fn name(&self) -> String {
        let mut out = "clean".to_string();
        for (op, n) in &self.0 {
            let op = match op {
                Cmp::Ne => "ne",
                Cmp::Ge => "ge",
                _ => "le",
            };
            out += &format!("_{op}{n}");
        }
        out
    }

    pub fn constants(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for &test in &self.0 {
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
}

#[derive(Clone, Debug)]
pub(super) struct Glide {
    pub header: usize,
    pub last: usize,
    pub index: usize,
    pub memory: Term,
    pub region: Region,
    pub class: usize,
    pub found: Term,
    pub slip: usize,
    pub clean: usize,
}

struct Route {
    at: usize,
    facts: Vec<Fact>,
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
        for &fact in &route.facts {
            if let Some((memory, region, tests)) = self.tested(fact, own) {
                if found.is_some_and(|f| f != (memory, region)) {
                    return None;
                }
                found = Some((memory, region));
                class.extend(tests);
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
        let length = self.term(Node::Arg(region.length()));
        let ranked = self.blocks[header].rank == Some((length, own));
        let class = Class(class);
        let fits = class.constants().len() <= CONSTANTS;
        (bound == Some(length) && ranked && fits && class.width() >= COMMON).then_some(Found {
            header,
            last: route.at,
            index,
            memory,
            region,
            class,
        })
    }

    fn routes(&self, header: usize) -> Vec<Route> {
        let mut out = Vec::new();
        let mut open = vec![Route {
            at: header,
            facts: Vec::new(),
        }];
        while let Some(route) = open.pop() {
            let block = &self.blocks[route.at];
            let quiet = block.items.iter().all(|i| !matches!(i, Item::Write(_)));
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

    pub(super) fn accelerate(&mut self) -> bool {
        let mut found = Vec::new();
        for &k in &self.order.clone() {
            let block = &self.blocks[k];
            if block.rank.is_none() || block.fresh.is_some() || !block.cases.is_empty() {
                continue;
            }
            let routes = self.routes(k);
            let glides = routes.iter().filter_map(|r| self.glide(k, r));
            found.extend(glides.max_by_key(|g| g.class.width()));
        }
        let mut used = std::collections::BTreeSet::new();
        let mut any = false;
        for glide in &found {
            let mut all = used.clone();
            all.extend(glide.class.constants().into_iter().filter(|&n| n > 0));
            if all.len() <= CONSTANTS {
                used = all;
                any = true;
                self.widen(glide);
            }
        }
        any
    }

    fn fork(&mut self, above: Option<usize>, via: Option<Fact>, like: usize) -> usize {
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

    fn settle(&mut self, from: usize, to: usize, args: Vec<Term>) {
        let map = self.blocks[to].params.iter().copied();
        let map = map.zip(args.iter().copied()).collect();
        for (line, claim) in self.blocks[to].stated.clone() {
            let claim = self.replace_claim(&claim, &map);
            let need = Item::Need(line, Reason::Invariant, claim);
            self.blocks[from].items.push(need);
        }
        self.blocks[to].entries.push(from);
        self.blocks[from].end = End::Jump(to, args);
    }

    fn widen(&mut self, glide: &Found) {
        let h = glide.header;
        let params = self.blocks[h].params.clone();
        let own = self.term(Node::Param(params[glide.index]));
        let safe = {
            let (high, _) = self.blocks[h].rank.expect("ranked");
            let mut facts = self.globals.clone();
            facts.extend(self.facts_before(h));
            self.entails(&facts, Fact(own, Cmp::Le, high))
        };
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
        for from in std::mem::take(&mut self.blocks[h].entries) {
            if from == glide.last {
                self.blocks[h].entries.push(from);
                continue;
            }
            if let End::Jump(to, _) = &mut self.blocks[from].end {
                *to = top;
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
        let rest = self.term(Node::Sub(high, at));
        let fact = Fact(rest, Cmp::Ge, lanes);
        let body = self.part(from, fact, h, &held, &mut order);
        let end = self.term(Node::Add(at, lanes));
        let need = Fact(end, Cmp::Le, high);
        self.blocks[body]
            .items
            .push(Item::Need(1, Reason::Access, need.into()));
        let class = match self.classes.iter().position(|c| *c == glide.class) {
            Some(k) => k,
            None => {
                self.classes.push(glide.class.clone());
                self.classes.len() - 1
            }
        };
        let scan = Node::Scan(glide.memory, glide.region, at, class);
        let scan = self.term(scan);
        let most = Fact(scan, Cmp::Le, lanes);
        self.blocks[body].items.push(Item::Typed(scan, most));
        let mut past = held.clone();
        past[glide.index] = self.term(Node::Add(at, scan));
        let clean = self.part(body, Fact(scan, Cmp::Eq, lanes), h, &past, &mut order);
        let mut next = held.clone();
        next[glide.index] = end;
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
            class,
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
