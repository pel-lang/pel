use super::carry::End;
use super::solve::Known;
use super::spec::{Actual, Definition, Proved, Tree};
use super::{linear, plain, Claim, Fact, Flow, Logic, Node, Path, Term};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Asked<'a> = (&'a Known, &'a [Fact], &'a Claim);

pub(super) struct Lean {
    flow: Flow,
    less: BTreeMap<Term, Term>,
    signs: BTreeMap<Term, Term>,
    calls: BTreeMap<(usize, Term), Vec<Term>>,
}

impl Lean {
    pub fn new(flow: &Flow) -> Self {
        let mut flow = flow.clone();
        flow.ids = linear::Quick::default();
        flow.memory = std::cell::RefCell::default();
        let apart = flow.apart.iter().filter(|_| flow.keeping);
        let apart = apart.copied().collect::<Vec<_>>();
        let own = |n: usize| apart.iter().all(|r| n < r.0 || r.1 <= n);
        let all = flow.nodes.iter().enumerate().filter(|(n, _)| own(*n));
        let one = |x: &Term| flow.number(*x) == Some(1);
        let less = all.clone().filter_map(|(n, node)| match node {
            Node::Sub(x, by) if one(by) => Some((*x, Term(n))),
            _ => None,
        });
        let less = less.collect::<BTreeMap<_, _>>();
        let signs = all.clone().filter_map(|(n, node)| match node {
            Node::Bits(Logic::Flip, x, by) if flow.number(*by) == Some(0) => Some((*x, Term(n))),
            _ => None,
        });
        let signs = signs.collect();
        let ends = less.values().collect::<BTreeSet<_>>();
        let mut calls = BTreeMap::<_, Vec<_>>::new();
        for (n, node) in all {
            let Node::Spec(k, list) = *node else { continue };
            let end = flow.specs[k].descent;
            let end = end.and_then(|w| flow.actual_word(list, w));
            if let Some(end) = end.filter(|x| ends.contains(x)) {
                calls.entry((k, end)).or_default().push(Term(n));
            }
        }
        Self {
            flow,
            less,
            signs,
            calls,
        }
    }

    pub fn climbs(&mut self, on: bool) {
        self.flow.climbing = on;
    }
}

pub(super) struct Reach {
    seen: BTreeSet<Term>,
    joined: BTreeSet<Term>,
    near: usize,
    walk: Vec<Term>,
    specs: Vec<usize>,
    next: Vec<Term>,
}

impl Reach {
    fn fact(&mut self, fact: &Fact) {
        self.next.extend([fact.0, fact.2]);
    }

    fn claim(&mut self, claim: &Claim) {
        self.next
            .extend(claim.bound.iter().flat_map(|b| [b.1, b.2]));
        claim.guards.iter().for_each(|g| self.fact(g));
        self.fact(&claim.goal);
    }

    fn path(&mut self, path: &Path) {
        path.facts.iter().for_each(|f| self.fact(f));
        path.claims.iter().for_each(|c| self.claim(c));
        path.inner.iter().flatten().for_each(|p| self.path(p));
    }

    fn tree(&mut self, tree: &Tree) {
        match tree {
            Tree::Leaf(x) => self.next.push(*x),
            Tree::Test(fact, yes, no) => {
                self.fact(fact);
                self.tree(yes);
                self.tree(no);
            }
        }
    }

    fn end(&mut self, end: &End) {
        match end {
            End::Known(x) => self.next.push(*x),
            End::Num(_) => {}
            End::Add(both) | End::Mul(both) => both.iter().for_each(|e| self.end(e)),
        }
    }

    fn proved(&mut self, lemma: &Proved) {
        let claims = lemma.requires.iter().chain(&lemma.ensures);
        claims.for_each(|c| self.claim(c));
    }

    fn definition(&mut self, def: &Definition) {
        def.base
            .iter()
            .chain([&def.step])
            .for_each(|t| self.tree(t));
        self.next.extend(def.reach.iter().flatten().map(|r| r.1));
        let carry = &def.carry;
        carry.needs.iter().for_each(|c| self.claim(c));
        carry.when.iter().for_each(|f| self.fact(f));
        self.next.extend(carry.most);
        let ends = carry.whole.iter().flat_map(|w| &w.1);
        ends.for_each(|e| self.end(&e.1));
        let ranges = carry.ranges.iter();
        self.next.extend(ranges.flat_map(|r| [r.1, r.2]));
        def.rules.iter().for_each(|r| self.proved(r));
    }

    fn spec(&mut self, flow: &Flow, k: usize) {
        if self.specs.contains(&k) {
            return;
        }
        self.specs.push(k);
        let def = &flow.specs[k];
        self.definition(def);
        let own = |l: &&std::sync::Arc<Proved>| {
            let keeps = l.joins.is_none() && l.keeps.is_some_and(|w| w.0 == k);
            keeps || def.locates() && l.locates()
        };
        flow.lemmas.iter().filter(own).for_each(|l| self.proved(l));
    }

    fn term(&mut self, flow: &Flow, x: Term) {
        if !self.seen.insert(x) {
            return;
        }
        self.walk.push(x);
        match flow.node(x) {
            Node::Num(_)
            | Node::Arg(_)
            | Node::Param(_)
            | Node::Answer(_)
            | Node::Memory
            | Node::After
            | Node::Link => {}
            Node::Wrap(a) | Node::Pow2(a) => self.next.push(a),
            Node::Lane(_, _, all) => self.next.extend(all),
            Node::Scan(m, _, index, _, key) => {
                self.next.extend([m, index]);
                self.next.extend(key.iter().flat_map(|k| [k.byte, k.wide]));
            }
            Node::Decide(a, _, b)
            | Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b)
            | Node::Load(a, _, b, _) => self.next.extend([a, b]),
            Node::Store(m, _, index, value, _) => self.next.extend([m, index, value]),
            Node::Spec(k, list) => {
                for actual in &flow.lists[list] {
                    match *actual {
                        Actual::Slice(m, _, a, b) => self.next.extend([m, a, b]),
                        Actual::Scalar(a) => self.next.push(a),
                    }
                }
                self.spec(flow, k);
            }
        }
    }

    pub fn of(lean: &Lean, (known, base, goal): Asked) -> Self {
        let flow = &lean.flow;
        let mut out = Self {
            seen: BTreeSet::new(),
            joined: BTreeSet::new(),
            near: 0,
            walk: Vec::new(),
            specs: Vec::new(),
            next: Vec::new(),
        };
        let claims = known.claims.iter().chain(&known.late).chain([goal]);
        claims.for_each(|c| out.claim(c));
        for path in known.cases.iter().flatten() {
            out.path(path);
        }
        base.iter().for_each(|f| out.fact(f));
        out.next.extend(&known.live);
        out.all(flow);
        out.near = out.walk.len();
        let less = out.walk.iter().filter_map(|x| lean.less.get(x));
        let less = less.copied().collect::<Vec<_>>();
        for &x in &less {
            let calls = out.specs.iter().filter_map(|&k| lean.calls.get(&(k, x)));
            out.next.extend(calls.flatten());
            out.next.push(x);
        }
        let signs = out.walk[..out.near].iter();
        out.next.extend(signs.filter_map(|x| lean.signs.get(x)));
        out.all(flow);
        out.join(lean);
        out
    }

    fn join(&mut self, lean: &Lean) {
        let own = |l: &&std::sync::Arc<Proved>| {
            l.joins.is_some() && l.keeps.is_some_and(|w| self.specs.contains(&w.0))
        };
        let lemmas = lean.flow.lemmas.iter().filter(own).cloned();
        let lemmas = lemmas.collect::<Vec<_>>();
        if lemmas.is_empty() {
            return;
        }
        let before = (self.walk.len(), self.specs.len());
        lemmas.iter().for_each(|l| self.proved(l));
        self.all(&lean.flow);
        self.joined = self.walk.split_off(before.0).into_iter().collect();
        for x in &self.joined {
            self.seen.remove(x);
        }
        self.specs.truncate(before.1);
    }

    pub fn plain(&self, lean: &Lean) -> Option<Flow> {
        let whole = &lean.flow;
        let laned = |x: &Term| matches!(whole.node(*x), Node::Lane(..)) || whole.wide.contains(x);
        if !whole.laned() || self.seen.iter().any(laned) {
            return None;
        }
        let mut flow = self.flow(lean);
        flow.wide = BTreeSet::new();
        flow.lanes = false;
        Some(flow)
    }

    fn turned(&self, flow: &Flow) -> bool {
        let turned = |x: &Term| match flow.node(*x) {
            Node::Sub(m, _) => flow.number(m) == Some(u64::MAX),
            _ => false,
        };
        self.seen.iter().any(turned)
    }

    fn all(&mut self, flow: &Flow) {
        while let Some(x) = self.next.pop() {
            self.term(flow, x);
        }
    }

    pub fn order(&self, Lean { flow, .. }: &Lean) -> Vec<u8> {
        let ranks = self.seen.iter().enumerate();
        let ranks = ranks.map(|(n, &x)| (x, n)).collect::<BTreeMap<_, _>>();
        let mut specs = self.specs.clone();
        specs.sort_unstable();
        let mut out = Vec::with_capacity(4 * (self.walk.len() + specs.len()));
        for x in &self.walk {
            let wide = u32::from(flow.wide.contains(x));
            let rank = u32::try_from(ranks[x]).expect("terms");
            out.extend((2 * rank + wide).to_le_bytes());
        }
        for k in &self.specs {
            let rank = specs.binary_search(k).expect("a specification");
            out.extend(u32::try_from(rank).expect("specifications").to_le_bytes());
        }
        out.push(u8::from(flow.turned && self.turned(flow)));
        let own = u8::from(flow.bare) + 2 * u8::from(flow.others);
        out.push(u8::from(flow.laned()) + 2 * own);
        for &x in &self.walk[self.near..] {
            out.extend(flow.show(x, &plain).bytes());
            out.push(0);
        }
        out.extend(format!("{:?}{:?}", flow.rooms, flow.twins).bytes());
        out
    }

    pub(super) fn terms(&self, lean: &Lean) -> Vec<u8> {
        let flow = &lean.flow;
        let mut out = Vec::with_capacity(64 + 12 * self.walk.len());
        let counts = [
            flow.nodes.len(),
            flow.lists.len(),
            flow.params,
            flow.share,
            self.walk.len(),
            self.joined.len(),
        ];
        for n in counts {
            out.extend(n.to_le_bytes());
        }
        for x in self.walk.iter().chain(&self.joined) {
            out.extend(x.0.to_le_bytes());
            match flow.node(*x) {
                Node::Param(p) => {
                    out.push(1);
                    out.extend(p.to_le_bytes());
                }
                Node::Spec(k, list) => {
                    out.push(2);
                    out.extend(k.to_le_bytes());
                    out.extend(list.to_le_bytes());
                }
                _ => out.push(0),
            }
        }
        out.push(u8::from(flow.climbing));
        out.push(u8::from(flow.keeping));
        if !flow.tabled.is_empty() {
            out.extend(format!("{:?}", flow.tabled).bytes());
        }
        out
    }

    pub fn flow(&self, Lean { flow: lean, .. }: &Lean) -> Flow {
        let mut flow = lean.clone();
        let own = self.seen.iter().chain(&self.joined);
        let own = own.map(|&x| (lean.node(x), x));
        flow.ids.extend(own);
        flow.turned &= self.turned(lean);
        flow
    }
}
