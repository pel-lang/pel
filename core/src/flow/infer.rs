use super::{Claim, End, Fact, Flow, Logic, Node, Term};
use crate::model::Cmp;
use std::collections::{BTreeMap, BTreeSet};

const MAX: u128 = u64::MAX as u128;
type Range = (u128, u128);

impl Flow {
    fn range(&self, x: Term, known: &BTreeMap<usize, Range>, facts: &[Fact]) -> Option<Range> {
        let (mut lo, mut hi) = match self.node(x) {
            Node::Num(n) => (u128::from(n), u128::from(n)),
            Node::Param(p) => *known.get(&p)?,
            Node::Decide(..) => (0, 1),
            Node::Div(a, b) => {
                let (a, b) = (self.range(a, known, facts)?, self.range(b, known, facts)?);
                (a.0 / b.1.max(1), a.1 / b.0.max(1))
            }
            Node::Mod(a, b) => {
                let (a, b) = (self.range(a, known, facts)?, self.range(b, known, facts)?);
                (0, a.1.min(b.1.saturating_sub(1)))
            }
            Node::Bits(op, a, b) => {
                let (a, b) = (self.range(a, known, facts)?, self.range(b, known, facts)?);
                match op {
                    Logic::And => (0, a.1.min(b.1)),
                    Logic::Or => (a.0, (a.1 + b.1).min(MAX)),
                    Logic::Xor => (0, (a.1 + b.1).min(MAX)),
                    Logic::Leading | Logic::Trailing => (0, 64),
                    Logic::Minus
                    | Logic::Mirror
                    | Logic::Swap
                    | Logic::Flip
                    | Logic::Extend
                    | Logic::Slide
                    | Logic::Share => (0, MAX),
                    Logic::Carry => (0, 1),
                }
            }
            Node::Wrap(a) => match self.range(a, known, facts)? {
                (lo, hi) if hi < MAX => (lo, hi),
                _ => (0, MAX),
            },
            Node::Pow2(_) => (1, 1 << 63),
            Node::Lane(act, size, _) => (0, act.most(size)),
            Node::Scan(..) => (0, u128::from(super::scan::LANES)),
            Node::Arg(_) | Node::Answer(_) | Node::Spec(..) => (0, MAX),
            Node::Load(.., size) => (0, size.limit() - 1),
            Node::Store(..) | Node::Memory | Node::After | Node::Link => return None,
            Node::Add(a, b) => {
                let (a, b) = (self.range(a, known, facts)?, self.range(b, known, facts)?);
                (a.0 + b.0, (a.1 + b.1).min(MAX))
            }
            Node::Sub(a, b) => {
                let (a, b) = (self.range(a, known, facts)?, self.range(b, known, facts)?);
                (a.0.saturating_sub(b.1), a.1.saturating_sub(b.0))
            }
            Node::Mul(a, b) => {
                let (a, b) = (self.range(a, known, facts)?, self.range(b, known, facts)?);
                (a.0.saturating_mul(b.0), a.1.saturating_mul(b.1).min(MAX))
            }
        };
        for &Fact(a, op, b) in self.globals.iter().chain(facts) {
            let (other, op) = if a == x {
                (b, op)
            } else if b == x {
                (a, op.reverse())
            } else {
                continue;
            };
            let (low, high) = match self.node(other) {
                Node::Num(n) => (u128::from(n), u128::from(n)),
                Node::Param(p) => *known.get(&p)?,
                _ => continue,
            };
            match op {
                Cmp::Lt => hi = hi.min(high.saturating_sub(1)),
                Cmp::Le => hi = hi.min(high),
                Cmp::Gt => lo = lo.max(low + 1),
                Cmp::Ge => lo = lo.max(low),
                Cmp::Eq => {
                    lo = lo.max(low);
                    hi = hi.min(high);
                }
                Cmp::Ne => {}
            }
        }
        (lo <= hi).then_some((lo, hi))
    }

    fn intervals(&self) -> BTreeMap<usize, Range> {
        let mut levels = self
            .nodes
            .iter()
            .filter_map(|n| match n {
                Node::Num(n) => Some(u128::from(*n)),
                _ => None,
            })
            .flat_map(|n| [n.saturating_sub(1), n, (n + 1).min(MAX)])
            .collect::<BTreeSet<_>>();
        levels.extend([0, MAX]);
        let mut known = BTreeMap::<usize, Range>::new();
        for &k in &self.order {
            if self.resumes(k) {
                known.extend(self.blocks[k].params.iter().map(|&p| (p, (0, MAX))));
            }
        }
        for round in 0..40 {
            let mut changed = false;
            for &k in &self.order {
                let block = &self.blocks[k];
                for (from, args) in self.edges(k) {
                    let facts = self.facts_after(from);
                    for (p, x) in args {
                        let Some((mut lo, mut hi)) = self.range(x, &known, &facts) else {
                            continue;
                        };
                        if let Some(&(a, b)) = known.get(&p) {
                            if a <= lo && hi <= b {
                                continue;
                            }
                            (lo, hi) = (lo.min(a), hi.max(b));
                            if (block.rank.is_some() || block.endless) && round > 2 {
                                if lo < a {
                                    lo = levels.range(..=lo).next_back().copied().unwrap_or(0);
                                }
                                if hi > b {
                                    hi = levels.range(hi..).next().copied().unwrap_or(MAX);
                                }
                            }
                            if round > 30 {
                                (lo, hi) = (0, MAX);
                            }
                        }
                        known.insert(p, (lo, hi));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        known
    }

    pub(super) fn heaps(&self) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for b in &self.blocks {
            out.extend(b.fresh);
            for mut x in b.memory.into_iter().chain(b.left) {
                while let Node::Store(below, ..) = self.node(x) {
                    x = below;
                }
                if let Node::Param(p) = self.node(x) {
                    out.insert(p);
                }
            }
        }
        out
    }

    fn landmarks(&self, block: usize, heaps: &BTreeSet<usize>) -> Vec<Term> {
        let mut out = Vec::new();
        let mut at = self.blocks[block].above;
        let own = self.blocks[block]
            .params
            .iter()
            .copied()
            .collect::<BTreeSet<_>>();
        while let Some(k) = at {
            out.extend(self.blocks[k].params.iter().copied().map(Node::Param));
            at = self.blocks[k].above;
        }
        let mut terms = out
            .into_iter()
            .filter_map(|n| self.ids.get(&n).copied())
            .collect::<Vec<_>>();
        terms.extend((0..self.entry_slots).filter_map(|k| self.ids.get(&Node::Arg(k)).copied()));
        for (_, args) in self.edges(block) {
            let tanks = &self.blocks[block].tanks;
            let own = args.iter().filter(|a| tanks.iter().all(|t| t.1 != *a.0));
            terms.extend(own.map(|a| a.1));
        }
        for b in &self.blocks {
            if b.loops.contains(&block) {
                if let End::Branch(Fact(a, _, c), _, _) = b.end {
                    terms.extend([a, c]);
                }
            }
        }
        let mut seen = BTreeSet::new();
        terms.retain(|&x| match self.node(x) {
            Node::Memory | Node::Store(..) => false,
            Node::Param(p) => !heaps.contains(&p),
            _ => true,
        });
        terms.retain(|&x| {
            let mut used = BTreeSet::new();
            self.mentions(x, &mut used);
            let visible = used
                .iter()
                .all(|p| !own.contains(p) && self.reaches(block, *p));
            visible && self.number(x).is_none() && seen.insert(x)
        });
        terms.truncate(24);
        terms
    }

    pub(super) fn reaches(&self, block: usize, param: usize) -> bool {
        let mut at = self.blocks[block].above;
        while let Some(k) = at {
            if self.blocks[k].owned().any(|p| p == param) {
                return true;
            }
            at = self.blocks[k].above;
        }
        false
    }

    pub(super) fn shown(&self, fact: Fact, block: usize) -> bool {
        let own = &self.blocks[block];
        let near = |p| own.owned().any(|q| q == p) || self.reaches(block, p);
        self.scope(fact).into_iter().all(near)
    }

    pub(super) fn resolved(
        &mut self,
        from: usize,
        split: usize,
        block: usize,
        last: Option<Fact>,
    ) -> Vec<(Claim, Fact)> {
        let mut stated = Vec::new();
        let mut at = Some(from);
        while let Some(k) = at.filter(|&k| k != split) {
            let own = self.blocks[k].stated.iter().map(|c| c.1.clone());
            stated.extend(own.filter(|c| c.bound.is_none()));
            at = self.blocks[k].above;
        }
        if stated.is_empty() {
            return Vec::new();
        }
        let mut facts = self.facts_after(from);
        facts.extend(last);
        stated.retain(|c| c.guards.iter().all(|&g| self.entails(&facts, g)));
        stated.extend(last.map(Claim::from));
        let mut map = BTreeMap::new();
        for _ in 0..stated.len() {
            for claim in &stated {
                let Fact(a, Cmp::Eq, b) = claim.goal else {
                    continue;
                };
                for (a, b) in [(a, b), (b, a)] {
                    let (Node::Param(p), b) = (self.node(a), self.replace(b, &map)) else {
                        continue;
                    };
                    let hidden = !self.shown(Fact(a, Cmp::Eq, a), block);
                    if hidden && self.shown(Fact(b, Cmp::Eq, b), block) {
                        map.entry(p).or_insert(b);
                    }
                }
            }
        }
        let mut out = Vec::new();
        for claim in stated {
            let fact = self.replace_fact(claim.goal, &map);
            let plain = self.number(fact.0).is_some() && self.number(fact.2).is_some();
            if fact.0 != fact.2 && !plain && self.shown(fact, block) {
                out.push((claim, fact));
            }
        }
        out
    }

    pub(super) fn infer(&mut self) {
        let session = super::cache::session();
        let key = session.map(|s| s.arithmetic(self));
        self.memory.get_mut().forget();
        let mut count = 0;
        if let Some((session, key)) = session.zip(key.as_ref()) {
            count = self.memory.get_mut().remember(session.answers(key));
        }
        self.weigh();
        let memory = self.memory.get_mut();
        memory.forget();
        if let Some((session, key)) = session.zip(key).filter(|_| memory.count() > count) {
            session.keep(key, memory.answers());
        }
    }

    fn weigh(&mut self) {
        let known = self.intervals();
        let heaps = self.heaps();
        let max = self.constant(u64::MAX);
        let merges = self
            .order
            .iter()
            .copied()
            .filter(|&k| {
                let block = &self.blocks[k];
                (!block.params.is_empty() || block.tank().is_some()) && !self.resumes(k)
            })
            .collect::<Vec<_>>();
        for &k in &merges {
            let mut params = self.blocks[k].params.clone();
            params.retain(|p| !heaps.contains(p));
            let near = self.landmarks(k, &heaps);
            let mut facts = Vec::new();
            let terms = params
                .iter()
                .map(|&p| self.term(Node::Param(p)))
                .collect::<Vec<_>>();
            for (i, (&p, &x)) in params.iter().zip(&terms).enumerate() {
                let (lo, hi) = known.get(&p).copied().unwrap_or((0, MAX));
                if lo > 0 {
                    let lo = self.constant(lo as u64);
                    facts.push(Fact(lo, Cmp::Le, x));
                }
                if hi < MAX {
                    let hi = self.constant(hi as u64);
                    facts.push(Fact(x, Cmp::Le, hi));
                }
                facts.push(Fact(x, Cmp::Le, max));
                for &y in near.iter().chain(&terms[i + 1..]) {
                    facts.push(Fact(x, Cmp::Le, y));
                    facts.push(Fact(y, Cmp::Le, x));
                }
            }
            let above = self.blocks[k].above.and_then(|a| self.blocks[a].fuel());
            if let Some((p, before)) = self.blocks[k].tank().zip(above) {
                let x = self.term(Node::Param(p));
                facts.push(Fact(x, Cmp::Lt, before));
                facts.push(Fact(x, Cmp::Le, before));
            }
            self.blocks[k].inferred = facts;
        }
        loop {
            let mut changed = false;
            for &k in &merges {
                for (from, args) in self.edges(k) {
                    let mut facts = self.globals.clone();
                    facts.extend(self.facts_after(from));
                    let wanted = self.blocks[k].inferred.clone();
                    let before = wanted.len();
                    let mut kept = Vec::new();
                    for fact in wanted {
                        let goal = self.replace_fact(fact, &args);
                        let gaps = self.gaps(goal);
                        if gaps.iter().chain([&goal]).all(|&f| self.entails(&facts, f)) {
                            kept.push(fact);
                        }
                    }
                    changed |= kept.len() != before;
                    self.blocks[k].inferred = kept;
                }
            }
            if !changed {
                break;
            }
        }
        for &k in &merges {
            let mut base = self.globals.clone();
            if let Some(above) = self.blocks[k].above {
                base.extend(self.facts_after(above));
            }
            let mut kept = self.blocks[k].inferred.clone();
            let mut at = kept.len();
            while at > 0 {
                at -= 1;
                let fact = kept.remove(at);
                let own = self.scope(fact);
                let mut rest = base.clone();
                rest.extend(&kept);
                rest.retain(|&f| self.within(f, &own));
                if !self.entails(&rest, fact) {
                    kept.insert(at, fact);
                }
            }
            self.blocks[k].inferred = kept;
        }
    }
}
