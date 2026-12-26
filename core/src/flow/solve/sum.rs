use super::super::act::Act;
use super::super::{plain, Claim, Fact, Flow, Logic, Node, Term, TOP};
use super::{Known, Solver, State, ARITH};
use crate::model::{Cmp, Size};
use std::collections::BTreeSet;

type Hidden = (Known, Claim, usize, Term);

impl Flow {
    fn added_to(&self, x: Term) -> Option<Term> {
        match self.node(x) {
            Node::Wrap(whole) => match self.node(whole) {
                Node::Add(sum, _) => Some(sum),
                _ => None,
            },
            Node::Add(sum, bits) => self.adds_bits(bits).then_some(sum),
            _ => None,
        }
    }

    fn adds_bits(&self, x: Term) -> bool {
        match self.node(x) {
            Node::Decide(..) => true,
            Node::Add(a, b) => self.adds_bits(a) && self.adds_bits(b),
            _ => false,
        }
    }

    fn sums_in(&self, x: Term, out: &mut Vec<Term>) {
        match self.node(x) {
            Node::Add(a, b) | Node::Sub(a, b) => {
                if self.added_to(x).is_some() {
                    out.push(x);
                }
                self.sums_in(a, out);
                self.sums_in(b, out);
            }
            Node::Bits(Logic::Flip, a, _) => self.sums_in(a, out),
            Node::Wrap(a) => {
                out.push(x);
                self.sums_in(a, out);
            }
            _ => {}
        }
    }

    fn exchanged(&mut self, x: Term, sum: Term, by: Term) -> Term {
        if x == sum {
            return by;
        }
        let node = match self.node(x) {
            Node::Add(a, b) => Node::Add(self.exchanged(a, sum, by), self.exchanged(b, sum, by)),
            Node::Sub(a, b) => Node::Sub(self.exchanged(a, sum, by), self.exchanged(b, sum, by)),
            Node::Bits(Logic::Flip, a, b) => Node::Bits(Logic::Flip, self.exchanged(a, sum, by), b),
            Node::Wrap(a) => Node::Wrap(self.exchanged(a, sum, by)),
            _ => return x,
        };
        self.term(node)
    }

    pub(in crate::flow) fn hidden(&mut self, known: &Known, claim: &Claim) -> Option<Hidden> {
        if !self.turning || !known.cases.is_empty() || claim.bound.is_some() {
            return None;
        }
        let mut keys = BTreeSet::new();
        self.keys(claim.goal.0, &mut keys);
        if keys.iter().any(|&x| matches!(self.node(x), Node::Lane(..))) {
            return None;
        }
        let mut sums = Vec::new();
        for fact in claim.guards.iter().chain([&claim.goal]) {
            self.sums_in(fact.0, &mut sums);
            self.sums_in(fact.2, &mut sums);
        }
        let sum = sums.into_iter().find_map(|x| {
            let sum = self.added_to(x)?;
            self.added_to(sum).map(|_| sum)
        })?;
        let mut start = sum;
        while let Some(next) = self.added_to(start) {
            start = next;
        }
        let Node::Param(first) = self.node(start) else {
            return None;
        };
        let p = self.params;
        self.params += 1;
        let by = self.term(Node::Param(p));
        let change = |flow: &mut Self, claim: &Claim| {
            let mut side = |f: Fact| {
                Fact(
                    flow.exchanged(f.0, sum, by),
                    f.1,
                    flow.exchanged(f.2, sum, by),
                )
            };
            Claim {
                bound: claim.bound,
                guards: claim.guards.iter().map(|&g| side(g)).collect(),
                goal: side(claim.goal),
            }
        };
        let own = change(self, claim);
        let mut near = known.clone();
        near.claims = known.claims.iter().map(|c| change(self, c)).collect();
        near.claims.retain(|c| {
            let mut used = BTreeSet::new();
            for fact in c.guards.iter().chain([&c.goal]) {
                self.mentions(fact.0, &mut used);
                self.mentions(fact.2, &mut used);
            }
            !used.contains(&first)
        });
        let specs = |flow: &Self, c: &Claim| {
            let mut out = BTreeSet::new();
            for fact in c.guards.iter().chain([&c.goal]) {
                flow.keys(fact.0, &mut out);
                flow.keys(fact.2, &mut out);
            }
            out.retain(|&x| matches!(flow.node(x), Node::Spec(..)));
            out
        };
        let names = |c: &Claim| {
            let sides = c.guards.iter().chain([&c.goal]);
            let mut sides = sides.flat_map(|f| [f.0, f.2]);
            sides.any(|x| self.free[x.0].contains(&p))
        };
        let mut seen = specs(self, &own);
        for c in near.claims.iter().filter(|c| names(c)) {
            seen.extend(specs(self, c));
        }
        near.claims.retain(|c| specs(self, c).is_subset(&seen));
        Some((near, own, p, sum))
    }
}

impl Solver<'_> {
    pub(super) fn thinned(flow: &Flow, known: &Known, goal: &Claim) -> Option<Known> {
        if !flow.turning || goal.bound.is_some() {
            return None;
        }
        let kinds = |c: &Claim| {
            let mut used = BTreeSet::new();
            for fact in c.guards.iter().chain([&c.goal]) {
                flow.keys(fact.0, &mut used);
                flow.keys(fact.2, &mut used);
            }
            let mut nodes = used.iter().map(|&x| flow.node(x));
            let lanes = nodes.any(|n| matches!(n, Node::Lane(..)));
            let mut nodes = used.iter().map(|&x| flow.node(x));
            (lanes, nodes.any(|n| matches!(n, Node::Spec(..))))
        };
        let (lanes, specs) = kinds(goal);
        let mut near = known.clone();
        near.claims.retain(|c| {
            let own = kinds(c);
            !own.0 && (specs || !own.1)
        });
        (!lanes && near.claims.len() < known.claims.len()).then_some(near)
    }

    pub(super) fn signed_total(&mut self, s: &mut State, x: Term, v: Term) -> bool {
        let zero = self.flow.constant(0);
        let bits = self.flow.constant(32);
        let mut sum = None;
        for i in 0..4 {
            let i = self.flow.constant(i);
            let lane = Node::Lane(Act::At, Size::Word, [v, i, zero]);
            let lane = self.flow.term(lane);
            let part = self.flow.term(Node::Bits(Logic::Extend, lane, bits));
            sum = Some(match sum {
                Some(sum) => self.flow.term(Node::Add(sum, part)),
                None => part,
            });
        }
        let Some(sum) = sum else {
            return false;
        };
        let sum = self.flow.term(Node::Wrap(sum));
        s.opened.insert(x);
        self.inherit(s, x, sum);
        let shown = self.flow.show(v, &plain);
        let proof = format!("note all signed_lanes \"{shown}\"; assumption | arith");
        self.learn(s, Fact(x, Cmp::Eq, sum), &proof);
        true
    }

    pub(super) fn stepped(&mut self, s: &mut State, goal: Fact) -> bool {
        let Fact(whole, Cmp::Eq, last) = goal else {
            return false;
        };
        let added = |flow: &Flow, x: Term| match flow.node(x) {
            Node::Wrap(x) => match flow.node(x) {
                Node::Add(a, b) => Some((a, b)),
                _ => None,
            },
            _ => None,
        };
        let Some((start, total)) = added(self.flow, whole) else {
            return false;
        };
        let Node::Lane(Act::SumSigned, _, [v, ..]) = self.flow.node(total) else {
            return false;
        };
        let (mut at, mut parts) = (last, Vec::new());
        for _ in 0..4 {
            let Some((before, part)) = added(self.flow, at) else {
                return false;
            };
            parts.push(part);
            at = before;
        }
        parts.reverse();
        let zero = self.flow.constant(0);
        let bits = self.flow.constant(32);
        for (i, &part) in parts.iter().enumerate() {
            let i = self.flow.constant(i as u64);
            let lane = Node::Lane(Act::At, Size::Word, [v, i, zero]);
            let lane = self.flow.term(lane);
            let lane = self.flow.term(Node::Bits(Logic::Extend, lane, bits));
            if !self.flow.entails(&s.facts, Fact(lane, Cmp::Eq, part)) {
                return false;
            }
        }
        if at != start || s.facts.contains(&goal) {
            return false;
        }
        let all = [v, start].into_iter().chain(parts);
        let all = all.map(|x| format!(" \"{}\"", self.flow.show(x, &plain)));
        let all = all.collect::<String>();
        let proof = format!("apply signed_steps{all} {ARITH} {ARITH} {ARITH} {ARITH}");
        self.learn(s, goal, &proof);
        true
    }

    fn factors_of(&self, x: Term, out: &mut Vec<Term>) {
        match self.flow.node(x) {
            Node::Mul(a, b) => {
                self.factors_of(a, out);
                self.factors_of(b, out);
            }
            _ => out.push(x),
        }
    }

    fn product_of(&mut self, all: &[Term]) -> Term {
        let mut out = None;
        for &x in all {
            out = Some(match out {
                Some(out) => self.flow.term(Node::Mul(out, x)),
                None => x,
            });
        }
        out.unwrap_or_else(|| self.flow.constant(1))
    }

    fn is_bit(&self, x: Term) -> bool {
        matches!(self.flow.node(x), Node::Decide(..))
    }

    fn masked_value(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Bits(Logic::Extend, v, bits) = self.flow.node(x) else {
            return false;
        };
        let Some(k) = self.flow.number(bits).filter(|&k| k < 64) else {
            return false;
        };
        if s.reduced.contains(&(x, 0)) {
            return false;
        }
        for form in self.forms(s, v) {
            let mut all = Vec::new();
            self.factors_of(form, &mut all);
            let (tests, rest): (Vec<_>, Vec<_>) = all.into_iter().partition(|&x| self.is_bit(x));
            let [value] = rest[..] else {
                continue;
            };
            let again = matches!(self.flow.node(value), Node::Bits(Logic::Extend, ..));
            if tests.is_empty() || again {
                continue;
            }
            let c = self.product_of(&tests);
            let one = self.flow.constant(1);
            let top = self.flow.constant((1 << k) - 1);
            let sides = [Fact(c, Cmp::Le, one), Fact(value, Cmp::Le, top)];
            if !sides.iter().all(|&f| self.flow.entails(&s.facts, f)) {
                continue;
            }
            let plain_value = self.flow.term(Node::Bits(Logic::Extend, value, bits));
            let y = self.flow.term(Node::Mul(c, plain_value));
            let fact = Fact(x, Cmp::Eq, y);
            s.reduced.insert((x, 0));
            let [v, c, value] = [v, c, value].map(|x| self.flow.show(x, &plain));
            let size = 1_u64 << k;
            let small = format!("{{ apply table_small; {ARITH} }}");
            let proof = format!("have left \"MOD {v} {size} = {v}\" {small}; have right \"MOD {value} {size} = {value}\" {small}; have whole \"asx {k} (MOD {v} {size}) = {c} * asx {k} (MOD {value} {size})\" {{ apply extend_bit {ARITH} {{ rewrite [left, right]; arith }} }}; assumption | arith");
            self.learn(s, fact, &proof);
            return true;
        }
        false
    }

    fn side_of(&self, x: Term) -> Option<(Term, bool)> {
        let top = |x: Term| self.flow.number(x) == Some(TOP);
        let (up, low) = match self.flow.node(x) {
            Node::Decide(a, Cmp::Le, b) if top(a) => (b, true),
            Node::Decide(a, Cmp::Lt, b) if top(b) => (a, false),
            _ => return None,
        };
        match self.flow.node(up) {
            Node::Bits(Logic::Flip, x, _) => Some((x, low)),
            _ => None,
        }
    }

    fn sides_of(&mut self, s: &mut State, atoms: &[Term], at: Term) -> bool {
        let mut all = Vec::new();
        self.factors_of(at, &mut all);
        let Some(k) = all.iter().position(|&f| self.side_of(f).is_some()) else {
            return false;
        };
        let (x, low) = self.side_of(all[k]).expect("a test of a sign");
        let test = all.remove(k);
        let max = self.flow.constant(u64::MAX);
        let least = self.flow.term(Node::Sub(max, x));
        let one = self.flow.constant(1);
        let next = self.flow.term(Node::Add(least, one));
        let own = |f: Term| match low {
            true => f == x,
            false => f == least || f == next,
        };
        let Some(k) = all.iter().position(|&f| own(f)) else {
            return false;
        };
        all.remove(k);
        if !all.iter().all(|&f| self.is_bit(f)) {
            return false;
        }
        let Node::Decide(a, op, b) = self.flow.node(test) else {
            return false;
        };
        let other = self.flow.decided(Fact(a, op, b).invert());
        let mut seen = Vec::new();
        atoms.iter().for_each(|&y| self.factors_of(y, &mut seen));
        let paired = seen.contains(&other);
        let (yes, no) = if low { (test, other) } else { (other, test) };
        let c = self.product_of(&all);
        let [first, second] = [yes, no].map(|t| self.flow.term(Node::Mul(c, t)));
        let gain = self.flow.term(Node::Mul(first, x));
        let loss = match seen.contains(&next) {
            true => self.flow.term(Node::Mul(second, next)),
            false => {
                let loss = self.flow.term(Node::Mul(second, least));
                self.flow.term(Node::Add(loss, second))
            }
        };
        let whole = self.flow.term(Node::Mul(c, x));
        let sides = [Fact(c, Cmp::Le, one), Fact(x, Cmp::Le, max)];
        if !sides.iter().all(|&f| self.flow.entails(&s.facts, f)) {
            return false;
        }
        let left = self.flow.term(Node::Add(whole, loss));
        let turn = self.flow.term(Node::Mul(second, max));
        let turn = self.flow.term(Node::Add(turn, second));
        let right = self.flow.term(Node::Add(gain, turn));
        let (mut half, mut wide) = (TOP, String::new());
        let mut turned = "{ intro; cases halves >> arith }";
        if let Node::Bits(Logic::Extend, v, bits) = self.flow.node(x) {
            if let Some(k) = self.flow.number(bits).filter(|&k| k < 64) {
                half = 1 << (k - 1);
                wide = format!("; note wide wide_{k} \"{}\"", self.flow.show(v, &plain));
                turned = "{ intro; cases halves >> { cases wide >> arith } }";
            }
        }
        let [most, least] = [half - 1, half].map(|n| self.flow.constant(n));
        let facts = [
            Fact(left, Cmp::Eq, right),
            Fact(gain, Cmp::Le, most),
            Fact(loss, Cmp::Le, least),
            Fact(second, Cmp::Le, one),
        ];
        let asked = [paired, paired || low, paired || !low, paired];
        let Some(k) = facts
            .iter()
            .zip(asked)
            .position(|(&f, asked)| asked && !self.flow.entails(&s.facts, f))
        else {
            return false;
        };
        let fact = facts[k];
        let tests = [yes, no].map(|t| match self.flow.node(t) {
            Node::Decide(a, op, b) => self.state(Fact(a, op, b)),
            _ => String::new(),
        });
        let [c, x] = [c, x].map(|x| self.flow.show(x, &plain));
        let [p, q] = &tests;
        let plainly = match c.as_str() {
            "1" => "; unfold_at whole [one_times]",
            _ => "",
        };
        let near = format!("have range \"{x} <= 18446744073709551615\" {ARITH}; have bit \"{c} <= 1\" {ARITH}; note halves up_sides \"{x}\"{wide}");
        let proof = match k {
            0 => format!("have whole \"{c} * {x} + {c} * (if {q} then 1 else 0) * (DIFF 18446744073709551615 {x} + 1) = {c} * (if {p} then 1 else 0) * {x} + ({c} * (if {q} then 1 else 0) * 18446744073709551615 + {c} * (if {q} then 1 else 0))\" {{ {near}; apply signed_term {{ assumption }} {{ assumption }} {{ split {turned} {turned} }} {{ split {turned} {turned} }} }}{plainly}; {{ assumption | arith }}"),
            1 => format!("have whole \"{c} * (if {p} then 1 else 0) * {x} <= {}\" {{ {near}; apply signed_low {{ assumption }} {turned} }}{plainly}; {{ assumption | arith }}", half - 1),
            2 => format!("have whole \"{c} * (if {q} then 1 else 0) * (DIFF 18446744073709551615 {x} + 1) <= {half}\" {{ {near}; apply signed_high {{ assumption }} {{ assumption }} {turned} }}{plainly}; {{ assumption | arith }}"),
            _ => ARITH.into(),
        };
        self.learn(s, fact, &proof);
        true
    }

    fn same_tests(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let tests = atoms.iter().filter_map(|&x| match self.flow.node(x) {
            Node::Decide(a, op, b) => Some((x, Fact(a, op, b))),
            _ => None,
        });
        let tests = tests.collect::<Vec<_>>();
        let laned = |f: &Fact| {
            [f.0, f.2]
                .iter()
                .any(|&x| matches!(self.flow.node(x), Node::Lane(..)))
        };
        let (lanes, plains): (Vec<_>, Vec<_>) = tests.into_iter().partition(|(_, f)| laned(f));
        for &(x, f) in &lanes {
            for &(y, g) in &plains {
                let fact = Fact(x, Cmp::Eq, y);
                if s.reduced.contains(&(x, 0)) || self.flow.entails(&s.facts, fact) {
                    continue;
                }
                let sides = [(f, g), (f.invert(), g.invert())];
                let same = sides.into_iter().all(|(given, then)| {
                    let mut facts = s.facts.clone();
                    facts.push(given);
                    self.flow.entails(&facts, then)
                });
                if !same {
                    continue;
                }
                s.reduced.insert((x, 0));
                let proof = format!("apply same_bit {{ intro; {ARITH} }} {{ intro; {ARITH} }}");
                self.learn(s, fact, &proof);
                return true;
            }
        }
        false
    }

    fn turned_over(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Wrap(whole) = self.flow.node(x) else {
            return false;
        };
        let max = self.flow.constant(u64::MAX);
        let one = self.flow.constant(1);
        let past = self.flow.term(Node::Add(x, max));
        let past = self.flow.term(Node::Add(past, one));
        let least = self.flow.term(Node::Add(max, one));
        let sides = [
            (Fact(whole, Cmp::Le, max), Fact(x, Cmp::Eq, whole)),
            (Fact(least, Cmp::Le, whole), Fact(past, Cmp::Eq, whole)),
        ];
        if s.reduced.contains(&(x, 1))
            || sides.iter().any(|side| self.flow.entails(&s.facts, side.1))
        {
            return false;
        }
        let twice = self.flow.term(Node::Add(max, max));
        if !self.flow.entails(&s.facts, Fact(whole, Cmp::Le, twice)) {
            return false;
        }
        let dead = sides.map(|(a, b)| {
            let mut facts = s.facts.clone();
            facts.extend([a, b]);
            self.flow.inconsistent(&facts)
        });
        let fact = match dead {
            [true, _] => sides[1].1,
            [false, true] => sides[0].1,
            [false, false] => return false,
        };
        s.reduced.insert((x, 1));
        let shown = self.flow.show(whole, &plain);
        let mut parts = Vec::new();
        self.factors_of(whole, &mut parts);
        if let Node::Add(a, b) = self.flow.node(whole) {
            self.factors_of(a, &mut parts);
            self.factors_of(b, &mut parts);
        }
        let test = parts.into_iter().find(|&x| self.is_bit(x));
        let close = test.map_or(ARITH.to_string(), |x| {
            let test = self.flow.show(x, &plain);
            format!("{{ {ARITH} | {{ cases \"{test} = 0\" >> {ARITH} }} }}")
        });
        let proof = format!("have sides \"({shown} <= 18446744073709551615 /\\ MOD {shown} 18446744073709551616 = {shown}) \\/ (18446744073709551616 <= {shown} /\\ MOD {shown} 18446744073709551616 + 18446744073709551615 + 1 = {shown})\" {{ apply wrap_sides; {ARITH} }}; cases sides >> {close}");
        self.learn(s, fact, &proof);
        true
    }

    pub(super) fn levelled(
        flow: &Flow,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
    ) -> Option<String> {
        let fact = goal.goal;
        let mut keys = BTreeSet::new();
        flow.keys(fact.0, &mut keys);
        flow.keys(fact.2, &mut keys);
        let has = |test: fn(&Node) -> bool| keys.iter().any(|&x| test(&flow.node(x)));
        let plain = !has(|n| matches!(n, Node::Spec(..)));
        let lanes = has(|n| matches!(n, Node::Lane(..)));
        let plain = plain && lanes && fact.1 == Cmp::Eq;
        let own = has(|n| matches!(n, Node::Bits(Logic::Extend, ..)));
        let own = own || matches!(flow.node(fact.0), Node::Lane(Act::At, ..));
        if plain && own && flow.turning {
            let mut flow = flow.clone();
            let mut near = known.clone();
            near.claims.retain(|c| {
                let mut used = BTreeSet::new();
                for fact in c.guards.iter().chain([&c.goal]) {
                    flow.keys(fact.0, &mut used);
                    flow.keys(fact.2, &mut used);
                }
                let far = |n: Node| match n {
                    Node::Spec(..) | Node::Decide(..) | Node::Lane(..) => true,
                    n => matches!(n, Node::Bits(Logic::Extend, ..)),
                };
                !used.iter().any(|&x| far(flow.node(x)))
            });
            let solver = Solver {
                limit: 400,
                open: true,
                ..Solver::new(&mut flow)
            };
            return solver.prove(&near, base, goal);
        }
        let shaped = has(|n| matches!(n, Node::Spec(..))) && has(|n| matches!(n, Node::Wrap(_)));
        let shaped = shaped && goal.bound.is_none() && fact.1 == Cmp::Eq;
        if !shaped || !flow.laned() || !flow.signs() {
            return None;
        }
        let mut flow = flow.clone();
        let solver = Solver {
            level: true,
            limit: 200,
            ..Solver::new(&mut flow)
        };
        solver.prove(known, base, goal)
    }

    pub(super) fn balance(&mut self, mut s: State, goal: Fact, splits: usize) -> bool {
        if s.aims.is_empty() {
            self.flow.keys(goal.0, &mut s.aims);
            self.flow.keys(goal.2, &mut s.aims);
        }
        loop {
            self.steps += 1;
            if self.stopped() {
                return false;
            }
            if s.facts.contains(&goal) || self.flow.inconsistent(&s.facts) {
                self.line(ARITH);
                return true;
            }
            if self.balanced(&mut s, goal) || self.answered(&mut s) {
                continue;
            }
            let atoms = self.atoms(&s.facts[s.own..], goal);
            let mut pending = Vec::new();
            let mut progress = false;
            for &x in &atoms {
                match self.flow.node(x) {
                    Node::Spec(..) if s.aims.contains(&x) => {
                        progress |= self.unfold(&mut s, x, &mut pending);
                    }
                    Node::Decide(..) => progress |= self.vector(&mut s, x),
                    Node::Mul(..) => progress |= self.vector(&mut s, x) | self.scaled(&mut s, x),
                    Node::Bits(Logic::Extend | Logic::Flip, ..) => {
                        progress |= self.bound(&mut s, x);
                    }
                    Node::Wrap(_) => progress |= self.turned_over(&mut s, x),
                    _ => {}
                }
            }
            if progress || atoms.iter().any(|&x| self.sides_of(&mut s, &atoms, x)) {
                continue;
            }
            let one = self.flow.constant(1);
            let full = atoms.iter().find_map(|&x| {
                let mut all = Vec::new();
                self.factors_of(x, &mut all);
                let whole = Fact(x, Cmp::Eq, one);
                let bits = !all.is_empty() && all.iter().all(|&f| self.is_bit(f));
                let known = s.facts.contains(&whole) || !self.flow.entails(&s.facts, whole);
                (bits && !known).then_some(whole)
            });
            if let Some(full) = full {
                self.learn(&mut s, full, ARITH);
                continue;
            }
            if splits == 0 {
                return false;
            }
            let guards = s.rules.iter().flat_map(|(_, claim)| claim.guards.clone());
            let guards = guards.collect::<Vec<_>>();
            let zero = self.flow.constant(0);
            let signs = atoms.iter().filter_map(|&x| {
                let mut all = Vec::new();
                self.factors_of(x, &mut all);
                let bits = all.iter().all(|&f| self.is_bit(f));
                let low = all.iter().any(|&f| self.side_of(f).is_some_and(|s| !s.1));
                (bits && low).then_some(Fact(x, Cmp::Eq, zero))
            });
            let mut signs = signs.collect::<Vec<_>>();
            signs.reverse();
            let open = |f: &Fact| {
                !self.flow.entails(&s.facts, *f) && !self.flow.entails(&s.facts, f.invert())
            };
            let Some(guard) = guards.into_iter().chain(signs).find(open) else {
                return false;
            };
            return self.split(&s, guard, goal, splits);
        }
    }

    fn answered(&mut self, s: &mut State) -> bool {
        let found = s.rules.iter().find(|(_, claim)| {
            claim.bound.is_none()
                && !s.facts.contains(&claim.goal)
                && claim.guards.iter().all(|&g| self.flow.entails(&s.facts, g))
        });
        let Some((name, goal)) = found.map(|(name, claim)| (name.clone(), claim.goal)) else {
            return false;
        };
        self.learn(s, goal, &format!("apply {name} >> {ARITH}"));
        true
    }

    pub(super) fn balanced(&mut self, s: &mut State, goal: Fact) -> bool {
        if s.facts.contains(&goal) || !self.flow.balances(&s.facts, goal) {
            return false;
        }
        self.learn(s, goal, ARITH);
        true
    }

    pub(super) fn signed_parts(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        atoms.iter().any(|&x| self.masked_value(s, x))
            || atoms.iter().any(|&x| self.sides_of(s, atoms, x))
            || self.same_tests(s, atoms)
            || atoms.iter().any(|&x| self.turned_over(s, x))
    }
}
