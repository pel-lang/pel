use super::spec::Tree;
use super::{plain, Claim, Fact, Flow, Node, Path, Slot, Term};
use crate::model::Cmp;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const STEPS: usize = 2000;
const CUT: usize = 60;
const DOMAIN: u64 = 64;
const SPLITS: usize = 24;

#[derive(Clone, Default)]
pub(super) struct Known {
    pub claims: Vec<Claim>,
    pub cases: Vec<Vec<Path>>,
}

impl Known {
    pub fn texts(&self, flow: &Flow, names: super::Names) -> Vec<String> {
        let mut out = self
            .claims
            .iter()
            .map(|c| flow.announce(c, names))
            .collect::<Vec<_>>();
        out.extend(self.cases.iter().map(|c| choice(flow, c, names)));
        out
    }

    pub fn facts(&self) -> Vec<Fact> {
        self.claims
            .iter()
            .filter(|c| c.is_plain())
            .map(|c| c.goal)
            .collect()
    }
}

fn conjunction(flow: &Flow, path: &Path, names: super::Names) -> String {
    let facts = path.facts.iter().map(|&f| flow.state(f, names));
    let inner = path.inner.iter().map(|c| choice(flow, c, names));
    let parts = facts.chain(inner).collect::<Vec<_>>();
    format!("({})", parts.join(" /\\ "))
}

pub(super) fn choice(flow: &Flow, paths: &[Path], names: super::Names) -> String {
    let parts = paths
        .iter()
        .map(|p| conjunction(flow, p, names))
        .collect::<Vec<_>>();
    format!("({})", parts.join(" \\/ "))
}

#[derive(Clone)]
struct State {
    facts: Vec<Fact>,
    rules: Vec<(String, Claim)>,
    cases: Vec<(String, Vec<Path>)>,
    opened: BTreeSet<Term>,
    reduced: BTreeSet<(Term, u64)>,
    used: BTreeSet<(usize, Term)>,
    tried: Vec<Fact>,
    inside: bool,
}

pub(super) struct Solver<'a> {
    flow: &'a mut Flow,
    out: String,
    count: usize,
    steps: usize,
    limit: usize,
}

const ARITH: &str = "{ assumption | arith | { diffs; arith } | close | simp }";

impl<'a> Solver<'a> {
    pub fn new(flow: &'a mut Flow) -> Self {
        Self {
            flow,
            out: String::new(),
            count: 0,
            steps: 0,
            limit: STEPS,
        }
    }

    pub fn prove(mut self, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        let mut state = State {
            facts: base.to_vec(),
            rules: Vec::new(),
            cases: Vec::new(),
            opened: BTreeSet::new(),
            reduced: BTreeSet::new(),
            used: BTreeSet::new(),
            tried: Vec::new(),
            inside: false,
        };
        state.facts.extend(known.facts());
        for claim in known.claims.iter().filter(|c| !c.is_plain()) {
            let name = self.fresh("rule");
            let text = self.flow.announce(claim, &plain);
            self.line(&format!("have {name} \"{text}\" {{ assumption }}"));
            state.rules.push((name, claim.clone()));
        }
        for paths in &known.cases {
            let name = self.fresh("path");
            let text = choice(self.flow, paths, &plain);
            self.line(&format!("have {name} \"{text}\" {{ assumption }}"));
            state.cases.push((name, paths.clone()));
        }
        if let Some((p, lo, hi)) = goal.bound {
            let x = self.flow.term(Node::Param(p));
            state.facts.push(Fact(lo, Cmp::Le, x));
            state.facts.push(Fact(x, Cmp::Lt, hi));
        }
        state.facts.extend(&goal.guards);
        self.attempt(state, goal.goal, SPLITS).then_some(self.out)
    }

    fn fresh(&mut self, stem: &str) -> String {
        self.count += 1;
        format!("{stem}{}", self.count)
    }

    fn line(&mut self, text: &str) {
        self.out.push_str("  ");
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn state(&self, f: Fact) -> String {
        self.flow.state(f, &plain)
    }

    fn atoms(&self, facts: &[Fact], goal: Fact) -> Vec<Term> {
        fn visit(flow: &Flow, x: Term, seen: &mut BTreeSet<Term>, out: &mut Vec<Term>) {
            if !seen.insert(x) {
                return;
            }
            match flow.node(x) {
                Node::Num(_) | Node::Arg(_) | Node::Param(_) | Node::Answer => {}
                Node::Load(_, index, _) => {
                    visit(flow, index, seen, out);
                    out.push(x);
                }
                Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                    visit(flow, a, seen, out);
                    visit(flow, b, seen, out);
                }
                Node::Wrap(a) | Node::Pow2(a) => {
                    visit(flow, a, seen, out);
                    out.push(x);
                }
                Node::Div(a, b) | Node::Mod(a, b) | Node::Bits(_, a, b) => {
                    visit(flow, a, seen, out);
                    visit(flow, b, seen, out);
                    out.push(x);
                }
                Node::Decide(a, _, b) => {
                    visit(flow, a, seen, out);
                    visit(flow, b, seen, out);
                    out.push(x);
                }
                Node::Spec(_, list) => {
                    for actual in &flow.lists[list] {
                        match *actual {
                            super::Actual::Slice(_, a, b) => {
                                visit(flow, a, seen, out);
                                visit(flow, b, seen, out);
                            }
                            super::Actual::Scalar(a) => visit(flow, a, seen, out),
                        }
                    }
                    out.push(x);
                }
            }
        }
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for f in std::iter::once(&goal).chain(facts.iter().rev()) {
            visit(self.flow, f.0, &mut seen, &mut out);
            visit(self.flow, f.2, &mut seen, &mut out);
        }
        out
    }

    fn attempt(&mut self, mut s: State, goal: Fact, splits: usize) -> bool {
        loop {
            self.steps += 1;
            if self.steps > self.limit {
                return false;
            }
            if self.flow.entails(&s.facts, goal) || self.flow.inconsistent(&s.facts) {
                self.line(ARITH);
                return true;
            }
            let atoms = self.atoms(&s.facts, goal);
            let mut pending = Vec::new();
            let mut choices = Vec::new();
            let mut progress = false;
            for &x in &atoms {
                progress |= self.reduce(&mut s, x);
            }
            if progress {
                continue;
            }
            for &x in &atoms {
                progress |= self.unfold(&mut s, x, &mut pending);
                progress |= self.bound(&mut s, x);
                progress |= self.evaluate(&mut s, x);
            }
            progress = progress || self.instantiate(&mut s, &atoms, &mut choices);
            progress = progress || self.congruence(&mut s, &atoms);
            if progress {
                continue;
            }
            if splits == 0 {
                return false;
            }
            pending.sort_by_key(|&f| self.fact_keys(f).len());
            for &guard in &pending {
                let mut deeper = Vec::new();
                for x in self.atoms(&[], guard) {
                    progress |= self.unfold(&mut s, x, &mut deeper);
                    progress |= self.bound(&mut s, x);
                    progress |= self.evaluate(&mut s, x);
                }
                if progress || self.cut(&mut s, guard) {
                    progress = true;
                    break;
                }
                if choices.is_empty() {
                    choices.push(deeper.first().copied().unwrap_or(guard));
                    if !s.inside {
                        break;
                    }
                }
            }
            if progress {
                continue;
            }
            let near = choices.first().copied().unwrap_or(goal);
            let at = self.relevant(&s, near);
            let guided = s.inside && at.is_some();
            if let Some(&guard) = choices.first().filter(|_| !guided) {
                let text = self.state(guard);
                self.line(&format!("cases \"{text}\""));
                for side in [guard, guard.invert()] {
                    let mut next = s.clone();
                    self.line("{");
                    let name = self.fresh("side");
                    let text = self.state(side);
                    self.line(&format!("have {name} \"{text}\" {ARITH}"));
                    next.facts.push(side);
                    if !self.attempt(next, goal, splits - 1) {
                        return false;
                    }
                    self.line("}");
                }
                return true;
            }
            if s.inside && at.is_none() {
                return false;
            }
            if s.cases.is_empty() {
                return match self.domain(&s, &atoms) {
                    Some((x, last)) => self.enumerate(&s, x, (0, last), goal, splits - 1),
                    None => false,
                };
            }
            let last = s.cases.len() - 1;
            let (name, paths) = s.cases.remove(at.unwrap_or(last));
            return self.divide(&s, &name, &paths, goal, splits - 1);
        }
    }

    fn fact_keys(&self, f: Fact) -> BTreeSet<Term> {
        let mut out = BTreeSet::new();
        self.flow.keys(f.0, &mut out);
        self.flow.keys(f.2, &mut out);
        out
    }

    fn relevant(&self, s: &State, near: Fact) -> Option<usize> {
        let mut wanted = self.fact_keys(near);
        for &f in s.facts.iter().filter(|f| f.1 == Cmp::Eq) {
            if wanted.contains(&f.0) || wanted.contains(&f.2) {
                wanted.extend(self.fact_keys(f));
            }
        }
        s.cases.iter().rposition(|(_, paths)| {
            paths
                .iter()
                .any(|p| p.mentions(&|f| !self.fact_keys(f).is_disjoint(&wanted)))
        })
    }

    fn cut(&mut self, s: &mut State, guard: Fact) -> bool {
        if s.inside || s.tried.contains(&guard) || self.relevant(s, guard).is_none() {
            return false;
        }
        s.tried.push(guard);
        for side in [guard, guard.invert()] {
            let mark = self.out.len();
            let (limit, steps) = (self.limit, self.steps);
            self.limit = (steps + CUT).min(limit);
            let name = self.fresh("cut");
            let text = self.state(side);
            self.line(&format!("have {name} \"{text}\""));
            self.line("{");
            let mut next = s.clone();
            next.inside = true;
            let found = self.attempt(next, side, 6);
            self.limit = limit;
            if found {
                self.line("}");
                s.facts.push(side);
                return true;
            }
            self.steps = steps;
            self.out.truncate(mark);
        }
        false
    }

    fn divide(&mut self, s: &State, name: &str, paths: &[Path], goal: Fact, splits: usize) -> bool {
        self.line(&format!("cases {name}"));
        for path in paths {
            self.line("{");
            let mut next = s.clone();
            next.facts.extend(&path.facts);
            for inner in &path.inner {
                let name = self.fresh("path");
                let text = choice(self.flow, inner, &plain);
                self.line(&format!("have {name} \"{text}\" {{ assumption }}"));
                next.cases.push((name, inner.clone()));
            }
            if !self.attempt(next, goal, splits) {
                return false;
            }
            self.line("}");
        }
        true
    }

    fn learn(&mut self, s: &mut State, fact: Fact, proof: &str) {
        let name = self.fresh("fact");
        let text = self.state(fact);
        self.line(&format!("have {name} \"{text}\" {{ {proof} }}"));
        s.facts.push(fact);
    }

    fn value(&self, s: &State, x: Term) -> Option<u64> {
        self.flow.number(x).or_else(|| {
            s.facts.iter().find_map(|&Fact(a, op, b)| match op {
                Cmp::Eq if a == x => self.flow.number(b),
                Cmp::Eq if b == x => self.flow.number(a),
                _ => None,
            })
        })
    }

    fn evaluate(&mut self, s: &mut State, x: Term) -> bool {
        if self.value(s, x).is_some() {
            return false;
        }
        let args = match self.flow.node(x) {
            Node::Div(a, b) | Node::Mod(a, b) | Node::Bits(_, a, b) => vec![a, b],
            Node::Pow2(a) => vec![a],
            _ => return false,
        };
        let mut known = Vec::new();
        for &a in &args {
            let Some(n) = self.value(s, a) else {
                return false;
            };
            known.push(self.flow.constant(n));
        }
        let node = match self.flow.node(x) {
            Node::Div(..) => Node::Div(known[0], known[1]),
            Node::Mod(..) => Node::Mod(known[0], known[1]),
            Node::Bits(op, ..) => Node::Bits(op, known[0], known[1]),
            _ => Node::Pow2(known[0]),
        };
        let result = self.flow.term(node);
        if self.flow.number(result).is_none() {
            return false;
        }
        let mut proof = String::new();
        let mut names = Vec::new();
        for (a, n) in args.into_iter().zip(known) {
            if a != n {
                let name = self.fresh("even");
                let text = self.state(Fact(a, Cmp::Eq, n));
                write!(proof, "have {name} \"{text}\" {{ assumption | arith }}; ").unwrap();
                names.push(name);
            }
        }
        if !names.is_empty() {
            write!(proof, "rewrite [{}]; ", names.join(", ")).unwrap();
        }
        proof.push_str("simp [pow2_num]");
        self.learn(s, Fact(x, Cmp::Eq, result), &proof);
        true
    }

    fn domain(&self, s: &State, atoms: &[Term]) -> Option<(Term, u64)> {
        let mut found = None;
        for &x in atoms {
            let inner = match self.flow.node(x) {
                Node::Pow2(a) => a,
                Node::Bits(_, a, _) => a,
                _ => continue,
            };
            if self.value(s, inner).is_some() {
                continue;
            }
            let limit = s.facts.iter().filter_map(|&Fact(a, op, b)| match op {
                Cmp::Le if a == inner => self.flow.number(b),
                Cmp::Lt if a == inner => self.flow.number(b)?.checked_sub(1),
                Cmp::Ge if b == inner => self.flow.number(a),
                Cmp::Gt if b == inner => self.flow.number(a)?.checked_sub(1),
                _ => None,
            });
            let Some(limit) = limit.min().filter(|&n| n < DOMAIN) else {
                continue;
            };
            if found.is_none_or(|(_, best)| limit < best) {
                found = Some((inner, limit));
            }
        }
        found
    }

    fn enumerate(
        &mut self,
        s: &State,
        x: Term,
        (low, high): (u64, u64),
        goal: Fact,
        splits: usize,
    ) -> bool {
        if low == high {
            let n = self.flow.constant(low);
            let mut next = s.clone();
            self.learn(&mut next, Fact(x, Cmp::Eq, n), "arith");
            return self.attempt(next, goal, splits);
        }
        let middle = low + (high - low) / 2;
        let n = self.flow.constant(middle);
        let below = Fact(x, Cmp::Le, n);
        let text = self.state(below);
        self.line(&format!("cases \"{text}\""));
        for (fact, range) in [(below, (low, middle)), (below.invert(), (middle + 1, high))] {
            self.line("{");
            let mut next = s.clone();
            self.learn(&mut next, fact, ARITH);
            if !self.flow.inconsistent(&next.facts) {
                if !self.enumerate(&next, x, range, goal, splits) {
                    return false;
                }
            } else {
                self.line(ARITH);
            }
            self.line("}");
        }
        true
    }

    fn settled(&self, s: &State, x: Term) -> bool {
        self.forms(s, x).into_iter().any(|form| {
            let mut keys = BTreeSet::new();
            self.flow.keys(form, &mut keys);
            !keys
                .iter()
                .any(|&x| matches!(self.flow.node(x), Node::Spec(..)))
        })
    }

    fn forms(&self, s: &State, x: Term) -> Vec<Term> {
        let mut forms = vec![x];
        let mut at = 0;
        while let Some(&from) = forms.get(at) {
            at += 1;
            for &Fact(c, _, d) in s.facts.iter().filter(|f| f.1 == Cmp::Eq) {
                for (x, y) in [(c, d), (d, c)] {
                    if x == from && !forms.contains(&y) {
                        forms.push(y);
                    }
                }
            }
        }
        forms
    }

    fn reduce(&mut self, s: &mut State, x: Term) -> bool {
        let (Node::Div(a, b) | Node::Mod(a, b)) = self.flow.node(x) else {
            return false;
        };
        let Some(n) = self.flow.number(b).filter(|n| *n > 0) else {
            return false;
        };
        if s.reduced.contains(&(a, n)) {
            return false;
        }
        for form in self.forms(s, a) {
            let Some((whole, rest)) = self.flow.split(form, n) else {
                continue;
            };
            let quotient = self.flow.term(Node::Div(a, b));
            let left = self.flow.term(Node::Mod(a, b));
            if rest == a || whole == quotient || rest == left {
                continue;
            }
            if !self.flow.entails(&s.facts, Fact(rest, Cmp::Lt, b)) {
                continue;
            }
            s.reduced.insert((a, n));
            let [from, whole_text, rest_text] = [a, whole, rest].map(|x| self.flow.show(x, &plain));
            for (term, rule, value) in [(quotient, "div", whole), (left, "mod", rest)] {
                if term != value {
                    self.learn(s, Fact(term, Cmp::Eq, value), &format!("apply arith_{rule} \"{from}\" \"{n}\" \"{whole_text}\" \"{rest_text}\" >> {ARITH}"));
                }
            }
            return true;
        }
        false
    }

    fn bound(&mut self, s: &mut State, x: Term) -> bool {
        let mut progress = false;
        for axiom in self.flow.axioms(x) {
            if s.facts.contains(&axiom.fact)
                || axiom.guard.is_some_and(|g| !self.flow.entails(&s.facts, g))
            {
                continue;
            }
            self.learn(s, axiom.fact, &axiom.proof);
            progress = true;
        }
        progress
    }

    fn unfold(&mut self, s: &mut State, x: Term, pending: &mut Vec<Fact>) -> bool {
        if let Node::Decide(a, op, b) = self.flow.node(x) {
            if s.opened.contains(&x) {
                return false;
            }
            let fact = Fact(a, op, b);
            let (n, rule) = if self.flow.entails(&s.facts, fact) {
                (1, "take_yes")
            } else if self.flow.entails(&s.facts, fact.invert()) {
                (0, "take_no")
            } else {
                pending.push(fact);
                return false;
            };
            s.opened.insert(x);
            let value = self.flow.constant(n);
            self.learn(
                s,
                Fact(x, Cmp::Eq, value),
                &format!("apply {rule} {ARITH} {{ rewrite [reflexive] }}"),
            );
            return true;
        }
        let Node::Spec(k, list) = self.flow.node(x) else {
            return false;
        };
        if s.opened.contains(&x) || s.opened.len() > 60 || self.settled(s, x) {
            return false;
        }
        let def = self.flow.specs[k].clone();
        let mut words = self.flow.words(list, &plain);
        let (kind, tree, before) = match def.descent {
            None => ("next", def.step.clone(), None),
            Some(w) => {
                let Some(at) = self.flow.actual_word(list, w) else {
                    return false;
                };
                let zero = self.flow.constant(0);
                let form = self
                    .forms(s, at)
                    .into_iter()
                    .find(|&x| match self.flow.node(x) {
                        Node::Num(n) => n > 0,
                        Node::Add(_, c) => self.flow.number(c).is_some_and(|c| c > 0),
                        _ => false,
                    });
                match self.flow.node(form.unwrap_or(at)) {
                    Node::Num(n) if n > 0 => {
                        let less = self.flow.constant(n - 1);
                        ("next", def.step.clone(), Some((w, less)))
                    }
                    Node::Add(y, c) if self.flow.number(c).is_some_and(|c| c > 0) => {
                        let c = self.flow.number(c).unwrap();
                        let less = self.flow.constant(c - 1);
                        let less = self.flow.term(Node::Add(y, less));
                        ("next", def.step.clone(), Some((w, less)))
                    }
                    _ if self.flow.entails(&s.facts, Fact(at, Cmp::Eq, zero)) => {
                        ("zero", def.base.clone().expect("base case"), None)
                    }
                    _ => return false,
                }
            }
        };
        let mut at = &tree;
        let mut index = 0;
        let mut guards = Vec::new();
        let leaf = loop {
            match at {
                Tree::Leaf(x) => break *x,
                Tree::Test(fact, yes, no) => {
                    let mut real = |x: Term| self.flow.rebase(x, list, before);
                    let real = Fact(real(fact.0), fact.1, real(fact.2));
                    if self.flow.entails(&s.facts, real) {
                        guards.push((*fact, true));
                        at = yes;
                    } else if self.flow.entails(&s.facts, real.invert()) {
                        guards.push((*fact, false));
                        index += yes.count();
                        at = no;
                    } else {
                        pending.push(real);
                        return false;
                    }
                }
            }
        };
        s.opened.insert(x);
        let value = self.flow.rebase(leaf, list, before);
        let shown = self.flow.applied(k, &words);
        let mut args = Vec::new();
        let mut call = shown.clone();
        if let Some(w) = def.descent {
            let zero = kind == "zero";
            let whole = if zero {
                "0".to_string()
            } else {
                let less = self.flow.show(before.unwrap().1, &plain);
                args.push(less.clone());
                let whole = format!("({less} + 1)");
                words[w] = less;
                whole
            };
            let mut unfolded = words.clone();
            unfolded[w] = whole.clone();
            call = self.flow.applied(k, &unfolded);
            if call != shown {
                let old = self
                    .flow
                    .show(self.flow.actual_word(list, w).unwrap(), &plain);
                let name = self.fresh("same");
                self.line(&format!("have {name} \"{shown} = {call}\" {{ have even \"{old} = {whole}\" {{ arith }}; rewrite [even] }}"));
            }
        }
        args.push("h".into());
        args.extend(
            words
                .iter()
                .enumerate()
                .filter(|(w, _)| Some(*w) != def.descent)
                .map(|(_, t)| t.clone()),
        );
        let names = |slot: Slot| match slot {
            Slot::Arg(k) if k >= super::spec::FORMAL => words[k - super::spec::FORMAL].clone(),
            slot => plain(slot),
        };
        let raw = self.flow.show(leaf, &names);
        let given = args.iter().map(|a| format!(" \"{a}\"")).collect::<String>();
        let rule = format!("{}_{kind}_{index}", def.name);
        let close = format!(" {ARITH}").repeat(guards.len());
        let name = self.fresh("open");
        self.line(&format!(
            "have {name} \"{call} = {raw}\" {{ apply {rule}{given}{close} }}"
        ));
        let fact = Fact(x, Cmp::Eq, value);
        let text = self.state(fact);
        if text != format!("({call} = {raw})") {
            let opened = name;
            let name = self.fresh("fact");
            self.line(&format!(
                "have {name} \"{text}\" {{ arith | {{ simp [add_assoc] >> arith }} | {{ rewrite [{opened}]; simp [add_assoc] }} }}"
            ));
        }
        s.facts.push(fact);
        true
    }

    fn matches(&mut self, pattern: Term, p: usize, x: Term) -> Option<Term> {
        match self.flow.node(pattern) {
            Node::Param(q) if q == p => Some(x),
            Node::Add(a, b) => {
                let (inner, shift) = if self.flow.node(a) == Node::Param(p) {
                    (a, b)
                } else {
                    (b, a)
                };
                if self.flow.node(inner) != Node::Param(p) {
                    return None;
                }
                match self.flow.node(x) {
                    Node::Add(y, c) if c == shift => Some(y),
                    Node::Add(y, c) if y == shift => Some(c),
                    _ => {
                        let (n, c) = (self.flow.number(x)?, self.flow.number(shift)?);
                        Some(self.flow.constant(n.checked_sub(c)?))
                    }
                }
            }
            _ => None,
        }
    }

    fn triggers(&self, claim: &Claim, p: usize) -> Vec<Term> {
        self.atoms(&claim.guards, claim.goal)
            .into_iter()
            .filter(|x| self.flow.free[x.0].contains(&p))
            .collect()
    }

    fn instantiate(&mut self, s: &mut State, atoms: &[Term], pending: &mut Vec<Fact>) -> bool {
        let mut progress = false;
        for index in 0..s.rules.len() {
            let (name, claim) = s.rules[index].clone();
            let mut choices = BTreeSet::new();
            match claim.bound {
                None => {
                    choices.insert(self.flow.constant(0));
                }
                Some((p, ..)) => {
                    for trigger in self.triggers(&claim, p) {
                        for &x in atoms {
                            let found = match (self.flow.node(trigger), self.flow.node(x)) {
                                (Node::Load(a, i, m), Node::Load(b, j, n)) if a == b && m == n => {
                                    self.matches(i, p, j)
                                }
                                (Node::Spec(f, a), Node::Spec(g, b)) if f == g => {
                                    let pairs = self.flow.lists[a]
                                        .clone()
                                        .into_iter()
                                        .zip(self.flow.lists[b].clone())
                                        .collect::<Vec<_>>();
                                    pairs.into_iter().find_map(|pair| match pair {
                                        (super::Actual::Scalar(i), super::Actual::Scalar(j)) => {
                                            self.matches(i, p, j)
                                        }
                                        _ => None,
                                    })
                                }
                                _ => None,
                            };
                            choices.extend(found);
                        }
                    }
                }
            }
            for x in choices {
                if s.used.contains(&(index, x)) || s.used.len() > 80 {
                    continue;
                }
                let map = claim
                    .bound
                    .map(|(p, ..)| BTreeMap::from([(p, x)]))
                    .unwrap_or_default();
                let mut guards = Vec::new();
                if let Some((_, lo, hi)) = claim.bound {
                    guards.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
                }
                for &g in &claim.guards {
                    guards.push(self.flow.replace_fact(g, &map));
                }
                if guards
                    .iter()
                    .any(|&g| self.flow.entails(&s.facts, g.invert()))
                {
                    s.used.insert((index, x));
                    continue;
                }
                if let Some(&g) = guards.iter().find(|&&g| !self.flow.entails(&s.facts, g)) {
                    pending.push(g);
                    continue;
                }
                s.used.insert((index, x));
                let fact = self.flow.replace_fact(claim.goal, &map);
                if s.facts.contains(&fact) {
                    continue;
                }
                let given = match claim.bound {
                    Some(_) => format!(" \"{}\"", self.flow.show(x, &plain)),
                    None => String::new(),
                };
                let close = format!(" {ARITH}").repeat(guards.len());
                self.learn(s, fact, &format!("apply {name}{given}{close}"));
                progress = true;
            }
        }
        progress
    }

    fn congruence(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        for (i, &x) in atoms.iter().enumerate() {
            for &y in &atoms[i + 1..] {
                let pairs = match (self.flow.node(x), self.flow.node(y)) {
                    (Node::Load(a, i, m), Node::Load(b, j, n)) if a == b && m == n => {
                        vec![(i, j)]
                    }
                    (Node::Div(a, b), Node::Div(c, d)) | (Node::Mod(a, b), Node::Mod(c, d)) => {
                        vec![(a, c), (b, d)]
                    }
                    (Node::Bits(o, a, b), Node::Bits(p, c, d)) if o == p => vec![(a, c), (b, d)],
                    (Node::Wrap(a), Node::Wrap(b)) | (Node::Pow2(a), Node::Pow2(b)) => vec![(a, b)],
                    (Node::Spec(f, a), Node::Spec(g, b)) if f == g => {
                        let mut out = Vec::new();
                        let mut same = true;
                        for pair in self.flow.lists[a].iter().zip(&self.flow.lists[b]) {
                            match pair {
                                (super::Actual::Slice(p, a, b), super::Actual::Slice(q, c, d))
                                    if p == q =>
                                {
                                    out.extend([(*a, *c), (*b, *d)])
                                }
                                (super::Actual::Scalar(a), super::Actual::Scalar(b)) => {
                                    out.push((*a, *b));
                                }
                                _ => same = false,
                            }
                        }
                        if !same {
                            continue;
                        }
                        out
                    }
                    _ => continue,
                };
                let fact = Fact(x, Cmp::Eq, y);
                let back = Fact(y, Cmp::Eq, x);
                if s.facts.contains(&fact) || s.facts.contains(&back) {
                    continue;
                }
                let different = pairs
                    .into_iter()
                    .filter(|(a, b)| a != b)
                    .collect::<Vec<_>>();
                if !different
                    .iter()
                    .all(|&(a, b)| self.flow.entails(&s.facts, Fact(a, Cmp::Eq, b)))
                {
                    continue;
                }
                let mut proof = String::new();
                let mut names = Vec::new();
                for (a, b) in different {
                    let name = self.fresh("even");
                    let text = self.state(Fact(a, Cmp::Eq, b));
                    write!(proof, "have {name} \"{text}\" {ARITH}; ").unwrap();
                    names.push(name);
                }
                write!(proof, "rewrite [{}]", names.join(", ")).unwrap();
                self.learn(s, fact, &proof);
                return true;
            }
        }
        false
    }
}
