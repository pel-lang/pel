use super::solve::Solver;
use super::spec::{typed, Actual, Definition, Tree, FORMAL};
use super::{plain, Claim, Fact, Flow, Names, Node, Slot, Term};
use crate::model::{Cmp, Region, Size, Width};
use crate::parse::Kind;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

mod range;

const NEEDS: usize = 6;
pub(super) const OUTSIDE: &str = "may read outside its slice";
const WIDE: usize = 24;
const BOUND: usize = 900_000;
const NEAR: &str = "{ assumption | arith | { diffs; arith } | { contradiction >> absurd } }";

#[derive(Clone, Debug)]
pub(super) enum End {
    Known(Term),
    Num(u64),
    Add(Box<[End; 2]>),
    Mul(Box<[End; 2]>),
}

#[derive(Clone, Default, Debug)]
pub(super) struct Carry {
    pub needs: Vec<Claim>,
    pub same: Option<String>,
    pub whole: Option<(String, Vec<(usize, End)>)>,
    pub tests: Option<Tests>,
    pub most: Option<Term>,
    pub limit: String,
    pub when: Vec<Fact>,
    pub open: String,
    pub near: Option<String>,
    pub ranges: Vec<Range>,
    pub moves: Vec<(usize, String)>,
}

pub(super) type Range = (usize, Term, Term);

#[derive(Clone, Default, Debug)]
pub(super) struct Tests {
    pub text: String,
    reach: Vec<(usize, Term)>,
    needs: Vec<Claim>,
}

struct Walk<'a> {
    this: usize,
    def: &'a Definition,
    needs: Vec<Claim>,
    calls: Vec<usize>,
    ranges: Vec<Range>,
    goal: Vec<Range>,
    count: usize,
    coarse: bool,
    exact: bool,
}

impl Walk<'_> {
    fn fresh(&mut self) -> usize {
        self.count += 1;
        self.count - 1
    }
}

const CASES: usize = 64;
const FEW: usize = 8;
const AGAIN: char = '\u{1}';

impl Definition {
    pub(super) fn case_limit(&self) -> Option<String> {
        let count = self.cases();
        let name = self.name.trim_start_matches("spec_");
        (count > CASES).then(|| format!("'{name}' has {count} cases, and the compiler finds out which elements it reads for up to {CASES}, so its value is not known to survive a write to another slice; split it into smaller specification functions"))
    }
}

impl Flow {
    pub(super) fn carry(&mut self, this: usize, def: &mut Definition) {
        if def.cases() > CASES {
            return;
        }
        self.specs.push(def.clone().into());
        self.limited(this, def);
        self.meaning(def);
        let refused = |def: &Definition, kind: &str| {
            let name = format!("{}_{kind}", def.name);
            super::cache::refused(&name)
        };
        if refused(def, "when") > 0 {
            def.carry.when.clear();
            def.carry.open.clear();
        }
        let plain = refused(def, "same");
        let loose = def.reach.take_if(|r| {
            let mut ends = r.iter().map(|x| x.1);
            def.descent.is_none() && ends.any(|x| self.loose(Fact(x, Cmp::Eq, x)))
        });
        if def.reach.is_none() {
            self.specs[this] = def.clone().into();
            let mut fine = def.clone();
            if plain == 0 {
                self.framed(this, &mut fine, false);
            }
            let count = fine.reach.as_ref().map(|_| fine.carry.needs.len());
            if count.is_none_or(|n| n > 1) {
                let mut coarse = def.clone();
                self.framed(this, &mut coarse, true);
                let needs = coarse.carry.needs.clone();
                if plain > 0
                    && needs
                        .iter()
                        .any(|n| !n.guards.is_empty() || self.loose(n.goal))
                {
                    coarse = def.clone();
                }
                let fewer = coarse.carry.needs.len() * 2;
                if coarse.reach.is_some() && count.is_none_or(|n| fewer <= n) {
                    fine = coarse;
                }
            }
            *def = fine;
        }
        if def.reach.is_none() {
            def.reach = loose;
        }
        if plain > 1 {
            def.reach = None;
            def.carry.same = None;
            def.carry.needs.clear();
        }
        if refused(def, "whole") == 0 {
            def.carry.whole = self.enclosed(this, def);
        }
        self.specs[this] = def.clone().into();
        self.parted(this, def);
        self.specs[this] = def.clone().into();
        self.ranged(this, def);
        if refused(def, "near") > 0 {
            def.carry.near = None;
            def.carry.ranges.clear();
        }
        let kept = |m: &(usize, String)| refused(def, &format!("move{}", m.0)) == 0;
        let moves = def.carry.moves.iter().filter(|m| kept(m)).cloned();
        def.carry.moves = moves.collect();
        self.specs.pop();
    }

    fn loose(&mut self, fact: Fact) -> bool {
        let gaps = self.gaps(fact);
        gaps.iter().any(|&g| !self.entails(&[], g))
    }

    pub(super) fn keeps(&self) -> bool {
        self.keeping && self.lemmas.iter().any(|l| l.keeps.is_some())
    }

    pub(super) fn framed_here(&mut self, k: usize, list: usize, facts: &[Fact]) -> bool {
        self.specs[k].reach.is_some() && self.missing(k, list, facts).is_none()
    }

    pub(super) fn unframed(&mut self, k: usize, list: usize, facts: &[Fact]) -> Option<String> {
        let (line, name) = (self.specs[k].line, &self.specs[k].name);
        let name = name.trim_start_matches("spec_").to_string();
        if self.specs[k].reach.is_none() {
            if let Some(reason) = self.specs[k].case_limit() {
                return Some(format!("line {line}: {reason}"));
            }
            return Some(format!("line {line}: '{name}' {OUTSIDE}, so its value is not known to survive a write to another slice"));
        }
        let need = self.missing(k, list, facts)?;
        let used = self.clear(&need);
        let words = used.split(|c: char| !c.is_alphanumeric() && c != '_');
        let words = words.collect::<BTreeSet<_>>();
        let free = ["k", "m", "p", "q"]
            .into_iter()
            .find(|n| !words.contains(n));
        if let Some((p, ..)) = need.bound {
            let each = self.term(Node::Param(p));
            self.entitle(each, free.unwrap_or("each"));
        }
        let need = self.clear(&need);
        Some(format!("'{name}' {OUTSIDE}, so its value is not known to survive the writes of this call; not known is `{need}`. State it, for example in the contract of the called function, or write a test that says it before the read. '{name}' stands in line {line}"))
    }

    fn missing(&mut self, k: usize, list: usize, facts: &[Fact]) -> Option<Claim> {
        let needs = self.specs[k].carry.needs.clone();
        let mut needs = needs.into_iter();
        needs.find_map(|need| self.lacks(need, list, facts))
    }

    pub(super) fn wanting(&mut self, k: usize, list: usize, facts: &[Fact]) -> Vec<Claim> {
        let needs = self.specs[k].carry.needs.clone();
        let needs = needs.into_iter();
        needs
            .filter_map(|need| self.lacks(need, list, facts))
            .collect()
    }

    fn lacks(&mut self, need: Claim, list: usize, facts: &[Fact]) -> Option<Claim> {
        let need = self.rebase_claim(&need, list, None);
        let mut near = facts.to_vec();
        near.extend(&need.guards);
        if let Some((p, lo, hi)) = need.bound {
            let x = self.term(Node::Param(p));
            near.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
        }
        if self.entails(&near, need.goal) {
            return None;
        }
        let floors = self.floors(&need.guards);
        near.extend(floors.iter().map(|f| f.0));
        (floors.is_empty() || !self.entails(&near, need.goal)).then_some(need)
    }

    pub(super) fn floors(&mut self, guards: &[Fact]) -> Vec<(Fact, Term, u64)> {
        let mut all = Vec::new();
        for &Fact(a, _, b) in guards {
            self.subterms(a, &mut all);
            self.subterms(b, &mut all);
        }
        let mut out = Vec::new();
        for x in all {
            let Node::Div(whole, by) = self.node(x) else {
                continue;
            };
            if let Some(size) = self.number(by).filter(|&n| n > 1) {
                let most = self.term(Node::Mul(x, by));
                out.push((Fact(most, Cmp::Le, whole), whole, size));
            }
        }
        out
    }

    pub(super) fn reaches_end(&mut self, this: usize, def: &Definition, x: Term) -> bool {
        let mut all = Vec::new();
        self.subterms(x, &mut all);
        all.into_iter().any(|x| {
            let Node::Sub(a, _) = self.node(x) else {
                return false;
            };
            let mut words = BTreeSet::new();
            self.measures(this, a, &mut words);
            def.bases().iter().any(|w| words.contains(&(w + 2)))
        })
    }

    pub(super) fn exact(&mut self, fact: Fact) -> Vec<Fact> {
        let mut all = Vec::new();
        self.subterms(fact.0, &mut all);
        self.subterms(fact.2, &mut all);
        let pairs = all.into_iter().filter_map(|x| match self.node(x) {
            Node::Sub(a, b) => Some(Fact(b, Cmp::Le, a)),
            _ => None,
        });
        pairs.collect()
    }

    pub(super) fn subterms(&mut self, x: Term, out: &mut Vec<Term>) {
        if out.contains(&x) {
            return;
        }
        if let Node::Spec(_, list) = self.node(x) {
            for actual in self.lists[list].clone() {
                match actual {
                    Actual::Scalar(y) => self.subterms(y, out),
                    Actual::Slice(_, _, start, len) => {
                        self.subterms(start, out);
                        self.subterms(len, out);
                    }
                }
            }
        } else {
            let mut inner = Vec::new();
            self.children(x, &mut |_, y| {
                inner.push(y);
                y
            });
            inner.into_iter().for_each(|y| self.subterms(y, out));
        }
        out.push(x);
    }

    fn given(&self, k: usize, list: usize) -> String {
        let words = self.words(list, &plain);
        let order = self.specs[k].order().into_iter();
        order.map(|w| format!(" \"{}\"", words[w])).collect()
    }

    fn mosts(&mut self, w: &mut Walk, x: Term, path: &mut Vec<Fact>) -> String {
        let mut all = Vec::new();
        self.subterms(x, &mut all);
        let mut out = String::new();
        let mut at = 0;
        while let Some(&y) = all.get(at) {
            at += 1;
            let Node::Spec(k, list) = self.node(y) else {
                continue;
            };
            if k == w.this {
                continue;
            }
            let def = &self.specs[k];
            let leaf = match (&def.step, def.descent) {
                (Tree::Leaf(x), None) if !def.least() => Some(*x),
                _ => None,
            };
            let (name, most) = (def.name.clone(), def.carry.most);
            let given = self.given(k, list);
            let mut found = Vec::new();
            if let Some(raw) = leaf {
                let leaf = self.rebase(raw, list, None);
                let own = self.own_list(k);
                let own = self.term(Node::Spec(k, own));
                found.push((
                    Fact(own, Cmp::Eq, raw),
                    Fact(y, Cmp::Eq, leaf),
                    format!("apply {name}_next_0{given}"),
                ));
                if at < 64 {
                    self.subterms(leaf, &mut all);
                }
            }
            if let Some(raw) = most {
                let most = self.rebase(raw, list, None);
                let own = self.own_list(k);
                let own = self.term(Node::Spec(k, own));
                found.push((
                    Fact(own, Cmp::Le, raw),
                    Fact(y, Cmp::Le, most),
                    format!("apply {name}_most{given}"),
                ));
            }
            for (raw, fact, rule) in found {
                if path.contains(&fact) {
                    continue;
                }
                path.push(fact);
                out.push_str(&self.adapted(w, &[(raw, fact)], list, &rule));
            }
        }
        out
    }

    fn own_list(&mut self, k: usize) -> usize {
        let mut out = Vec::new();
        let mut at = FORMAL;
        let zero = self.constant(0);
        for kind in self.specs[k].kinds.clone() {
            out.push(match kind {
                Kind::Scalar(_) => Actual::Scalar(self.term(Node::Arg(at))),
                Kind::Slice(_) => {
                    let (heap, len) = (Node::Arg(at), Node::Arg(at + 2));
                    let (heap, len) = (self.term(heap), self.term(len));
                    Actual::Slice(heap, Region(at + 1), zero, len)
                }
            });
            at += if matches!(kind, Kind::Slice(_)) { 3 } else { 1 };
        }
        self.list(out)
    }

    fn adapted(&mut self, w: &mut Walk, facts: &[(Fact, Fact)], list: usize, rule: &str) -> String {
        self.adapted_by(&mut w.count, facts, list, rule)
    }

    fn adapted_by(
        &mut self,
        count: &mut usize,
        facts: &[(Fact, Fact)],
        list: usize,
        rule: &str,
    ) -> String {
        let mut fresh = || {
            *count += 1;
            *count - 1
        };
        let words = self.words(list, &plain);
        let names = |slot: Slot| match slot {
            Slot::Arg(k) if k >= FORMAL => match words[k - FORMAL].as_str() {
                "0" => "(0)".into(),
                word => word.to_string(),
            },
            slot => plain(slot),
        };
        let raws = facts.iter().map(|f| self.state(f.0, &names));
        let raws = raws.collect::<Vec<_>>();
        let n = fresh();
        let cases = match facts.len() {
            1 => String::new(),
            _ => format!("cases fact{n}; "),
        };
        let mut out = format!(
            "have fact{n} \"{}\" {{ {rule} }}; {cases}",
            raws.join(" /\\ ")
        );
        for ((raw, real), text) in facts.iter().zip(&raws) {
            let shown = self.state(*real, &plain);
            if shown == *text {
                continue;
            }
            let mut pairs = Vec::new();
            for (a, b) in [(raw.0, real.0), (raw.2, real.2)] {
                Solver::new(self).differ(a, b, &names, &mut pairs);
            }
            let evens = pairs.iter().enumerate();
            let evens = evens.map(|(i, (a, b))| format!("have even{i} \"{a} = {b}\" {NEAR}; "));
            let evens = evens.collect::<String>();
            let rules = (0..pairs.len()).map(|i| format!("even{i}"));
            let mut rules = rules.collect::<Vec<_>>().join(", ");
            if text.contains("+ (0)") {
                rules.push_str(", add_zero");
            }
            let direct = match pairs.is_empty() {
                true => String::new(),
                false => format!(" | {{ {evens}have part \"{text}\" {{ assumption }}; unfold_at part [{rules}]; {NEAR} }}"),
            };
            let n = fresh();
            write!(out, "have fact{n} \"{shown}\" {{ {NEAR} | {{ simp [add_assoc] >> {NEAR} }}{direct} }}; ").unwrap();
        }
        out
    }

    pub(super) fn gaps(&mut self, fact: Fact) -> Vec<Fact> {
        let mut all = Vec::new();
        self.subterms(fact.0, &mut all);
        self.subterms(fact.2, &mut all);
        let gaps = all.into_iter().filter_map(|x| match self.node(x) {
            Node::Sub(a, b) => Some(Fact(b, Cmp::Le, a)),
            _ => None,
        });
        gaps.collect()
    }

    fn follows(&mut self, facts: &[Fact], goal: Fact) -> bool {
        let all = facts.iter().map(|&f| (f, self.gaps(f)));
        let mut rest = all.collect::<Vec<_>>();
        let mut sound = Vec::new();
        loop {
            let before = rest.len();
            let (ready, left) = rest
                .into_iter()
                .partition::<Vec<_>, _>(|(_, gaps)| gaps.iter().all(|&g| self.entails(&sound, g)));
            sound.extend(ready.into_iter().map(|x| x.0));
            rest = left;
            if rest.is_empty() || rest.len() == before {
                break;
            }
        }
        let gaps = self.gaps(goal);
        gaps.iter().all(|&g| self.entails(&sound, g)) && self.entails(&sound, goal)
    }

    fn exactly(&mut self, facts: &[Fact], goal: Fact, fine: bool) -> bool {
        if !self.follows(facts, goal) {
            return false;
        }
        let like = |f: &Fact| f.1 == Cmp::Le && f.2 == goal.2 && !(fine && f.0 == f.2);
        let (near, far) = facts.iter().partition::<Vec<_>, _>(|f| like(f));
        let below = |f: Fact| Fact(goal.0, Cmp::Le, f.0);
        goal.1 != Cmp::Le
            || near.is_empty()
            || near.into_iter().any(|f| self.follows(facts, below(f)))
            || self.follows(&far, goal)
    }

    fn limited(&mut self, this: usize, def: &mut Definition) {
        if def.result != Width::Word {
            return;
        }
        let bases = def.bases();
        let words = match def.descent {
            Some(d) => vec![d],
            None => {
                let ends = bases.iter().map(|w| w + 2);
                let inner = |w: &usize| !bases.iter().any(|b| (*b..b + 3).contains(w));
                ends.chain((0..def.words).filter(inner)).collect()
            }
        };
        for word in words {
            let most = self.term(Node::Arg(FORMAL + word));
            let (zero, one) = (self.constant(0), self.constant(1));
            let whole = match def.descent {
                Some(_) => self.term(Node::Add(most, one)),
                None => most,
            };
            let mut walk = Walk {
                this,
                def,
                needs: Vec::new(),
                calls: Vec::new(),
                count: 0,
                ranges: Vec::new(),
                goal: Vec::new(),
                coarse: false,
                exact: false,
            };
            let mut own = Vec::new();
            if def.descent.is_some() {
                own.push(most);
            }
            let first = match &def.base {
                Some(base) => self.capped(&mut walk, base, zero, &own, Vec::new()),
                None => Some(String::new()),
            };
            let step = self.capped(&mut walk, &def.step, whole, &own, Vec::new());
            let (Some(first), Some(step)) = (first, step) else {
                continue;
            };
            let name = &def.name;
            let vars = |skip: bool| {
                let types = typed(&def.kinds);
                let order = def.order().into_iter().skip(usize::from(skip));
                order.map(|w| types[w].clone() + " ").collect::<String>()
            };
            let formals = def.formals();
            def.carry.limit = match def.descent {
                None => format!(
                    "theorem {name}_most: !{}. {name} {} <= a{word}\nproof intro; unfold [{}]; {step} qed\n",
                    vars(false),
                    formals.join(" "),
                    def.opened()
                ),
                Some(d) => {
                    let (rest, others) = (vars(true), formals[1..].join(" "));
                    let rest = match rest.is_empty() {
                        true => rest,
                        false => format!("!{rest}. "),
                    };
                    let at = |n: &str| format!("({rest}{name} {n} {others} <= {n})");
                    let (zero, now) = (at("0"), at(&format!("a{d}")));
                    let next = at(&format!("(a{d} + 1)"));
                    format!("theorem {name}_most: !a{d}. {now}\nproof\n  have zero \"{zero}\" {{ intro; rewrite [{name}_unfold] >> {{ {first} }} }}\n  have step \"!a{d}. {now} ==> {next}\"\n  {{ intro1; intro1; have before \"{now}\" {{ assumption }}; intro; rewrite [{name}_unfold]; {step} }}\n  apply count_up >> assumption\nqed\n")
                }
            };
            def.carry.most = Some(most);
            return;
        }
    }

    fn capped(
        &mut self,
        w: &mut Walk,
        tree: &Tree,
        top: Term,
        own: &[Term],
        path: Vec<Fact>,
    ) -> Option<String> {
        match tree {
            Tree::Test(fact, yes, no) => {
                let mut near = path.clone();
                near.push(*fact);
                let yes = self.capped(w, yes, top, own, near)?;
                let mut near = path;
                near.push(fact.invert());
                let no = self.capped(w, no, top, own, near)?;
                Some(format!(
                    "apply most_if {{ intro; {yes} }} {{ intro; {no} }}"
                ))
            }
            Tree::Leaf(x) => {
                let mut path = path;
                let mut lines = self.mosts(w, *x, &mut path);
                let mut all = Vec::new();
                self.subterms(*x, &mut all);
                for y in all {
                    let Node::Spec(k, list) = self.node(y) else {
                        continue;
                    };
                    let Some(&n) = own.first().filter(|_| k == w.this) else {
                        continue;
                    };
                    let fact = Fact(y, Cmp::Le, n);
                    if path.contains(&fact) {
                        continue;
                    }
                    path.push(fact);
                    let given = self.given(k, list);
                    let given = given.split_once("\" \"").map_or("", |x| x.1);
                    let given = match given.is_empty() {
                        true => String::new(),
                        false => format!(" \"{given}"),
                    };
                    let (text, n) = (self.state(fact, &plain), w.fresh());
                    write!(lines, "have most{n} \"{text}\" {{ apply before{given} }}; ").unwrap();
                }
                self.follows(&path, Fact(*x, Cmp::Le, top))
                    .then(|| format!("{lines}{NEAR}"))
            }
        }
    }

    fn meaning(&mut self, def: &mut Definition) {
        if def.result != Width::Bool || def.descent.is_some() {
            return;
        }
        let mut facts = Vec::new();
        let mut lines = String::new();
        let mut at = &def.step;
        let null = |x: Term, flow: &Self| flow.number(x) == Some(0);
        loop {
            let (fact, rule, next) = match at {
                Tree::Test(fact, yes, no) => match (&**yes, &**no) {
                    (_, Tree::Leaf(x)) if null(*x, self) => (*fact, "if_when", yes),
                    (Tree::Leaf(x), _) if null(*x, self) => (fact.invert(), "if_unless", no),
                    _ => break,
                },
                Tree::Leaf(x) => {
                    if let Node::Decide(a, op, b) = self.node(*x) {
                        let n = facts.len();
                        let text = self.state(Fact(a, op, b), &plain);
                        write!(lines, "have part{n} \"{text} /\\ 1 = 1\" {{ apply if_when; assumption }}; cases part{n}; ").unwrap();
                        facts.push(Fact(a, op, b));
                    }
                    break;
                }
            };
            let Tree::Test(raw, ..) = at else { break };
            let text = self.side(*raw, rule == "if_when", &plain);
            let rest = self.formula(next, &plain);
            let n = facts.len();
            write!(lines, "have part{n} \"{text} /\\ {rest} = 1\" {{ apply {rule}; assumption }}; cases part{n}; ").unwrap();
            facts.push(fact);
            at = next;
        }
        if facts.is_empty() {
            return;
        }
        let texts = facts.iter().map(|f| self.state(*f, &plain));
        let texts = texts.collect::<Vec<_>>().join(" /\\ ");
        let name = &def.name;
        let types = typed(&def.kinds);
        let vars = def.order().into_iter().map(|w| types[w].clone() + " ");
        let vars = vars.collect::<String>();
        let formals = def.formals().join(" ");
        let opened = def.opened();
        def.carry.open = format!("theorem {name}_when: !{vars}. {name} {formals} = 1 ==> {texts}\nproof intro; unfold_at h1 [{opened}]; {lines}conjs >> {{ assumption | arith | {{ contradiction >> absurd }} }} qed\n");
        def.carry.when = facts;
    }

    fn parted(&mut self, this: usize, def: &mut Definition) {
        let bases = def.bases();
        if bases.len() < 2 || def.reach.is_some() && def.carry.needs.is_empty() {
            return;
        }
        for &word in &bases {
            let mut lone = def.clone();
            let rest = bases.iter().filter(|b| **b != word);
            lone.still = rest.flat_map(|&b| b..b + 3).collect();
            let mut walk = Walk {
                this,
                def: &lone,
                needs: Vec::new(),
                calls: Vec::new(),
                ranges: Vec::new(),
                goal: Vec::new(),
                count: 0,
                coarse: false,
                exact: false,
            };
            let zero = match &lone.base {
                Some(base) => self.turn(&mut walk, base, Vec::new()),
                None => Some(String::new()),
            };
            let step = self.turn(&mut walk, &lone.step, Vec::new());
            let (Some(zero), Some(step)) = (zero, step) else {
                continue;
            };
            if !walk.needs.is_empty() {
                continue;
            }
            let end = self.whole(&walk, word);
            let end = self.show(end, &plain);
            let p = word + 1;
            let text = format!("(!j. j < {end} ==> a{word} (a{p} + j) = b{word} (b{p} + j))");
            let near = vec![vec![(word, text)]; 3];
            let kind = format!("move{word}");
            let text = self.kept(&lone, &kind, &near, (&[], &BTreeMap::new()), &zero, &step);
            def.carry.moves.push((word, text));
        }
    }

    pub(super) fn hops(&mut self, k: usize, from: usize, to: usize) -> Option<Vec<(usize, usize)>> {
        let (mut now, far) = (self.lists[from].clone(), self.lists[to].clone());
        let mut out = Vec::new();
        let mut word = 0;
        for i in 0..now.len() {
            match (now[i], far[i]) {
                (Actual::Slice(m, p, a, l), Actual::Slice(n, q, b, r)) => {
                    if l != r {
                        return None;
                    }
                    if (m, p, a) != (n, q, b) {
                        self.specs[k].carry.moves.iter().find(|m| m.0 == word)?;
                        now[i] = far[i];
                        out.push((word, self.list(now.clone())));
                    }
                    word += 3;
                }
                (x, y) if x == y => word += 1,
                _ => return None,
            }
        }
        Some(out)
    }

    fn enclosed(&self, this: usize, def: &Definition) -> Option<(String, Vec<(usize, End)>)> {
        let mut apart = self.clone();
        apart.specs[this] = def.clone().into();
        let (text, ends) = apart.widened(this, def)?;
        let known = self.nodes.len();
        let ends = ends
            .into_iter()
            .map(|(w, x)| Some((w, apart.ending(known, x)?)));
        Some((text, ends.collect::<Option<_>>()?))
    }

    fn ending(&self, known: usize, x: Term) -> Option<End> {
        if x.0 < known {
            return Some(End::Known(x));
        }
        let both = |a, b| Some([self.ending(known, a)?, self.ending(known, b)?].into());
        Some(match self.node(x) {
            Node::Num(n) => End::Num(n),
            Node::Add(a, b) => End::Add(both(a, b)?),
            Node::Mul(a, b) => End::Mul(both(a, b)?),
            _ => return None,
        })
    }

    pub(super) fn end(&mut self, end: &End) -> Term {
        match end {
            End::Known(x) => *x,
            End::Num(n) => self.constant(*n),
            End::Add(parts) | End::Mul(parts) => {
                let (a, b) = (self.end(&parts[0]), self.end(&parts[1]));
                self.term(match end {
                    End::Add(_) => Node::Add(a, b),
                    _ => Node::Mul(a, b),
                })
            }
        }
    }

    fn widened(&mut self, this: usize, def: &Definition) -> Option<(String, Vec<(usize, Term)>)> {
        let reach = def.reach.clone().filter(|_| def.carry.same.is_none())?;
        let bases = def.bases();
        if def.descent.is_some() || !bases.iter().all(|w| def.lens.contains(&(w + 2))) {
            return None;
        }
        let mut all = def.clone();
        all.reach = None;
        self.framing(this, &mut all, (false, false));
        let (text, ends) = (all.carry.same?, all.reach?);
        let inside = |&(w, x): &(usize, Term)| {
            let mut ends = ends.iter().filter(|e| e.0 == w);
            ends.any(|e| self.entails(&[], Fact(x, Cmp::Le, e.1)))
        };
        if !all.carry.needs.is_empty() || reach.iter().all(inside) {
            return None;
        }
        let name = &def.name;
        let text = text.replacen(&format!("{name}_same:"), &format!("{name}_whole:"), 1);
        Some((text, ends))
    }

    fn framed(&mut self, this: usize, def: &mut Definition, coarse: bool) {
        let mut exact = def.clone();
        self.framing(this, def, (coarse, false));
        if def.reach.is_none() || def.fine && !def.carry.needs.is_empty() {
            self.framing(this, &mut exact, (coarse, true));
            if def.reach.is_none() || exact.reach.is_some() {
                *def = exact;
            }
        }
    }

    fn finer(&mut self, this: usize) -> bool {
        let def = Definition::clone(&self.specs[this]);
        if def.fine || def.carry.needs.is_empty() {
            return false;
        }
        let mut made = |coarse: bool, exact: bool| {
            let mut own = def.clone();
            own.fine = exact;
            own.reach = None;
            own.carry.needs.clear();
            self.framing(this, &mut own, (coarse, exact));
            own.reach.map(|_| own.carry.needs)
        };
        [false, true].into_iter().any(|coarse| {
            made(coarse, false).as_ref() == Some(&def.carry.needs)
                && made(coarse, true).is_some_and(|needs| needs != def.carry.needs)
        })
    }

    pub(super) fn finely(&self, open: &[(usize, String)]) -> bool {
        if open.is_empty() {
            return false;
        }
        let mut flow = self.clone();
        let mut finer = Vec::new();
        for k in 0..flow.specs.len() {
            let def = flow.specs[k].clone();
            let mut inner = Vec::new();
            for x in def.base.iter().chain([&def.step]).flat_map(Tree::terms) {
                flow.subterms(x, &mut inner);
            }
            let calls = inner.into_iter().any(|x| match flow.node(x) {
                Node::Spec(j, _) => j < k && finer[j],
                _ => false,
            });
            finer.push(calls || flow.finer(k));
        }
        let named = self.specs.iter().zip(finer).filter(|x| x.1);
        let mut names = named.map(|x| format!("{}(", x.0.name.trim_start_matches("spec_")));
        names.any(|name| open.iter().any(|(_, text)| text.contains(&name)))
    }

    fn framing(&mut self, this: usize, def: &mut Definition, (coarse, exact): (bool, bool)) {
        let bases = def.bases();
        let lens = bases.iter().map(|w| w + 2).collect::<BTreeSet<_>>();
        def.lens.extend(&lens);
        std::sync::Arc::make_mut(&mut self.specs[this])
            .lens
            .clone_from(&def.lens);
        let mut walk = Walk {
            this,
            def,
            needs: Vec::new(),
            calls: Vec::new(),
            ranges: Vec::new(),
            goal: Vec::new(),
            count: 0,
            coarse,
            exact,
        };
        let zero = match &def.base {
            Some(base) => self.turn(&mut walk, base, Vec::new()),
            None => Some(String::new()),
        };
        let first = walk.needs.len();
        let step = self.turn(&mut walk, &def.step, Vec::new());
        let (Some(zero), Some(step)) = (zero, step) else {
            return;
        };
        let (mut needs, calls) = (walk.needs, walk.calls);
        if first > 0 && def.descent.is_some() {
            return;
        }
        let mut used = BTreeSet::new();
        for need in &needs {
            self.counted_in(need, &mut used);
        }
        let steady = |list: usize| {
            let mut word = 0;
            self.lists[list].iter().all(|a| match *a {
                Actual::Slice(..) => {
                    word += 3;
                    true
                }
                Actual::Scalar(x) => {
                    word += 1;
                    let own = Node::Arg(FORMAL + word - 1);
                    Some(word - 1) == def.descent
                        || !used.contains(&(word - 1))
                        || self.node(x) == own
                }
            })
        };
        if !calls.into_iter().all(steady) {
            return;
        }
        if let Some(d) = def.descent {
            for need in &mut needs {
                if need.bound.is_some() {
                    continue;
                }
                let own = Node::Arg(FORMAL + d);
                let p = BOUND;
                let (zero, count) = (self.constant(0), self.term(Node::Arg(FORMAL + d)));
                let at = self.term(Node::Param(p));
                let mut plug =
                    |f: Fact| Fact(self.plug(f.0, own, at), f.1, self.plug(f.2, own, at));
                let guards = need.guards.iter().map(|&g| plug(g)).collect();
                *need = Claim {
                    goal: plug(need.goal),
                    guards,
                    bound: Some((p, zero, count)),
                };
            }
        }
        let weak = self.weaker(&needs, def.fine);
        if needs.len() - weak.len() > NEEDS {
            return;
        }
        let mut reach = Vec::new();
        for (w, kind) in bases.iter().zip(def.kinds.iter().filter_map(|k| match k {
            Kind::Slice(unit) => Some(*unit),
            Kind::Scalar(_) => None,
        })) {
            let len = self.term(Node::Arg(FORMAL + w + 2));
            reach.push((*w, self.scaled(len, kind)));
        }
        let text = |(w, end): &(usize, Term)| {
            let (end, p) = (self.show(*end, &plain), w + 1);
            (
                *w,
                format!("(!j. j < {end} ==> a{w} (a{p} + j) = b{w} (b{p} + j))"),
            )
        };
        let near = vec![reach.iter().map(text).collect::<Vec<_>>(); 3];
        def.carry.same = Some(self.kept(def, "same", &near, (&needs, &weak), &zero, &step));
        let needs = needs.into_iter().enumerate();
        let needs = needs.filter(|(i, _)| !weak.contains_key(i));
        def.carry.needs = needs.map(|x| x.1).collect();
        def.reach = Some(reach);
    }

    fn weaker(&mut self, needs: &[Claim], fine: bool) -> BTreeMap<usize, usize> {
        let mut out = BTreeMap::new();
        for (i, need) in needs.iter().enumerate() {
            let found = (0..needs.len()).find(|&j| {
                let other = &needs[j];
                if i == j || out.contains_key(&j) || other.bound != need.bound {
                    return false;
                }
                let mut near = need.guards.clone();
                if let Some((p, lo, hi)) = need.bound {
                    let x = self.term(Node::Param(p));
                    near.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
                }
                if !other.guards.iter().all(|&g| self.follows(&near, g)) {
                    return false;
                }
                near.push(other.goal);
                self.exactly(&near, need.goal, fine)
            });
            if let Some(j) = found {
                out.insert(i, j);
            }
        }
        for i in out.clone().into_keys() {
            while let Some(&j) = out.get(&out[&i]) {
                out.insert(i, j);
            }
        }
        out
    }

    fn counted_in(&self, need: &Claim, out: &mut BTreeSet<usize>) {
        let ends = need.bound.iter().flat_map(|b| [b.1, b.2]);
        let facts = need.guards.iter().chain([&need.goal]);
        for x in ends.chain(facts.flat_map(|f| [f.0, f.2])) {
            self.measures(usize::MAX, x, out);
        }
    }

    fn plug(&mut self, x: Term, word: Node, value: Term) -> Term {
        match self.node(x) {
            node if node == word => value,
            Node::Spec(k, list) => {
                let mut out = Vec::new();
                for actual in self.lists[list].clone() {
                    out.push(match actual {
                        Actual::Scalar(y) => Actual::Scalar(self.plug(y, word, value)),
                        Actual::Slice(m, r, a, b) => {
                            let (a, b) = (self.plug(a, word, value), self.plug(b, word, value));
                            Actual::Slice(m, r, a, b)
                        }
                    });
                }
                let list = self.list(out);
                self.term(Node::Spec(k, list))
            }
            _ => self.children(x, &mut |flow, y| flow.plug(y, word, value)),
        }
    }

    fn kept(
        &self,
        def: &Definition,
        kind: &str,
        near: &[Vec<(usize, String)>],
        (needs, weak): (&[Claim], &BTreeMap<usize, usize>),
        zero: &str,
        step: &str,
    ) -> String {
        let moved = def.moved();
        let twin = |slot: Slot| match slot {
            Slot::Arg(k) if k >= FORMAL && moved.contains(&(k - FORMAL)) => {
                format!("b{}", k - FORMAL)
            }
            slot => plain(slot),
        };
        let types = typed(&def.kinds);
        let mut binders = String::new();
        for w in (0..def.words).filter(|w| Some(*w) != def.descent) {
            binders.push_str(&types[w]);
            binders.push(' ');
        }
        for w in &moved {
            binders.push_str(&types[*w].replacen("(a", "(b", 1));
            binders.push(' ');
        }
        let call = |names: Names, count: Option<&str>| {
            let words = def.order().into_iter().map(|w| match count {
                Some(n) if Some(w) == def.descent => n.to_string(),
                _ => names(Slot::Arg(FORMAL + w)),
            });
            let words = words.collect::<Vec<_>>().join(" ");
            format!("({} {words})", def.name)
        };
        let mut body = String::new();
        for (w, text) in &near[2] {
            write!(body, "have near{w} \"{text}\" {{ assumption }}; ").unwrap();
        }
        let count = def.descent.map(|d| format!("a{d}"));
        let texts = |n: Option<&str>| {
            let all = needs.iter().map(|c| self.announce(c, &plain));
            all.map(|text| match (n, &count) {
                (Some(n), Some(count)) => {
                    let from = format!("< {count} ==>");
                    text.replacen(&from, &format!("< {n} ==>"), 1)
                }
                _ => text,
            })
            .collect::<Vec<_>>()
        };
        let statement = |n: Option<&str>, stage: usize| {
            let mut all = near[stage].iter().map(|x| x.1.clone()).collect::<Vec<_>>();
            let own = texts(n).into_iter().enumerate();
            let own = own.filter(|(i, _)| !weak.contains_key(i));
            all.extend(own.map(|x| x.1));
            all.push(format!("{} = {}", call(&plain, n), call(&twin, n)));
            format!("!{binders}. {}", all.join(" ==> "))
        };
        let whole = count.as_ref().map(|c| format!("({c} + 1)"));
        let whole = texts(whole.as_deref());
        for (i, text) in whole.iter().enumerate() {
            if !weak.contains_key(&i) {
                write!(body, "have need{i} \"{text}\" {{ assumption }}; ").unwrap();
            }
        }
        for (i, j) in weak {
            let (text, strong) = (&whole[*i], self.state(needs[*j].goal, &plain));
            let own = self.instance(&needs[*j], None);
            write!(body, "have need{i} \"{text}\" {{ intro; have strong \"{strong}\" {{ apply need{j}{own} >> {NEAR} }}; {NEAR} }}; ").unwrap();
        }
        let rest = needs.iter().enumerate().map(|(i, need)| {
            let own = self.instance(need, None);
            format!(" | {{ intro; apply need{i}{own} >> {NEAR} }}")
        });
        let rest = rest.collect::<String>();
        let step = step.replace(AGAIN, &rest);
        let name = &def.name;
        let Some(d) = def.descent else {
            let (all, opened) = (statement(None, 1), def.opened());
            return format!(
                "theorem {name}_{kind}: {all}\nproof intro; {body}unfold [{opened}]; {step} qed\n"
            );
        };
        let at = |n: &str, stage: usize| format!("({})", statement(Some(n), stage));
        let (first, now) = (at("0", 0), at(&format!("a{d}"), 1));
        let next = at(&format!("(a{d} + 1)"), 2);
        let zero = match zero.contains("if_frame") || zero.contains("back") {
            true => format!("; {zero}"),
            false => String::new(),
        };
        let mut open = String::new();
        if zero.contains("apply near") {
            for (w, text) in &near[0] {
                write!(open, "have near{w} \"{text}\" {{ assumption }}; ").unwrap();
            }
        }
        if zero.contains("apply need") {
            for (i, text) in texts(Some("0")).iter().enumerate() {
                write!(open, "have need{i} \"{text}\" {{ assumption }}; ").unwrap();
            }
        }
        format!("theorem {name}_{kind}: !a{d}. {now}\nproof\n  have zero \"{first}\" {{ intro; {open}rewrite [{name}_unfold]{zero} }}\n  have step \"!a{d}. {now} ==> {next}\"\n  {{ intro1; intro1; have before \"{now}\" {{ assumption }}; intro; {body}rewrite [{name}_unfold]; {step} }}\n  apply count_up >> assumption\nqed\n")
    }

    fn turn(&mut self, w: &mut Walk, tree: &Tree, path: Vec<Fact>) -> Option<String> {
        match tree {
            Tree::Leaf(x) => {
                let (lines, rules) = self.sides(w, &[*x], &path)?;
                Some(format!("{lines}{rules}"))
            }
            Tree::Test(fact, yes, no) => {
                let (lines, rules) = self.sides(w, &[fact.0, fact.2], &path)?;
                let mut near = path.clone();
                near.push(*fact);
                let seen = self.seen(w, *fact, &mut near);
                let yes = self.turn(w, yes, near)?;
                let mut near = path;
                let other = fact.invert();
                near.push(other);
                let given = if other.1 == Cmp::Eq {
                    let equality = self.state(other, &plain);
                    let n = w.fresh();
                    format!("have equal{n} \"{equality}\" {{ apply affirmative; assumption }}; ")
                } else {
                    String::new()
                };
                let no = self.turn(w, no, near)?;
                Some(format!("apply if_frame {{ {lines}{rules} }} {{ intro; {seen}{yes} }} {{ intro; {given}{no} }}"))
            }
        }
    }

    fn seen(&mut self, w: &mut Walk, fact: Fact, path: &mut Vec<Fact>) -> String {
        let (Node::Spec(k, list), Cmp::Eq, Some(1)) =
            (self.node(fact.0), fact.1, self.number(fact.2))
        else {
            return String::new();
        };
        let pairs = self.promised(k, list);
        if pairs.is_empty() {
            return String::new();
        }
        path.extend(pairs.iter().map(|p| p.1));
        self.promise(&mut w.count, k, list, &pairs, None)
    }

    pub(super) fn promised(&mut self, k: usize, list: usize) -> Vec<(Fact, Fact)> {
        let facts = self.specs[k].carry.when.clone().into_iter();
        let real = |f: Fact| {
            let [a, b] = [f.0, f.2].map(|x| self.rebase(x, list, None));
            (f, Fact(a, f.1, b))
        };
        facts.map(real).collect()
    }

    pub(super) fn promise(
        &mut self,
        count: &mut usize,
        k: usize,
        list: usize,
        pairs: &[(Fact, Fact)],
        rule: Option<String>,
    ) -> String {
        let (name, given) = (self.specs[k].name.clone(), self.given(k, list));
        let rule = rule.unwrap_or_else(|| format!("apply {name}_when{given}; assumption"));
        self.adapted_by(count, pairs, list, &rule)
    }

    fn sides(&mut self, w: &mut Walk, all: &[Term], path: &[Fact]) -> Option<(String, String)> {
        let mut lines = String::new();
        let mut rules = Vec::new();
        let mut path = path.to_vec();
        let base = path.len();
        let mut cells = Vec::new();
        for &x in all {
            lines.push_str(&self.mosts(w, x, &mut path));
            self.subterms(x, &mut cells);
        }
        let ranks = self.ranks(&cells, &path);
        let mut order = (0..cells.len()).collect::<Vec<_>>();
        order.sort_by_key(|&i| std::cmp::Reverse(ranks[i]));
        for i in order {
            let x = cells[i];
            let Some((known, text, proof)) = self.cell(w, x, &mut path, base)? else {
                continue;
            };
            lines.push_str(&known);
            let (own, n) = (self.show(x, &plain), w.fresh());
            write!(lines, "have cell{n} \"{own} = {text}\" {{ {proof} }}; have back{n} \"{text} = {own}\" {{ rewrite [cell{n}] }}; ").unwrap();
            rules.push((i, format!("back{n}")));
        }
        rules.sort();
        let rules = rules.into_iter().map(|r| r.1).collect::<Vec<_>>();
        let close = match rules.is_empty() {
            true => "rewrite [reflexive]".into(),
            false => format!("rewrite [{}]", rules.join(", ")),
        };
        Some((lines, close))
    }

    fn ranks(&mut self, cells: &[Term], path: &[Fact]) -> Vec<usize> {
        let ends = cells.iter().map(|&x| match self.node(x) {
            Node::Load(memory, _, index, size) => {
                let width = self.constant(size.bytes());
                Some((memory, self.term(Node::Add(index, width))))
            }
            _ => None,
        });
        let ends = ends.collect::<Vec<_>>();
        let above = |a: Term, b: Term| self.entails(path, Fact(a, Cmp::Le, b));
        let below = |&(memory, end): &(Term, Term)| {
            let all = ends.iter().flatten();
            all.filter(|e| e.0 == memory && above(e.1, end)).count()
        };
        ends.iter().map(|e| e.as_ref().map_or(0, below)).collect()
    }

    fn far(&self, w: &Walk, x: Term, start: Term) -> Option<(usize, String, String)> {
        let Node::Arg(word) = self.node(x) else {
            return None;
        };
        let word = word.checked_sub(FORMAL)?;
        let base = self.twin(w, Slot::Arg(FORMAL + word + 1));
        let at = match self.show(start, &plain).as_str() {
            "0" => base,
            start => format!("({base} + {start})"),
        };
        Some((word, self.other(w, x), at))
    }

    fn other(&self, w: &Walk, x: Term) -> String {
        self.show(x, &|slot: Slot| self.twin(w, slot))
    }

    fn turned(&mut self, w: &Walk, x: Term) -> String {
        let mut cells = Vec::new();
        self.subterms(x, &mut cells);
        let mut text = self.other(w, x);
        for cell in cells.into_iter().rev() {
            if !matches!(self.node(cell), Node::Load(..) | Node::Spec(..)) {
                continue;
            }
            text = text.replace(&self.other(w, cell), &self.show(cell, &plain));
        }
        text
    }

    fn instance(&self, need: &Claim, count: Option<usize>) -> String {
        let name = match (need.bound, count) {
            (Some((p, ..)), _) => format!("v{p}"),
            (None, Some(d)) => format!("a{d}"),
            (None, None) => return String::new(),
        };
        let goal = self.state(need.goal, &plain);
        let mut words = goal.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        match words.any(|w| w == name) {
            true => String::new(),
            false => format!(" \"{name}\""),
        }
    }

    fn twin(&self, w: &Walk, slot: Slot) -> String {
        match slot {
            Slot::Arg(k) if k >= FORMAL && w.def.moved().contains(&(k - FORMAL)) => {
                format!("b{}", k - FORMAL)
            }
            slot => plain(slot),
        }
    }

    fn whole(&mut self, w: &Walk, word: usize) -> Term {
        let len = self.term(Node::Arg(FORMAL + word + 2));
        let at = w.def.bases().iter().position(|b| *b == word);
        let slices = w.def.kinds.iter().filter_map(|k| match k {
            Kind::Slice(unit) => Some(*unit),
            Kind::Scalar(_) => None,
        });
        let unit = slices.collect::<Vec<_>>()[at.expect("a slice")];
        self.scaled(len, unit)
    }

    fn near(&self, word: usize, start: Term) -> String {
        let start = self.show(start, &plain);
        let (m, p, n, q) = (
            format!("a{word}"),
            format!("a{}", word + 1),
            format!("b{word}"),
            format!("b{}", word + 1),
        );
        let close = format!("apply near{word} >> {NEAR}");
        if start == "0" {
            return close;
        }
        format!("have raw \"{m} ({p} + ({start} + j)) = {n} ({q} + ({start} + j))\" {{ {close} }}; have left \"{p} + {start} + j = {p} + ({start} + j)\" {{ arith }}; have right \"{q} + {start} + j = {q} + ({start} + j)\" {{ arith }}; rewrite [left, right]; assumption")
    }

    #[allow(clippy::type_complexity)]
    fn cell(
        &mut self,
        w: &mut Walk,
        x: Term,
        path: &mut Vec<Fact>,
        base: usize,
    ) -> Option<Option<(String, String, String)>> {
        match self.node(x) {
            Node::Load(memory, _, index, size) => {
                let (word, heap, at) = self.far(w, memory, index)?;
                if w.def.still.contains(&word) {
                    return Some(None);
                }
                let width = self.constant(size.bytes());
                let end = self.term(Node::Add(index, width));
                let inside = self.inside(w, word, [index, end], path, base)?;
                let own = self.show(index, &plain);
                Some(Some(if size == Size::Byte {
                    let p = word + 1;
                    (inside, format!("({heap} {at})"), format!("have raw \"a{word} (a{p} + {own}) = b{word} (b{p} + {own})\" {{ apply near{word} >> {NEAR} }}; {{ assumption | {{ unfold_at raw [add_zero]; assumption }} }}"))
                } else {
                    let near = self.near(word, index);
                    (
                        inside,
                        format!("(load {} {heap} {at})", size.bytes()),
                        format!("apply load_match; intro; {near}"),
                    )
                }))
            }
            Node::Spec(k, list) => {
                let mut words = self.words(list, &plain);
                let mut at = 0;
                let mut views = Vec::new();
                for actual in self.lists[list].clone() {
                    match actual {
                        Actual::Scalar(_) => at += 1,
                        Actual::Slice(memory, _, start, len) => {
                            let (word, heap, place) = self.far(w, memory, start)?;
                            words[at] = heap;
                            words[at + 1] = place;
                            words[at + 2] = match self.specs[k].lens.contains(&(at + 2)) {
                                true => self.show(len, &plain),
                                false => self.turned(w, len),
                            };
                            views.push((at, word, start, len));
                            at += 3;
                        }
                    }
                }
                if views.iter().all(|v| w.def.still.contains(&v.1)) {
                    return Some(None);
                }
                let text = self.applied(k, &words);
                if k == w.this {
                    let zero = self.constant(0);
                    let still = views.iter().all(|&(at, word, start, len)| {
                        at == word
                            && start == zero
                            && self.node(len) == Node::Arg(FORMAL + word + 2)
                    });
                    w.calls.push(list);
                    if !still {
                        return None;
                    }
                    let (lines, close) = self.again(w, list, path, base)?;
                    let proof = format!("apply before >> {{ assumption{close}{AGAIN} }}");
                    return Some(Some((lines, text, proof)));
                }
                let def = self.specs[k].clone();
                let whole = def.reach.is_some() && def.carry.needs.is_empty();
                if !w.def.still.is_empty() && !whole {
                    let (lines, proof) = self.relay(w, (k, list), &words, &views, path, base)?;
                    return Some(Some((lines, text, proof)));
                }
                let (mut lines, mut close) = (String::new(), String::new());
                let near = def.carry.near.is_some() && !w.ranges.is_empty();
                let tests = match near || !w.exact || w.def.name == def.name {
                    true => None,
                    false => self.tests(k, list, &views, path),
                };
                let reach = match (near, &tests) {
                    (true, _) => def.carry.ranges.clone(),
                    (false, Some(tests)) => {
                        let zero = self.constant(0);
                        let reach = tests.reach.iter();
                        reach.map(|&(w, x)| (w, zero, x)).collect()
                    }
                    (false, None) => {
                        let zero = self.constant(0);
                        def.reach
                            .clone()?
                            .into_iter()
                            .map(|(w, x)| (w, zero, x))
                            .collect()
                    }
                };
                for (word, low, high) in reach {
                    let &(_, own, start, _) = views.iter().find(|v| v.0 == word)?;
                    if w.def.still.contains(&own) {
                        close.push_str(" { intro; rewrite [reflexive] }");
                        continue;
                    }
                    let span = [low, high].map(|x| {
                        let x = self.rebase(x, list, None);
                        self.term(Node::Add(start, x))
                    });
                    lines.push_str(&self.inside(w, own, span, path, base)?);
                    write!(close, " {{ intro; {} }}", self.near(own, start)).unwrap();
                }
                let needs: &[Claim] = match (near, &tests) {
                    (true, _) => &[],
                    (false, Some(tests)) => &tests.needs,
                    (false, None) => &def.carry.needs,
                };
                for need in needs {
                    let need = self.rebase_claim(need, list, None);
                    let strong = self.state(need.goal, &plain);
                    let own = self.instance(&need, None);
                    lines.push_str(&self.oblige(w, need, path, base)?);
                    let n = w.count - 1;
                    write!(
                        close,
                        " {{ {{ assumption | arith | {{ intro; {NEAR} }} | {{ simp [add_assoc]; intro; have strong \"{strong}\" {{ {{ assumption | {{ apply inside{n}{own} >> {NEAR} }} }} }}; {NEAR} }} }} }}"
                    )
                    .unwrap();
                }
                let kind = match (near, &tests) {
                    (true, _) => "near",
                    (false, Some(_)) => "tests",
                    (false, None) => "same",
                };
                let rule = format!("apply {}_{kind}{close}", def.name);
                Some(Some((lines, text, rule)))
            }
            _ => Some(None),
        }
    }

    fn tests(
        &mut self,
        k: usize,
        list: usize,
        views: &[(usize, usize, Term, Term)],
        path: &[Fact],
    ) -> Option<Tests> {
        let def = self.specs[k].clone();
        if def.descent.is_some() || def.least() || def.carry.same.is_some() {
            return None;
        }
        let inside = |flow: &mut Self, (word, end): (usize, Term)| {
            let view = views.iter().find(|v| v.0 == word);
            view.is_some_and(|v| {
                let end = flow.rebase(end, list, None);
                flow.follows(path, Fact(end, Cmp::Le, v.3))
            })
        };
        if def.reach.clone()?.into_iter().all(|x| inside(self, x)) {
            return None;
        }
        if def.carry.tests.is_none() {
            let mut all = Definition::clone(&def);
            all.reach = None;
            self.framed(k, &mut all, false);
            let tests = match (all.carry.same, all.reach) {
                (Some(text), Some(reach)) if all.carry.needs.len() <= FEW => Tests {
                    text: text.replacen("_same:", "_tests:", 1),
                    reach,
                    needs: all.carry.needs,
                },
                _ => Tests::default(),
            };
            let failed = super::cache::refused(&format!("{}_tests", def.name)) > 0;
            let mut def = Definition::clone(&def);
            def.carry.tests = Some(if failed { Tests::default() } else { tests });
            self.specs[k] = def.into();
        }
        let tests = self.specs[k].carry.tests.clone();
        tests.filter(|t| !t.text.is_empty())
    }

    fn relay(
        &mut self,
        w: &mut Walk,
        (k, list): (usize, usize),
        words: &[String],
        views: &[(usize, usize, Term, Term)],
        path: &mut Vec<Fact>,
        base: usize,
    ) -> Option<(String, String)> {
        let def = self.specs[k].clone();
        let slices = def.kinds.iter().filter_map(|k| match k {
            Kind::Slice(unit) => Some(*unit),
            Kind::Scalar(_) => None,
        });
        let units = def.bases().into_iter().zip(slices).collect::<Vec<_>>();
        let mut now = self.words(list, &plain);
        let (mut lines, mut rules) = (String::new(), Vec::new());
        for &(at, own, start, len) in views {
            if w.def.still.contains(&own) {
                continue;
            }
            def.carry.moves.iter().find(|m| m.0 == at)?;
            let unit = units.iter().find(|u| u.0 == at)?.1;
            let len = self.scaled(len, unit);
            let end = self.term(Node::Add(start, len));
            lines.push_str(&self.inside(w, own, [start, end], path, base)?);
            let before = self.applied(k, &now);
            now[at..at + 3].clone_from_slice(&words[at..at + 3]);
            let (after, n) = (self.applied(k, &now), w.fresh());
            let near = self.near(own, start);
            write!(
                lines,
                "have hop{n} \"{before} = {after}\" {{ apply {}_move{at} {{ intro; {near} }} }}; ",
                def.name
            )
            .unwrap();
            rules.push(format!("hop{n}"));
        }
        Some((lines, format!("rewrite [{}]", rules.join(", "))))
    }

    fn oblige(
        &mut self,
        w: &mut Walk,
        need: Claim,
        path: &mut Vec<Fact>,
        base: usize,
    ) -> Option<String> {
        let mut lines = String::new();
        let mut inner = Vec::new();
        self.subterms(need.goal.0, &mut inner);
        self.subterms(need.goal.2, &mut inner);
        if need.is_plain() {
            for x in inner {
                if let Node::Sub(a, b) = self.node(x) {
                    let fits = Fact(b, Cmp::Le, a);
                    if !path.contains(&fits) {
                        lines.push_str(&self.oblige(w, fits.into(), path, base)?);
                    }
                }
            }
        }
        let mut near = path.clone();
        near.extend(&need.guards);
        if let Some((p, lo, hi)) = need.bound {
            let x = self.term(Node::Param(p));
            near.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
        }
        let exact = w.ranges.is_empty() && w.def.still.is_empty();
        let fine = w.def.fine;
        let enough = |flow: &mut Flow, facts: &[Fact]| match exact {
            true => flow.exactly(facts, need.goal, fine),
            false => flow.follows(facts, need.goal),
        };
        let mut known = enough(self, &near);
        let mut opened = String::new();
        if !known {
            let mark = self.mark();
            let count = w.count;
            for f in path[..base].iter().chain(&need.guards) {
                let before = near.len();
                for x in [f.0, f.2] {
                    opened.push_str(&self.mosts(w, x, &mut near));
                }
                if near.len() > before && enough(self, &near) {
                    known = true;
                    break;
                }
            }
            self.forget(mark);
            if !known {
                w.count = count;
            }
        }
        let (text, n) = (self.announce(&need, &plain), w.fresh());
        if known {
            let open = if need.is_plain() { "" } else { "intro; " };
            write!(
                lines,
                "have inside{n} \"{text}\" {{ {open}{opened}{NEAR} }}; "
            )
            .unwrap();
        } else {
            let claim = match (need.bound, w.def.descent) {
                (None, _) => {
                    let mut guards = Vec::new();
                    if !w.coarse || self.loose(need.goal) {
                        guards.extend(&path[..base]);
                        guards.extend(&need.guards);
                    }
                    Claim {
                        bound: None,
                        guards,
                        goal: need.goal,
                    }
                }
                (Some(bound), None) => {
                    let near = if w.coarse { &[] } else { &path[..base] };
                    let guards = near.iter().chain(&need.guards).copied().collect();
                    Claim {
                        bound: Some(bound),
                        guards,
                        goal: need.goal,
                    }
                }
                (Some((p, _, hi)), Some(d)) => {
                    let (count, one) = (self.term(Node::Arg(FORMAL + d)), self.constant(1));
                    let whole = self.term(Node::Add(count, one));
                    let mut used = BTreeSet::new();
                    self.counted_in(&need, &mut used);
                    let mut inner = BTreeSet::new();
                    let open = Claim {
                        bound: None,
                        ..need.clone()
                    };
                    self.counted_in(&open, &mut inner);
                    if !used.contains(&d) {
                        need.clone()
                    } else if inner.contains(&d) {
                        return None;
                    } else if self.entails(path, Fact(hi, Cmp::Le, whole)) {
                        let mut plug = |x: Term| self.plug(x, Node::Param(p), count);
                        let mut turn = |f: &Fact| Fact(plug(f.0), f.1, plug(f.2));
                        let claim = Claim {
                            bound: None,
                            guards: need.guards.iter().map(&mut turn).collect(),
                            goal: turn(&need.goal),
                        };
                        claim
                    } else {
                        return None;
                    }
                }
            };
            let own = self.instance(&claim, w.def.descent);
            let at = w.needs.iter().position(|c| *c == claim);
            let at = at.unwrap_or_else(|| {
                w.needs.push(claim);
                w.needs.len() - 1
            });
            if w.needs.len() > WIDE {
                return None;
            }
            write!(lines, "have inside{n} \"{text}\" {{ assumption | {{ intro; apply need{at}{own} >> {NEAR} }} | {{ apply need{at}{own} >> {NEAR} }} }}; ").unwrap();
        }
        if need.is_plain() {
            path.push(need.goal);
        }
        Some(lines)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substitution_preserves_shared_children_and_respects_each_binding() {
        let mut flow = Flow::default();
        let mut root = flow.term(Node::Param(0));
        let other = flow.term(Node::Param(1));
        let mut a = flow.term(Node::Arg(0));
        let mut b = other;
        let first = BTreeMap::from([(0, a)]);
        let second = BTreeMap::from([(0, other), (1, a)]);
        for _ in 0..64 {
            root = flow.term(Node::Add(root, root));
            a = flow.term(Node::Add(a, a));
            b = flow.term(Node::Add(b, b));
        }
        assert_eq!(flow.replace(root, &first), a);
        assert_eq!(flow.replace(root, &second), b);
        assert_eq!(flow.replace(root, &BTreeMap::new()), root);
    }

    #[test]
    fn shared_subexpressions_are_visited_once_in_postorder() {
        let mut flow = Flow::default();
        let mut x = flow.term(Node::Arg(0));
        let mut expected = vec![x];
        for _ in 0..64 {
            x = flow.term(Node::Add(x, x));
            expected.push(x);
        }
        let mut out = Vec::new();
        flow.subterms(expected[7], &mut out);
        flow.subterms(x, &mut out);
        flow.subterms(expected[21], &mut out);
        assert_eq!(out, expected);
    }
}
