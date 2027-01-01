use super::Unit;
use super::{Axiom, Claim, Fact, Flow, Logic, Node, Term, TOP};
use crate::model::Cmp;
use std::collections::BTreeSet;

const MAX: u64 = u64::MAX;

pub(super) enum Side {
    Word(Term),
    Small(u16),
}

struct Narrow {
    low: Fact,
    high: Fact,
    part: Term,
    over: Term,
    least: Term,
    most: Term,
}

type Quarter = (Vec<Fact>, [Term; 2], bool);

pub(super) fn up(x: &str) -> String {
    format!("(MOD ({x} + {TOP}) 18446744073709551616)")
}

const ORDER: &str = "define up a = MOD (a + 9223372036854775808) 18446744073709551616;\n";

const TURNED: &str = " + 9223372036854775808) 18446744073709551616)";

pub(crate) fn ordered(text: &str) -> bool {
    shown(text) != text
}

fn shown(text: &str) -> String {
    let end = TURNED;
    let mut out = String::new();
    for (i, c) in text.char_indices() {
        out.push(c);
        if !text[..=i].ends_with(end) {
            continue;
        }
        let (mut depth, mut from) = (0, None);
        for (k, c) in out.char_indices().rev() {
            depth += i32::from(c == ')') - i32::from(c == '(');
            if depth == 0 {
                from = Some(k);
                break;
            }
        }
        let Some(from) = from else {
            continue;
        };
        let last = out.len() - end.len();
        if let Some(inner) = out[from..last].strip_prefix("(MOD (") {
            let inner = format!("(up {inner})");
            out.truncate(from);
            out.push_str(&inner);
        }
    }
    out
}

pub(super) fn named(unit: &mut Unit) {
    let text = shown(&unit.reference);
    if text == unit.reference {
        return;
    }
    let mut names = Vec::new();
    let mut name = "";
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("define ") {
            name = rest.split([' ', ':']).next().unwrap_or(name);
        }
        if line.contains("(up ") && !names.contains(&name) {
            names.push(name);
        }
    }
    let opened = |script: &str| {
        let mut out = script.to_string();
        for name in &names {
            for end in [",", "]"] {
                let rule = format!("{name}_def{end}");
                for start in ["[", " "] {
                    let old = format!("{start}{rule}");
                    let new = format!("{start}{name}_def, up_def{end}");
                    out = out.replace(&old, &new);
                }
            }
        }
        out
    };
    unit.candidate = opened(&unit.candidate.replace(ORDER, ""));
    for file in &mut unit.files {
        file.text = opened(&file.text.replace(ORDER, ""));
    }
    unit.source = opened(&unit.source);
    unit.reference = ORDER.to_string() + &text;
}

fn proved(rule: &str, goal: &str) -> String {
    format!(
        "have whole \"{goal}\" {{ apply {rule} >> {{ assumption | arith | {{ diffs; arith }} }} }}"
    )
}

pub(super) fn rules<'a>(flows: impl Iterator<Item = &'a Flow>, out: &mut String) {
    let (mut slides, mut sizes, mut any) = (BTreeSet::new(), BTreeSet::new(), false);
    let mut factors = BTreeSet::new();
    for flow in flows {
        for node in &flow.nodes {
            let Node::Bits(Logic::Flip, x, _) = *node else {
                continue;
            };
            if let Node::Wrap(whole) = flow.node(x) {
                if let Node::Mul(_, b) = flow.node(whole) {
                    factors.extend(flow.number(b).filter(|&n| n < TOP));
                }
            }
        }
        for node in &flow.nodes {
            if let Node::Mod(v, size) = *node {
                sizes.extend(flow.short(v, size));
            }
            let Node::Bits(op, _, b) = node else {
                continue;
            };
            any |= matches!(
                op,
                Logic::Flip | Logic::Extend | Logic::Slide | Logic::Share
            );
            match (op, flow.number(*b)) {
                (Logic::Extend, Some(bits)) => sizes.insert(bits),
                (Logic::Slide, Some(k)) if k > 0 && k < 64 => slides.insert(k),
                _ => false,
            };
        }
    }
    if any {
        out.push_str(SIGNED);
        out.push_str(CHOSEN);
        for small in [false, true] {
            out.extend([10, 11].map(|test| elect(small, test)));
        }
    }
    out.extend(factors.into_iter().map(grown));
    out.extend(slides.into_iter().map(slide));
    out.extend(sizes.into_iter().map(wide));
}

impl Flow {
    pub(super) fn signs(&self) -> bool {
        let flips = |n: &Node| {
            let Node::Bits(op, ..) = n else {
                return false;
            };
            matches!(
                op,
                Logic::Flip | Logic::Extend | Logic::Slide | Logic::Share
            )
        };
        self.ids.keys().any(flips)
    }

    pub(super) fn tail(&mut self, x: Term) -> Option<Axiom> {
        let Node::Mod(v, size) = self.node(x) else {
            return None;
        };
        let bits = self.short(v, size)?;
        let own = self.flip(v);
        let top = self.constant(TOP);
        let least = self.constant(TOP - (1 << (bits - 1)));
        let rest = self.constant((1u64 << bits).wrapping_neg());
        let whole = self.term(Node::Add(x, rest));
        let text = self.show(v, &super::plain);
        Some(Axiom {
            guards: vec![Fact(top, Cmp::Le, v), Fact(least, Cmp::Le, own)],
            fact: Fact(whole, Cmp::Eq, v),
            proof: format!("have whole \"MOD {text} {} + {} = {text}\" {{ apply tail_{bits} >> {{ assumption | arith | {{ diffs; arith }} }} }}; arith", 1u64 << bits, (1u64 << bits).wrapping_neg()),
        })
    }

    fn short(&self, v: Term, size: Term) -> Option<u64> {
        let zero = *self.ids.get(&Node::Num(0))?;
        self.ids.get(&Node::Bits(Logic::Flip, v, zero))?;
        let bits = u64::from(self.number(size)?.trailing_zeros());
        [8, 16, 32].contains(&bits).then_some(bits)
    }

    pub(super) fn undecided(
        &mut self,
        facts: &[Fact],
        near: &[Term],
        all: &[Term],
    ) -> Option<Fact> {
        let half = self.constant(TOP - 1);
        let mut found = Vec::new();
        for &x in near.iter().chain(all) {
            match self.node(x) {
                Node::Bits(Logic::Extend, v, bits) => {
                    let bits = self.number(bits)?;
                    found.push(self.narrowed_parts(v, bits).low);
                }
                Node::Bits(Logic::Flip, a, _) => match self.rest(a) {
                    Some((a, b)) => found.extend([a, b].map(|x| Fact(x, Cmp::Le, half))),
                    None => found.push(Fact(a, Cmp::Le, half)),
                },
                _ => {}
            }
        }
        let open = |f: &Fact| !self.entails(facts, *f) && !self.entails(facts, f.invert());
        found.into_iter().find(open)
    }

    fn rest(&self, x: Term) -> Option<(Term, Term)> {
        let Node::Bits(Logic::Minus, a, whole) = self.node(x) else {
            return None;
        };
        let Node::Wrap(product) = self.node(whole) else {
            return None;
        };
        let Node::Mul(share, b) = self.node(product) else {
            return None;
        };
        (self.node(share) == Node::Bits(Logic::Share, a, b)).then_some((a, b))
    }

    pub(super) fn flip(&mut self, x: Term) -> Term {
        let zero = self.constant(0);
        self.term(Node::Bits(Logic::Flip, x, zero))
    }

    fn opposite(&mut self, x: Term) -> Term {
        let zero = self.constant(0);
        self.term(Node::Bits(Logic::Minus, zero, x))
    }

    pub(super) fn ordered(&self, Fact(a, op, b): Fact) -> Option<(Term, Cmp, Side)> {
        let bare = |x: Term| match self.node(x) {
            Node::Bits(Logic::Flip, y, _) => Some(y),
            _ => None,
        };
        if matches!(op, Cmp::Eq | Cmp::Ne) {
            return None;
        }
        let (a, op, b) = match (bare(a), bare(b)) {
            (Some(x), Some(y)) => return Some((x, op, Side::Word(y))),
            (Some(x), None) => (x, op, self.number(b)?),
            (None, Some(y)) => (y, op.reverse(), self.number(a)?),
            _ => return None,
        };
        let n = b ^ TOP;
        let (near, next) = match op {
            Cmp::Gt => (Cmp::Ge, n.wrapping_add(1)),
            Cmp::Le => (Cmp::Lt, n.wrapping_add(1)),
            op => (op, n),
        };
        match u16::try_from(next).ok().filter(|&n| n < 4096) {
            Some(small) if n != MAX => Some((a, near, Side::Small(small))),
            Some(small) => Some((a, near, Side::Small(small))),
            None => {
                let word = self.interned(Node::Num(n))?;
                Some((a, op, Side::Word(word)))
            }
        }
    }

    pub(super) fn prepared(&mut self, fact: Fact) -> Fact {
        let flips = |x: Term| matches!(self.node(x), Node::Bits(Logic::Flip, ..));
        if !flips(fact.0) && !flips(fact.2) {
            return fact;
        }
        for x in [fact.0, fact.2] {
            if let Some(n) = self.number(x) {
                self.constant(n ^ TOP);
            }
        }
        fact
    }

    pub(super) fn limits(&mut self, x: Term) -> Option<(Vec<Fact>, Fact, String)> {
        let (top, max) = (self.constant(TOP), self.constant(MAX));
        let whole = match self.node(x) {
            Node::Bits(Logic::Minus, a, b) => {
                let (p, q) = (self.flip(a), self.flip(b));
                let own = self.flip(x);
                let high = self.term(Node::Add(p, top));
                let half = self.constant(TOP - 1);
                let least = self.term(Node::Add(q, half));
                let sum = self.term(Node::Add(own, q));
                let [one, two] = [a, b].map(|t| self.show(t, &super::plain));
                let goal = format!(
                    "{} + {} = {} + {TOP}",
                    up(&format!("(WSUB {one} {two})")),
                    up(&two),
                    up(&one)
                );
                return Some((
                    vec![Fact(q, Cmp::Le, high), Fact(p, Cmp::Le, least)],
                    Fact(sum, Cmp::Eq, high),
                    proved("up_less", &goal),
                ));
            }
            Node::Wrap(whole) => whole,
            _ => return None,
        };
        let own = self.flip(x);
        match self.node(whole) {
            Node::Add(a, b) => {
                let (p, q) = (self.flip(a), self.flip(b));
                let sum = self.term(Node::Add(p, q));
                let most = self.term(Node::Add(max, top));
                let back = self.term(Node::Add(own, top));
                let [one, two] = [a, b].map(|t| self.show(t, &super::plain));
                let inner = format!("(MOD ({one} + {two}) 18446744073709551616)");
                let goal = format!("{} + {TOP} = {} + {}", up(&inner), up(&one), up(&two));
                Some((
                    vec![Fact(top, Cmp::Le, sum), Fact(sum, Cmp::Le, most)],
                    Fact(back, Cmp::Eq, sum),
                    proved("up_more", &goal),
                ))
            }
            Node::Mul(a, b) => {
                let n = self.number(b).filter(|&n| n < TOP)?;
                let p = self.flip(a);
                let grown = self.term(Node::Mul(p, b));
                let high = self.term(Node::Add(grown, top));
                let base = self.constant(n);
                let base = self.term(Node::Mul(top, base));
                let most = self.term(Node::Add(base, max));
                let back = self.term(Node::Add(own, base));
                let one = self.show(a, &super::plain);
                let inner = format!("(MOD ({one} * {n}) 18446744073709551616)");
                let goal = format!("{} + {TOP} * {n} = {} * {n} + {TOP}", up(&inner), up(&one));
                Some((
                    vec![Fact(base, Cmp::Le, high), Fact(high, Cmp::Le, most)],
                    Fact(back, Cmp::Eq, high),
                    proved(&format!("grown_{n}"), &goal),
                ))
            }
            _ => None,
        }
    }

    pub(super) fn quarters(&mut self, a: Term, b: Term) -> Vec<Quarter> {
        let (top, half) = (self.constant(TOP), self.constant(TOP - 1));
        let side = |flow: &mut Self, x: Term, under: bool| match under {
            true => (Fact(top, Cmp::Le, x), flow.opposite(x)),
            false => (Fact(x, Cmp::Le, half), x),
        };
        let mut out = Vec::new();
        for (left, right) in [(false, false), (true, false), (false, true), (true, true)] {
            let (first, second) = (side(self, a, left), side(self, b, right));
            let guards = vec![first.0, second.0];
            let known = guards.iter().map(|&Fact(x, op, y)| {
                let both = self.number(x).zip(self.number(y));
                both.map(|(x, y)| op.test(x, y))
            });
            let known = known.collect::<Vec<_>>();
            if known.contains(&Some(false)) {
                continue;
            }
            let guards = guards.into_iter().zip(known);
            let guards = guards.filter(|(_, k)| k.is_none()).map(|(g, _)| g);
            out.push((guards.collect(), [first.1, second.1], left != right));
        }
        out
    }

    pub(super) fn products(&mut self, a: Term, b: Term) -> Vec<Claim> {
        let limits = [self.constant(TOP - 1), self.constant(TOP)];
        let all = self.quarters(a, b).into_iter();
        all.map(|(guards, [p, q], under)| {
            let product = self.term(Node::Mul(p, q));
            Claim {
                bound: None,
                guards,
                goal: Fact(product, Cmp::Le, limits[usize::from(under)]),
            }
        })
        .collect()
    }

    fn raised(&self, v: Term, bits: u64) -> Option<Term> {
        let id = |n| self.interned(n);
        let half = id(Node::Num(1 << (bits - 1)))?;
        let size = id(Node::Num(1 << bits))?;
        id(Node::Mod(id(Node::Add(v, half))?, size))
    }

    pub(super) fn signed(&mut self, x: Term) -> Option<Vec<Axiom>> {
        let Node::Bits(op, a, b) = self.node(x) else {
            return None;
        };
        let max = self.constant(MAX);
        let mut out = Vec::new();
        let mut add = |guards: Vec<Fact>, fact: Fact, proof: String| {
            out.push(Axiom {
                guards,
                fact,
                proof,
            });
        };
        let close = || "arith | { diffs; arith }".to_string();
        let text = self.show(a, &super::plain);
        match op {
            Logic::Flip => {}
            Logic::Extend => {
                let bits = self.number(b)?;
                add(
                    vec![],
                    Fact(x, Cmp::Le, max),
                    format!("note bounds wide_{bits} \"{text}\"; cases bounds; arith"),
                );
                let small = self.narrowed_parts(a, bits);
                let proof = format!("note bounds wide_{bits} \"{text}\"; cases bounds; arith");
                let sum = self.term(Node::Add(x, small.over));
                let one = self.constant(1);
                let whole = self.term(Node::Add(small.part, max));
                let whole = self.term(Node::Add(whole, one));
                add(vec![small.low], Fact(x, Cmp::Eq, small.part), proof.clone());
                add(vec![small.high], Fact(sum, Cmp::Eq, whole), proof);
                return Some(out);
            }
            Logic::Slide | Logic::Share => {
                let rule = "slide_most";
                let other = self.show(b, &super::plain);
                add(
                    vec![],
                    Fact(x, Cmp::Le, max),
                    format!("have small \"{text} <= 18446744073709551615\" {{ arith | {{ diffs; arith }} }}; note bounds {rule} \"{text}\" \"{other}\"; arith"),
                );
                return Some(out);
            }
            _ => return None,
        }
        let (top, half) = (self.constant(TOP), self.constant(TOP - 1));
        add(vec![], Fact(x, Cmp::Le, max), "arith".into());
        let over = self.term(Node::Add(a, top));
        let back = self.term(Node::Add(x, top));
        for (guard, fact, rule) in [
            (Fact(a, Cmp::Le, half), Fact(x, Cmp::Eq, over), "up_low"),
            (Fact(top, Cmp::Le, a), Fact(back, Cmp::Eq, a), "up_high"),
            (Fact(top, Cmp::Le, x), Fact(x, Cmp::Eq, over), "up_natural"),
            (
                Fact(x, Cmp::Le, half),
                Fact(back, Cmp::Eq, a),
                "up_negative",
            ),
        ] {
            let proof = format!(
                "{{ apply {rule} >> {{ assumption | arith | {{ diffs; arith }} }} }} | {}",
                close()
            );
            add(vec![guard], fact, proof);
        }
        for (rank, value) in [(self.constant(0), top), (max, half)] {
            add(
                vec![Fact(x, Cmp::Eq, rank), Fact(a, Cmp::Le, max)],
                Fact(a, Cmp::Eq, value),
                close(),
            );
        }
        if let Some((guards, fact, rule)) = self.limits(a) {
            let words = self.wordy(a);
            add(guards, fact, format!("{words}{rule}; arith"));
        }
        match self.node(a) {
            Node::Bits(Logic::Extend, v, bits) => {
                let bits = self.number(bits)?;
                let small = self.narrowed_parts(v, bits);
                let inner = self.show(v, &super::plain);
                let proof = format!("note bounds wide_{bits} \"{inner}\"; cases bounds; arith");
                add(vec![], Fact(small.least, Cmp::Le, x), proof.clone());
                add(vec![], Fact(x, Cmp::Le, small.most), proof.clone());
                let plus = self.term(Node::Add(small.part, top));
                let sum = self.term(Node::Add(x, small.over));
                add(vec![small.low], Fact(x, Cmp::Eq, plus), proof.clone());
                add(
                    vec![Fact(top, Cmp::Le, x)],
                    Fact(a, Cmp::Eq, small.part),
                    proof.clone(),
                );
                add(vec![small.high], Fact(sum, Cmp::Eq, plus), proof.clone());
                for value in [v, small.part] {
                    if let Some(turned) = self.raised(value, bits) {
                        let whole = self.term(Node::Add(turned, small.least));
                        add(vec![], Fact(x, Cmp::Eq, whole), proof.clone());
                        break;
                    }
                }
            }
            Node::Wrap(_) | Node::Bits(Logic::Share | Logic::Minus, ..) => {
                self.halves(a, x, &mut out);
            }
            Node::Bits(Logic::Slide, p, k) => {
                if let Some(k) = self.number(k).filter(|&k| k > 0 && k < 64) {
                    let own = self.flip(p);
                    let power = self.constant(1 << k);
                    let part = self.term(Node::Div(own, power));
                    let rest = self.constant(TOP - (1 << (63 - k)));
                    let whole = self.term(Node::Add(part, rest));
                    let inner = self.show(p, &super::plain);
                    add(
                        vec![],
                        Fact(x, Cmp::Eq, whole),
                        format!("have small \"{inner} <= 18446744073709551615\" {{ arith | {{ diffs; arith }} }}; note bounds slide_{k} \"{inner}\"; arith"),
                    );
                }
            }
            _ => {}
        }
        Some(out)
    }

    fn halves(&mut self, x: Term, own: Term, out: &mut Vec<Axiom>) {
        let rest = self.rest(x);
        let (a, b, share) = match self.node(x) {
            Node::Bits(Logic::Share, a, b) => (a, b, true),
            Node::Wrap(whole) => match self.node(whole) {
                Node::Mul(a, b) if self.number(b).is_none_or(|n| n >= TOP) => (a, b, false),
                _ => return,
            },
            _ => match rest {
                Some((a, b)) => (a, b, true),
                None => return,
            },
        };
        let (zero, top) = (self.constant(0), self.constant(TOP));
        let half = self.constant(TOP - 1);
        let words = [a, b].map(|t| self.show(t, &super::plain));
        for (mut guards, sides, under) in self.quarters(a, b) {
            let node = match share {
                _ if rest.is_some() => Node::Mod(sides[0], sides[1]),
                true => Node::Div(sides[0], sides[1]),
                false => Node::Mul(sides[0], sides[1]),
            };
            let size = self.term(node);
            let turned = [sides[0] != a, sides[1] != b];
            let under = if rest.is_some() { turned[0] } else { under };
            if share {
                guards.push(Fact(zero, Cmp::Lt, b));
            }
            if rest.is_none() && (!share || turned == [true; 2]) {
                guards.push(Fact(size, Cmp::Le, if under { top } else { half }));
            }
            let fact = match under {
                true => Fact(self.term(Node::Add(own, size)), Cmp::Eq, top),
                false => Fact(own, Cmp::Eq, self.term(Node::Add(size, top))),
            };
            let mut first = String::new();
            let mut names = String::new();
            let mut parts = words.clone();
            for k in 0..2 {
                if !turned[k] {
                    continue;
                }
                parts[k] = format!("(WSUB 0 {})", words[k]);
                if let Some(n) = self.number([a, b][k]) {
                    let least = n.wrapping_neg();
                    first.push_str(&format!("have turn{k} \"WSUB 0 {n} = {least}\" {{ note both opposite_whole \"{n}\"; arith }}; "));
                    names.push_str(&format!(
                        "{}turn{k}",
                        if names.is_empty() { "" } else { ", " }
                    ));
                }
            }
            let [p, q] = &parts;
            let [one, two] = &words;
            let part = format!("(MOD (asdiv 1 {one} {two}) 18446744073709551616)");
            let (inner, size) = match share {
                _ if rest.is_some() => (
                    format!("(WSUB {one} (MOD ({part} * {two}) 18446744073709551616))"),
                    format!("MOD {p} {q}"),
                ),
                true => (part, format!("DIV {p} {q}")),
                false => (
                    format!("(MOD ({one} * {two}) 18446744073709551616)"),
                    format!("{p} * {q}"),
                ),
            };
            let goal = match under {
                true => format!("{} + {size} = {TOP}", up(&inner)),
                false => format!("{} = {size} + {TOP}", up(&inner)),
            };
            let rule = match turned {
                [false, false] => "same",
                [true, false] => "left",
                [false, true] => "right",
                [true, true] => "both",
            };
            let kind = match share {
                _ if rest.is_some() => "rest",
                true => "share",
                false => "product",
            };
            let last = match names.is_empty() {
                true => String::new(),
                false => format!("unfold_at whole [{names}]; "),
            };
            let limit = "{ assumption | arith | { diffs; arith } }";
            let shown = match names.is_empty() {
                true => limit.to_string(),
                false => format!("{{ {limit} | {{ rewrite [{names}]; {limit} }} }}"),
            };
            let proof = format!(
                "{first}have whole \"{goal}\" {{ apply {kind}_{rule} >> {shown} }}; {last}arith"
            );
            out.push(Axiom {
                guards,
                fact,
                proof,
            });
        }
    }

    fn wordy(&mut self, x: Term) -> String {
        let (a, b) = match self.node(x) {
            Node::Bits(_, a, b) => (a, b),
            Node::Wrap(y) => match self.node(y) {
                Node::Add(a, b) | Node::Mul(a, b) => (a, b),
                _ => return String::new(),
            },
            _ => return String::new(),
        };
        let mut out = String::new();
        for (k, x) in [a, b].into_iter().enumerate() {
            let text = self.show(x, &super::plain);
            out.push_str(&format!("have word{k} \"{text} <= 18446744073709551615\" {{ assumption | arith | {{ diffs; arith }} }}; "));
        }
        out
    }

    fn narrowed_parts(&mut self, v: Term, bits: u64) -> Narrow {
        let half = 1u64 << (bits - 1);
        let over = self.constant(1 << bits);
        let part = self.term(Node::Mod(v, over));
        let low = self.constant(half - 1);
        let high = self.constant(half);
        Narrow {
            low: Fact(part, Cmp::Le, low),
            high: Fact(high, Cmp::Le, part),
            part,
            over,
            least: self.constant(TOP - half),
            most: self.constant(TOP + (half - 1)),
        }
    }
}

const CHOSEN: &str = r#"
theorem set_word: !(r:num -> num) d v w. d < 31 ==> MOD v 18446744073709551616 = w ==> aput 1 r d v = (\y. if y = d then w else r y)
proof
  intro
  have dd "~(d = 31)" { arith }
  have to "MOD v 18446744073709551616 = w" { assumption }
  simp [aput_def, alim_def, WORD_def, dd, to, UPDATE_def]
qed
theorem put_word: !(r:num -> num) d v w. d < 31 ==> MOD v 18446744073709551616 = w ==> aput 1 r d v = UPDATE r d w
proof
  intro
  have dd "~(d = 31)" { arith }
  have to "MOD v 18446744073709551616 = w" { assumption }
  simp [aput_def, alim_def, WORD_def, dd, to]
qed
theorem chosen_yes: !g (a:num) b v. g ==> a = v ==> (if g then a else b) = v
proof
  intro
  simp
qed
theorem chosen_no: !g (a:num) b v. ~g ==> b = v ==> (if g then a else b) = v
proof
  intro
  simp
qed
"#;

fn elect(small: bool, test: u8) -> String {
    let (name, op, args, other, fits) = match small {
        true => (
            format!("elect_small_{test}"),
            "Ext (AddI 1 1 1 31 n b)",
            "n",
            "",
            "b <= 4095",
        ),
        false => (
            format!("elect_{test}"),
            "Cmp n m",
            "n m",
            "r m = b ==> ",
            "b <= 18446744073709551615",
        ),
    };
    let (yes, no) = if test == 10 { ("x", "y") } else { ("y", "x") };
    let (own, reads) = match small {
        true => ("", "simp []\n  "),
        false => ("  have other \"r m = b\" { assumption }\n", ""),
    };
    let more = if small { "" } else { ", other" };
    format!(
        r#"theorem {name}: !{args} a b d x y v p q t f R W r z c h nf vf P.
  f p = {op} ==> f q = Ext (Csel 1 0 0 d x y {test}) ==> WADD p 4 = q ==> WADD q 4 = t ==> r n = a ==> {other}a <= 18446744073709551615 ==> {fits} ==>
  (if up b <= up a then r {yes} else r {no}) = v ==> v <= 18446744073709551615 ==> d < 31 ==> x < 31 ==> y < 31 ==>
  (!k j i o. returns f R W (Mach (UPDATE r d v) k j t h i o) P) ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have near "WADD p 4 = q" {{ assumption }}
  have after "WADD q 4 = t" {{ assumption }}
  have own "r n = a" {{ assumption }}
{own}  have pick "(if up b <= up a then r {yes} else r {no}) = v" {{ assumption }}
  have fits "b <= 18446744073709551615" {{ arith }}
  have dd "~(d = 31)" {{ arith }}
  have xx "~(x = 31)" {{ arith }}
  have yy "~(y = 31)" {{ arith }}
  have whole "MOD v 18446744073709551616 = v" {{ apply arith_mod "v" "18446744073709551616" "0" "v" >> arith }}
  note both order_flags "a" "b"
  have flags "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T) = (up b <= up a)" {{ assumption }}
  have low "MOD a (alim 1) = a" {{ simp [alim_def]; apply within_word; rewrite [WORD_def]; arith }}
  apply enter "{op}" {{ assumption }}
  rewrite [go_def, ago_def, aadd_def, aput_def, agetsp_def, own{more}, low, near]
  {reads}apply enter "Ext (Csel 1 0 0 d x y {test})" {{ assumption }}
  rewrite [go_def, ago_def, aholds_def, after]
  cases "up b <= up a"
  {{ have yes "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" {{ rewrite [flags]; assumption }}
    have to "r {yes} = v" {{ simp_at pick; assumption }}
    simp [yes]; simp [to, aput_def, aget_def, acs_def, alim_def, WORD_def, dd, xx, yy, whole]; assumption }}
  {{ have no "~(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" {{ rewrite [flags]; assumption }}
    have to "r {no} = v" {{ simp_at pick; assumption }}
    simp [no]; simp [to, aput_def, aget_def, acs_def, alim_def, WORD_def, dd, xx, yy, whole]; assumption }}
qed
"#
    )
}

pub(super) const SIGNED: &str = r#"
define up a = MOD (a + 9223372036854775808) 18446744073709551616;
theorem up_cases: !a. a <= 18446744073709551615 ==>
  (a <= 9223372036854775807 /\ up a = a + 9223372036854775808) \/ (9223372036854775808 <= a /\ up a + 9223372036854775808 = a)
proof
  intro; unfold [up_def]
  cases "a <= 9223372036854775807"
  { left; split >> arith }
  { right; split >> arith }
qed
theorem up_sides: !a. a <= 18446744073709551615 ==>
  (a <= 9223372036854775807 /\ MOD (a + 9223372036854775808) 18446744073709551616 = a + 9223372036854775808) \/
  (9223372036854775808 <= a /\ MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808 = a)
proof
  intro
  cases "a <= 9223372036854775807"
  { left; split >> arith }
  { right; split >> arith }
qed
theorem up_low: !a. a <= 9223372036854775807 ==> MOD (a + 9223372036854775808) 18446744073709551616 = a + 9223372036854775808
proof intro; arith qed
theorem up_high: !a. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808 = a
proof intro; arith qed
theorem up_natural: !a. 9223372036854775808 <= MOD (a + 9223372036854775808) 18446744073709551616 ==> a <= 18446744073709551615 ==> MOD (a + 9223372036854775808) 18446744073709551616 = a + 9223372036854775808
proof intro; arith qed
theorem up_negative: !a. MOD (a + 9223372036854775808) 18446744073709551616 <= 9223372036854775807 ==> a <= 18446744073709551615 ==> MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808 = a
proof intro; arith qed
theorem up_less: !a b. a <= 18446744073709551615 ==> b <= 18446744073709551615 ==>
  MOD (b + 9223372036854775808) 18446744073709551616 <= MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808 ==>
  MOD (a + 9223372036854775808) 18446744073709551616 <= MOD (b + 9223372036854775808) 18446744073709551616 + 9223372036854775807 ==>
  MOD (WSUB a b + 9223372036854775808) 18446744073709551616 + MOD (b + 9223372036854775808) 18446744073709551616 = MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808
proof
  intro
  have small "WSUB a b <= 18446744073709551615" { note most minus_bounds "a" "b"; assumption }
  note first up_sides "a"
  note second up_sides "b"
  note third up_sides "WSUB a b"
  cases "b <= a"
  { have e "WSUB a b = DIFF a b" { apply minus_plain >> assumption }
    have d "a = b + DIFF a b" { apply diff_spec; assumption }
    have g "a = b + WSUB a b" { rewrite [e]; assumption }
    cases first >> { cases second >> { cases third >> { arith } } } }
  { have g "WSUB a b + b = a + 18446744073709551615 + 1" { apply minus_round >> arith }
    cases first >> { cases second >> { cases third >> { arith } } } }
qed
theorem up_more: !a b. a <= 18446744073709551615 ==> b <= 18446744073709551615 ==>
  9223372036854775808 <= MOD (a + 9223372036854775808) 18446744073709551616 + MOD (b + 9223372036854775808) 18446744073709551616 ==>
  MOD (a + 9223372036854775808) 18446744073709551616 + MOD (b + 9223372036854775808) 18446744073709551616 <= 27670116110564327423 ==>
  MOD (MOD (a + b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + 9223372036854775808 = MOD (a + 9223372036854775808) 18446744073709551616 + MOD (b + 9223372036854775808) 18446744073709551616
proof
  intro
  have most "MOD (a + b) 18446744073709551616 <= 18446744073709551615" { arith }
  note first up_sides "a"
  note second up_sides "b"
  note third up_sides "MOD (a + b) 18446744073709551616"
  cases first >> { cases second >> { cases third >> { arith } } }
qed
theorem mul_most: !a b m n. a <= m ==> b <= n ==> a * b <= m * n
proof
  intro
  have one "a * b <= a * n" { apply arith_le_mul; assumption }
  have two "n * a <= n * m" { apply arith_le_mul; assumption }
  note c arith_mult_comm "n" "a"
  note d arith_mult_comm "n" "m"
  arith
qed
theorem opposite_whole: !a. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> WSUB 0 a + a = 18446744073709551616
proof intro; have g "WSUB 0 a + a = 0 + 18446744073709551615 + 1" { apply minus_round >> arith }; arith qed
theorem product_same: !a b. a * b <= 9223372036854775807 ==>
  MOD (MOD (a * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = a * b + 9223372036854775808
proof intro; arith qed
theorem product_left: !a b. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> WSUB 0 a * b <= 9223372036854775808 ==>
  MOD (MOD (a * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + WSUB 0 a * b = 9223372036854775808
proof
  intro
  have g "WSUB 0 a + a = 18446744073709551616" { apply opposite_whole >> assumption }
  have e "(WSUB 0 a + a) * b = 18446744073709551616 * b" { rewrite [g]; simp }
  note d mult_add "WSUB 0 a" "a" "b"
  have f "a * b + WSUB 0 a * b = 18446744073709551616 * b" { arith }
  arith
qed
theorem product_right: !a b. 9223372036854775808 <= b ==> b <= 18446744073709551615 ==> a * WSUB 0 b <= 9223372036854775808 ==>
  MOD (MOD (a * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + a * WSUB 0 b = 9223372036854775808
proof
  intro
  have g "WSUB 0 b + b = 18446744073709551616" { apply opposite_whole >> assumption }
  have e "a * (WSUB 0 b + b) = a * 18446744073709551616" { rewrite [g]; simp }
  note d arith_mult_add "a" "WSUB 0 b" "b"
  have f "a * b + a * WSUB 0 b = 18446744073709551616 * a" { arith }
  arith
qed
theorem parts_left: !m a b. m + a = 18446744073709551616 ==> 18446744073709551616 * b = m * b + a * b
proof
  intro; have g "m + a = 18446744073709551616" { assumption }
  have e "(m + a) * b = 18446744073709551616 * b" { rewrite [g]; simp }
  note d mult_add "m" "a" "b"
  arith
qed
theorem parts_right: !m a b. m + a = 18446744073709551616 ==> 18446744073709551616 * b = b * m + b * a
proof
  intro
  note d parts_left "m" "a" "b"
  note x arith_mult_comm "m" "b"
  note y arith_mult_comm "a" "b"
  arith
qed
theorem both_sum: !(s:num) q w u p. s = q + w ==> u = p + q ==> w + u = s + p
proof intro; arith qed
theorem both_end: !w b m p. w + 18446744073709551616 * m = 18446744073709551616 * b + p ==> p <= 9223372036854775807 ==>
  MOD (MOD w 18446744073709551616 + 9223372036854775808) 18446744073709551616 = p + 9223372036854775808
proof
  intro
  have low "MOD w 18446744073709551616 = p" { arith }
  rewrite [low]; arith
qed
theorem product_both: !a b. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> 9223372036854775808 <= b ==> b <= 18446744073709551615 ==>
  WSUB 0 a * WSUB 0 b <= 9223372036854775807 ==>
  MOD (MOD (a * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = WSUB 0 a * WSUB 0 b + 9223372036854775808
proof
  intro
  have g "WSUB 0 a + a = 18446744073709551616" { apply opposite_whole >> assumption }
  have k "WSUB 0 b + b = 18446744073709551616" { apply opposite_whole >> assumption }
  note x parts_left "WSUB 0 a" "a" "b"
  note y parts_right "WSUB 0 b" "b" "WSUB 0 a"
  apply both_end "a * b" "b" "WSUB 0 a" "WSUB 0 a * WSUB 0 b" { apply both_sum "18446744073709551616 * b" "WSUB 0 a * b" >> assumption } { assumption }
qed
theorem opposite_size: !a. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> DIFF 18446744073709551616 a = WSUB 0 a
proof intro; have g "WSUB 0 a + a = 18446744073709551616" { apply opposite_whole >> assumption }; diffs; arith qed
theorem size_low: !a. a <= 9223372036854775807 ==> ~aneg 1 a /\ amag 1 a = a
proof
  intro
  have n "~aneg 1 a" { simp [aneg_def, alim_def, WORD_def]; arith }
  split { assumption } { rewrite [amag_def]; simp [n] }
qed
theorem size_high: !a. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> aneg 1 a /\ amag 1 a = WSUB 0 a
proof
  intro
  have n "aneg 1 a" { simp [aneg_def, alim_def, WORD_def]; arith }
  have s "DIFF 18446744073709551616 a = WSUB 0 a" { apply opposite_size >> assumption }
  split { assumption } { rewrite [amag_def]; simp [n, alim_def, WORD_def]; assumption }
qed
theorem share_same: !a b. 0 < b ==> a <= 9223372036854775807 ==> b <= 9223372036854775807 ==>
  MOD (MOD (asdiv 1 a b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = DIV a b + 9223372036854775808
proof
  intro
  have p "~aneg 1 a /\ amag 1 a = a" { apply size_low; assumption }
  have q "~aneg 1 b /\ amag 1 b = b" { apply size_low; assumption }
  have z "~(b = 0)" { arith }
  have u "DIV a b <= a" { apply div_le; assumption }
  have e "asdiv 1 a b = DIV a b" { simp [asdiv_def, asgn_def, p, q, z] }
  rewrite [e]; arith
qed
theorem share_left: !a b. 0 < b ==> 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> b <= 9223372036854775807 ==>
  MOD (MOD (asdiv 1 a b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + DIV (WSUB 0 a) b = 9223372036854775808
proof
  intro
  have p "aneg 1 a /\ amag 1 a = WSUB 0 a" { apply size_high >> assumption }
  have q "~aneg 1 b /\ amag 1 b = b" { apply size_low; assumption }
  have z "~(b = 0)" { arith }
  have g "WSUB 0 a + a = 18446744073709551616" { apply opposite_whole >> assumption }
  have u "DIV (WSUB 0 a) b <= WSUB 0 a" { apply div_le; assumption }
  have e "asdiv 1 a b = DIFF 18446744073709551616 (DIV (WSUB 0 a) b)" { simp [asdiv_def, asgn_def, p, q, z, alim_def, WORD_def] }
  rewrite [e]; diffs; arith
qed
theorem share_right: !a b. a <= 9223372036854775807 ==> 9223372036854775808 <= b ==> b <= 18446744073709551615 ==>
  MOD (MOD (asdiv 1 a b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + DIV a (WSUB 0 b) = 9223372036854775808
proof
  intro
  have p "~aneg 1 a /\ amag 1 a = a" { apply size_low; assumption }
  have q "aneg 1 b /\ amag 1 b = WSUB 0 b" { apply size_high >> assumption }
  have z "~(b = 0)" { arith }
  have g "WSUB 0 b + b = 18446744073709551616" { apply opposite_whole >> assumption }
  have u "DIV a (WSUB 0 b) <= a" { apply div_le; arith }
  have e "asdiv 1 a b = DIFF 18446744073709551616 (DIV a (WSUB 0 b))" { simp [asdiv_def, asgn_def, p, q, z, alim_def, WORD_def] }
  rewrite [e]; diffs; arith
qed
theorem share_both: !a b. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> 9223372036854775808 <= b ==> b <= 18446744073709551615 ==>
  DIV (WSUB 0 a) (WSUB 0 b) <= 9223372036854775807 ==>
  MOD (MOD (asdiv 1 a b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = DIV (WSUB 0 a) (WSUB 0 b) + 9223372036854775808
proof
  intro
  have p "aneg 1 a /\ amag 1 a = WSUB 0 a" { apply size_high >> assumption }
  have q "aneg 1 b /\ amag 1 b = WSUB 0 b" { apply size_high >> assumption }
  have z "~(b = 0)" { arith }
  have e "asdiv 1 a b = DIV (WSUB 0 a) (WSUB 0 b)" { simp [asdiv_def, asgn_def, p, q, z] }
  rewrite [e]; arith
qed
theorem word_less: !x. MOD x 18446744073709551616 < 18446744073709551616
proof
  intro; arith
qed
theorem zero_part: !q s. MOD (s + 9223372036854775808) 18446744073709551616 + q = 9223372036854775808 ==> s <= 9223372036854775807 ==> s = 0 /\ q = 0
proof
  intro
  have u "MOD (s + 9223372036854775808) 18446744073709551616 = s + 9223372036854775808" { apply up_low; assumption }
  conjs >> arith
qed
theorem part_whole: !q s. MOD (s + 9223372036854775808) 18446744073709551616 + q = 9223372036854775808 ==> 9223372036854775808 <= s ==> s <= 18446744073709551615 ==> WSUB 0 s = q
proof
  intro
  have u "MOD (s + 9223372036854775808) 18446744073709551616 + 9223372036854775808 = s" { apply up_high >> assumption }
  have g "WSUB 0 s + s = 18446744073709551616" { apply opposite_whole >> assumption }
  arith
qed
theorem part_equal: !q s. MOD (s + 9223372036854775808) 18446744073709551616 = q + 9223372036854775808 ==> s <= 18446744073709551615 ==> s = q
proof
  intro
  have g "MOD (s + 9223372036854775808) 18446744073709551616 = s + 9223372036854775808" { apply up_natural >> arith }
  arith
qed
theorem less_low: !a t p q r. a <= 18446744073709551615 ==> t <= 18446744073709551615 ==> MOD (a + 9223372036854775808) 18446744073709551616 + p = 9223372036854775808 ==> MOD (t + 9223372036854775808) 18446744073709551616 + q = 9223372036854775808 ==> p = q + r ==>
  MOD (WSUB a t + 9223372036854775808) 18446744073709551616 + r = 9223372036854775808
proof
  intro
  have s "MOD (WSUB a t + 9223372036854775808) 18446744073709551616 + MOD (t + 9223372036854775808) 18446744073709551616 = MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808" { apply up_less >> { assumption | arith } }
  arith
qed
theorem less_high: !a t p q r. a <= 18446744073709551615 ==> t <= 18446744073709551615 ==> MOD (a + 9223372036854775808) 18446744073709551616 = p + 9223372036854775808 ==> MOD (t + 9223372036854775808) 18446744073709551616 = q + 9223372036854775808 ==> p = q + r ==>
  MOD (WSUB a t + 9223372036854775808) 18446744073709551616 = r + 9223372036854775808
proof
  intro
  have m "MOD (a + 9223372036854775808) 18446744073709551616 < 18446744073709551616" { apply word_less }
  have s "MOD (WSUB a t + 9223372036854775808) 18446744073709551616 + MOD (t + 9223372036854775808) 18446744073709551616 = MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808" { apply up_less >> { assumption | arith } }
  arith
qed
theorem rest_same: !a b. 0 < b ==> a <= 9223372036854775807 ==> b <= 9223372036854775807 ==>
  MOD (WSUB a (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616) + 9223372036854775808) 18446744073709551616 = MOD a b + 9223372036854775808
proof
  intro
  note word word_less "asdiv 1 a b"
  have fits "MOD (asdiv 1 a b) 18446744073709551616 <= 18446744073709551615" { arith }
  have size "MOD (MOD (asdiv 1 a b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = DIV a b + 9223372036854775808" { apply share_same >> assumption }
  note same part_equal "DIV a b" "MOD (asdiv 1 a b) 18446744073709551616"
  have own "MOD (asdiv 1 a b) 18446744073709551616 = DIV a b" { apply same >> assumption }
  note parts div_mod "a" "b"
  have turn "b * DIV a b = DIV a b * b" { ring }
  have most "DIV a b * b <= 9223372036854775807" { arith }
  have whole "MOD (MOD (DIV a b * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = DIV a b * b + 9223372036854775808" { apply product_same; assumption }
  rewrite [own]
  note last word_less "DIV a b * b"
  have up "MOD (a + 9223372036854775808) 18446744073709551616 = a + 9223372036854775808" { apply up_low; assumption }
  apply less_high "a" "MOD (DIV a b * b) 18446744073709551616" "a" "DIV a b * b" "MOD a b" >> { assumption | arith }
qed
theorem rest_left: !a b. 0 < b ==> 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> b <= 9223372036854775807 ==>
  MOD (WSUB a (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616) + 9223372036854775808) 18446744073709551616 + MOD (WSUB 0 a) b = 9223372036854775808
proof
  intro
  note word word_less "asdiv 1 a b"
  have fits "MOD (asdiv 1 a b) 18446744073709551616 <= 18446744073709551615" { arith }
  have size "MOD (MOD (asdiv 1 a b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + DIV (WSUB 0 a) b = 9223372036854775808" { apply share_left >> assumption }
  have g "WSUB 0 a + a = 18446744073709551616" { apply opposite_whole >> assumption }
  have up "MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808 = a" { apply up_high >> assumption }
  note parts div_mod "WSUB 0 a" "b"
  have turn "b * DIV (WSUB 0 a) b = DIV (WSUB 0 a) b * b" { ring }
  have most "DIV (WSUB 0 a) b * b <= 9223372036854775808" { arith }
  note last word_less "MOD (asdiv 1 a b) 18446744073709551616 * b"
  have whole "MOD (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + DIV (WSUB 0 a) b * b = 9223372036854775808"
  { cases "MOD (asdiv 1 a b) 18446744073709551616 <= 9223372036854775807"
    { note none zero_part "DIV (WSUB 0 a) b" "MOD (asdiv 1 a b) 18446744073709551616"
      have both "MOD (asdiv 1 a b) 18446744073709551616 = 0 /\ DIV (WSUB 0 a) b = 0" { apply none >> assumption }
      simp [both]; arith }
    { have own "WSUB 0 (MOD (asdiv 1 a b) 18446744073709551616) = DIV (WSUB 0 a) b" { apply part_whole >> { assumption | arith } }
      have made "MOD (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + WSUB 0 (MOD (asdiv 1 a b) 18446744073709551616) * b = 9223372036854775808" { apply product_left >> { assumption | arith | { rewrite [own]; assumption } } }
      unfold_at made [own]; assumption } }
  apply less_low "a" "MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616" "WSUB 0 a" "DIV (WSUB 0 a) b * b" "MOD (WSUB 0 a) b" >> { assumption | arith }
qed
theorem rest_right: !a b. a <= 9223372036854775807 ==> 9223372036854775808 <= b ==> b <= 18446744073709551615 ==>
  MOD (WSUB a (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616) + 9223372036854775808) 18446744073709551616 = MOD a (WSUB 0 b) + 9223372036854775808
proof
  intro
  note word word_less "asdiv 1 a b"
  have fits "MOD (asdiv 1 a b) 18446744073709551616 <= 18446744073709551615" { arith }
  have size "MOD (MOD (asdiv 1 a b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + DIV a (WSUB 0 b) = 9223372036854775808" { apply share_right >> assumption }
  have g "WSUB 0 b + b = 18446744073709551616" { apply opposite_whole >> assumption }
  have up "MOD (a + 9223372036854775808) 18446744073709551616 = a + 9223372036854775808" { apply up_low; assumption }
  have some "0 < WSUB 0 b" { arith }
  note parts div_mod "a" "WSUB 0 b"
  have turn "WSUB 0 b * DIV a (WSUB 0 b) = DIV a (WSUB 0 b) * WSUB 0 b" { ring }
  have most "DIV a (WSUB 0 b) * WSUB 0 b <= 9223372036854775807" { arith }
  note last word_less "MOD (asdiv 1 a b) 18446744073709551616 * b"
  have whole "MOD (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = DIV a (WSUB 0 b) * WSUB 0 b + 9223372036854775808"
  { cases "MOD (asdiv 1 a b) 18446744073709551616 <= 9223372036854775807"
    { note none zero_part "DIV a (WSUB 0 b)" "MOD (asdiv 1 a b) 18446744073709551616"
      have both "MOD (asdiv 1 a b) 18446744073709551616 = 0 /\ DIV a (WSUB 0 b) = 0" { apply none >> assumption }
      simp [both]; arith }
    { have own "WSUB 0 (MOD (asdiv 1 a b) 18446744073709551616) = DIV a (WSUB 0 b)" { apply part_whole >> { assumption | arith } }
      have made "MOD (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = WSUB 0 (MOD (asdiv 1 a b) 18446744073709551616) * WSUB 0 b + 9223372036854775808" { apply product_both >> { assumption | arith | { rewrite [own]; assumption } } }
      unfold_at made [own]; assumption } }
  apply less_high "a" "MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616" "a" "DIV a (WSUB 0 b) * WSUB 0 b" "MOD a (WSUB 0 b)" >> { assumption | arith }
qed
theorem rest_under: !a b. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> 9223372036854775808 <= b ==> b <= 18446744073709551615 ==> DIV (WSUB 0 a) (WSUB 0 b) <= 9223372036854775807 ==>
  MOD (WSUB a (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616) + 9223372036854775808) 18446744073709551616 + MOD (WSUB 0 a) (WSUB 0 b) = 9223372036854775808
proof
  intro
  note word word_less "asdiv 1 a b"
  have fits "MOD (asdiv 1 a b) 18446744073709551616 <= 18446744073709551615" { arith }
  have size "MOD (MOD (asdiv 1 a b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 = DIV (WSUB 0 a) (WSUB 0 b) + 9223372036854775808" { apply share_both >> assumption }
  note same part_equal "DIV (WSUB 0 a) (WSUB 0 b)" "MOD (asdiv 1 a b) 18446744073709551616"
  have own "MOD (asdiv 1 a b) 18446744073709551616 = DIV (WSUB 0 a) (WSUB 0 b)" { apply same >> assumption }
  have g "WSUB 0 b + b = 18446744073709551616" { apply opposite_whole >> assumption }
  have g2 "WSUB 0 a + a = 18446744073709551616" { apply opposite_whole >> assumption }
  have up "MOD (a + 9223372036854775808) 18446744073709551616 + 9223372036854775808 = a" { apply up_high >> assumption }
  have some "0 < WSUB 0 b" { arith }
  note parts div_mod "WSUB 0 a" "WSUB 0 b"
  have turn "WSUB 0 b * DIV (WSUB 0 a) (WSUB 0 b) = DIV (WSUB 0 a) (WSUB 0 b) * WSUB 0 b" { ring }
  have most "DIV (WSUB 0 a) (WSUB 0 b) * WSUB 0 b <= 9223372036854775808" { arith }
  have whole "MOD (MOD (DIV (WSUB 0 a) (WSUB 0 b) * b) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + DIV (WSUB 0 a) (WSUB 0 b) * WSUB 0 b = 9223372036854775808" { apply product_right >> assumption }
  rewrite [own]
  note last word_less "DIV (WSUB 0 a) (WSUB 0 b) * b"
  apply less_low "a" "MOD (DIV (WSUB 0 a) (WSUB 0 b) * b) 18446744073709551616" "WSUB 0 a" "DIV (WSUB 0 a) (WSUB 0 b) * WSUB 0 b" "MOD (WSUB 0 a) (WSUB 0 b)" >> { assumption | arith }
qed
theorem rest_both: !a b. 9223372036854775808 <= a ==> a <= 18446744073709551615 ==> 9223372036854775808 <= b ==> b <= 18446744073709551615 ==>
  MOD (WSUB a (MOD (MOD (asdiv 1 a b) 18446744073709551616 * b) 18446744073709551616) + 9223372036854775808) 18446744073709551616 + MOD (WSUB 0 a) (WSUB 0 b) = 9223372036854775808
proof
  intro
  cases "DIV (WSUB 0 a) (WSUB 0 b) <= 9223372036854775807"
  { apply rest_under >> assumption }
  { have g "WSUB 0 b + b = 18446744073709551616" { apply opposite_whole >> assumption }
    have g2 "WSUB 0 a + a = 18446744073709551616" { apply opposite_whole >> assumption }
    have some "0 < WSUB 0 b" { arith }
    note parts div_mod "WSUB 0 a" "WSUB 0 b"
    have one "WSUB 0 b = 1"
    { cases "WSUB 0 b <= 1"
      { arith }
      { have two "2 <= WSUB 0 b" { arith }
        note step arith_le_mul "DIV (WSUB 0 a) (WSUB 0 b)" "2" "WSUB 0 b"
        have more "DIV (WSUB 0 a) (WSUB 0 b) * 2 <= DIV (WSUB 0 a) (WSUB 0 b) * WSUB 0 b" { apply step; assumption }
        have turn "WSUB 0 b * DIV (WSUB 0 a) (WSUB 0 b) = DIV (WSUB 0 a) (WSUB 0 b) * WSUB 0 b" { ring }
        arith } }
    have bb "b = 18446744073709551615" { arith }
    have low "DIV (WSUB 0 a) 1 = WSUB 0 a" { arith }
    have size "~(DIV (WSUB 0 a) (WSUB 0 b) <= 9223372036854775807)" { assumption }
    unfold_at size [one, low]
    have aa "a = 9223372036854775808" { arith }
    rewrite [aa, bb]
    simp [asdiv_def, asgn_def, amag_def, aneg_def, alim_def, WSUB_def, WORD_def] >> arith }
qed
theorem slide_most: !a k. a <= 18446744073709551615 ==> aasr 1 a k <= 18446744073709551615
proof
  intro
  have less "DIV a (pow2 k) <= a" { apply div_le; apply pow2_pos }
  cases "aneg 1 a"
  { have e "aasr 1 a k = DIFF (DIFF (alim 1) 1) (DIV (DIFF (DIFF (alim 1) 1) a) (pow2 k))" { unfold [aasr_def]; apply take_yes >> { assumption | rewrite [reflexive] } }
    rewrite [e]; simp [alim_def, WORD_def]
    have low "DIFF 18446744073709551615 a <= 18446744073709551615" { diffs; arith }
    have under "DIV (DIFF 18446744073709551615 a) (pow2 k) <= DIFF 18446744073709551615 a" { apply div_le; apply pow2_pos }
    have fits "DIV (DIFF 18446744073709551615 a) (pow2 k) <= 18446744073709551615" { arith }
    note part diff_spec "18446744073709551615" "DIV (DIFF 18446744073709551615 a) (pow2 k)"
    arith }
  { have e "aasr 1 a k = DIV a (pow2 k)" { unfold [aasr_def]; apply take_no >> { assumption | rewrite [reflexive] } }
    rewrite [e]; arith }
qed
theorem slide_any: !a k. a <= 18446744073709551615 ==> k < 64 ==> MOD (atwo 1 10 (MOD a WORD) (MOD k WORD)) WORD = aasr 1 a k
proof
  intro
  have low "MOD a WORD = a" { apply within_word; unfold [WORD_def]; arith }
  have near "MOD k WORD = k" { apply within_word; unfold [WORD_def]; arith }
  have six "MOD k 64 = k" { apply arith_mod "k" "64" "0" "k" >> arith }
  note most slide_most "a" "k"
  rewrite [low, near]; simp [atwo_def, ashift_def, abits_def, six]
  apply within_word; unfold [WORD_def]; arith
qed
theorem share_any: !a b. a <= 18446744073709551615 ==> b <= 18446744073709551615 ==>
  MOD (atwo 1 3 (MOD a WORD) (MOD b WORD)) WORD = MOD (asdiv 1 a b) 18446744073709551616
proof
  intro
  have low "MOD a WORD = a" { apply within_word; unfold [WORD_def]; arith }
  have near "MOD b WORD = b" { apply within_word; unfold [WORD_def]; arith }
  rewrite [low, near]; simp [atwo_def, WORD_def]
qed
theorem order_flags: !a b. a <= 18446744073709551615 ==> b <= 18446744073709551615 ==>
  ((aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T) <=> up b <= up a)
proof
  intro
  have low "MOD a 18446744073709551616 = a" { apply arith_mod "a" "18446744073709551616" "0" "a" >> arith }
  have under "MOD b 18446744073709551616 = b" { apply arith_mod "b" "18446744073709551616" "0" "b" >> arith }
  have part "18446744073709551615 = b + DIFF 18446744073709551615 b" { apply diff_spec; assumption }
  note first up_cases "a"
  note second up_cases "b"
  simp [aneg_def, aov_def, asum_def, anot_def, alim_def, WORD_def, low, under]
  cases "9223372036854775808 <= MOD (a + DIFF 18446744073709551615 b + 1) 18446744073709551616" >> {
  cases "9223372036854775808 <= a" >> {
  cases "9223372036854775808 <= MOD (DIFF 18446744073709551615 b) 18446744073709551616" >> {
  cases "up b <= up a" >> { simp | { cases first >> { cases second >> { arith } } } } } } }
qed
theorem order_branch_10: !n m a b off t q f R W r z c p h nf vf P.
  f p = Cmp n m ==> f q = Ext (Bcond 10 off) ==> WADD p 4 = q ==> r n = a ==> r m = b ==> a <= 18446744073709551615 ==> b <= 18446744073709551615 ==>
  (if up b <= up a then WADD q off else WADD q 4) = t ==>
  (!y x i o. returns f R W (Mach r y x t h i o) P) ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have near "WADD p 4 = q" { assumption }
  have own "r n = a" { assumption }
  have other "r m = b" { assumption }
  have far "(if up b <= up a then WADD q off else WADD q 4) = t" { assumption }
  have fits "b <= 18446744073709551615" { arith }
  note both order_flags "a" "b"
  have flags "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T) = (up b <= up a)" { assumption }
  have low "MOD a (alim 1) = a" { simp [alim_def]; apply within_word; rewrite [WORD_def]; arith }
  apply enter "Cmp n m" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, agetsp_def, own, other, low, near]
  apply enter "Ext (Bcond 10 off)" { assumption }
  rewrite [go_def, ago_def, aholds_def]
  cases "up b <= up a"
  { have yes "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" { rewrite [flags]; assumption }
    have to "WADD q off = t" { simp_at far; assumption }
    simp [yes, to]; assumption }
  { have no "~(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" { rewrite [flags]; assumption }
    have to "WADD q 4 = t" { simp_at far; assumption }
    simp [no, to]; assumption }
qed
theorem order_branch_11: !n m a b off t q f R W r z c p h nf vf P.
  f p = Cmp n m ==> f q = Ext (Bcond 11 off) ==> WADD p 4 = q ==> r n = a ==> r m = b ==> a <= 18446744073709551615 ==> b <= 18446744073709551615 ==>
  (if up b <= up a then WADD q 4 else WADD q off) = t ==>
  (!y x i o. returns f R W (Mach r y x t h i o) P) ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have near "WADD p 4 = q" { assumption }
  have own "r n = a" { assumption }
  have other "r m = b" { assumption }
  have far "(if up b <= up a then WADD q 4 else WADD q off) = t" { assumption }
  have fits "b <= 18446744073709551615" { arith }
  note both order_flags "a" "b"
  have flags "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T) = (up b <= up a)" { assumption }
  have low "MOD a (alim 1) = a" { simp [alim_def]; apply within_word; rewrite [WORD_def]; arith }
  apply enter "Cmp n m" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, agetsp_def, own, other, low, near]
  apply enter "Ext (Bcond 11 off)" { assumption }
  rewrite [go_def, ago_def, aholds_def]
  cases "up b <= up a"
  { have yes "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" { rewrite [flags]; assumption }
    have to "WADD q 4 = t" { simp_at far; assumption }
    simp [yes, to]; assumption }
  { have no "~(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" { rewrite [flags]; assumption }
    have to "WADD q off = t" { simp_at far; assumption }
    simp [no, to]; assumption }
qed
theorem order_small_10: !n a b off t q f R W r z c p h nf vf P.
  f p = Ext (AddI 1 1 1 31 n b) ==> f q = Ext (Bcond 10 off) ==> WADD p 4 = q ==> r n = a ==> a <= 18446744073709551615 ==> b <= 4095 ==>
  (if up b <= up a then WADD q off else WADD q 4) = t ==>
  (!y x i o. returns f R W (Mach r y x t h i o) P) ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have near "WADD p 4 = q" { assumption }
  have own "r n = a" { assumption }
  have far "(if up b <= up a then WADD q off else WADD q 4) = t" { assumption }
  have fits "b <= 18446744073709551615" { arith }
  note both order_flags "a" "b"
  have flags "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T) = (up b <= up a)" { assumption }
  have low "MOD a (alim 1) = a" { simp [alim_def]; apply within_word; rewrite [WORD_def]; arith }
  apply enter "Ext (AddI 1 1 1 31 n b)" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, agetsp_def, own, low, near]
  simp []
  apply enter "Ext (Bcond 10 off)" { assumption }
  rewrite [go_def, ago_def, aholds_def]
  cases "up b <= up a"
  { have yes "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" { rewrite [flags]; assumption }
    have to "WADD q off = t" { simp_at far; assumption }
    simp [yes, to]; assumption }
  { have no "~(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" { rewrite [flags]; assumption }
    have to "WADD q 4 = t" { simp_at far; assumption }
    simp [no, to]; assumption }
qed
theorem order_small_11: !n a b off t q f R W r z c p h nf vf P.
  f p = Ext (AddI 1 1 1 31 n b) ==> f q = Ext (Bcond 11 off) ==> WADD p 4 = q ==> r n = a ==> a <= 18446744073709551615 ==> b <= 4095 ==>
  (if up b <= up a then WADD q 4 else WADD q off) = t ==>
  (!y x i o. returns f R W (Mach r y x t h i o) P) ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have near "WADD p 4 = q" { assumption }
  have own "r n = a" { assumption }
  have far "(if up b <= up a then WADD q 4 else WADD q off) = t" { assumption }
  have fits "b <= 18446744073709551615" { arith }
  note both order_flags "a" "b"
  have flags "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T) = (up b <= up a)" { assumption }
  have low "MOD a (alim 1) = a" { simp [alim_def]; apply within_word; rewrite [WORD_def]; arith }
  apply enter "Ext (AddI 1 1 1 31 n b)" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, agetsp_def, own, low, near]
  simp []
  apply enter "Ext (Bcond 11 off)" { assumption }
  rewrite [go_def, ago_def, aholds_def]
  cases "up b <= up a"
  { have yes "(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" { rewrite [flags]; assumption }
    have to "WADD q 4 = t" { simp_at far; assumption }
    simp [yes, to]; assumption }
  { have no "~(aneg 1 (MOD (asum 1 1 a b T) (alim 1)) <=> aov 1 1 a b T)" { rewrite [flags]; assumption }
    have to "WADD q off = t" { simp_at far; assumption }
    simp [no, to]; assumption }
qed
"#;

pub(super) fn grown(n: u64) -> String {
    format!(
        r#"
theorem grown_{n}: !a. a <= 18446744073709551615 ==>
  9223372036854775808 * {n} <= MOD (a + 9223372036854775808) 18446744073709551616 * {n} + 9223372036854775808 ==>
  MOD (a + 9223372036854775808) 18446744073709551616 * {n} + 9223372036854775808 <= 9223372036854775808 * {n} + 18446744073709551615 ==>
  MOD (MOD (a * {n}) 18446744073709551616 + 9223372036854775808) 18446744073709551616 + 9223372036854775808 * {n} = MOD (a + 9223372036854775808) 18446744073709551616 * {n} + 9223372036854775808
proof
  intro; note first up_sides "a"; cases first >> {{ arith }}
qed
"#
    )
}

pub(super) fn slide(k: u64) -> String {
    let (power, rest) = (1u64 << k, TOP - (1 << (63 - k)));
    let clear = u64::MAX >> k;
    let sides = match k {
        63 => {
            r#"
  { simp; diffs; have none "DIV (DIFF 18446744073709551615 a) 9223372036854775808 = 0" { arith }; simp [none]; arith }
  { simp; have none "DIV a 9223372036854775808 = 0" { arith }; have one "DIV (MOD (a + 9223372036854775808) 18446744073709551616) 9223372036854775808 = 1" { arith }; simp [none, one] }"#
        }
        _ => ">> { simp; diffs; arith }",
    };
    format!(
        r#"
theorem slide_{k}: !a. a <= 18446744073709551615 ==> MOD (aasr 1 a {k} + 9223372036854775808) 18446744073709551616 = DIV (MOD (a + 9223372036854775808) 18446744073709551616) {power} + {rest}
proof
  intro; simp [aasr_def, aneg_def, alim_def, WORD_def, pow2_num]
  cases "9223372036854775808 <= a" {sides}
qed
theorem slide_word_{k}: !a y. a <= 18446744073709551615 ==> MOD (abfm 1 0 {k} 63 y (MOD a WORD)) WORD = aasr 1 a {k}
proof
  intro
  have low "MOD a 18446744073709551616 = a" {{ apply arith_mod "a" "18446744073709551616" "0" "a" >> arith }}
  have whole "MOD (DIV a {power}) {size} = DIV a {power}" {{ apply arith_mod "DIV a {power}" "{size}" "0" "DIV a {power}" >> arith }}
  simp [abfm_def, afield_def, abfk_def, abfsrc_def, abfpos_def, abits_def, aasr_def, aneg_def, alim_def, WORD_def, pow2_num, low, whole]
  cases "9223372036854775808 <= a"
  {{ have one "DIV a 9223372036854775808 = 1" {{ arith }}; simp [one]; diffs; arith }}
  {{ have none "DIV a 9223372036854775808 = 0" {{ arith }}; simp [none]; diffs; arith }}
qed
"#,
        size = u128::from(clear) + 1,
    )
}

pub(super) fn wide(bits: u64) -> String {
    let size = 1u64 << bits;
    let half = size / 2;
    let under = half - 1;
    let last = bits - 1;
    let (least, rest) = (TOP - half, size.wrapping_neg());
    format!(
        r#"
theorem wide_{bits}: !v. (MOD v {size} <= {under} /\ asx {bits} (MOD v {size}) = MOD v {size}) \/ ({half} <= MOD v {size} /\ asx {bits} (MOD v {size}) + {size} = MOD v {size} + 18446744073709551616)
proof
  intro
  cases "MOD v {size} < {half}"
  {{ left; split {{ arith }} {{ simp [asx_def, pow2_num] }} }}
  {{ right; split {{ arith }} {{ simp [asx_def, pow2_num, WORD_def]; arith }} }}
qed
theorem tail_{bits}: !v. 9223372036854775808 <= v ==> v <= 18446744073709551615 ==> {least} <= MOD (v + 9223372036854775808) 18446744073709551616 ==>
  MOD v {size} + {rest} = v
proof intro; arith qed
theorem wide_word_{bits}: !a y. a <= 18446744073709551615 ==> MOD (abfm 1 0 0 {last} y (MOD a WORD)) WORD = asx {bits} (MOD a {size})
proof
  intro
  have low "MOD a 18446744073709551616 = a" {{ apply arith_mod "a" "18446744073709551616" "0" "a" >> arith }}
  simp [abfm_def, afield_def, abfk_def, abfsrc_def, abfpos_def, abits_def, asx_def, alim_def, WORD_def, pow2_num, low]
  cases "MOD a {size} < {half}"
  {{ have none "MOD (DIV a {half}) 2 = 0" {{ arith }}; simp [none]; arith }}
  {{ have one "MOD (DIV a {half}) 2 = 1" {{ arith }}; simp [one]; arith }}
qed
"#
    )
}
