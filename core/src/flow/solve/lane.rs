use super::super::act::Act;
use super::super::ratio::Step;
use super::super::{plain, Fact, Flow, Logic, Node, Slot, Term};
use super::{Solver, State, ARITH};
use crate::model::{Cmp, Region, Size};
use std::collections::BTreeSet;

pub(in crate::flow) fn limited(flow: &Flow, x: Term) -> Option<String> {
    let Node::Lane(act, size, [v, i, _]) = flow.node(x) else {
        return None;
    };
    let [v, i] = [v, i].map(|x| flow.show(x, &plain));
    let (s, k) = (size as u8, size.bytes());
    match act {
        Act::At => Some(format!("have near \"lane_at {s} {v} {i} 0 < {}\" {{ apply lane_limit; simp [pow2_num] }}; arith", size.limit())),
        Act::Bits => Some(format!("note near nibs_limit \"16\" \"\\j. vbyte {v} j = 0\"; have size \"4 * 16 = 64\" {{ arith }}; unfold_at near [size, pow2_64]; unfold [lane_bits_def]; arith")),
        Act::Sum => Some(format!("note near sum_most_{s} \"{v}\"; arith")),
        Act::SumSigned => Some(format!("note near signed_most \"{v}\"; unfold_at near [WORD_def]; arith")),
        Act::First => Some(format!("apply first_most \"{s}\" \"{k}\" >> {{ simp [pow2_num] | arith }}")),
        _ => None,
    }
}

pub(in crate::flow) fn masked(flow: &Flow, x: Term) -> Option<String> {
    let Node::Lane(act, _, [a, b, _]) = flow.node(x) else {
        return None;
    };
    let name = act.name();
    let name = name.trim_start_matches("lane_");
    match act {
        Act::Equal | Act::Above | Act::Least => Some(format!("apply masked_{name}")),
        Act::And | Act::Or | Act::Xor => {
            let (a, b) = (masked(flow, a)?, masked(flow, b)?);
            Some(format!(
                "apply masked_{name} {{ arith }} {{ {a} }} {{ {b} }}"
            ))
        }
        _ => None,
    }
}

#[derive(Copy, Clone)]
struct Seen {
    region: Region,
    index: Term,
    from: u64,
    bytes: u64,
}

enum Near {
    Hit,
    Lane(Term),
    Open(Fact),
    Away,
}

impl Solver<'_> {
    fn part(&mut self, x: Term, k: u64) -> Option<Term> {
        if k == 1 {
            return Some(x);
        }
        match self.flow.node(x) {
            Node::Num(n) => n.is_multiple_of(k).then(|| self.flow.constant(n / k)),
            Node::Add(a, b) => {
                let (a, b) = (self.part(a, k)?, self.part(b, k)?);
                Some(self.flow.term(Node::Add(a, b)))
            }
            Node::Mul(a, b) => {
                let n = self.flow.number(b).filter(|n| n.is_multiple_of(k))?;
                if n == k {
                    return Some(a);
                }
                let n = self.flow.constant(n / k);
                Some(self.flow.term(Node::Mul(a, n)))
            }
            _ => None,
        }
    }

    fn ahead(&mut self, s: &State, from: Term, to: Term, lanes: u64) -> Option<Term> {
        if let Node::Add(a, d) = self.flow.node(to) {
            let end = self.flow.constant(lanes);
            if a == from && self.flow.entails(&s.facts, Fact(d, Cmp::Lt, end)) {
                return Some(d);
            }
        }
        let step = (0..lanes).find(|&d| {
            let step = self.flow.constant(d);
            let at = self.flow.term(Node::Add(from, step));
            self.flow.entails(&s.facts, Fact(at, Cmp::Eq, to))
        });
        if let Some(d) = step {
            return Some(self.flow.constant(d));
        }
        let end = self.flow.constant(lanes);
        let end = self.flow.term(Node::Add(from, end));
        let inside = self.flow.entails(&s.facts, Fact(from, Cmp::Le, to))
            && self.flow.entails(&s.facts, Fact(to, Cmp::Lt, end));
        inside.then(|| self.flow.onward(to, from))
    }

    pub(super) fn pieced(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Load(memory, region, j, size) = self.flow.node(x) else {
            return false;
        };
        let Node::Store(before, _, i, value, wrote) = self.flow.node(memory) else {
            return false;
        };
        let Node::Lane(Act::At, own, [v, q, zero]) = self.flow.node(value) else {
            return false;
        };
        let (k, n) = (size.bytes(), wrote.bytes());
        let (Some(from), Some(to)) = (self.part(i, k), self.part(j, k)) else {
            return false;
        };
        let Some(first) = self.flow.number(q).filter(|_| own == wrote) else {
            return false;
        };
        let Some(d) = self.ahead(s, from, to, n / k) else {
            return false;
        };
        s.opened.insert(x);
        let first = self.flow.constant(first * n / k);
        let e = self.flow.term(Node::Add(d, first));
        let y = self.flow.term(Node::Lane(Act::At, size, [v, e, zero]));
        self.inherit(s, x, y);
        let base = plain(Slot::Arg(region.0));
        let all = [before, i, j, value, v, d, e, q];
        let [heap, i, j, value, v, d, e, q] = all.map(|x| self.flow.show(x, &plain));
        let (code, t) = (size as u8, wrote as u8);
        let wide = "{ simp [pow2_num] }";
        let after = format!("(store {n} {heap} ({base} + {i}) {value})");
        let (left, rule) = match size {
            Size::Byte => (
                format!("{after} ({base} + {j})"),
                format!("byte_piece \"{base}\" \"{heap}\" \"{i}\" \"{j}\" \"{v}\" \"{n}\" \"{d}\" \"{q}\" \"{e}\" \"{t}\" {wide}"),
            ),
            _ => (
                format!("load {k} {after} ({base} + {j})"),
                format!("lane_piece \"{base}\" \"{heap}\" \"{i}\" \"{j}\" \"{v}\" \"{k}\" \"{n}\" \"{d}\" \"{q}\" \"{e}\" \"{code}\" \"{t}\" {wide} {wide}"),
            ),
        };
        let name = self.fresh("lane");
        self.line(&format!("have {name} \"{left} = lane_at {code} {v} {e} 0\" {{ apply {rule} {ARITH} {ARITH} {ARITH} }}"));
        if i == "0" || j == "0" {
            self.line(&format!("unfold_at {name} [add_zero]"));
        }
        self.learn(s, Fact(x, Cmp::Eq, y), "assumption | arith");
        true
    }

    pub(super) fn covered(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Load(memory, region, j, size) = self.flow.node(x) else {
            return false;
        };
        let Node::Store(before, _, i, value, _) = self.flow.node(memory) else {
            return false;
        };
        let k = size.bytes();
        let (Some(from), Some(to)) = (self.part(i, k), self.part(j, k)) else {
            return false;
        };
        let Some(d) = self.ahead(s, from, to, 16 / k) else {
            return false;
        };
        s.opened.insert(x);
        let zero = self.flow.constant(0);
        let y = self.flow.term(Node::Lane(Act::At, size, [value, d, zero]));
        self.inherit(s, x, y);
        let base = plain(Slot::Arg(region.0));
        let [heap, i, j, v, d] = [before, i, j, value, d].map(|x| self.flow.show(x, &plain));
        let code = size as u8;
        let left = match size {
            Size::Byte => format!("store 16 {heap} ({base} + {i}) {v} ({base} + {j})"),
            _ => format!("load {k} (store 16 {heap} ({base} + {i}) {v}) ({base} + {j})"),
        };
        let rule = match size {
            Size::Byte => format!("lane_put \"{base}\" \"{heap}\" \"{i}\" \"{j}\" \"{v}\" \"{d}\""),
            _ => format!("lane_store \"{base}\" \"{heap}\" \"{i}\" \"{j}\" \"{v}\" \"{k}\" \"{d}\" \"{code}\" {{ simp [pow2_num] }}"),
        };
        let name = self.fresh("lane");
        self.line(&format!(
            "have {name} \"{left} = lane_at {code} {v} {d} 0\" {{ apply {rule} {ARITH} {ARITH} }}"
        ));
        if i == "0" || j == "0" {
            self.line(&format!("unfold_at {name} [add_zero]"));
        }
        self.learn(s, Fact(x, Cmp::Eq, y), "assumption | arith");
        true
    }

    pub(super) fn carried_over(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Load(memory, region, j, size) = self.flow.node(x) else {
            return false;
        };
        let Node::Store(before, _, i, value, wrote) = self.flow.node(memory) else {
            return false;
        };
        let Node::Load(source, other, from, _) = self.flow.node(value) else {
            return false;
        };
        let (k, n) = (size.bytes(), wrote.bytes());
        let (Some(first), Some(to)) = (self.part(i, k), self.part(j, k)) else {
            return false;
        };
        let Some(d) = self.ahead(s, first, to, n / k) else {
            return false;
        };
        let end = self.flow.constant(n);
        let end = self.flow.term(Node::Add(from, end));
        let length = self.flow.extent(other);
        if other.0 >= super::super::spec::FORMAL
            || !self.flow.entails(&s.facts, Fact(end, Cmp::Le, length))
        {
            return false;
        }
        s.opened.insert(x);
        let width = self.flow.constant(k);
        let step = self.flow.term(Node::Mul(d, width));
        let at = self.flow.term(Node::Add(from, step));
        let y = self.flow.term(Node::Load(source, other, at, size));
        self.inherit(s, x, y);
        let (base, own) = (plain(Slot::Arg(region.0)), plain(Slot::Arg(other.0)));
        let len = self.flow.room(other);
        let held = self.flow.heap(source, other, &plain);
        let all = [before, i, j, from, at, step];
        let [heap, i, j, from, at, step] = all.map(|x| self.flow.show(x, &plain));
        let mask = &self.mask;
        let span = format!("{{ assumption | {{ apply live_span \"{mask}\" \"{own}\" \"{len}\" \"h\" >> assumption }} }}");
        let close = format!(" {ARITH}").repeat(4);
        let name = self.fresh("lane");
        let left = format!("load {k} (store {n} {heap} ({base} + {i}) (load {n} {held} ({own} + {from}))) ({base} + {j})");
        self.line(&format!("have {name} \"{left} = load {k} {held} ({own} + {at})\" {{ apply load_moved \"{base}\" \"{heap}\" \"{i}\" \"{j}\" \"{own}\" \"{len}\" \"{held}\" \"{from}\" \"{at}\" \"{k}\" \"{n}\" \"{step}\" {span}{close} }}"));
        if size == Size::Byte {
            self.line(&format!("unfold_at {name} [load_one]"));
        }
        if [&i, &j, &from, &at].contains(&&"0".to_string()) {
            self.line(&format!("unfold_at {name} [add_zero]"));
        }
        self.learn(s, Fact(x, Cmp::Eq, y), "assumption | arith");
        true
    }

    pub(super) fn vector(&mut self, s: &mut State, x: Term) -> bool {
        if let Node::Decide(..) = self.flow.node(x) {
            let limit = Fact(x, Cmp::Le, self.flow.constant(1));
            if !self.flow.laned() || s.facts.contains(&limit) || s.opened.contains(&x) {
                return false;
            }
            self.learn(s, limit, "apply bit_if >> arith");
            return true;
        }
        if let Node::Mul(test, y) = self.flow.node(x) {
            let limit = Fact(x, Cmp::Le, y);
            let bit = matches!(self.flow.node(test), Node::Decide(..)) && self.flow.laned();
            if !bit || self.flow.number(y).is_some() || s.facts.contains(&limit) {
                return false;
            }
            self.learn(s, limit, "apply bit_part | arith");
            return true;
        }
        let Node::Lane(act, size, all) = self.flow.node(x) else {
            return false;
        };
        let k = size.bytes();
        let most = match act {
            Act::At => u64::try_from(size.limit() - 1).expect("a lane is a word"),
            Act::First => 16 / k,
            Act::Bits | Act::SumSigned => u64::MAX,
            Act::Sum => (size.limit() as u64 - 1) * (16 / k),
            _ => return false,
        };
        if act == Act::At
            && !s.opened.contains(&x)
            && (self.element(s, x, size, [all[0], all[1]]) || self.made(s, x, size, all))
        {
            return true;
        }
        let most = self.flow.constant(most);
        let limit = Fact(x, Cmp::Le, most);
        let mut progress = false;
        if !s.facts.contains(&limit) {
            if let Some(proof) = limited(self.flow, x) {
                self.learn(s, limit, &proof);
                progress = true;
            }
        }
        if s.opened.contains(&x) {
            return progress;
        }
        if act == Act::Bits {
            return progress | self.flagged(s, x, size, all);
        }
        if act == Act::Sum {
            return progress | self.totalled(s, x, size, all[0]);
        }
        if act == Act::SumSigned {
            return progress | self.signed_total(s, x, all[0]);
        }
        progress
    }

    fn totalled(&mut self, s: &mut State, x: Term, size: Size, v: Term) -> bool {
        let zero = self.flow.constant(0);
        let mut sum = None;
        for i in 0..16 / size.bytes() {
            let i = self.flow.constant(i);
            let part = self.flow.term(Node::Lane(Act::At, size, [v, i, zero]));
            sum = Some(match sum {
                Some(sum) => self.flow.term(Node::Add(sum, part)),
                None => part,
            });
        }
        let Some(sum) = sum else {
            return false;
        };
        s.opened.insert(x);
        self.inherit(s, x, sum);
        let shown = self.flow.show(v, &plain);
        self.learn(
            s,
            Fact(x, Cmp::Eq, sum),
            &format!("note all sum_lanes_{} \"{shown}\"; arith", size as u8),
        );
        true
    }

    fn flagged(&mut self, s: &mut State, x: Term, size: Size, all: [Term; 3]) -> bool {
        let zero = self.flow.constant(0);
        let none = self.flow.entails(&s.facts, Fact(x, Cmp::Eq, zero));
        if !none && !self.flow.entails(&s.facts, Fact(zero, Cmp::Lt, x)) {
            return false;
        }
        let Some(whole) = masked(self.flow, all[0]) else {
            return false;
        };
        s.opened.insert(x);
        let k = size.bytes();
        let lanes = self.flow.constant(16 / k);
        let first = self.flow.term(Node::Lane(Act::First, size, all));
        let (rule, op) = match none {
            true => ("bits_none", Cmp::Eq),
            false => ("bits_some", Cmp::Lt),
        };
        let proof = format!("apply {rule} \"{}\" \"{k}\" {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ {whole} }} {ARITH}", size as u8);
        self.learn(s, Fact(first, op, lanes), &proof);
        true
    }

    fn test(
        &mut self,
        x: Term,
        size: Size,
        d: Term,
    ) -> Option<(Term, &'static str, String, String)> {
        let Node::Lane(act, own, [a, b, _]) = self.flow.node(x) else {
            return None;
        };
        if own != size {
            return None;
        }
        let zero = self.flow.constant(0);
        let [a, b] = [a, b].map(|v| self.flow.term(Node::Lane(Act::At, size, [v, d, zero])));
        let [left, right] = [a, b].map(|x| self.flow.show(x, &plain));
        let (test, rule, form) = match act {
            Act::Equal => (
                Node::Decide(a, Cmp::Eq, b),
                "equal",
                format!("{left} = {right}"),
            ),
            Act::Above => (
                Node::Decide(b, Cmp::Lt, a),
                "above",
                format!("{right} < {left}"),
            ),
            Act::Least => (
                Node::Decide(b, Cmp::Le, a),
                "least",
                format!("{right} <= {left}"),
            ),
            _ => return None,
        };
        let test = self.flow.term(test);
        Some((test, rule, self.flow.show(x, &plain), form))
    }

    fn nested(
        &mut self,
        s: &mut State,
        x: Term,
        size: Size,
        (v, q, own): (Term, Term, Size),
        [d, zero]: [Term; 2],
    ) -> bool {
        let (k, n) = (size.bytes(), own.bytes());
        let fixed = self.flow.others || self.flow.number(d).is_some();
        let Some(from) = self.flow.number(q).filter(|_| k < n && fixed) else {
            return false;
        };
        let end = self.flow.constant(n / k);
        let inside = self.exact(s, d) && self.flow.entails(&s.facts, Fact(d, Cmp::Lt, end));
        if !inside || from * n + n > 16 {
            return false;
        }
        s.opened.insert(x);
        let first = self.flow.constant(from * (n / k));
        let e = match self.flow.number(d) {
            Some(at) => self.flow.constant(from * (n / k) + at),
            None if from == 0 => d,
            None => self.flow.term(Node::Add(d, first)),
        };
        let y = self.flow.term(Node::Lane(Act::At, size, [v, e, zero]));
        self.inherit(s, x, y);
        let proof = format!("apply lane_within \"{}\" \"{}\" \"{k}\" \"{n}\" {{ simp [pow2_num] }} {{ simp [pow2_num] }} {ARITH} {ARITH}", size as u8, own as u8);
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }

    fn above(&mut self, s: &mut State, x: Term, size: Size, [value, d, zero]: [Term; 3]) -> bool {
        let k = size.bytes();
        if matches!(self.flow.node(value), Node::Lane(act, ..) if act != Act::At) {
            return false;
        }
        let Some(from) = self.flow.number(d).filter(|&d| d > 0).map(|d| d * k) else {
            return false;
        };
        let bits = 8 * from.min(8);
        let code = size as u8;
        let most = u64::MAX >> (64 - bits);
        let limit = Fact(value, Cmp::Le, self.flow.constant(most));
        if !self.flow.entails(&s.facts, limit) {
            return false;
        }
        s.opened.insert(x);
        let end = u128::from(most) + 1;
        let [value, d] = [value, d].map(|x| self.flow.show(x, &plain));
        let size = "{ simp [pow2_num] }";
        let proof = format!("apply lane_over \"{bits}\" \"{end}\" \"{value}\" \"{}\" \"{k}\" \"{d}\" {size} {size} {ARITH} {ARITH}", code);
        self.learn(s, Fact(x, Cmp::Eq, zero), &proof);
        true
    }

    fn lowered(
        &mut self,
        s: &mut State,
        x: Term,
        [size, own]: [Size; 2],
        [v, d, zero]: [Term; 3],
    ) -> bool {
        let two = |flow: &Flow, d: Term| match flow.node(d) {
            Node::Mul(e, by) if flow.number(by) == Some(2) => Some(e),
            _ => None,
        };
        let mut odd = false;
        let half = match self.flow.node(d) {
            Node::Num(n) if n % 2 == 0 || self.flow.others => {
                odd = n % 2 == 1;
                Some(self.flow.constant(n / 2))
            }
            Node::Add(a, one) if self.flow.others && self.flow.number(one) == Some(1) => {
                odd = true;
                two(self.flow, a)
            }
            _ => two(self.flow, d),
        };
        let Some(e) = half else {
            return false;
        };
        let Ok(limit) = u64::try_from(size.limit()) else {
            return false;
        };
        s.opened.insert(x);
        let wide = self.flow.term(Node::Lane(Act::At, own, [v, e, zero]));
        let end = self.flow.constant(limit);
        let y = match odd {
            true => self.flow.term(Node::Div(wide, end)),
            false => self.flow.term(Node::Mod(wide, end)),
        };
        self.inherit(s, x, y);
        let k = size.bytes();
        let rule = if odd { "lane_high" } else { "lane_low" };
        let ready = "{ simp [pow2_num] }";
        let [v, d, e] = [v, d, e].map(|x| self.flow.show(x, &plain));
        let proof = format!("apply {rule} \"{}\" \"{}\" \"{k}\" \"{}\" \"{limit}\" \"{v}\" \"{e}\" \"{d}\" {ready} {ready} {{ arith }} {ready} {ARITH}", size as u8, own as u8, 2 * k);
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }

    fn taken(
        &mut self,
        s: &mut State,
        x: Term,
        size: Size,
        odd: bool,
        [a, b, d, zero]: [Term; 4],
    ) -> bool {
        let (k, code) = (size.bytes(), size as u8);
        let name = if odd { "odd" } else { "even" };
        let ready = "{ simp [pow2_num] }";
        let head = format!("\"{code}\" \"{k}\" \"{}\" \"{}\"", size.limit(), 8 / k);
        let start = format!("{ready} {ready} {{ simp }}");
        if self.beside(s, x, size, odd, [a, b, d], &[name, &head, &start]) {
            return true;
        }
        let half = self.flow.constant(8 / k);
        let below = Fact(d, Cmp::Lt, half);
        let low = self.flow.entails(&s.facts, below);
        if !low && !self.flow.entails(&s.facts, below.invert()) {
            self.later.push(below);
            return false;
        }
        let two = self.flow.constant(2);
        let place = if low { d } else { self.flow.onward(d, half) };
        let e = self.flow.term(Node::Mul(place, two));
        let one = self.flow.constant(u64::from(odd));
        let e = self.flow.term(Node::Add(e, one));
        s.opened.insert(x);
        let y = self.flow.term(Node::Lane(
            Act::At,
            size,
            [if low { a } else { b }, e, zero],
        ));
        self.inherit(s, x, y);
        let [a, b, d, e] = [a, b, d, e].map(|x| self.flow.show(x, &plain));
        let side = if low { "low" } else { "high" };
        let proof = format!("apply {name}_{side} {head} \"{a}\" \"{b}\" \"{d}\" \"{e}\" {start} {ARITH} {ARITH} {ARITH}");
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }

    fn beside(
        &mut self,
        s: &mut State,
        x: Term,
        size: Size,
        odd: bool,
        [a, b, d]: [Term; 3],
        text: &[&str; 3],
    ) -> bool {
        let (Node::Load(memory, region, i, one), Node::Load(other, near, j, two)) =
            (self.flow.node(a), self.flow.node(b))
        else {
            return false;
        };
        if (memory, region) != (other, near)
            || one.bytes() + two.bytes() != 32
            || region.0 >= super::super::spec::FORMAL
        {
            return false;
        }
        let [next, end] = [16, 32].map(|n| {
            let n = self.flow.constant(n);
            self.flow.term(Node::Add(i, n))
        });
        let length = self.flow.extent(region);
        if !self.exact(s, i)
            || !self.flow.entails(&s.facts, Fact(j, Cmp::Eq, next))
            || !self.flow.entails(&s.facts, Fact(end, Cmp::Le, length))
        {
            return false;
        }
        let k = size.bytes();
        let width = self.flow.constant(2 * k);
        let from = self.part(i, 2 * k);
        let e = match self.flow.node(d) {
            Node::Sub(to, a) if Some(a) == from => self.flow.term(Node::Mul(to, width)),
            _ => {
                let step = self.flow.term(Node::Mul(d, width));
                self.flow.term(Node::Add(i, step))
            }
        };
        let more = self.flow.constant(if odd { k } else { 0 });
        let e = self.flow.term(Node::Add(e, more));
        s.opened.insert(x);
        let y = self.flow.term(Node::Load(memory, region, e, size));
        self.inherit(s, x, y);
        let heap = self.flow.heap(memory, region, &plain);
        let base = plain(Slot::Arg(region.0));
        let len = self.flow.room(region);
        let [i, j, d, e] = [i, j, d, e].map(|x| self.flow.show(x, &plain));
        let (code, [name, head, start]) = (size as u8, text);
        let right = match size {
            Size::Byte => format!("{heap} ({base} + {e})"),
            _ => format!("load {k} {heap} ({base} + {e})"),
        };
        let mask = &self.mask;
        let span = format!("{{ assumption | {{ apply live_span \"{mask}\" \"{base}\" \"{len}\" \"h\" >> assumption }} }}");
        let rule = format!("apply {name}_near {head} \"{base}\" \"{len}\" \"{heap}\" \"{i}\" \"{j}\" \"{d}\" \"{e}\" {start} {{ simp }} {span} {ARITH} {ARITH} {ARITH} {ARITH}");
        let rule = match size {
            Size::Byte => format!("have wide \"lane_at 0 (lane_{name} 0 (load 16 {heap} ({base} + {i})) (load 16 {heap} ({base} + {j})) 0) {d} 0 = load 1 {heap} ({base} + {e})\" {{ {rule} }}; unfold_at wide [load_one]; assumption"),
            _ => rule,
        };
        let known = self.fresh("lane");
        self.line(&format!("have {known} \"lane_at {code} (lane_{name} {code} (load 16 {heap} ({base} + {i})) (load 16 {heap} ({base} + {j})) 0) {d} 0 = {right}\" {{ {rule} }}"));
        if i == "0" || e == "0" {
            self.line(&format!("unfold_at {known} [add_zero]"));
        }
        self.learn(s, Fact(x, Cmp::Eq, y), "assumption | arith");
        true
    }

    fn side_by_side(&mut self, s: &mut State, x: Term, [a, b, d]: [Term; 3]) -> bool {
        let (y, side) = match self.flow.number(d) {
            Some(0) => (a, "low"),
            Some(1) => (b, "high"),
            _ => return false,
        };
        let most = self.flow.constant(u64::MAX);
        if !self.flow.entails(&s.facts, Fact(y, Cmp::Le, most)) {
            return false;
        }
        s.opened.insert(x);
        self.inherit(s, x, y);
        let proof = format!("apply at_join_{side}; {{ assumption | {{ unfold [WORD_def]; {{ assumption | arith }} }} }}");
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }

    fn regrouped(
        &mut self,
        s: &mut State,
        x: Term,
        [size, own]: [Size; 2],
        (value, d): (Term, Term),
    ) -> bool {
        let Node::Lane(act, _, all) = self.flow.node(value) else {
            return false;
        };
        let (k, n) = (size.bytes(), own.bytes());
        let end = self.flow.constant(16 / k);
        if !self.exact(s, d) || !self.flow.entails(&s.facts, Fact(d, Cmp::Lt, end)) {
            return false;
        }
        s.opened.insert(x);
        let zero = self.flow.constant(0);
        let value = self.flow.term(Node::Lane(act, size, all));
        let y = self.flow.term(Node::Lane(Act::At, size, [value, d, zero]));
        self.inherit(s, x, y);
        let name = act.name();
        let name = name.trim_start_matches("lane_");
        let ready = "{ simp [pow2_num] }";
        let any = "{ arith }";
        let proof = format!("apply other_{name} \"{}\" \"{}\" \"{k}\" \"{n}\" \"{}\" \"{}\" {ready} {ready} {any} {any} {any} {any} {ARITH}", size as u8, own as u8, 16 / k, 16 / n);
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }

    fn repeated(
        &mut self,
        s: &mut State,
        x: Term,
        [size, own]: [Size; 2],
        [v, d]: [Term; 2],
    ) -> bool {
        let (k, n) = (size.bytes(), own.bytes());
        let end = self.flow.constant(16 / k);
        let Some(value) = self.flow.number(v) else {
            return false;
        };
        if !self.exact(s, d) || !self.flow.entails(&s.facts, Fact(d, Cmp::Lt, end)) {
            return false;
        }
        let byte = |j: u64| value >> (8 * (j % n)) & 0xff;
        let read = |d: u64| (0..k).fold(0, |all, j| all | byte(d * k + j) << (8 * j));
        let known = self.flow.number(d);
        let y = match known {
            Some(d) => read(d),
            None if (1..16 / k).all(|d| read(d) == read(0)) => read(0),
            None => return false,
        };
        s.opened.insert(x);
        let to = self.flow.constant(y);
        let d = self.flow.show(d, &plain);
        let ready = "{ simp [pow2_num] }";
        let digit = |j: &str| {
            format!("MOD (DIV {value} (octet_limit (MOD ({d} * {k} + {j}) {n}))) 256 = MOD (DIV {y} (octet_limit {j})) 256")
        };
        let digit_at = |j: u64| known.map_or(j % n, |d| (d * k + j) % n);
        let parts = (0..k).map(|j| {
            format!(" {{ have at \"MOD ({d} * {k} + {j}) {n} = {}\" {{ arith }}; rewrite [at]; simp [octet_pow, pow2_num] }}", digit_at(j))
        });
        let parts = parts.collect::<String>();
        let each = format!(
            "{{ intro; apply each_{k} \"\\spot. {}\" \"spot\"{parts} {{ assumption }} }}",
            digit("spot")
        );
        let proof = format!("apply spread_lane \"{}\" \"{}\" \"{k}\" \"{n}\" \"{value}\" \"{y}\" {ready} {ready} {{ arith }} {ready} {ARITH} {{ intro; arith }} {each}", size as u8, own as u8);
        self.learn(s, Fact(x, Cmp::Eq, to), &proof);
        true
    }

    fn made(&mut self, s: &mut State, x: Term, size: Size, [value, d, zero]: [Term; 3]) -> bool {
        if self.flow.number(value) == Some(0) {
            s.opened.insert(x);
            self.learn(s, Fact(x, Cmp::Eq, zero), "apply lane_none");
            return true;
        }
        if self.above(s, x, size, [value, d, zero]) {
            return true;
        }
        let Node::Lane(act, own, [a, b, _]) = self.flow.node(value) else {
            return false;
        };
        if self.zipped(s, x, size, [value, d, zero]) {
            return true;
        }
        let halves = (act, own, size) == (Act::Join, Size::Double, Size::Double);
        if halves && self.flow.others {
            return self.side_by_side(s, x, [a, b, d]);
        }
        if act == Act::At && own != size {
            return self.nested(s, x, size, (a, b, own), [d, zero]);
        }
        if self.flow.others
            && act == Act::Spread
            && own != size
            && self.repeated(s, x, [size, own], [a, d])
        {
            return true;
        }
        let k = size.bytes();
        let bits = matches!(act, Act::And | Act::Or | Act::Xor);
        if self.flow.others && bits && own.bytes() > k {
            return self.regrouped(s, x, [size, own], (value, d));
        }
        if own.bytes() == 2 * k && act != Act::Join {
            return self.lowered(s, x, [size, own], [value, d, zero]);
        }
        let lanes = self.flow.constant(16 / k);
        if own != size || !self.exact(s, d) || !self.flow.entails(&s.facts, Fact(d, Cmp::Lt, lanes))
        {
            return false;
        }
        if let Some(&Step::Divide {
            input,
            plan,
            remainder,
        }) = self.flow.lane_steps.get(&value)
        {
            if plan.size == size {
                let part = self.flow.term(Node::Lane(Act::At, size, [input, d, zero]));
                let by = self.flow.constant(plan.divisor);
                let q = self.flow.term(Node::Div(part, by));
                let y = if remainder {
                    let whole = self.flow.term(Node::Mul(q, by));
                    self.flow.term(Node::Sub(part, whole))
                } else {
                    q
                };
                s.opened.insert(x);
                self.inherit(s, x, y);
                self.learn(s, Fact(x, Cmp::Eq, y), &plan.proof(remainder));
                return true;
            }
        }
        if act == Act::And && self.kept(s, x, size, [a, b, d]) {
            return true;
        }
        if matches!(act, Act::Even | Act::Odd) {
            return self.taken(s, x, size, act == Act::Odd, [a, b, d, zero]);
        }
        if act == Act::Look {
            return self.looked(s, x, [a, b, d, zero]);
        }
        let part = |flow: &mut Flow, v: Term| flow.term(Node::Lane(Act::At, size, [v, d, zero]));
        let top = u64::try_from(size.limit() - 1).expect("a lane is a word");
        let top = self.flow.constant(top);
        let y = match act {
            Act::Spread if self.flow.entails(&s.facts, Fact(a, Cmp::Le, top)) => a,
            Act::Cnt if size == Size::Byte => {
                let a = part(self.flow, a);
                let two = self.flow.constant(2);
                let mut total = self.flow.term(Node::Mod(a, two));
                for j in 1..8 {
                    let by = self.flow.constant(1 << j);
                    let shifted = self.flow.term(Node::Div(a, by));
                    let bit = self.flow.term(Node::Mod(shifted, two));
                    total = self.flow.term(Node::Add(total, bit));
                }
                total
            }
            Act::Ushl => {
                let (a, b) = (part(self.flow, a), part(self.flow, b));
                let bits = self.flow.constant(8 * k);
                let byte = self.flow.constant(256);
                let left = self.flow.term(Node::Mod(b, byte));
                let right = self.flow.term(Node::Sub(byte, left));
                let mut shifted = |shift, op: fn(Term, Term) -> Node| {
                    let yes = self.flow.term(Node::Decide(shift, Cmp::Lt, bits));
                    let amount = self.flow.term(Node::Mod(shift, bits));
                    let by = self.flow.term(Node::Pow2(amount));
                    let value = self.flow.term(op(a, by));
                    self.flow.term(Node::Mul(yes, value))
                };
                let up = shifted(left, Node::Mul);
                let down = shifted(right, Node::Div);
                let y = self.flow.term(Node::Add(up, down));
                match u64::try_from(size.limit()) {
                    Ok(n) => {
                        let n = self.flow.constant(n);
                        self.flow.term(Node::Mod(y, n))
                    }
                    Err(_) => self.flow.term(Node::Wrap(y)),
                }
            }
            Act::Equal | Act::Above | Act::Least => {
                let (a, b) = (part(self.flow, a), part(self.flow, b));
                let decide = match act {
                    Act::Equal => Node::Decide(a, Cmp::Eq, b),
                    Act::Above => Node::Decide(b, Cmp::Lt, a),
                    _ => Node::Decide(b, Cmp::Le, a),
                };
                let decide = self.flow.term(decide);
                self.flow.term(Node::Mul(decide, top))
            }
            Act::Min | Act::Max => {
                let (a, b) = (part(self.flow, a), part(self.flow, b));
                let less = self.flow.term(Node::Decide(a, Cmp::Lt, b));
                let rest = self.flow.term(Node::Decide(b, Cmp::Le, a));
                let (one, two) = if act == Act::Min {
                    (less, rest)
                } else {
                    (rest, less)
                };
                let one = self.flow.term(Node::Mul(one, a));
                let two = self.flow.term(Node::Mul(two, b));
                self.flow.term(Node::Add(one, two))
            }
            Act::Add | Act::Sub | Act::Mul | Act::Pairs => {
                let [a, b] = match act {
                    Act::Pairs => [Act::Even, Act::Odd]
                        .map(|op| self.flow.term(Node::Lane(op, size, [a, b, zero]))),
                    _ => [a, b],
                };
                let (a, b) = (part(self.flow, a), part(self.flow, b));
                let limit = u64::try_from(size.limit()).ok();
                let limit = limit.map(|n| self.flow.constant(n));
                let node = match (act, limit) {
                    (Act::Add | Act::Pairs, _) => Node::Add(a, b),
                    (Act::Mul, _) => Node::Mul(a, b),
                    _ => Node::Bits(Logic::Minus, a, b),
                };
                let whole = match (act, self.flow.term(node)) {
                    (Act::Mul, whole) => self.flow.term(Node::Wrap(whole)),
                    (_, whole) => whole,
                };
                match (whole, limit) {
                    (whole, Some(n)) => self.flow.term(Node::Mod(whole, n)),
                    (whole, None) if act == Act::Sub => whole,
                    (whole, None) => self.flow.term(Node::Wrap(whole)),
                }
            }
            Act::Right(n) if u64::from(n) + 1 == 8 * k && self.test(a, size, d).is_some() => {
                self.test(a, size, d).expect("a comparison").0
            }
            Act::Right(n) => {
                let a = part(self.flow, a);
                let by = self.flow.constant(1 << n);
                self.flow.term(Node::Div(a, by))
            }
            Act::Left(n) => {
                let a = part(self.flow, a);
                let by = self.flow.constant(1 << n);
                let whole = self.flow.term(Node::Mul(a, by));
                let whole = self.flow.term(Node::Wrap(whole));
                match u64::try_from(size.limit()) {
                    Ok(n) => {
                        let n = self.flow.constant(n);
                        self.flow.term(Node::Mod(whole, n))
                    }
                    Err(_) => whole,
                }
            }
            Act::And | Act::Or | Act::Xor => {
                let (a, b) = (part(self.flow, a), part(self.flow, b));
                let op = match act {
                    Act::And => Logic::And,
                    Act::Or => Logic::Or,
                    _ => Logic::Xor,
                };
                self.flow.term(Node::Bits(op, a, b))
            }
            _ => return false,
        };
        s.opened.insert(x);
        self.inherit(s, x, y);
        let name = act.name();
        let rule = name.trim_start_matches("lane_");
        let (first, index) = (a, d);
        let [a, b, d] = [a, b, d].map(|x| self.flow.show(x, &plain));
        let (code, limit) = (size as u8, size.limit());
        let head = format!("apply at_{rule} \"{code}\" \"{k}\" \"{limit}\" {{ simp [pow2_num] }} {{ simp [pow2_num] }} {ARITH}");
        let proof = match act {
            Act::And | Act::Or | Act::Xor => {
                format!("apply at_{rule} \"{code}\" \"{k}\" \"{limit}\" {{ simp [pow2_num] }} {{ simp [pow2_num] }} {{ arith }} {ARITH}")
            }
            Act::Sub | Act::Mul => {
                let shown = self.flow.show(value, &plain);
                let [a, b] = [&a, &b].map(|v| format!("lane_at {code} {v} {d} 0"));
                let near = "apply lane_limit; simp [pow2_num]";
                let (form, end) = match (act, size) {
                    (Act::Mul, _) => (format!("{a} * {b}"), "have turn \"MOD (MOD (FORM) 18446744073709551616) LIMIT = MOD (FORM) LIMIT\" { apply mul_turn; arith }; rewrite [whole, turn]".to_string()),
                    (_, Size::Double) => (format!("{a} + DIFF {limit} ({b})"), "rewrite [whole]; simp [WSUB_def, WORD_def]".to_string()),
                    _ => (format!("{a} + DIFF {limit} ({b})"), format!("have turn \"MOD (FORM) LIMIT = MOD (WSUB ({a}) ({b})) LIMIT\" {{ apply sub_turn {{ arith }} {{ {near} }} {{ {near} }} }}; rewrite [whole, turn]")),
                };
                let end = end.replace("FORM", &form).replace("LIMIT", &limit.to_string());
                format!("have whole \"lane_at {code} {shown} {d} 0 = MOD ({form}) {limit}\" {{ {head} }}; {end}")
            }
            Act::Min | Act::Max => {
                let shown = self.flow.show(value, &plain);
                let [a, b] = [&a, &b].map(|v| format!("lane_at {code} {v} {d} 0"));
                let (yes, no, rule) = match act {
                    Act::Min => (&a, &b, "choice_low"),
                    _ => (&b, &a, "choice_high"),
                };
                format!("have whole \"lane_at {code} {shown} {d} 0 = (if {a} < {b} then {yes} else {no})\" {{ {head} }}; have both \"(if {a} < {b} then {yes} else {no}) = {}\" {{ {{ apply {rule} }} | {{ note parts {rule} \"{a}\" \"{b}\"; arith }} }}; rewrite [whole, both]", self.flow.show(y, &plain))
            }
            Act::Add | Act::Pairs => head,
            Act::Cnt => format!("have whole \"lane_at 0 (lane_cnt 0 {a} 0 0) {d} 0 = wbits (lane_at 0 {a} {d} 0)\" {{ apply at_cnt; {ARITH} }}; rewrite [whole, wbits_def]"),
            Act::Ushl => {
                let shown = self.flow.show(value, &plain);
                let [a, b] = [&a, &b].map(|v| format!("lane_at {code} {v} {d} 0"));
                let bits = 8 * k;
                format!("have whole \"lane_at {code} {shown} {d} 0 = MOD (wushl (8 * {k}) ({a}) ({b})) {limit}\" {{ {head} }}; have size \"8 * {k} = {bits}\" {{ arith }}; rewrite [whole, size]; apply split_ushl; arith")
            }
            Act::Right(n) if u64::from(n) + 1 == 8 * k && self.test(first, size, index).is_some() => {
                let (_, rule, shown, form) = self.test(first, size, index).expect("a comparison");
                let own = format!("lane_at {code} {shown} {d} 0");
                let whole = format!("lane_at {code} {} {d} 0", self.flow.show(value, &plain));
                let t = 1u64 << n;
                format!("have shift \"{whole} = DIV ({own}) {t}\" {{ apply at_right \"{code}\" \"{k}\" \"{n}\" \"{t}\" {{ simp [pow2_num] }} {{ simp [pow2_num] }} {ARITH} }}; have own \"{own} = (if {form} then DIFF {limit} 1 else 0)\" {{ apply at_{rule} \"{code}\" \"{k}\" \"{limit}\" {{ simp [pow2_num] }} {{ simp [pow2_num] }} {ARITH} }}; rewrite [shift]; rewrite [own]; apply choice_right >> arith")
            }
            Act::Right(n) => format!("apply at_right \"{code}\" \"{k}\" \"{n}\" \"{}\" {{ simp [pow2_num] }} {{ simp [pow2_num] }} {ARITH}", 1u64 << n),
            Act::Left(n) => {
                let head = format!("apply at_left \"{code}\" \"{k}\" \"{limit}\" \"{n}\" \"{}\" {{ simp [pow2_num] }} {{ simp [pow2_num] }} {{ simp [pow2_num] }} {ARITH}", 1u64 << n);
                match size {
                    Size::Double => head,
                    _ => {
                        let shown = self.flow.show(value, &plain);
                        let form = format!("lane_at {code} {a} {d} 0 * {}", 1u64 << n);
                        format!("have whole \"lane_at {code} {shown} {d} 0 = MOD ({form}) {limit}\" {{ {head} }}; have turn \"MOD (MOD ({form}) 18446744073709551616) {limit} = MOD ({form}) {limit}\" {{ apply mul_turn; arith }}; rewrite [whole, turn]")
                    }
                }
            }
            Act::Spread => format!("have whole \"lane_at {code} ({name} {code} {a} 0 0) {d} 0 = MOD {a} {limit}\" {{ {head} }}; have small \"MOD {a} {limit} = {a}\" {{ apply table_small; {ARITH} }}; arith"),
            _ => {
                let [a, b] = [&a, &b].map(|v| format!("lane_at {code} {v} {d} 0"));
                let test = match act {
                    Act::Equal => format!("{a} = {b}"),
                    Act::Above => format!("{b} < {a}"),
                    _ => format!("{b} <= {a}"),
                };
                let shown = self.flow.show(value, &plain);
                format!("have whole \"lane_at {code} {shown} {d} 0 = (if {test} then DIFF {limit} 1 else 0)\" {{ {head} }}; rewrite [whole]; apply at_choice")
            }
        };
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }

    fn looked(&mut self, s: &mut State, x: Term, [table, own, d, zero]: [Term; 4]) -> bool {
        let part = |flow: &mut Flow, v, d| flow.term(Node::Lane(Act::At, Size::Byte, [v, d, zero]));
        let index = part(self.flow, own, d);
        let [most, count] = [255, 16].map(|n| self.flow.constant(n));
        let (y, rule) = if self.flow.entails(&s.facts, Fact(index, Cmp::Lt, count)) {
            (part(self.flow, table, index), "at_look_known")
        } else if self.flow.entails(&s.facts, Fact(count, Cmp::Le, index)) {
            (zero, "at_look_past")
        } else {
            let typed = Fact(index, Cmp::Le, most);
            if s.facts.contains(&typed) {
                let inside = self.flow.term(Node::Decide(index, Cmp::Lt, count));
                let own = part(self.flow, table, index);
                let y = self.flow.term(Node::Mul(inside, own));
                s.opened.insert(x);
                self.inherit(s, x, y);
                self.learn(
                    s,
                    Fact(x, Cmp::Eq, y),
                    &format!("apply at_look_choice >> {ARITH}"),
                );
                return true;
            }
            let shown = self.flow.show(index, &plain);
            self.learn(
                s,
                typed,
                &format!(
                    "have near \"{shown} < 256\" {{ apply lane_limit; simp [pow2_num] }}; arith"
                ),
            );
            return true;
        };
        s.opened.insert(x);
        self.inherit(s, x, y);
        self.learn(s, Fact(x, Cmp::Eq, y), &format!("apply {rule} >> {ARITH}"));
        true
    }

    fn compared_words(&self, x: Term) -> Option<([Term; 2], Size)> {
        let Node::Bits(Logic::Xor, a, b) = self.flow.node(x) else {
            return None;
        };
        let [Node::Load(_, _, _, left), Node::Load(_, _, _, right)] =
            [a, b].map(|v| self.flow.node(v))
        else {
            return None;
        };
        (left == right && matches!(left, Size::Half | Size::Word | Size::Double))
            .then_some(([a, b], left))
    }

    fn read_digit(&mut self, s: &State, word: Term, byte: Term, d: Term) -> Option<String> {
        let Node::Load(memory, region, i, size) = self.flow.node(word) else {
            return None;
        };
        let Node::Load(other, place, j, Size::Byte) = self.flow.node(byte) else {
            return None;
        };
        if (memory, region) != (other, place) || region.0 >= super::super::spec::FORMAL {
            return None;
        }
        let span = self.span(memory, region)?;
        let n = self.flow.constant(size.bytes());
        let end = self.flow.term(Node::Add(i, n));
        let room = self.flow.extent(region);
        let at = self.flow.term(Node::Add(i, d));
        if !self.exact(s, i)
            || !self.exact(s, j)
            || !self.flow.entails(&s.facts, Fact(end, Cmp::Le, room))
            || !self.flow.entails(&s.facts, Fact(at, Cmp::Eq, j))
        {
            return None;
        }
        let base = plain(Slot::Arg(region.0));
        let room = self.flow.room(region);
        let heap = self.flow.heap(memory, region, &plain);
        let [word, byte, i, d] = [word, byte, i, d].map(|x| self.flow.show(x, &plain));
        let n = size.bytes();
        Some(format!("\"table_digit {word} {d} = {byte}\" {{ {span}apply read_digit \"{base}\" \"{room}\" \"{heap}\" \"{i}\" \"{n}\" \"{d}\" >> {ARITH} }}"))
    }

    pub(super) fn differing(&mut self, s: &mut State, atoms: &[Term], goal: Fact) -> bool {
        for &count in atoms {
            let Node::Bits(Logic::Trailing, xor, _) = self.flow.node(count) else {
                continue;
            };
            let Some(([a, b], size)) = self.compared_words(xor) else {
                continue;
            };
            let zero = self.flow.constant(0);
            let bits = 8 * size.bytes();
            let limit = Fact(count, Cmp::Lt, self.flow.constant(bits));
            let max = self.flow.constant((size.limit() - 1) as u64);
            if !s.facts.contains(&limit)
                && self.flow.entails(&s.facts, Fact(zero, Cmp::Lt, xor))
                && [a, b]
                    .iter()
                    .all(|&v| self.flow.entails(&s.facts, Fact(v, Cmp::Le, max)))
            {
                let [z, left, right] = [xor, a, b].map(|x| self.flow.show(x, &plain));
                let proof = format!("apply trailing_limit \"{bits}\" \"{z}\" {{ arith }} {{ apply xor_fits \"{bits}\" \"{left}\" \"{right}\" {{ arith }} {{ simp [pow2_num]; {ARITH} }} {{ simp [pow2_num]; {ARITH} }} }} {ARITH}");
                self.learn(s, limit, &proof);
                return true;
            }
            let Node::Load(_, _, i, _) = self.flow.node(a) else {
                continue;
            };
            for [x, y] in [[goal.0, goal.2], [goal.2, goal.0]] {
                let Node::Load(_, _, j, Size::Byte) = self.flow.node(x) else {
                    continue;
                };
                if !self.flow.entails(&s.facts, Fact(i, Cmp::Le, j)) {
                    continue;
                }
                let d = self.flow.onward(j, i);
                let eight = self.flow.constant(8);
                let lo = self.flow.term(Node::Mul(d, eight));
                let hi = self.flow.term(Node::Add(lo, eight));
                let n = self.flow.constant(size.bytes());
                if !self.exact(s, d)
                    || !self.flow.entails(&s.facts, Fact(d, Cmp::Lt, n))
                    || !self.flow.entails(&s.facts, Fact(lo, Cmp::Le, count))
                {
                    continue;
                }
                let op = if self.flow.entails(&s.facts, Fact(hi, Cmp::Le, count)) {
                    Cmp::Eq
                } else if self.flow.entails(&s.facts, Fact(count, Cmp::Lt, hi)) {
                    Cmp::Ne
                } else {
                    continue;
                };
                let fact = Fact(x, op, y);
                if s.facts.contains(&fact) {
                    continue;
                }
                let (Some(one), Some(two)) =
                    (self.read_digit(s, a, x, d), self.read_digit(s, b, y, d))
                else {
                    continue;
                };
                let [d, first, second, t, left, right] =
                    [d, x, y, count, a, b].map(|x| self.flow.show(x, &plain));
                let proof = format!("have one {one}; have two {two}; have spot \"({first} = {second}) = (8 * {d} + 8 <= {t})\" {{ apply differing_byte \"{left}\" \"{right}\" \"{t}\" \"{d}\" >> {ARITH} }}; rewrite [spot]; {ARITH}");
                self.learn(s, fact, &proof);
                return true;
            }
        }
        false
    }

    pub(super) fn parted(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let zero = self.flow.constant(0);
        for &x in atoms {
            let Node::Bits(Logic::Xor, a, b) = self.flow.node(x) else {
                continue;
            };
            if !self.flow.laned() {
                let max = self.flow.constant(u64::MAX);
                if self.compared_words(x).is_none()
                    || ![a, b]
                        .iter()
                        .all(|&v| self.flow.entails(&s.facts, Fact(v, Cmp::Le, max)))
                {
                    continue;
                }
            }
            let [left, right] = [a, b].map(|x| self.flow.show(x, &plain));
            for (know, learn, rule) in [
                (Fact(x, Cmp::Eq, zero), Fact(a, Cmp::Eq, b), "xor_none"),
                (Fact(zero, Cmp::Lt, x), Fact(a, Cmp::Ne, b), "xor_some"),
            ] {
                if s.facts.contains(&learn) || !self.flow.entails(&s.facts, know) {
                    continue;
                }
                let word = "{ unfold [WORD_def]; arith }";
                self.learn(
                    s,
                    learn,
                    &format!("apply {rule} \"{left}\" \"{right}\" {word} {word} {ARITH}"),
                );
                return true;
            }
        }
        false
    }

    fn reads(&self, x: Term, from: u64, out: &mut Vec<Seen>) {
        match self.flow.node(x) {
            Node::Load(_, region, index, size) => out.push(Seen {
                region,
                index,
                from,
                bytes: size.bytes(),
            }),
            Node::Lane(Act::Join, _, [a, b, _]) => {
                self.reads(a, from, out);
                self.reads(b, from + 8, out);
            }
            Node::Lane(_, _, all) => all.iter().for_each(|&a| self.reads(a, from, out)),
            _ => {
                if let Some((a, b)) = self.halves(x) {
                    self.reads(a, from, out);
                    self.reads(b, from + 4, out);
                }
            }
        }
    }

    pub(super) fn searches(&self, x: Term, of: (Region, Term, u64)) -> bool {
        let Node::Lane(Act::First, _, [mask, ..]) = self.flow.node(x) else {
            return false;
        };
        let mut reads = Vec::new();
        self.reads(mask, 0, &mut reads);
        reads.iter().any(|r| (r.region, r.index, r.bytes) == of)
    }

    fn halves(&self, x: Term) -> Option<(Term, Term)> {
        let Node::Add(a, up) = self.flow.node(x) else {
            return None;
        };
        let Node::Mul(b, by) = self.flow.node(up) else {
            return None;
        };
        let word = |x| matches!(self.flow.node(x), Node::Load(_, _, _, Size::Word));
        (self.flow.number(by) == Some(1 << 32) && word(a) && word(b)).then_some((a, b))
    }

    fn near(&mut self, s: &State, first: Term, seen: Seen, j: Term, k: u64) -> Near {
        let (Some(from), Some(to)) = (self.part(seen.index, k), self.part(j, k)) else {
            return Near::Away;
        };
        let (ahead, lanes) = (self.flow.constant(seen.from / k), seen.bytes / k);
        let below = |flow: &mut Flow, d: Term| match seen.from {
            0 => d,
            _ => flow.term(Node::Add(d, ahead)),
        };
        let hit = self.flow.term(Node::Add(from, first));
        let goal = below(self.flow, to);
        if self.flow.entails(&s.facts, Fact(hit, Cmp::Eq, goal)) {
            return Near::Hit;
        }
        if let Some(d) = self.ahead(s, from, to, lanes) {
            return Near::Lane(below(self.flow, d));
        }
        let end = self.flow.constant(lanes);
        let end = self.flow.term(Node::Add(from, end));
        let inside = Fact(to, Cmp::Lt, end);
        let after = self.flow.entails(&s.facts, Fact(from, Cmp::Le, to));
        match seen.bytes < 16 && after && !self.flow.entails(&s.facts, inside.invert()) {
            true => Near::Open(inside),
            false => Near::Away,
        }
    }

    fn reduced_mask(&self, s: &State, x: Term, zero: Term) -> Option<Term> {
        let Node::Lane(Act::At, Size::Byte, [joined, i, _]) = self.flow.node(x) else {
            return None;
        };
        let Node::Lane(Act::Join, Size::Double, [low, high, _]) = self.flow.node(joined) else {
            return None;
        };
        let Node::Lane(Act::Largest, Size::Byte, [mask, ..]) = self.flow.node(low) else {
            return None;
        };
        (i == zero && high == zero && self.value(s, x) == Some(0)).then_some(mask)
    }

    fn clear_parts(&self, mask: Term) -> Vec<(Term, String)> {
        let mut open = vec![(mask, format!("apply max_clear; {ARITH}"))];
        let mut seen = BTreeSet::new();
        let mut parts = Vec::new();
        while let Some((x, proof)) = open.pop() {
            if !seen.insert(x) {
                continue;
            }
            let Node::Lane(Act::Or, size, [a, b, _]) = self.flow.node(x) else {
                parts.push((x, proof));
                continue;
            };
            let [left, right] = [a, b].map(|x| self.flow.show(x, &plain));
            let (t, k) = (size as u8, size.bytes());
            let next = match size {
                Size::Byte => proof,
                _ => format!("apply clear_or \"{t}\" \"{k}\" \"{}\" {{ simp [pow2_num] }} {{ arith }} {{ arith }} {{ {proof} }}",16/k),
            };
            for (y, side) in [(b, "right"), (a, "left")] {
                open.push((
                    y,
                    format!("apply clear_{side} \"{left}\" \"{right}\" {{ {next} }}"),
                ));
            }
        }
        parts
    }

    fn clear_group(
        &mut self,
        s: &mut State,
        mask: Term,
        atoms: &[Term],
        pending: &mut Vec<Fact>,
    ) -> bool {
        let zero = self.flow.constant(0);
        for (value, proof) in self.clear_parts(mask) {
            let mut reads = Vec::new();
            self.reads(value, 0, &mut reads);
            for &x in atoms {
                let Node::Load(_, region, j, size) = self.flow.node(x) else {
                    continue;
                };
                if size == Size::Quad {
                    continue;
                }
                let k = size.bytes();
                let Some(to) = self.part(j, k) else { continue };
                for seen in reads
                    .iter()
                    .filter(|r| r.region == region && r.bytes == 16 && r.from == 0)
                {
                    let Some(from) = self.part(seen.index, k) else {
                        continue;
                    };
                    if !self.flow.entails(&s.facts, Fact(from, Cmp::Le, to)) {
                        continue;
                    }
                    let lanes = self.flow.constant(16 / k);
                    let end = self.flow.term(Node::Add(from, lanes));
                    let inside = Fact(to, Cmp::Lt, end);
                    if !self.flow.entails(&s.facts, inside) {
                        if !self.flow.entails(&s.facts, inside.invert()) {
                            pending.push(inside);
                        }
                        continue;
                    }
                    let d = self.flow.onward(to, from);
                    let part = self.flow.term(Node::Lane(Act::At, size, [value, d, zero]));
                    let fact = Fact(part, Cmp::Eq, zero);
                    if s.facts.contains(&fact) {
                        continue;
                    }
                    let t = size as u8;
                    self.learn(s,fact,&format!("apply clear_lane \"{t}\" \"{k}\" {{ simp [pow2_num] }} {ARITH} {{ {proof} }}"));
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn cleared(
        &mut self,
        s: &mut State,
        atoms: &[Term],
        pending: &mut Vec<Fact>,
    ) -> bool {
        let zero = self.flow.constant(0);
        for &first in atoms {
            if let Some(mask) = self.reduced_mask(s, first, zero) {
                if self.clear_group(s, mask, atoms, pending) {
                    return true;
                }
            }
            let Node::Lane(Act::First, size, [mask, ..]) = self.flow.node(first) else {
                continue;
            };
            let k = size.bytes();
            let mut reads = Vec::new();
            self.reads(mask, 0, &mut reads);
            reads.retain(|r| r.bytes >= k);
            for &x in atoms {
                let Node::Load(_, region, j, own) = self.flow.node(x) else {
                    continue;
                };
                if own != size {
                    continue;
                }
                for &seen in reads.iter().filter(|r| r.region == region) {
                    let (hit, d) = match self.near(s, first, seen, j, k) {
                        Near::Hit => (true, first),
                        Near::Lane(d) => (false, d),
                        Near::Open(guard) => {
                            pending.push(guard);
                            continue;
                        }
                        Near::Away => continue,
                    };
                    let part = self.flow.term(Node::Lane(Act::At, size, [mask, d, zero]));
                    let [v, at] = [mask, d].map(|x| self.flow.show(x, &plain));
                    let code = size as u8;
                    let lanes = self.flow.constant(16 / k);
                    let (fact, guard, proof) = match hit {
                        true => (Fact(zero, Cmp::Lt, part), Fact(first, Cmp::Lt, lanes), format!("have some \"~(lane_at {code} {v} {at} 0 = 0)\" {{ apply first_found \"{code}\" \"{k}\" \"{}\" >> {{ simp [pow2_num] | {ARITH} }} }}; arith", 16 / k)),
                        false => (Fact(part, Cmp::Eq, zero), Fact(d, Cmp::Lt, first), format!("apply first_clean; {ARITH}")),
                    };
                    if s.facts.contains(&fact) {
                        continue;
                    }
                    if self.flow.entails(&s.facts, guard) {
                        self.learn(s, fact, &proof);
                        return true;
                    }
                    if !self.flow.entails(&s.facts, guard.invert()) {
                        pending.push(guard);
                    }
                }
            }
        }
        false
    }

    fn weighed(
        &mut self,
        s: &mut State,
        x: Term,
        size: Size,
        d: Term,
        [mask, a, b]: [Term; 3],
        whole: &str,
    ) -> bool {
        let spread = |flow: &Flow, v: Term| match flow.node(v) {
            Node::Lane(Act::Spread, own, [n, ..]) if own == size => flow.number(n),
            _ => None,
        };
        let limit = size.limit();
        let small = |n: &u64| u128::from(*n) < limit;
        let p = spread(self.flow, a).filter(small);
        let q = spread(self.flow, b).filter(small);
        let (turned, own) = match (p, q) {
            (Some(p), Some(q)) => (p < q, p.min(q)),
            (None, Some(0)) => (false, 0),
            (Some(0), None) => (true, 0),
            _ => return false,
        };
        let Some((test, rule, shown, form)) = self.test(mask, size, d) else {
            return false;
        };
        s.opened.insert(x);
        let (test, other) = match self.flow.node(test) {
            Node::Decide(a, op, b) if turned => {
                let fact = Fact(a, op, b).invert();
                (self.flow.decided(fact), self.state(fact))
            }
            _ => (test, String::new()),
        };
        let zero = self.flow.constant(0);
        let low = self.flow.constant(own);
        let step = match (p, q) {
            (Some(p), Some(q)) => self.flow.constant(p.abs_diff(q)),
            _ => {
                let value = if turned { b } else { a };
                self.flow.term(Node::Lane(Act::At, size, [value, d, zero]))
            }
        };
        let part = self.flow.term(Node::Mul(test, step));
        let y = self.flow.term(Node::Add(part, low));
        let [a, b, i, step] = [a, b, d, step].map(|x| self.flow.show(x, &plain));
        let (code, k, top) = (size as u8, size.bytes(), limit - 1);
        let ready = "{ simp [pow2_num] }";
        let lane = |n: Option<u64>| {
            match n {
            Some(n) => format!("{{ have own \"lane_at {code} (lane_spread {code} {n} 0 0) {i} 0 = MOD {n} {limit}\" {{ apply at_spread \"{code}\" \"{k}\" \"{limit}\" {ready} {ready} {ARITH} }}; rewrite [own]; arith }}"),
            None => "{ arith }".into(),
        }
        };
        let mask = Self::shape(size, rule, &shown, &i, &form);
        let (name, tests, value, more) = match turned {
            true => (
                "select_other",
                format!("\"{form}\" \"{other}\""),
                other.clone(),
                " { intro; arith } { intro; arith }",
            ),
            false => ("select_test", format!("\"{form}\""), form, ""),
        };
        let proof = format!("{mask}; have total \"lane_at {code} (lane_select {code} {shown} {a} {b}) {i} 0 = (if {value} then 1 else 0) * {step} + {own}\" {{ apply {name} {tests} \"{code}\" \"{k}\" \"{shown}\" \"{a}\" \"{b}\" \"{i}\" \"{top}\" \"{own}\" \"{step}\" {ready} {{ arith }} {ARITH} {{ {whole} }} {{ assumption }} {{ arith }} {} {}{more} }}; arith", lane(p), lane(q));
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }

    fn shape(size: Size, rule: &str, shown: &str, i: &str, form: &str) -> String {
        let (code, k, limit) = (size as u8, size.bytes(), size.limit());
        let ready = "{ simp [pow2_num] }";
        format!("have mask \"lane_at {code} {shown} {i} 0 = (if {form} then {} else 0)\" {{ have raw \"lane_at {code} {shown} {i} 0 = (if {form} then DIFF {limit} 1 else 0)\" {{ apply at_{rule} \"{code}\" \"{k}\" \"{limit}\" {ready} {ready} {ARITH} }}; have less \"DIFF {limit} 1 = {}\" {{ diffs; arith }}; unfold_at raw [less]; assumption }}", limit - 1, limit - 1)
    }

    fn kept(&mut self, s: &mut State, x: Term, size: Size, [a, b, d]: [Term; 3]) -> bool {
        let sides = [(a, b, false), (b, a, true)];
        let tests = sides.map(|(m, v, turned)| (self.test(m, size, d), v, turned));
        let [(Some(_), ..), (Some(_), ..)] = &tests else {
            let found = tests
                .into_iter()
                .find_map(|(t, v, turned)| Some((t?, v, turned)));
            let Some(((test, rule, shown, form), v, turned)) = found else {
                return false;
            };
            s.opened.insert(x);
            let zero = self.flow.constant(0);
            let value = self.flow.term(Node::Lane(Act::At, size, [v, d, zero]));
            let y = self.flow.term(Node::Mul(test, value));
            let least = limited(self.flow, value).unwrap_or_else(|| ARITH.into());
            let [i, value, a, b] = [d, value, a, b].map(|x| self.flow.show(x, &plain));
            let (code, k, limit) = (size as u8, size.bytes(), size.limit());
            let (bits, top) = (8 * k, limit - 1);
            let ready = "{ simp [pow2_num] }";
            let mask = Self::shape(size, rule, &shown, &i, &form);
            let [first, second] = match turned {
                true => [&value, "MASK"],
                false => ["MASK", value.as_str()],
            }
            .map(|part| match part {
                "MASK" => format!("(if {form} then {top} else 0)"),
                part => part.to_string(),
            });
            let swap = match turned {
                true => format!("have swap \"BAND {first} {second} = BAND {second} {first}\" {{ apply band_comm }}; rewrite [swap]; "),
                false => String::new(),
            };
            let proof = format!("{mask}; have most \"{value} <= {top}\" {{ {least} }}; have both \"lane_at {code} (lane_and {code} {a} {b} 0) {i} 0 = BAND (lane_at {code} {a} {i} 0) (lane_at {code} {b} {i} 0)\" {{ apply at_and \"{code}\" \"{k}\" \"{limit}\" {ready} {ready} {{ arith }} {ARITH} }}; rewrite [both, mask]; {swap}apply mask_test \"{form}\" \"{bits}\" \"{top}\" \"{value}\" {ready} {{ arith }} {{ assumption }}");
            self.learn(s, Fact(x, Cmp::Eq, y), &proof);
            return true;
        };
        false
    }

    pub(super) fn chosen(
        &mut self,
        s: &mut State,
        atoms: &[Term],
        pending: &mut Vec<Fact>,
    ) -> bool {
        let zero = self.flow.constant(0);
        for &x in atoms {
            let Node::Lane(Act::At, size, [value, d, _]) = self.flow.node(x) else {
                continue;
            };
            let Node::Lane(Act::Select, own, [mask, a, b]) = self.flow.node(value) else {
                continue;
            };
            let k = size.bytes();
            let lanes = self.flow.constant(16 / k);
            if own != size || s.opened.contains(&x) || !self.exact(s, d) {
                continue;
            }
            let Some(whole) = masked(self.flow, mask) else {
                continue;
            };
            if !self.flow.entails(&s.facts, Fact(d, Cmp::Lt, lanes)) {
                continue;
            }
            if self.weighed(s, x, size, d, [mask, a, b], &whole) {
                return true;
            }
            let test = self.flow.term(Node::Lane(Act::At, size, [mask, d, zero]));
            let on = Fact(zero, Cmp::Lt, test);
            let taken = self.flow.entails(&s.facts, on);
            if !taken && !self.flow.entails(&s.facts, Fact(test, Cmp::Eq, zero)) {
                pending.push(on);
                continue;
            }
            let from = if taken { a } else { b };
            let y = self.flow.term(Node::Lane(Act::At, size, [from, d, zero]));
            s.opened.insert(x);
            self.inherit(s, x, y);
            let [m, a, b, d] = [mask, a, b, d].map(|x| self.flow.show(x, &plain));
            let head = format!("\"{}\" \"{k}\" \"{m}\" \"{a}\" \"{b}\" \"{d}\" {{ simp [pow2_num] }} {{ arith }} {ARITH}", size as u8);
            let proof = match taken {
                true => format!("apply select_on {head} {{ {whole} }} {ARITH}"),
                false => format!("apply select_off {head} {ARITH}"),
            };
            self.learn(s, Fact(x, Cmp::Eq, y), &proof);
            return true;
        }
        false
    }

    pub(super) fn divided(
        &mut self,
        s: &mut State,
        atoms: &[Term],
        pending: &mut Vec<Fact>,
    ) -> bool {
        let zero = self.flow.constant(0);
        for &x in atoms {
            let Node::Lane(Act::At, size, [value, d, _]) = self.flow.node(x) else {
                continue;
            };
            let (a, b, bytes, rule) = match self.flow.node(value) {
                Node::Lane(Act::Join, _, [a, b, _]) => (a, b, 8, "join"),
                _ => match self.halves(value) {
                    Some((a, b)) => (a, b, 4, "word"),
                    None => continue,
                },
            };
            let k = size.bytes();
            if s.opened.contains(&x) || bytes < k || !self.exact(s, d) {
                continue;
            }
            let lanes = self.flow.constant(bytes / k);
            let all = self.flow.constant(2 * bytes / k);
            if !self.flow.entails(&s.facts, Fact(d, Cmp::Lt, all)) {
                continue;
            }
            let low = Fact(d, Cmp::Lt, lanes);
            let left = self.flow.entails(&s.facts, low);
            if !left && !self.flow.entails(&s.facts, low.invert()) {
                pending.push(low);
                continue;
            }
            let e = match (left, self.flow.node(d)) {
                (true, _) => d,
                (_, Node::Add(e, n)) if n == lanes => e,
                _ => match self.flow.number(d) {
                    Some(n) => self.flow.constant(n - bytes / k),
                    None => self.flow.term(Node::Sub(d, lanes)),
                },
            };
            let own = if left { a } else { b };
            let y = self.flow.term(Node::Lane(Act::At, size, [own, e, zero]));
            s.opened.insert(x);
            self.inherit(s, x, y);
            let by = match self.flow.node(value) {
                Node::Add(_, up) => match self.flow.node(up) {
                    Node::Mul(b, _) => b,
                    _ => b,
                },
                _ => b,
            };
            let [a, b, d, e] = [a, by, d, e].map(|x| self.flow.show(x, &plain));
            let (code, size) = (size as u8, "{ simp [pow2_num] }");
            let near = match (rule, left) {
                ("join", _) => String::new(),
                _ => " { arith }".into(),
            };
            let code = match self.flow.node(value) {
                Node::Lane(Act::Join, own, _) => format!("\"{code}\" \"{}\"", own as u8),
                _ => format!("\"{code}\""),
            };
            let tail = match left {
                true => format!("low {code} \"{k}\" \"{a}\" \"{b}\" \"{d}\" {size}{near} {ARITH}"),
                false => format!(
                    "high {code} \"{k}\" \"{a}\" \"{b}\" \"{d}\" \"{e}\" {size}{near} {ARITH}{}",
                    if rule == "join" {
                        format!(" {ARITH}")
                    } else {
                        String::new()
                    }
                ),
            };
            self.learn(s, Fact(x, Cmp::Eq, y), &format!("apply {rule}_{tail}"));
            return true;
        }
        false
    }

    fn behind(&mut self, x: Term, at: Option<(Size, u64)>, out: &mut BTreeSet<Term>) -> bool {
        match (self.flow.node(x), at) {
            (Node::Num(_), None) => true,
            (Node::Load(memory, region, i, whole), Some((size, d))) if whole.bytes() == 16 => {
                let step = self.flow.constant(d * size.bytes());
                let index = self.flow.term(Node::Add(i, step));
                out.insert(self.flow.term(Node::Load(memory, region, index, size)));
                true
            }
            (Node::Lane(Act::At, size, [v, d, _]), None) => match self.flow.number(d) {
                Some(d) => self.behind(v, Some((size, d)), out),
                None => false,
            },
            (Node::Lane(Act::Spread, size, [v, ..]), Some((own, _))) => {
                size == own && self.behind(v, None, out)
            }
            (Node::Lane(act, size, [a, b, c]), Some((own, _))) if size == own => match act {
                Act::Right(_) | Act::Left(_) => self.behind(a, at, out),
                Act::Select => [a, b, c].into_iter().all(|v| self.behind(v, at, out)),
                Act::Join | Act::Sum | Act::SumSigned | Act::First | Act::Bits | Act::At => false,
                _ => [a, b].into_iter().all(|v| self.behind(v, at, out)),
            },
            (Node::Load(..) | Node::Arg(_) | Node::Param(_), None) => {
                out.insert(x);
                true
            }
            (
                Node::Add(a, b)
                | Node::Sub(a, b)
                | Node::Mul(a, b)
                | Node::Div(a, b)
                | Node::Mod(a, b)
                | Node::Bits(_, a, b)
                | Node::Decide(a, _, b),
                None,
            ) => self.behind(a, None, out) && self.behind(b, None, out),
            _ => false,
        }
    }

    fn tests(&self, x: Term) -> Option<usize> {
        match self.flow.node(x) {
            Node::Decide(..) => Some(1),
            Node::Mul(a, b) => Some(self.tests(a)? + self.tests(b)?),
            _ => None,
        }
    }

    pub(super) fn matched(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let mut sides = [Vec::new(), Vec::new()];
        for &x in atoms {
            let Some(bits) = self.tests(x) else {
                continue;
            };
            let mut near = BTreeSet::new();
            if !self.behind(x, None, &mut near) || near.is_empty() {
                continue;
            }
            let inner = self.atoms(&[], Fact(x, Cmp::Eq, x));
            let lane = inner
                .iter()
                .any(|&y| matches!(self.flow.node(y), Node::Lane(..)));
            sides[usize::from(lane)].push((x, near, bits));
        }
        let [plainly, laned] = sides;
        for (x, near, bits) in &laned {
            for (y, other, more) in &plainly {
                let fact = Fact(*x, Cmp::Eq, *y);
                if near != other || bits + more < 3 || !s.paired.insert((*x, *y, usize::MAX)) {
                    continue;
                }
                if self.element_wise(s, fact) {
                    return true;
                }
            }
        }
        false
    }

    fn element_wise(&mut self, s: &mut State, goal: Fact) -> bool {
        let mut near = self.atoms(&[], goal).into_iter().collect::<BTreeSet<_>>();
        loop {
            let ends = s
                .facts
                .iter()
                .filter(|f| f.1 == Cmp::Eq && near.contains(&f.0));
            let more = ends.flat_map(|&f| self.atoms(&[], f)).collect::<Vec<_>>();
            let before = near.len();
            near.extend(more);
            if near.len() == before {
                break;
            }
        }
        let facts = s.facts.iter().copied();
        let facts = facts.filter(|&f| self.atoms(&[], f).iter().all(|x| near.contains(x)));
        let mut small = s.clone();
        small.facts = facts.collect();
        small.rules.clear();
        small.cases.clear();
        small.deep = false;
        if !self.shown(&mut small, goal, super::CUT) {
            return false;
        }
        s.facts.push(goal);
        true
    }

    fn element(&mut self, s: &mut State, x: Term, size: Size, [value, d]: [Term; 2]) -> bool {
        let Node::Load(memory, region, i, whole) = self.flow.node(value) else {
            return false;
        };
        if region.0 >= super::super::spec::FORMAL {
            return false;
        }
        let k = size.bytes();
        let bytes = whole.bytes();
        if bytes < k {
            return false;
        }
        let end = self.flow.constant(bytes);
        let end = self.flow.term(Node::Add(i, end));
        let length = self.flow.extent(region);
        let lanes = self.flow.constant(bytes / k);
        if !self.exact(s, i)
            || !self.exact(s, d)
            || !self.flow.entails(&s.facts, Fact(end, Cmp::Le, length))
            || !self.flow.entails(&s.facts, Fact(d, Cmp::Lt, lanes))
        {
            return false;
        }
        s.opened.insert(x);
        let width = self.flow.constant(k);
        let step = match k {
            1 => d,
            _ => self.flow.term(Node::Mul(d, width)),
        };
        let from = self.part(i, k);
        let j = match self.flow.node(d) {
            Node::Sub(to, a) if Some(a) == from && k == 1 => to,
            Node::Sub(to, a) if Some(a) == from => self.flow.term(Node::Mul(to, width)),
            _ => self.flow.term(Node::Add(i, step)),
        };
        let y = self.flow.term(Node::Load(memory, region, j, size));
        self.inherit(s, x, y);
        let heap = self.flow.heap(memory, region, &plain);
        let base = plain(Slot::Arg(region.0));
        let len = self.flow.room(region);
        let [i, j, d] = [i, j, d].map(|x| self.flow.show(x, &plain));
        let code = size as u8;
        let right = match size {
            Size::Byte => format!("{heap} ({base} + {j})"),
            _ => format!("load {k} {heap} ({base} + {j})"),
        };
        let rule = match size {
            Size::Byte => format!("byte_part \"{base}\" \"{len}\" \"{heap}\" \"{i}\" \"{j}\" \"{d}\" \"{bytes}\" SPAN"),
            _ => format!("lane_part \"{base}\" \"{len}\" \"{heap}\" \"{i}\" \"{j}\" \"{k}\" \"{d}\" \"{code}\" \"{bytes}\" SPAN {ARITH} {{ simp [pow2_num] }}"),
        };
        let mask = &self.mask;
        let span = format!("{{ assumption | {{ apply live_span \"{mask}\" \"{base}\" \"{len}\" \"h\" >> assumption }} }}");
        let rule = rule.replace("SPAN", &span);
        let more = match size {
            Size::Byte => 3,
            _ => 2,
        };
        let close = format!(" {ARITH}").repeat(more);
        let name = self.fresh("lane");
        self.line(&format!("have {name} \"lane_at {code} (load {bytes} {heap} ({base} + {i})) {d} 0 = {right}\" {{ apply {rule}{close} }}"));
        if i == "0" || j == "0" {
            self.line(&format!("unfold_at {name} [add_zero]"));
        }
        self.learn(s, Fact(x, Cmp::Eq, y), "assumption | arith");
        true
    }
}
