use super::super::act::Act;
use super::super::{plain, Fact, Node, Term};
use super::{Solver, State, ARITH};
use crate::model::{Cmp, Size};

impl Solver<'_> {
    pub(super) fn zipped(
        &mut self,
        s: &mut State,
        x: Term,
        size: Size,
        [value, d, zero]: [Term; 3],
    ) -> bool {
        let Node::Lane(act @ (Act::ZipLow | Act::ZipHigh), own, [a, b, _]) = self.flow.node(value)
        else {
            return false;
        };
        let Node::Lane(Act::Spread, wide, [none, ..]) = self.flow.node(b) else {
            return false;
        };
        let (k, w) = (own.bytes(), size.bytes());
        if w != 2 * k || self.flow.number(none) != Some(0) {
            return false;
        }
        let lanes = self.flow.constant(16 / w);
        if !self.exact(s, d) || !self.flow.entails(&s.facts, Fact(d, Cmp::Lt, lanes)) {
            return false;
        }
        let from = if act == Act::ZipLow { 0 } else { 8 / k };
        let e = match self.flow.node(d) {
            Node::Num(d) => self.flow.constant(d + from),
            _ if from == 0 => d,
            Node::Sub(to, by) if self.flow.number(by) == Some(from) => to,
            _ => {
                let from = self.flow.constant(from);
                self.flow.term(Node::Add(d, from))
            }
        };
        s.opened.insert(x);
        let y = self.flow.term(Node::Lane(Act::At, own, [a, e, zero]));
        self.inherit(s, x, y);
        let [a, d, e] = [a, d, e].map(|x| self.flow.show(x, &plain));
        let (low, high, limit) = (own as u8, size as u8, own.limit());
        let name = act.name();
        let rule = name.trim_start_matches("lane_");
        let ready = "{ simp [pow2_num] }";
        let head = format!(
            "apply {rule}_any \"{}\" \"{low}\" \"{high}\" \"{k}\" \"{w}\" \"{limit}\" \"{a}\" \"{d}\"",
            wide as u8
        );
        let start = format!("{ready} {ready} {ready} {{ arith }} {{ simp }} {ARITH}");
        let proof = match act {
            Act::ZipLow => format!("{head} {start}"),
            _ => {
                let shown = self.flow.show(value, &plain);
                format!("have whole \"lane_at {high} {shown} {d} 0 = lane_at {low} {a} (DIV 8 {k} + {d}) 0\" {{ {head} {start} }}; have half \"DIV 8 {k} = {from}\" {{ simp }}; have place \"{from} + {d} = {e}\" {{ {{ diffs; arith }} | arith | simp }}; rewrite [whole, half, place]")
            }
        };
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }
}
