use super::{Definition, Flow, Range, Term, Walk, FORMAL, NEAR};
use crate::flow::spec::Actual;
use crate::flow::{plain, Fact, Node, Slot};
use crate::model::Cmp;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt::Write;

impl Flow {
    pub(super) fn ranged(&mut self, this: usize, def: &mut Definition) {
        let mut spans = Vec::new();
        let mut calls = Vec::new();
        for x in def.base.iter().flat_map(|b| b.terms()) {
            if self.spans(this, x, &mut spans, &mut calls).is_none() || !spans.is_empty() {
                return;
            }
        }
        for x in def.step.terms() {
            if self.spans(this, x, &mut spans, &mut calls).is_none() {
                return;
            }
        }
        let words = spans.iter().map(|s| s.0).collect::<BTreeSet<_>>();
        if words.is_empty() || spans.len() > 64 || calls.len() > 8 {
            return;
        }
        let mut choices = vec![Vec::new()];
        for word in words {
            let own = spans.iter().filter(|s| s.0 == word).copied();
            let found = self.widest(def, &own.collect::<Vec<_>>(), &calls);
            choices = choices
                .iter()
                .flat_map(|old: &Vec<Range>| {
                    found.iter().map(|&(lo, hi)| {
                        let mut new = old.clone();
                        new.push((word, lo, hi));
                        new
                    })
                })
                .collect();
        }
        for ranges in choices.into_iter().take(16) {
            if self.precise(def, &ranges) {
                return;
            }
            if let Some(text) = self.close(this, def, &ranges) {
                def.carry.near = Some(text);
                def.carry.ranges = ranges;
                return;
            }
        }
    }

    fn precise(&self, def: &Definition, ranges: &[Range]) -> bool {
        let Some(reach) = def.reach.as_ref().filter(|_| def.carry.same.is_none()) else {
            return false;
        };
        ranges.iter().all(|&(word, lo, hi)| {
            let same = |r: &(usize, Term)| r.0 == word && self.entails(&[], Fact(r.1, Cmp::Le, hi));
            self.number(lo) == Some(0) && reach.iter().any(same)
        })
    }

    fn spans(
        &mut self,
        this: usize,
        x: Term,
        out: &mut Vec<Range>,
        calls: &mut Vec<usize>,
    ) -> Option<()> {
        let mut all = Vec::new();
        self.subterms(x, &mut all);
        for x in all {
            match self.node(x) {
                Node::Load(memory, _, index, size) => {
                    let Node::Arg(word) = self.node(memory) else {
                        return None;
                    };
                    let width = self.constant(size.bytes());
                    let end = self.term(Node::Add(index, width));
                    out.push((word.checked_sub(FORMAL)?, index, end));
                }
                Node::Spec(k, list) if k == this => calls.push(list),
                Node::Spec(k, list) => {
                    let def = &self.specs[k];
                    let zero = self.ids.get(&Node::Num(0)).copied();
                    let spans = match (&def.carry.near, &def.reach) {
                        (Some(_), _) => def.carry.ranges.clone(),
                        (_, Some(reach)) if def.carry.needs.is_empty() => {
                            let zero = zero?;
                            reach.iter().map(|&(w, end)| (w, zero, end)).collect()
                        }
                        _ => return None,
                    };
                    for (word, lo, hi) in spans {
                        let (start, own) = self.lists[list]
                            .iter()
                            .try_fold((0, None), |(at, found), actual| match *actual {
                                Actual::Slice(m, _, start, _) if at == word => {
                                    Some((at + 3, Some((start, m))))
                                }
                                Actual::Slice(..) => Some((at + 3, found)),
                                Actual::Scalar(_) => Some((at + 1, found)),
                            })
                            .and_then(|x| x.1)?;
                        let Node::Arg(own) = self.node(own) else {
                            return None;
                        };
                        let [lo, hi] = [lo, hi].map(|x| {
                            let x = self.rebase(x, list, None);
                            self.term(Node::Add(start, x))
                        });
                        out.push((own.checked_sub(FORMAL)?, lo, hi));
                    }
                }
                _ => {}
            }
        }
        Some(())
    }

    fn widest(&mut self, def: &Definition, spans: &[Range], calls: &[usize]) -> Vec<(Term, Term)> {
        let mut moves = Vec::new();
        for &list in calls {
            let mut at = 0;
            for actual in self.lists[list].clone() {
                match actual {
                    Actual::Slice(..) => at += 3,
                    Actual::Scalar(x) => {
                        let own = self.term(Node::Arg(FORMAL + at));
                        if Some(at) != def.descent {
                            if let Some(n) = self.gain(own, x).filter(|&n| n != 0) {
                                if !moves.contains(&(own, n)) {
                                    moves.push((own, n));
                                }
                            }
                        }
                        at += 1;
                    }
                }
            }
        }
        let mut sides = [Vec::new(), Vec::new()];
        for &(_, lo, hi) in spans {
            for (side, x) in sides.iter_mut().zip([lo, hi]) {
                let ends = match def.descent {
                    None => vec![x],
                    Some(d) => {
                        let count = self.term(Node::Arg(FORMAL + d));
                        self.ends(x, count, &moves)
                    }
                };
                for x in ends {
                    if !self.reading(x) && !side.contains(&x) {
                        side.push(x);
                    }
                }
            }
        }
        let [lows, highs] = sides;
        let mut out = Vec::new();
        for &lo in &lows {
            for &hi in &highs {
                if out.len() < 16 {
                    out.push((lo, hi));
                }
            }
        }
        out
    }

    fn stage(&mut self, def: &Definition, ranges: &[Range], count: Option<Term>) -> Vec<Range> {
        let (Some(d), Some(count)) = (def.descent, count) else {
            return ranges.to_vec();
        };
        let mut out = Vec::new();
        for &(w, lo, hi) in ranges {
            let own = Node::Arg(FORMAL + d);
            out.push((w, self.plug(lo, own, count), self.plug(hi, own, count)));
        }
        out
    }

    fn close(&mut self, this: usize, def: &Definition, ranges: &[Range]) -> Option<String> {
        let one = self.constant(1);
        let count = def.descent.map(|d| self.term(Node::Arg(FORMAL + d)));
        let next = count.map(|n| self.term(Node::Add(n, one)));
        let whole = self.stage(def, ranges, next);
        let mut walk = Walk {
            this,
            def,
            needs: Vec::new(),
            calls: Vec::new(),
            ranges: whole,
            goal: ranges.to_vec(),
            count: 0,
            coarse: false,
            exact: false,
        };
        let first = match &def.base {
            Some(base) => self.turn(&mut walk, base, Vec::new())?,
            None => String::new(),
        };
        let step = self.turn(&mut walk, &def.step, Vec::new())?;
        if !walk.needs.is_empty() {
            return None;
        }
        let count = def.descent.map(|d| FORMAL + d);
        let own = plain(Slot::Arg(count.unwrap_or(FORMAL)));
        let near = ["0".to_string(), own.clone(), format!("({own} + 1)")].map(|n| {
            let names = |slot: Slot| match slot {
                Slot::Arg(k) if Some(k) == count => n.clone(),
                slot => plain(slot),
            };
            let text = |&(w, lo, hi): &Range| {
                let (lo, hi, p) = (self.show(lo, &names), self.show(hi, &names), w + 1);
                let text =
                    format!("(!j. {lo} <= j ==> j < {hi} ==> a{w} (a{p} + j) = b{w} (b{p} + j))");
                (w, text)
            };
            ranges.iter().map(text).collect::<Vec<_>>()
        });
        Some(self.kept(def, "near", &near, (&[], &BTreeMap::new()), &first, &step))
    }

    pub(super) fn inside(
        &mut self,
        w: &mut Walk,
        word: usize,
        [low, high]: [Term; 2],
        path: &mut Vec<Fact>,
        base: usize,
    ) -> Option<String> {
        if w.ranges.is_empty() {
            let goal = Fact(high, Cmp::Le, self.whole(w, word));
            return self.oblige(w, goal.into(), path, base);
        }
        let &(_, lo, hi) = w.ranges.iter().find(|r| r.0 == word)?;
        let mut lines = self.oblige(w, Fact(lo, Cmp::Le, low).into(), path, base)?;
        lines.push_str(&self.oblige(w, Fact(high, Cmp::Le, hi).into(), path, base)?);
        w.needs.is_empty().then_some(lines)
    }

    pub(super) fn again(
        &mut self,
        w: &mut Walk,
        list: usize,
        path: &mut Vec<Fact>,
        base: usize,
    ) -> Option<(String, String)> {
        let (mut lines, mut close) = (String::new(), String::new());
        if w.ranges.is_empty() {
            return Some((lines, close));
        }
        for (word, lo, hi) in w.goal.clone() {
            let span = [lo, hi].map(|x| self.rebase(x, list, None));
            lines.push_str(&self.inside(w, word, span, path, base)?);
            write!(close, " | {{ intro; apply near{word} >> {NEAR} }}").unwrap();
        }
        Some((lines, close))
    }
}
