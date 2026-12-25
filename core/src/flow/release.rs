use super::facts::Licence;
use super::spec::Actual;
use super::{Claim, End, Fact, Flow, Item, Node, Term};
use crate::model::{Cmp, Region};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Spot {
    pub region: Region,
    pub at: Term,
}

enum Spoken {
    Place(Region, Term),
    Range(Region, Term, Term),
}

impl Flow {
    pub(super) fn released(&mut self, claim: &Claim) -> Option<Spot> {
        let mut found = Vec::new();
        self.spoken(claim.goal.0, &mut found);
        match found[..] {
            [Spoken::Place(region, at)] => Some(Spot { region, at }),
            _ => None,
        }
    }

    fn spoken(&mut self, x: Term, out: &mut Vec<Spoken>) {
        let after = self.term(Node::After);
        match self.node(x) {
            Node::Load(memory, region, at, _) if memory == after => {
                out.push(Spoken::Place(region, at));
                self.spoken(at, out);
                return;
            }
            Node::Spec(_, list) => {
                for actual in self.lists[list].clone() {
                    if let Actual::Slice(memory, region, start, length) = actual {
                        if memory == after {
                            out.push(Spoken::Range(region, start, length));
                        }
                    }
                }
            }
            Node::Scan(memory, region, at, ..) if memory == after => {
                let length = self.term(Node::Arg(region.length()));
                out.push(Spoken::Range(region, at, length));
            }
            _ => {}
        }
        self.children(x, &mut |flow, y| {
            flow.spoken(y, out);
            y
        });
    }

    fn bounds_of(&mut self, claim: &Claim, out: &mut Vec<Fact>) {
        if let Some((p, low, high)) = claim.bound {
            let own = self.term(Node::Param(p));
            out.extend([Fact(low, Cmp::Le, own), Fact(own, Cmp::Lt, high)]);
        }
        out.extend(&claim.guards);
    }

    pub(super) fn coherent(
        &mut self,
        released: &[(usize, Claim)],
        promised: &[(usize, Claim)],
    ) -> Result<(), (usize, String)> {
        let mut known = self.globals.clone();
        let plain = |c: &&(usize, Claim)| c.1.bound.is_none() && c.1.guards.is_empty();
        known.extend(promised.iter().filter(plain).map(|c| c.1.goal));
        let never = Fact(self.constant(1), Cmp::Le, self.constant(0));
        for (line, free) in released {
            let Some(spot) = self.released(free) else {
                return Err((*line, "'releases' names a part of a slice".into()));
            };
            let mut known = known.clone();
            self.bounds_of(free, &mut known);
            for (other, claim) in promised {
                let mut all = Vec::new();
                for x in [claim.goal.0, claim.goal.2] {
                    self.spoken(x, &mut all);
                }
                for &Fact(a, _, b) in &claim.guards {
                    self.spoken(a, &mut all);
                    self.spoken(b, &mut all);
                }
                for one in all {
                    let mut known = known.clone();
                    self.bounds_of(claim, &mut known);
                    match one {
                        Spoken::Place(region, _) | Spoken::Range(region, ..)
                            if region != spot.region =>
                        {
                            continue;
                        }
                        Spoken::Place(_, at) => {
                            known.extend([Fact(at, Cmp::Le, spot.at), Fact(spot.at, Cmp::Le, at)]);
                        }
                        Spoken::Range(_, start, length) => {
                            let end = self.term(Node::Add(start, length));
                            let inside =
                                [Fact(start, Cmp::Le, spot.at), Fact(spot.at, Cmp::Lt, end)];
                            known.extend(inside);
                        }
                    }
                    if !self.entails(&known, never) {
                        let text = format!(
                            "the contract releases a place that 'ensures' in line {other} may speak about"
                        );
                        return Err((*line, text));
                    }
                }
            }
        }
        Ok(())
    }

    fn touched(&self, x: Term, region: Region) -> bool {
        match self.node(x) {
            Node::Load(_, own, at, _) => own == region || self.touched(at, region),
            Node::Num(_) | Node::Arg(_) | Node::Param(_) => false,
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b) => self.touched(a, region) || self.touched(b, region),
            _ => true,
        }
    }

    pub(super) fn free_after(
        &mut self,
        header: usize,
        (own, high): (Term, Term),
        write: &Spot,
    ) -> Option<Fact> {
        if self.freed.is_empty() || self.blocks[header].loops[..] != [header] {
            return None;
        }
        let one = self.constant(1);
        let next = self.term(Node::Add(own, one));
        let p = match self.node(own) {
            Node::Param(p) => p,
            _ => return None,
        };
        let (mut open, mut seen) = (vec![header], BTreeSet::from([header]));
        let mut told = None;
        while let Some(k) = open.pop() {
            let inside = self.blocks[k].loops.contains(&header);
            if !inside && !self.quiet_after(k, write.region) {
                return None;
            }
            if let End::Return(_, all) = self.blocks[k].end.clone() {
                let passed = self.written_on(k, header, write.region)?;
                let memory = self.blocks[k].left?;
                let from = if passed { next } else { own };
                let from = self.replace(write.at, &BTreeMap::from([(p, from)]));
                let to = self.replace(write.at, &BTreeMap::from([(p, high)]));
                let mut known = self.globals.clone();
                known.extend(self.facts_after(k));
                let mut found = None;
                for (_, claim) in self.freed.clone() {
                    let claim = self.finished(&claim, &all, memory);
                    found = found.or(self.covers(&known, &claim, write.region, (from, to)));
                }
                told = Some(found?);
            }
            let next = self.blocks[k].targets();
            open.extend(next.into_iter().filter(|&to| seen.insert(to)));
        }
        told
    }

    fn quiet_after(&self, k: usize, region: Region) -> bool {
        let block = &self.blocks[k];
        let still = |i: &Item| !matches!(i, Item::Write(_) | Item::Lane(_));
        let read = |x: &Term| self.touched(*x, region);
        let ends = match &block.end {
            End::Return(_, all) | End::Jump(_, all) => !all.iter().any(read),
            End::Branch(Fact(a, _, b), ..) => !read(a) && !read(b),
            End::Call(..) | End::Open => false,
        };
        ends && block.loops.is_empty() && block.items.iter().all(still)
    }

    fn written_on(&self, k: usize, header: usize, region: Region) -> Option<bool> {
        let mut at = Some(k);
        let mut passed = false;
        while let Some(k) = at {
            if k == header {
                return Some(passed);
            }
            let writes = |i: &Item| match i {
                Item::Write(x) => matches!(self.node(*x), Node::Store(_, r, ..) if r == region),
                _ => false,
            };
            passed |= self.blocks[k].items.iter().any(writes);
            at = self.blocks[k].above;
        }
        None
    }

    fn covers(
        &mut self,
        known: &[Fact],
        claim: &Claim,
        region: Region,
        (from, to): (Term, Term),
    ) -> Option<Fact> {
        let (p, low, high) = claim.bound?;
        let Node::Load(_, own, at, _) = self.loaded_in(claim.goal.0)? else {
            return None;
        };
        let [low, high] = [low, high].map(|x| self.replace(at, &BTreeMap::from([(p, x)])));
        let fact = Fact(low, Cmp::Le, from);
        let guards = claim.guards.iter().all(|&g| self.entails(known, g));
        let whole = self.entails(known, Fact(to, Cmp::Le, high));
        (own == region && guards && whole && self.grants(Licence::Released, known, fact))
            .then_some(fact)
    }

    fn loaded_in(&mut self, x: Term) -> Option<Node> {
        let mut found = None;
        let node = self.node(x);
        if matches!(node, Node::Load(..)) {
            return Some(node);
        }
        self.children(x, &mut |flow, y| {
            found = found.or(flow.loaded_in(y));
            y
        });
        found
    }
}
