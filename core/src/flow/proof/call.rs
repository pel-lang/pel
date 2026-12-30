use super::{answer, cell, crew, manner::Manner, same};
use super::{place, Part, Simulation, Writer, TRY};
use crate::arm::{input, state_index, word, Reg, FRAME, FUEL};
use crate::flow::solve::{Known, Solver};
use crate::flow::spec::Actual;
use crate::flow::{plain, Claim, End, Fact, Flow, Item, Names, Node, Slot, Term};
use crate::model::{Cmp, Count, Reason, Region, Size, GHOST};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(super) fn turning(raw: &Claim, real: &Claim, count: usize) -> String {
    match raw.goal == real.goal {
        true => String::new(),
        false => format!("rewrite [{}]; ", swapped(count)),
    }
}

pub(super) fn reached(raw: &Claim, real: &Claim, count: usize) -> String {
    match count == 0 || raw.guards == real.guards {
        true => TRY.to_string(),
        false => format!("{{ {TRY} | {{ rewrite [{}]; {TRY} }} }}", swapped(count)),
    }
}

pub(super) fn swapped(count: usize) -> String {
    let names = (0..count).map(|i| format!("swap{i}"));
    names.collect::<Vec<_>>().join(", ")
}

fn cleared(text: &str) -> Option<String> {
    let mut parts = text.split(" * 0").collect::<Vec<_>>();
    parts.pop();
    let digit = |c: char| c.is_ascii_digit();
    let ends = parts.iter().filter_map(|part| {
        let rest = part.trim_end_matches(digit);
        (rest.ends_with('(') && rest.len() < part.len()).then(|| &part[rest.len()..])
    });
    let ends = ends.collect::<BTreeSet<_>>();
    let known = ends.iter().enumerate();
    let known = known.map(|(i, n)| format!("have zero{i} \"{n} * 0 = 0\" {{ arith }}; "));
    let names = (0..ends.len()).map(|i| format!("zero{i}"));
    let names = names.collect::<Vec<_>>().join(", ");
    (!ends.is_empty()).then(|| format!("{}rewrite [{names}]", known.collect::<String>()))
}

impl Flow {
    fn observation_bounds(&mut self, claim: &Claim) -> Vec<Claim> {
        let mut out = Vec::new();
        if claim.bound.is_some() || claim.guards.is_empty() {
            return out;
        }
        let mut terms = Vec::new();
        self.subterms(claim.goal.0, &mut terms);
        self.subterms(claim.goal.2, &mut terms);
        for x in terms {
            let Node::Spec(k, list) = self.node(x) else {
                continue;
            };
            for need in self.specs[k].carry.needs.clone() {
                if need.bound.is_none() {
                    let mut bound = self.rebase_claim(&need, list, None);
                    bound.guards.extend(&claim.guards);
                    out.push(bound);
                }
            }
        }
        out
    }

    fn supported_at_returns(&mut self, claim: &Claim) -> bool {
        let mut seen = false;
        for k in self.order.clone() {
            let End::Return(_, mut answer) = self.blocks[k].end.clone() else {
                continue;
            };
            let Some(left) = self.blocks[k].left else {
                return false;
            };
            answer.extend(self.blocks[k].state.iter().skip(1));
            let given = self.finished(claim, &answer, left);
            let mut facts = self.facts_after(k);
            facts.extend(&self.globals);
            if given
                .guards
                .iter()
                .any(|&g| self.entails(&facts, g.invert()))
            {
                continue;
            }
            seen |= given.guards.iter().all(|&g| self.entails(&facts, g));
            facts.extend(&given.guards);
            if !self.entails(&facts, given.goal) {
                return false;
            }
        }
        seen
    }
}

pub(super) fn live_across_calls(parts: &mut [Part]) {
    if parts.len() < 2
        || parts.iter().any(|p| {
            p.manner() != Manner::Plain
                || p.system.is_some()
                || p.inner.is_some()
                || p.law.signature.has_writes()
        })
    {
        return;
    }
    let mut needed = vec![BTreeSet::<Reg>::new(); parts.len()];
    for (caller, part) in parts.iter().enumerate().rev() {
        let (earlier, own) = needed.split_at_mut(caller);
        for &k in &part.flow.order {
            let End::Call(index, _, next) = part.flow.blocks[k].end else {
                continue;
            };
            let (Some(live), Some(after)) = (earlier.get_mut(index), part.code.segments.get(&next))
            else {
                return;
            };
            live.extend(after.entry.values().copied());
            let through = part.code.kept.iter().filter(|r| own[0].contains(r));
            live.extend(through.copied());
        }
    }
    needed.pop();
    for (part, live) in parts.iter_mut().zip(needed) {
        part.code.kept.retain(|&r| r >= 16 || live.contains(&r));
    }
}

pub(super) fn supply_bounds(parts: &mut [Part]) {
    let mut sites = vec![Vec::new(); parts.len()];
    for (caller, part) in parts.iter().enumerate() {
        for &k in &part.flow.order {
            if let End::Call(index, _, next) = part.flow.blocks[k].end {
                sites[index].push((caller, next));
            }
        }
    }
    for (index, sites) in sites.into_iter().enumerate().take(parts.len() - 1) {
        if parts[index].system.is_some()
            || parts[index].inner.is_some()
            || sites.iter().any(|&(caller, _)| caller == index)
        {
            continue;
        }
        for i in (0..parts[index].flow.ensures.len()).rev() {
            let changes = sites.iter().any(|&(caller, next)| {
                let block = &parts[caller].flow.blocks[next];
                block
                    .raised
                    .get(i)
                    .is_some_and(|raw| *raw != block.stated[i].1)
            });
            if !changes {
                continue;
            }
            let flow = &mut parts[index].flow;
            let claim = flow.ensures[i].clone();
            let bounds = flow.observation_bounds(&claim);
            let add = bounds
                .iter()
                .enumerate()
                .filter_map(|(j, c)| {
                    (!flow.ensures.contains(c) && flow.supported_at_returns(c)).then_some(j)
                })
                .collect::<Vec<_>>();
            if add.is_empty() {
                continue;
            }
            let raised = sites.iter().map(|&(caller, next)| {
                let flow = &mut parts[caller].flow;
                let raw = flow.blocks[next].raised.get(i)?.clone();
                let extra = flow.observation_bounds(&raw);
                (extra.len() == bounds.len()).then_some(extra)
            });
            let Some(raised) = raised.collect::<Option<Vec<_>>>() else {
                continue;
            };
            for ((caller, next), extra) in sites.iter().copied().zip(raised) {
                let block = &mut parts[caller].flow.blocks[next];
                let line = block.stated[i].0;
                for &j in add.iter().rev() {
                    block.stated.insert(i, (line, extra[j].clone()));
                    block.raised.insert(i, extra[j].clone());
                }
            }
            for &j in add.iter().rev() {
                parts[index].flow.ensures.insert(i, bounds[j].clone());
            }
        }
    }
}

impl Writer<'_> {
    fn gained(&self, next: usize, held: &[Claim]) -> Vec<Claim> {
        let mut gained = self.known(next).claims;
        gained.retain(Claim::is_plain);
        gained.extend(held.iter().filter(|c| !c.is_plain()).cloned());
        gained
    }

    pub(super) fn keep_snapshots(&mut self) {
        for k in self.sequence().into_iter().rev() {
            let End::Call(_, _, next) = self.flow.blocks[k].end else {
                continue;
            };
            let mut held = self.known(k).claims;
            held.extend(self.flow.blocks[k].items.iter().filter_map(Item::claim));
            let mut gained = self.gained(next, &held);
            let raised = self.flow.blocks[next].raised.clone();
            for (i, raw) in raised.into_iter().enumerate() {
                let mut claim = self.flow.blocks[next].stated[i].1.clone();
                if claim.is_plain() {
                    continue;
                }
                if raw != claim {
                    let mark = self.flow.mark();
                    let attempt = self.swaps(&raw, &claim, &gained, &plain);
                    self.flow.forget(mark);
                    if let Err(why) = attempt {
                        self.flow.titles.snapshots.push((raw.clone(), claim, why));
                        self.flow.blocks[next].stated[i].1 = raw.clone();
                        claim = raw;
                    }
                }
                gained.push(claim);
            }
        }
    }

    fn swaps(
        &mut self,
        raw: &Claim,
        real: &Claim,
        held: &[Claim],
        names: Names,
    ) -> Result<Vec<String>, String> {
        let buffers = self.law.signature.placed();
        let steady = buffers.filter(|b| !self.law.signature.writes(b.region));
        let spots = steady.map(|b| format!("fixed{}", state_index(b.region.0)));
        let spots = spots.collect::<Vec<_>>();
        self.swaps_by(raw, real, held, names, &spots)
    }

    pub(super) fn swaps_by(
        &mut self,
        raw: &Claim,
        real: &Claim,
        held: &[Claim],
        names: Names,
        spots: &[String],
    ) -> Result<Vec<String>, String> {
        self.swaps_near([raw, real], held, None, names, spots)
    }

    fn swaps_near(
        &mut self,
        [raw, real]: [&Claim; 2],
        held: &[Claim],
        outer: Option<&[Fact]>,
        names: Names,
        spots: &[String],
    ) -> Result<Vec<String>, String> {
        let mut found = Vec::new();
        for (a, b) in raw.guards.iter().zip(&real.guards) {
            self.swap(a.0, b.0, &mut found);
            self.swap(a.2, b.2, &mut found);
        }
        self.swap(raw.goal.0, real.goal.0, &mut found);
        self.swap(raw.goal.2, real.goal.2, &mut found);
        if let (Some(_), Some(a), Some(b)) = (outer, raw.bound, real.bound) {
            self.swap(a.1, b.1, &mut found);
            self.swap(a.2, b.2, &mut found);
        }
        let plain = held.iter().filter(|c| c.is_plain());
        let mut facts = plain.map(|c| c.goal).collect::<Vec<_>>();
        facts.extend(&self.flow.globals);
        facts.extend(outer.into_iter().flatten());
        let given = if outer.is_some() { raw } else { real };
        facts.extend(&given.guards);
        if let Some((p, lo, hi)) = given.bound {
            let x = self.flow.term(Node::Param(p));
            facts.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
        }
        let mut out = Vec::new();
        for (i, (from, to)) in found.into_iter().enumerate() {
            if let Some(proof) = self.hopped(from, to, &facts, names, spots) {
                let text = self.flow.state(Fact(from, Cmp::Eq, to), names);
                out.push(format!("have swap{i} \"{text}\" {{ {proof} }};"));
                if outer.is_some() {
                    facts.push(Fact(from, Cmp::Eq, to));
                }
                continue;
            }
            let mut before = self.recalled(held, &mut facts, Fact(to, Cmp::Eq, to), names, false);
            if let Node::Load(_, region, index, size) = self.flow.node(to) {
                let width = self.flow.constant(size.bytes());
                let end = self.flow.term(Node::Add(index, width));
                let inside = Fact(end, Cmp::Le, self.flow.extent(region));
                if !self.flow.entails(&facts, inside) {
                    before.push_str(&self.recalled(held, &mut facts, inside, names, true));
                }
            }
            if let (Node::Spec(k, a), Node::Spec(_, b)) = (self.flow.node(from), self.flow.node(to))
            {
                if let Some(why) = self.flow.unframed(k, a, &facts) {
                    let direct = self.flow.specs[k].fine && {
                        before.push_str(&self.granted(held, &mut facts, names));
                        self.flow.framed_here(k, a, &facts)
                    };
                    if !direct {
                        let needs = self.supplied(k, [a, b], held, &facts, names, spots)?;
                        before.push_str(&needs.ok_or(why)?);
                    }
                }
            }
            let text = self.flow.state(Fact(from, Cmp::Eq, to), names);
            let near = "{ intro; { { apply fixed >> FACTS } | simp | arith } }";
            let near = near.replace("FACTS", TRY);
            let spots = spots
                .iter()
                .map(|name| near.replace("fixed", name))
                .collect::<Vec<_>>()
                .join(" | ");
            let proof = match (self.flow.node(from), self.flow.node(to)) {
                (Node::Spec(k, a), Node::Spec(_, b)) => {
                    let own = self.flow.words(a, names);
                    let far = self.flow.words(b, names);
                    let def = &self.flow.specs[k];
                    let order = def.order().into_iter().map(|w| &own[w]);
                    let args = order.chain(def.moved().into_iter().map(|w| &far[w]));
                    let given = args.map(|a| format!(" \"{a}\"")).collect::<String>();
                    let rest = match def.carry.needs.is_empty() {
                        true => String::new(),
                        false => format!(" | {TRY} | {{ intro; {TRY} }}"),
                    };
                    let same = format!("apply {}_same{given} >> {{ {spots}{rest} }}", def.name);
                    match def.carry.whole {
                        Some(_) => format!(
                            "{{ {same} }} | {{ apply {}_whole{given} >> {{ {spots} }} }}",
                            def.name
                        ),
                        None => same,
                    }
                }
                (Node::Load(.., Size::Byte), _) => spots.replace("{ intro; ", "{ "),
                _ => format!("apply load_match >> {{ {spots} }}"),
            };
            if outer.is_some() {
                facts.push(Fact(from, Cmp::Eq, to));
            }
            out.push(format!("{before}have swap{i} \"{text}\" {{ {proof} }};"));
        }
        Ok(out)
    }

    fn wants(&mut self, raw: &Claim, real: &Claim, held: &[Claim], names: Names) -> Option<String> {
        let mut found = Vec::new();
        for (a, b) in raw.guards.iter().zip(&real.guards) {
            self.swap(a.0, b.0, &mut found);
            self.swap(a.2, b.2, &mut found);
        }
        self.swap(raw.goal.0, real.goal.0, &mut found);
        self.swap(raw.goal.2, real.goal.2, &mut found);
        let plain = held.iter().filter(|c| c.is_plain()).map(|c| c.goal);
        let mut facts = plain.chain(self.flow.globals.clone()).collect::<Vec<_>>();
        facts.extend(&real.guards);
        if let Some((p, lo, hi)) = real.bound {
            let x = self.flow.term(Node::Param(p));
            facts.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
        }
        self.granted(held, &mut facts, names);
        for (_, x) in found {
            let Node::Load(_, region, at, _) = self.flow.node(x) else {
                continue;
            };
            let inside = Fact(at, Cmp::Lt, self.flow.extent(region));
            if !self.flow.entails(&facts, inside) {
                let guards = Vec::new();
                let (bound, goal) = (real.bound, inside);
                let need = Claim {
                    bound,
                    guards,
                    goal,
                };
                return Some(self.flow.clear(&need));
            }
        }
        None
    }

    fn hopped(
        &mut self,
        from: Term,
        to: Term,
        near: &[Fact],
        names: Names,
        spots: &[String],
    ) -> Option<String> {
        let (Node::Spec(k, a), Node::Spec(_, b)) = (self.flow.node(from), self.flow.node(to))
        else {
            return None;
        };
        if self.flow.framed_here(k, a, near) {
            return None;
        }
        let hops = self.flow.hops(k, a, b)?;
        let mut out = String::new();
        let mut now = self.flow.words(a, names);
        let def = self.flow.specs[k].clone();
        for (i, &(word, list)) in hops.iter().enumerate() {
            let next = self.flow.words(list, names);
            let order = def.order().into_iter().map(|w| &now[w]);
            let moved = (word..word + 3).filter(|w| !def.lens.contains(w));
            let args = order.chain(moved.map(|w| &next[w]));
            let given = args.map(|a| format!(" \"{a}\"")).collect::<String>();
            let [left, right] = [&now, &next].map(|w| self.flow.applied(k, w));
            let near = spots
                .iter()
                .map(|name| {
                    format!("{{ intro; {{ {{ apply {name} >> {TRY} }} | simp | arith }} }}")
                })
                .collect::<Vec<_>>()
                .join(" | ");
            write!(out, "have hop{i} \"{left} = {right}\" {{ apply {}_move{word}{given} >> {{ {near} }} }}; ", def.name).unwrap();
            now = next;
        }
        let rules = (0..hops.len()).map(|i| format!("hop{i}"));
        let rules = rules.collect::<Vec<_>>().join(", ");
        Some(format!("{out}rewrite [{rules}]"))
    }

    fn recalled(
        &mut self,
        held: &[Claim],
        near: &mut Vec<Fact>,
        goal: Fact,
        names: Names,
        wide: bool,
    ) -> String {
        let mut out = String::new();
        for (k, x, fact) in Solver::new(self.flow).instances(held, near, goal, wide) {
            if self.flow.entails(near, fact) {
                continue;
            }
            near.push(fact);
            let whole = self.flow.announce(&held[k], names);
            let (part, x) = (self.flow.state(fact, names), self.flow.show(x, names));
            write!(out, "have known \"{part}\" {{ have every \"{whole}\" {{ assumption }}; {{ {{ apply every \"{x}\" >> {TRY} }} | {{ note own every \"{x}\"; simp_at own; {{ assumption | arith | {{ apply own >> {TRY} }} }} }} }} }}; ").unwrap();
        }
        out
    }

    fn granted(&mut self, held: &[Claim], near: &mut Vec<Fact>, names: Names) -> String {
        let mut out = String::new();
        let mut rest = held.iter().collect::<Vec<_>>();
        rest.retain(|c| c.bound.is_none() && !c.guards.is_empty());
        loop {
            let ready = rest
                .iter()
                .position(|c| c.guards.iter().all(|&g| self.flow.entails(near, g)));
            let Some(i) = ready else {
                return out;
            };
            let claim = rest.remove(i);
            if self.flow.entails(near, claim.goal) {
                continue;
            }
            near.push(claim.goal);
            let whole = self.flow.announce(claim, names);
            let part = self.flow.state(claim.goal, names);
            write!(out, "have known \"{part}\" {{ have every \"{whole}\" {{ assumption }}; apply every >> {TRY} }}; ").unwrap();
        }
    }

    fn ordered(&mut self, near: &mut Vec<Fact>, goal: Fact, names: Names) -> String {
        let (mut own, mut all) = (Vec::new(), Vec::new());
        for x in [goal.0, goal.2] {
            self.flow.subterms(x, &mut own);
        }
        for f in near.clone() {
            self.flow.subterms(f.0, &mut all);
            self.flow.subterms(f.2, &mut all);
        }
        let mut pairs = BTreeSet::new();
        for &x in &own {
            let Node::Mul(a, s) = self.flow.node(x) else {
                continue;
            };
            if self.flow.number(a).or(self.flow.number(s)).is_some() {
                continue;
            }
            for &y in &all {
                if let Node::Mul(b, t) = self.flow.node(y) {
                    if x != y && s == t && self.flow.entails(near, Fact(a, Cmp::Le, b)) {
                        pairs.insert((x, y));
                    }
                }
            }
        }
        let mut out = String::new();
        for (x, y) in pairs {
            let (Node::Mul(a, s), Node::Mul(b, _)) = (self.flow.node(x), self.flow.node(y)) else {
                continue;
            };
            let fact = Fact(x, Cmp::Le, y);
            if self.flow.entails(near, fact) {
                continue;
            }
            near.push(fact);
            let part = self.flow.state(fact, names);
            let under = self.flow.state(Fact(a, Cmp::Le, b), names);
            let [a, b, s] = [a, b, s].map(|x| self.flow.show(x, names));
            write!(out, "have under \"{under}\" {{ {TRY} }}; have known \"{part}\" {{ note step arith_le_mul \"{s}\" \"{a}\" \"{b}\"; have more \"{s} * {a} <= {s} * {b}\" {{ apply step; assumption }}; have first \"{s} * {a} = {a} * {s}\" {{ apply arith_mult_comm }}; have last \"{s} * {b} = {b} * {s}\" {{ apply arith_mult_comm }}; unfold_at more [first, last]; {TRY} }}; ").unwrap();
        }
        out
    }

    fn supplied(
        &mut self,
        k: usize,
        lists: [usize; 2],
        held: &[Claim],
        near: &[Fact],
        names: Names,
        spots: &[String],
    ) -> Result<Option<String>, String> {
        if self.flow.specs[k].reach.is_none() {
            return Ok(None);
        }
        let mut out = String::new();
        for need in self.flow.specs[k].carry.needs.clone() {
            let [raw, real] = lists.map(|list| self.flow.rebase_claim(&need, list, None));
            let mut outer = near.to_vec();
            let mut own = real.guards.clone();
            if let Some((p, lo, hi)) = real.bound {
                let x = self.flow.term(Node::Param(p));
                own.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
            }
            let (mut first, mut last) = (String::new(), String::new());
            let mut near = [&outer[..], &own].concat();
            if !self.flow.entails(&near, real.goal) {
                first = self.granted(held, &mut outer, names);
                near = [&outer[..], &own].concat();
            }
            if !self.flow.entails(&near, real.goal) {
                last = self.recalled(held, &mut near, real.goal, names, false);
            }
            if !self.flow.entails(&near, real.goal) {
                last.push_str(&self.granted(held, &mut near, names));
            }
            if !self.flow.entails(&near, real.goal) {
                last.push_str(&self.recalled(held, &mut near, real.goal, names, true));
            }
            if !self.flow.entails(&near, real.goal) {
                last.push_str(&self.ordered(&mut near, real.goal, names));
            }
            if !self.flow.entails(&near, real.goal) {
                for (fact, whole, size) in self.flow.floors(&real.guards) {
                    let part = self.flow.state(fact, names);
                    let whole = self.flow.show(whole, names);
                    write!(last, "have known \"{part}\" {{ note parts div_mod \"{whole}\" \"{size}\"; arith }}; ").unwrap();
                    near.push(fact);
                }
            }
            if !self.flow.entails(&near, real.goal) {
                return Ok(None);
            }
            let swaps = self.swaps_near([&raw, &real], held, Some(&outer), names, spots)?;
            let text = self.flow.announce(&raw, names);
            let rules = swapped(swaps.len());
            let mut turn = swaps.join(" ");
            for (a, b) in raw.guards.iter().zip(&real.guards).filter(|(a, b)| a != b) {
                let [a, b] = [a, b].map(|f| self.flow.state(*f, names));
                write!(turn, " have side \"{b}\" {{ have part \"{a}\" {{ assumption }}; unfold_at part [{rules}]; {TRY} }}; ").unwrap();
            }
            if raw.goal != real.goal {
                write!(last, "rewrite [{rules}]; ").unwrap();
            }
            write!(
                out,
                "have ask \"{text}\" {{ intro; {first}{turn}{last}{TRY} }}; "
            )
            .unwrap();
        }
        Ok(Some(out))
    }

    fn swap(&mut self, raw: Term, real: Term, out: &mut Vec<(Term, Term)>) {
        if raw == real {
            return;
        }
        let from = match (self.flow.node(raw), self.flow.node(real)) {
            (Node::Load(m, r, i, n), Node::Load(_, _, j, _)) => {
                self.swap(i, j, out);
                self.flow.term(Node::Load(m, r, j, n))
            }
            (Node::Spec(k, a), Node::Spec(_, b)) => {
                let mut mixed = Vec::new();
                let pairs = self.flow.lists[a].clone().into_iter();
                for pair in pairs.zip(self.flow.lists[b].clone()) {
                    mixed.push(match pair {
                        (Actual::Slice(m, r, i, n), Actual::Slice(_, _, j, l)) => {
                            self.swap(i, j, out);
                            self.swap(n, l, out);
                            Actual::Slice(m, r, j, l)
                        }
                        (Actual::Scalar(x), Actual::Scalar(y)) => {
                            self.swap(x, y, out);
                            Actual::Scalar(y)
                        }
                        (_, other) => other,
                    });
                }
                let mixed = self.flow.list(mixed);
                self.flow.term(Node::Spec(k, mixed))
            }
            (Node::Add(a, b), Node::Add(c, d))
            | (Node::Sub(a, b), Node::Sub(c, d))
            | (Node::Mul(a, b), Node::Mul(c, d))
            | (Node::Div(a, b), Node::Div(c, d))
            | (Node::Mod(a, b), Node::Mod(c, d))
            | (Node::Bits(_, a, b), Node::Bits(_, c, d))
            | (Node::Decide(a, _, b), Node::Decide(c, _, d)) => {
                self.swap(a, c, out);
                self.swap(b, d, out);
                return;
            }
            (Node::Wrap(a), Node::Wrap(b)) | (Node::Pow2(a), Node::Pow2(b)) => {
                self.swap(a, b, out);
                return;
            }
            _ => return,
        };
        if from != real && !out.contains(&(from, real)) {
            out.push((from, real));
        }
    }

    fn shortened(&mut self, args: &[Term], goal: Fact) -> String {
        let masks = args.iter().filter_map(|&x| self.flow.number(x));
        let masks = masks.filter(|m| *m != u64::MAX && (m + 1).is_power_of_two());
        let masks = masks.collect::<BTreeSet<_>>();
        if masks.is_empty() {
            return String::new();
        }
        let mut names = Vec::new();
        let mut known = String::new();
        for (i, m) in masks.into_iter().enumerate() {
            let (c, k) = (m + 1, (m + 1).trailing_zeros());
            let low = format!("have low \"BAND a {m} = MOD a {c}\" {{ apply mask_low \"a\" \"{k}\" {{ simp [pow2_num] }} {{ simp }} {{ simp }} }}");
            let (rule, end) = match m {
                0 => (
                    "0".into(),
                    "have one \"MOD a 1 = 0\" { arith }; rewrite [low, one]",
                ),
                _ => (format!("MOD a {c}"), "assumption"),
            };
            write!(
                known,
                "have mask{i} \"!a. BAND a {m} = {rule}\" {{ intro; {low}; {end} }}; "
            )
            .unwrap();
            names.push(format!("mask{i}"));
        }
        let first = names.join(", ");
        let mut all = Vec::new();
        self.flow.subterms(goal.0, &mut all);
        self.flow.subterms(goal.2, &mut all);
        let last = all.into_iter().filter_map(|x| match self.flow.node(x) {
            Node::Add(_, n) => self.flow.number(n),
            _ => None,
        });
        let mut turned = String::new();
        for (i, n) in last.collect::<BTreeSet<_>>().into_iter().enumerate() {
            write!(
                turned,
                "have turn{i} \"!a. {n} + a = a + {n}\" {{ intro; arith }}; "
            )
            .unwrap();
            names.push(format!("turn{i}"));
        }
        let all = names.join(", ");
        format!(" | {{ {known}{{ {{ simp [{first}, add_assoc] >> {TRY} }} | {{ {turned}simp_at part [{all}]; {TRY} }} }} }}")
    }

    pub(super) fn cross(
        &mut self,
        k: usize,
        m: &Simulation,
        facts: &Known,
        far: Option<usize>,
        near: usize,
    ) -> Result<(), String> {
        let End::Call(index, args, next) = self.flow.blocks[k].end.clone() else {
            return Err("unexpected call".into());
        };
        let itself;
        let callee = match self.callees.get(index) {
            Some(part) => part,
            None => {
                itself = Part {
                    flow: self.flow.clone(),
                    law: self.outer.clone(),
                    inner: None,
                    code: self.code.clone(),
                    system: None,
                    spent: false,
                    calm: self.manner == Manner::Calm,
                };
                &itself
            }
        };
        let tag = index + 1;
        let words = args
            .iter()
            .map(|&x| self.flow.show(x, &plain))
            .collect::<Vec<_>>();
        let state = self.flow.blocks[k].state.iter();
        let state = state.map(|&x| self.flow.show(x, &plain));
        let state = state.collect::<Vec<_>>();
        let streams = self.law.signature.placed().filter(|b| b.stream());
        let streams = streams.flat_map(|b| [b.region.0, b.region.length()]);
        let streams = streams.collect::<Vec<_>>();
        let near_pure = self.manner.fueled()
            && callee.system.is_none()
            && callee.flow.blocks[0].state.is_empty();
        let mut told = words
            .iter()
            .cloned()
            .enumerate()
            .collect::<BTreeMap<_, _>>();
        if self.manner.fueled() && !near_pure {
            told.extend(
                state
                    .iter()
                    .cloned()
                    .enumerate()
                    .map(|(j, x)| (GHOST + j, x)),
            );
            told.extend(streams.iter().map(|&j| (j, plain(Slot::Arg(j)))));
        }
        let told = told;
        let before = self.memory(self.flow.blocks[k].left, &plain);
        let mut regs = BTreeMap::<Reg, String>::new();
        for (&j, word) in &told {
            regs.insert(input(j), word.clone());
        }
        let result = self.flow.blocks[next].params.clone();
        let value = |p: usize| result.iter().position(|&q| q == p).map(answer);
        let own = |x: Term| matches!(self.flow.node(x), Node::Param(p) if result.contains(&p));
        let landing = self.code.segments[&next].entry.clone();
        let back = self.code.segments[&next].back.clone();
        let stays = |x: Term| !own(x) && !back.contains_key(&x);
        for (&x, &r) in landing.iter().filter(|e| *e.1 < FUEL && stays(*e.0)) {
            regs.insert(r, self.flow.show(x, &plain));
        }
        for (j, text) in state.iter().enumerate() {
            regs.insert(input(GHOST + j), text.clone());
        }
        let mut states = regs
            .iter()
            .map(|(r, text)| format!("{} = {text}", self.kept_at(*r, "q", "deep")))
            .collect::<Vec<_>>();
        states.extend(self.kept().iter().map(|&r| same("q", "r", r)));
        let saved = self
            .saved(self.tall && self.code.frame > 0)
            .replace("u j", "q j");
        states.push(format!("({saved})"));
        let home = place(near);
        states.push(format!("q 30 = {home}"));
        if self.tall {
            states.push(format!("q 31 = {}", self.base()));
            states.push("still H (r 31) deep G".into());
        }
        let vars = self.vars(k, &plain);
        let (admitted, goal) = (self.admitted(), self.goal());
        let mut premises = vec![
            format!("{admitted} R W r h"),
            self.whole(),
            format!("p + {} < WORD", self.code.own),
        ];
        premises.extend(self.past());
        let to = match far {
            Some(at) => format!("({} + dist)", place(at)),
            None => "p".into(),
        };
        if far.is_some() {
            premises.push(format!("{to} < WORD"));
            premises.push(format!("meets{tag} {}f {to}", callee.lead()));
        }
        let known = facts.texts(self.flow, &plain);
        premises.extend(known.iter().cloned());
        if let Some(at) = self.behavior.at.get(&k) {
            premises.push(at.clone());
        }
        let loops = self.flow.blocks[k].loops.clone();
        for &h in &loops {
            premises.push(format!("({})", self.again(h, 'y', "q", None)));
        }
        premises.extend(states.iter().cloned());
        let heaps = self.heaps();
        let typed = self.scope[&k]
            .iter()
            .map(|&p| plain(Slot::Param(p)))
            .map(|v| match heaps.contains(&v) {
                true => format!(" ({v}:num -> num)"),
                false if self.flow.blocks[k].state.is_empty() => format!(" {v}"),
                false => format!(" ({v}:num)"),
            })
            .collect::<String>();
        let (ghosts, more, opened) = (self.ghosts(), self.more(), self.opened());
        let physical = self.veiled("deep", &before);
        let distance = far.map_or("", |_| " (dist:num)");
        let log = self.journal_type();
        let prior = self.prior_type();
        let later = if self.behavior.events && !near_pure {
            " later"
        } else {
            ""
        };
        let mut text = format!(
            "\ntheorem cross{k}: !f R W{ghosts} (r:num -> num) (h:num -> num) p{typed}{distance} (q:num -> num) z c nf vf{more}{prior}{log}. {} ==> returns f R W (Mach q z c {} {physical} nf vf) {goal}\nproof\n  intro\n  have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}\n  have allowed \"{admitted} R W r h\" {{ assumption }}\n  unfold_at allowed [{opened}]\n",
            premises.join(" ==> "),
            to,
        );
        let mut line = |t: String| {
            text.push_str("  ");
            text.push_str(&t);
            text.push('\n');
        };
        for (r, word) in &regs {
            line(format!(
                "have a{r} \"{} = {word}\" {{ assumption }}",
                self.kept_at(*r, "q", "deep")
            ));
        }
        for r in self.kept() {
            line(format!(
                "have b{r} \"{}\" {{ assumption }}",
                same("q", "r", r)
            ));
        }
        line(format!("have calm \"{saved}\" {{ assumption }}"));
        line(format!("have link \"q 30 = {home}\" {{ assumption }}"));
        if self.tall {
            line(format!(
                "have sp \"q 31 = {}\" {{ assumption }}",
                self.base()
            ));
            for text in self.grounds() {
                line(text);
            }
        }
        let mask = self.mask();
        let needs = self.flow.blocks[k].needs.clone();
        let steady = match before.as_str() {
            "h" => Vec::new(),
            _ => self
                .law
                .signature
                .placed()
                .map(|b| b.region)
                .filter(|r| !self.law.signature.writes(*r))
                .collect::<Vec<_>>(),
        };
        let mut views = Vec::<(usize, String, String, String, bool)>::new();
        for buffer in callee.law.signature.placed() {
            let (at, size) = (buffer.region.0, buffer.count().slot);
            let rat = word(at);
            let rsize = word(size);
            if buffer.ghost {
                let extent = callee.law.signature.room(buffer.region);
                let (first, count) = match buffer.table() {
                    true => (&format!("({rat})"), &extent),
                    false => (&told[&at], &told[&size]),
                };
                let rsize = match buffer.table() {
                    true => extent.clone(),
                    false => rsize.clone(),
                };
                let start = first;
                let id = state_index(at);
                line(format!("have view{id} \"ordinary {start} {count} {before}\" {{ assumption | {{ apply live_span \"{mask}\" \"{rat}\" \"{rsize}\" \"h\" >> assumption }} }}"));
                for (other, space, first, extent, _) in views.iter().filter(|v| v.4) {
                    let rother = word(*other);
                    line(format!("have gap \"separate ({rother}) ({space}) ({rat}) ({rsize})\" {{ assumption | {{ apply separate_reverse; assumption }} }}"));
                    line(format!("have gap \"separate {first} {extent} {start} {count}\" {{ assumption | {{ apply separate_views \"{rother}\" \"{space}\" \"{rat}\" \"{rsize}\" >> {TRY} }} | {{ apply separate_views \"{rother}\" \"{space}\" \"{rat}\" \"{rsize}\" >> {{ simp | {TRY} }} }} }}"));
                }
                continue;
            }
            let base = match self.flow.node(args[at]) {
                Node::Add(a, _) => a,
                _ => args[at],
            };
            let Node::Arg(from) = self.flow.node(base) else {
                return Err("expected a slice argument".into());
            };
            let rfrom = word(from);
            let len = self.law.signature.room(Region(from));
            let count = match buffer.fixed.filter(|_| buffer.known) {
                Some(n) => n.to_string(),
                None => {
                    let known = words[size].parse().ok();
                    let known = known.and_then(|n| buffer.count().value(n));
                    let text = |count: Count| match count.plain() {
                        Some(_) => words[size].clone(),
                        None => format!("({})", count.text(&words[size])),
                    };
                    known.map_or_else(|| text(buffer.count()), |n| n.to_string())
                }
            };
            let count = match (count.parse::<u64>(), buffer.unit.stride) {
                (_, 1) => count,
                (Ok(n), stride) if n <= u64::MAX / stride => (n * stride).to_string(),
                (_, stride) => format!("({count} * {stride})"),
            };
            let (start, count) = (&words[at], &count);
            let first = match self.flow.node(args[at]) {
                Node::Add(..) => start.clone(),
                _ => format!("({start} + 0)"),
            };
            let settle = |name: &str| match self.flow.node(args[at]) {
                Node::Add(..) => String::new(),
                _ => format!("; unfold_at {name} [add_zero]"),
            };
            line(format!("have span \"ordinary ({rfrom}) ({len}) {before}\" {{ assumption | {{ apply live_span \"{mask}\" \"{rfrom}\" \"{len}\" \"h\" >> assumption }} }}"));
            line(format!("have view{at} \"ordinary {first} {count} {before}\" {{ {{ rewrite [add_zero]; assumption }} | assumption | {{ apply ordinary_view \"{rfrom}\" \"{len}\" >> {TRY} }} }}{}", settle(&format!("view{at}"))));
            let permits = if buffer.crew {
                Vec::new()
            } else if callee.law.signature.writes(buffer.region) {
                vec!["R", "W"]
            } else {
                vec!["R"]
            };
            for permit in permits {
                let window = self.cutout(permit, from, &len).unwrap_or_else(|| {
                    format!("apply access_window \"{permit}\" \"{rfrom}\" \"{len}\" >> {TRY}")
                });
                line(format!("have view{at}{permit} \"permits {permit} {first} {count}\" {{ {{ rewrite [add_zero]; assumption }} | assumption | {{ {window} }} }}{}", settle(&format!("view{at}{permit}"))));
            }
            if self.tall {
                line(format!("have away{at} \"clear H {first} {count}\" {{ {{ rewrite [add_zero]; assumption }} | assumption | {{ apply clear_part \"H\" \"{rfrom}\" \"{len}\" >> {TRY} }} | {{ rewrite [add_zero]; apply clear_head \"H\" \"{rfrom}\" \"{len}\" >> {TRY} }} }}{}", settle(&format!("away{at}"))));
            }
            for (other, space, first, extent, write) in &views {
                let mine = callee.law.signature.writes(buffer.region);
                if !(mine || *write) {
                    continue;
                }
                if *other == from {
                    let side = |s: &str| format!("{{ unfold [separate_def]; {s} >> {TRY} }}");
                    let loose = [format!("{{ unfold [separate_def]; cases \"{start} + {count} <= {first}\" >> {{ {{ right; right; right; assumption }} | {{ right; right; left; {TRY} }} }} }}")];
                    let sides = ["right; right; left", "right; right; right"].map(side);
                    let mut items = self.flow.blocks[k].items.iter();
                    let open = items
                        .any(|i| matches!(i, Item::Need(_, Reason::Disjoint, c) if !c.is_plain()));
                    let sides = [&sides[..], if open { &loose } else { &[] }].concat();
                    line(format!(
                        "have gap \"separate {first} {extent} {start} {count}\" {{ {} }}",
                        sides.join(" | ")
                    ));
                    continue;
                }
                let rother = word(*other);
                line(format!("have gap \"separate ({rother}) ({space}) ({rfrom}) ({len})\" {{ assumption | {{ apply separate_reverse; assumption }} }}"));
                line(format!("have gap \"separate {first} {extent} {start} {count}\" {{ assumption | {{ apply separate_views \"{rother}\" \"{space}\" \"{rfrom}\" \"{len}\" >> {TRY} }} }}"));
            }
            let write = callee.law.signature.writes(buffer.region);
            views.push((from, len, start.clone(), count.clone(), write));
        }
        for region in &steady {
            let (a, n) = (region.0, self.law.signature.room(*region));
            let ra = word(a);
            let outside = self.law.signature.excludes(*region);
            let id = state_index(a);
            line(format!("have fixed{id} \"!x. {ra} <= x ==> x < {ra} + {n} ==> {before} x = h x\" {{ intro; have inside \"byte_in ({ra}) ({n}) x\" {{ unfold [byte_in_def]; split >> assumption }}; apply live_read \"{mask}\" >> {{ assumption | {{ apply live_entry }} | {{ {outside} }} }} }}"));
        }
        let held = facts.claims.clone();
        for (i, (raw, real)) in needs.iter().enumerate() {
            let swaps = self.swaps(raw, real, &held, &plain)?;
            if swaps.is_empty() {
                continue;
            }
            let text = self.flow.announce(real, &plain);
            let goal = self.flow.announce(raw, &plain);
            line(format!("have flat{i} \"{text}\" {{ {TRY} }}"));
            let given = real.bound.map_or(String::new(), |b| {
                format!(" \"{}\"", plain(Slot::Param(b.0)))
            });
            let known = match real.is_plain() {
                true => "assumption".to_string(),
                false => format!("apply flat{i}{given} >> {TRY}"),
            };
            let rules = turning(raw, real, swaps.len());
            line(format!(
                "have need{i} \"{goal}\" {{ intro; {}{rules}{known} }}",
                swaps.join(" ")
            ));
        }
        let entry = callee.flow.order.first().copied().unwrap_or(0);
        let demands = &callee.flow.blocks[entry].stated;
        let posed = self.flow.blocks[k].posed.clone();
        for ((_, asked), i) in demands.iter().zip(posed) {
            let (raw, real) = &needs[i];
            let own = asked.bound.map(|b| b.0);
            let bound = raw.bound.map(|b| b.0);
            let names = |slot: Slot| match (slot, bound) {
                (Slot::Param(p), Some(b)) if own == Some(p) => plain(Slot::Param(b)),
                (Slot::Arg(j), _) if told.contains_key(&j) => told[&j].clone(),
                (Slot::Memory, _) => before.clone(),
                (slot, _) => plain(slot),
            };
            let from = self.flow.announce(raw, &plain);
            let to = callee.flow.announce(asked, &names);
            if from == to {
                continue;
            }
            let digit = |part: &str| part.starts_with(|c: char| c.is_ascii_digit());
            let power = match to.split("(pow2 ").skip(1).any(digit) {
                true => format!(" | {{ simp [pow2_num, pow2_zero] >> {TRY} }}"),
                false => String::new(),
            };
            let flat = format!("{{ {TRY} | {{ simp [add_assoc] >> {TRY} }}{power} }}");
            let Some(bound) = bound else {
                line(format!("have shaped{i} \"{to}\" {{ {flat} }}"));
                continue;
            };
            let name = match self.swaps(raw, real, &held, &plain)?.is_empty() {
                true => {
                    line(format!("have whole{i} \"{from}\" {{ assumption }}"));
                    "whole"
                }
                false => "need",
            };
            let spot = plain(Slot::Param(bound));
            let part = self.flow.state(raw.goal, &plain);
            line(format!("have shaped{i} \"{to}\" {{ intro; have part \"{part}\" {{ apply {name}{i} \"{spot}\" >> {flat} }}; {flat} }}"));
        }
        let rules = told
            .keys()
            .filter(|&&j| j != GHOST)
            .map(|&j| format!("a{}", input(j)))
            .collect::<Vec<_>>()
            .join(", ");
        let open = if rules.is_empty() {
            String::new()
        } else {
            format!("rewrite [{rules}]; ")
        };
        let tables = super::local::tables(&callee.law).into_iter();
        let tables = tables.map(|k| format!(" table{k}")).collect::<String>();
        let (need, done) = match self.tall {
            true => (
                format!("need{tag} H deep{tables} R W"),
                format!("done{tag} H deep"),
            ),
            false => (
                format!("need{tag}{tables} R W"),
                format!("done{tag}{}", if near_pure { "" } else { self.journal() }),
            ),
        };
        let mut start = "apply meets >> assumption".to_string();
        if far.is_some() {
            line(format!(
                "have meets \"meets{tag} {}f {to}\" {{ assumption }}",
                callee.lead()
            ));
            line(format!("unfold_last [meets{tag}_def]"));
        }
        if self.tall {
            let rest = self.rest();
            line("have tamed \"tame H deep\" { have s \"still H (r 31) deep G\" { assumption }; unfold_at s [still_def]; assumption }".into());
            let own = self.guarded_room();
            let quoted = own.replace(' ', "\" \"");
            line(format!("have floor \"roomy {own} (q 31) {}\" {{ rewrite [sp]; apply roomy_less \"{quoted}\" \"{}\" \"{rest}\" {{ assumption }} {TRY} }}", callee.reach(&words), self.base()));
        }
        if index == self.callees.len() {
            let past = self.past().ok_or("missing induction hypothesis")?;
            line(format!("have past \"{past}\" {{ assumption }}"));
            start = format!(
                "apply past >> {{ assumption | {{ {open}{{ assumption | arith }} }} | arith }}"
            );
        }
        let part = !callee.flow.strips.is_empty() && callee.law.signature.crew().is_none();
        let all = match part {
            true => format!("{{ {TRY} | {{ apply opened_from; assumption }} }}"),
            false => TRY.to_string(),
        };
        line(format!(
            "have ready \"{need} q {before}\" {{ unfold [need{tag}_def]; {open}conjs >> {all} }}"
        ));
        let state = format!("(Mach q z c {} {physical} nf vf) ({done} q {before})", to);
        if near_pure {
            line(format!(
                "have swift \"returns  f R W {state}\" {{ {start} }}"
            ));
            start = "apply acts_pure; assumption".into();
        }
        let light = callee.manner() == Manner::Plain;
        if self.woven() && light {
            line(format!(
                "have swift \"returns  f R W {state}\" {{ {start} }}"
            ));
            start = "apply weaves_pure; assumption".into();
        }
        if let (Some(manned), Some(own)) = (self.manned("r"), callee.law.signature.crew()) {
            let room = self.law.signature.crew().map_or(0, |r| r.0);
            line(format!("have filed \"filed q\" {{ have old \"{manned}\" {{ assumption }}; unfold_at old [manned_def]; have was \"filed r\" {{ assumption }}; unfold_at was [filed_def]; have link \"r 15 < WORD\" {{ apply filed_link; assumption }}; apply filed_same \"r\" {{ assumption }} {{ arith }} {{ arith }} {{ intro; apply calm >> assumption }} }}"));
            let known = crew::manned(own.0, "q");
            line(format!("have manned \"{known}\" {{ apply manned_same \"f\" \"act\" \"J\" \"Q\" \"{}\" \"{}\" \"r\" {{ assumption }} {{ assumption }} {{ arith }} {{ arith }} }}", word(room), word(room + 1)));
        }
        if near_pure && self.behavior.events {
            line(format!(
                "apply notes_lift; apply follow \"{done} q {before}\" {{ assumption }}"
            ));
        } else if self.behavior.events {
            let (source, pause) = self
                .behavior
                .pause
                .get(&k)
                .ok_or("a call needs a source request rule")?;
            let watch = format!("waiting_{source} q {before} log");
            let pay = super::events::payment(self.behavior.prefixes);
            let law = super::system::kernel(self.callees)?
                .ok_or("a call needs a system")?
                .answer();
            line(format!("have ran \"notes {pay} ({watch}) legal reply {law} Y f R W log {state}\" {{ {start} }}"));
            line(format!("apply notes_follow \"{done} q {before}\" \"{watch}\" {{ assumption }} {{ intro; {pause} }}"));
        } else {
            line(format!("have ran \"returns f R W {state}\" {{ {start} }}"));
            let follow = self.manner.follow();
            line(format!(
                "apply {follow} \"{done} q {before}\" {{ assumption }}"
            ));
        }
        if self.quiet() {
            line(format!("{{ intro; have top \"stack_top t = q 31\" {{ apply level{tag} \"H\" \"deep\" \"q\" \"{before}\"; assumption }}; rewrite [top, stack_top_def]; arith }}"));
        }
        line("intro".into());
        if near_pure && self.behavior.events {
            line("apply leave".into());
        }
        line(format!(
            "have over \"{done} q {before}{later} t\" {{ assumption }}"
        ));
        line(format!("unfold_at over [done{tag}_def]"));
        let replies = callee.flow.replies();
        let mut ends = replies
            .iter()
            .map(|&k| format!("u {} = {}", state_index(k), answer(k)))
            .collect::<Vec<_>>();
        let names = replies.into_iter().map(answer).collect::<Vec<_>>();
        let names = names.join(" ");
        ends.extend(callee.kept().map(|r| same("u", "q", r)));
        ends.extend(callee.left("u", "q"));
        if self.manner.fueled() && !near_pure {
            let less = if callee.spent { "<" } else { "<=" };
            ends.push(format!("u 1000 {less} q 1000"));
        }
        let firm = "!j. 16  <= j ==> ~scratch  j ==> u j = q j";
        ends.push(match near_pure {
            true => format!("({firm})"),
            false => "(!j. 16 <= j ==> ~scratch j ==> u j = q j)".into(),
        });
        let ends = ends.join(" /\\ ");
        let landed = self.veiled("g", "m");
        line(format!("have down \"?u x1 x2 x3 x4. t = Mach u x1 x2 (q 30) {landed} x3 x4 /\\ {ends}\" {{ apply landed \"t\" \"\\u. {ends}\" \"{landed}\" \"q 30\"; assumption }}"));
        line("cases down".into());
        line(format!(
            "have shape \"t = Mach u x1 x2 {home} {landed} x3 x4\" {{ have flat \"t = Mach u x1 x2 (q 30) {landed} x3 x4\" {{ assumption }}; unfold_at flat [link]; assumption }}"
        ));
        if near_pure {
            line(format!("have firm \"{firm}\" {{ assumption }}"));
            line("have after \"!j. 16 <= j ==> ~scratch j ==> u j = q j\" { intro; apply firm { arith } { apply not_passing; assumption } }".into());
            for (&r, text) in regs.range(FUEL..) {
                let (now, then) = (cell("u", r), cell("q", r));
                line(format!("have c{r} \"{now} = {text}\" {{ have near \"{now} = {then}\" {{ apply firm {{ arith }} {{ simp [scratch _def] }} }}; arith }}"));
            }
        } else {
            line("have after \"!j. 16 <= j ==> ~scratch j ==> u j = q j\" { assumption }".into());
        }
        let rules = if rules.is_empty() {
            String::new()
        } else {
            format!(", {rules}")
        };
        let history = if self.behavior.events && !near_pure && callee.system.is_none() {
            " log later"
        } else {
            ""
        };
        line(format!(
            "have gave \"give{tag} q {before} {names} m{history}\" {{ assumption }}"
        ));
        line(format!("unfold_at gave [give{tag}_def{rules}]"));
        let writes = callee.law.signature.has_writes();
        let ended = if writes {
            "m".to_string()
        } else {
            before.clone()
        };
        let there = |slot: Slot| match slot {
            Slot::Arg(j) if told.contains_key(&j) => told[&j].clone(),
            Slot::Memory => before.clone(),
            Slot::After => ended.clone(),
            Slot::Answer(k) => answer(k),
            Slot::Param(p) => format!("w{p}"),
            slot => plain(slot),
        };
        let fresh = self.flow.blocks[next].fresh;
        let tanks = self.flow.blocks[next].tanks.clone();
        let tank = |p: usize| tanks.iter().find(|t| t.1 == p).map(|t| t.0);
        let here = |slot: Slot| match slot {
            Slot::Param(p) if result.contains(&p) => value(p).unwrap_or_default(),
            Slot::Param(p) if fresh == Some(p) => "m".into(),
            Slot::Param(p) if tank(p) == Some(0) => "(u 1000)".into(),
            Slot::Param(p) if tank(p).is_some() => answer(GHOST + tank(p).unwrap_or_default()),
            slot => plain(slot),
        };
        let stated = self.flow.blocks[next].stated.clone();
        let raws = &callee.flow.ensures;
        let raised = self.flow.blocks[next].raised.clone();
        let mut gained = self.gained(next, &held);
        for (i, (_, claim)) in stated.iter().enumerate() {
            let real = self.flow.announce(claim, &here);
            let shifted = raised.get(i).unwrap_or(claim);
            let text = self.flow.announce(shifted, &here);
            let Some(raw) = raws.get(i) else {
                break;
            };
            let from = callee.flow.announce(raw, &there);
            line(match cleared(&from) {
                Some(rest) => {
                    format!("have raw{i} \"{from}\" {{ {{ {TRY} | {{ {rest} >> assumption }} }} }}")
                }
                None => format!("have raw{i} \"{from}\" {{ {TRY} }}"),
            });
            let promise = callee.flow.clear(raw);
            let swaps = self.swaps(shifted, claim, &gained, &here)?;
            let mark = self.flow.mark();
            let wants = self.wants(shifted, claim, &gained, &here);
            self.flow.forget(mark);
            let told = format!("{promise}\u{1f}{}", wants.unwrap_or_default());
            let place = self.flow.blocks[next].line;
            let tag = self.private.map_or(String::new(), |t| format!("{t}_"));
            writeln!(self.origins, "cross{tag}{k}.{i}\t{place}\tCall\t{told}").unwrap();
            let bound = claim.bound.map(|b| b.0);
            let first = raw.bound.map(|b| b.0);
            let there = |slot: Slot| match (slot, bound) {
                (Slot::Param(p), Some(b)) if first == Some(p) => plain(Slot::Param(b)),
                (slot, _) => there(slot),
            };
            let given = bound.map_or(String::new(), |b| format!(" \"{}\"", plain(Slot::Param(b))));
            let part = callee.flow.state(raw.goal, &there);
            let masked = match from.contains("BAND") {
                true => self.shortened(&args, shifted.goal),
                false => String::new(),
            };
            let flat = format!("{{ {TRY} | {{ simp [add_assoc] >> {TRY} }}{masked} }}");
            if from != text {
                line(if claim.is_plain() {
                    format!("have stated{i} \"{text}\" {{ {flat} }}")
                } else {
                    format!("have stated{i} \"{text}\" {{ intro; have part \"{part}\" {{ apply raw{i}{given} >> {flat} }}; {flat} }}")
                });
            }
            if !swaps.is_empty() {
                let name = if from == text { "raw" } else { "stated" };
                let part = self.flow.state(shifted.goal, &here);
                let known = match claim.is_plain() {
                    true => "assumption".to_string(),
                    false => {
                        let near = reached(shifted, claim, swaps.len());
                        format!("apply {name}{i}{given} >> {near}")
                    }
                };
                line(format!("have real{i} \"{real}\" {{ intro; {}have part \"{part}\" {{ {known} }}; unfold_at part [{}]; {TRY} }}", swaps.join(" "), swapped(swaps.len())));
            }
            if !claim.is_plain() {
                gained.push(claim.clone());
            }
        }
        if writes {
            let spans = views.iter().filter(|v| v.4).collect::<Vec<_>>();
            let part = spans
                .iter()
                .map(|v| format!("byte_in {} {}", v.2, v.3))
                .collect::<Vec<_>>();
            let (own, inside) = match part.as_slice() {
                [one] => (format!("({one})"), format!("{one} x")),
                all => {
                    let all = all.iter().map(|a| format!("{a} x")).collect::<Vec<_>>();
                    let all = all.join(" \\/ ");
                    (format!("(\\x. {all})"), all)
                }
            };
            line(format!(
                "have moved \"live {own} {before} m\" {{ assumption | {{ simp >> assumption }} }}"
            ));
            let mut arms = Vec::new();
            for v in &spans {
                let region = Region(v.0);
                let member = self.law.signature.allows(region)?;
                arms.push(format!("have inner \"byte_in {} {} x\" {{ assumption }}; unfold_at inner [byte_in_def]; {member}", v.2, v.3));
            }
            let inner = match arms.as_slice() {
                [one] => one.clone(),
                arms => format!("cases within {{ {} }}", arms.join(" } { ")),
            };
            line(format!("have living \"live {mask} h m\" {{ apply live_extend \"{own}\" \"{mask}\" \"h\" \"{before}\" {{ assumption | apply live_entry }} {{ assumption }} {{ intro; have within \"{inside}\" {{ assumption }}; {inner} }} }}"));
            for (i, (_, claim)) in stated.iter().enumerate().skip(raws.len()) {
                let text = self.flow.announce(claim, &here);
                let (Some((p, ..)), Node::Load(_, region, ..)) =
                    (claim.bound, self.flow.node(claim.goal.0))
                else {
                    return Err("unexpected frame claim".into());
                };
                let spot = format!("({} + {})", word(region.0), plain(Slot::Param(p)));
                let mut steps = String::new();
                for v in &spans {
                    let gone = format!("have gone \"~byte_in {} {} {spot}\"", v.2, v.3);
                    if v.0 == region.0 {
                        write!(steps, "{gone} {{ intro; have inner \"byte_in {} {} {spot}\" {{ assumption }}; unfold_at inner [byte_in_def]; arith }}; ", v.2, v.3).unwrap();
                        continue;
                    }
                    let (p, n) = (region.0, self.law.signature.room(region));
                    let (rp, rv) = (word(p), word(v.0));
                    write!(steps, "have near \"byte_in ({rp}) ({n}) {spot}\" {{ unfold [byte_in_def]; split >> arith [arith_zero_le] }}; have gap \"separate ({rp}) ({n}) ({}) ({})\" {{ assumption | {{ apply separate_reverse; assumption }} }}; have away \"~byte_in ({}) ({}) {spot}\" {{ apply apart_from \"{rp}\" \"{n}\" >> assumption }}; {gone} {{ assumption | {{ intro; have inner \"byte_in {} {} {spot}\" {{ assumption }}; have wide \"byte_in ({}) ({}) {spot}\" {{ unfold_at inner [byte_in_def]; unfold [byte_in_def]; split >> {{ arith | {{ diffs; arith }} }} }}; absurd }} }}; ", rv, v.1, rv, v.1, v.2, v.3, rv, v.1).unwrap();
                }
                let mut outside = "assumption".to_string();
                for _ in 1..spans.len() {
                    outside = format!("apply neither {{ assumption }} {{ {outside} }}");
                }
                line(format!("have still{i} \"{text}\" {{ intro; {steps}apply live_read \"{own}\" \"{before}\" {{ assumption }} {{ {outside} }} }}"));
            }
        } else {
            line(format!("have quiet \"m = {before}\" {{ assumption }}"));
        }
        for &r in regs.keys().filter(|r| (FRAME..FUEL).contains(*r)) {
            let (now, then) = (self.kept_at(r, "u", "g"), self.kept_at(r, "u", "deep"));
            line(format!("have c{r} \"{now} = {}\" {{ have near \"{now} = {then}\" {{ apply cell_still \"g\" \"deep\" \"H\" \"q 31\" {{ assumption }} {{ arith }} }}; arith }}", regs[&r]));
        }
        if self.tall {
            line(format!("have low \"u 31 = {}\" {{ have near \"u 31 = q 31\" {{ apply after >> {{ arith | simp [scratch_def] }} }}; arith }}", self.base()));
            line("have upper \"still H (r 31) g G\" { apply still_over \"g\" \"deep\" \"G\" \"H\" \"q 31\" \"r 31\" { assumption } { assumption } { arith } }".into());
        }
        let calm = |r: &&Reg| callee.code.kept.contains(r);
        for &r in regs.keys().filter(calm) {
            line(format!(
                "have c{r} \"{} = {}\" {{ have near \"{}\" {{ assumption }}; arith }}",
                cell("u", r),
                regs[&r],
                same("u", "q", r)
            ));
        }
        for (j, r) in back.values() {
            let (now, then) = (cell("u", *r), cell("q", input(*j)));
            line(format!(
                "have l{r} \"{now} = {}\" {{ have near \"{now} = {then}\" {{ assumption }}; arith }}",
                words[*j]
            ));
        }
        for r in self.kept() {
            line(format!(
                "have d{r} \"{}\" {{ have near \"{}\" {{ assumption }}; arith }}",
                same("u", "r", r),
                same("u", "q", r)
            ));
        }
        let quiet = if writes { "" } else { "; rewrite [quiet]" };
        line(format!("rewrite [shape]{quiet}"));
        let given = self.scope[&next]
            .iter()
            .map(|&p| format!("\"{}\" ", here(Slot::Param(p))))
            .collect::<String>();
        line(format!(
            "apply go{next} \"f\" \"R\" \"W\"{} \"r\" \"h\" \"p\" {given}",
            self.given()
        ));
        let state = self.known(next);
        let mut close = self.basics();
        close.push_str(&format!(" {TRY}").repeat(state.claims.len()));
        close.push_str(&" { assumption }".repeat(state.cases.len() + state.live.len()));
        let count = self.code.segments[&next].entry.len() + self.kept().len();
        let visited = self
            .behavior
            .step
            .get(&(k, next))
            .map_or_else(String::new, |proof| format!(" {{ {proof} }}"));
        write!(close, " {{ apply arrive{next}{visited}{} {{ intro; have near \"u j = q j\" {{ apply after >> assumption }}; have old \"q j = r j\" {{ apply calm >> assumption }}; arith }}{} }}", " { assumption | arith | simp }".repeat(count), if self.tall { " { assumption } { assumption }" } else { "" }).unwrap();
        close.push_str(&" { assumption }".repeat(self.flow.blocks[next].loops.len()));
        line(close);
        text.push_str("qed\n");
        self.lemmas.push_str(&text);
        if self.manner.lift().is_some() {
            self.line("apply leave");
            for j in streams.iter().copied().map(state_index) {
                self.line(format!("have s{j} \"u {j} = r {j}\" {{ apply saved{} >> {{ arith | simp [scratch_def] }} }}", m.tag()));
            }
        }
        self.line(format!(
            "apply cross{k} \"f\" \"R\" \"W\"{} \"r\" \"h\" \"p\"{}{}",
            self.given(),
            self.scope[&k]
                .iter()
                .map(|&p| format!(" \"{}\"", plain(Slot::Param(p))))
                .collect::<String>(),
            far.map_or("", |_| " \"dist\"")
        ));
        let links = far.map_or(0, |_| 2);
        let mut close = self.basics()
            + &" { assumption }".repeat(
                links + known.len() + loops.len() + usize::from(self.behavior.at.contains_key(&k)),
            );
        let rules = m.rules();
        let fuel = if self.manner.fueled() {
            m.fueled(&[30])
        } else {
            String::new()
        };
        close.push_str(&format!(" {{ {{ rewrite [select_yes, select_no, reflexive{rules}]; {{ arith | simp | assumption }} }} | assumption | arith | simp | {{ simp [UPDATE_def{rules}] >> arith }} | {{ diffs; arith }}{fuel} }}").repeat(states.len() - if self.tall { 4 } else { 2 }));
        let soft = match self.manner.fueled() {
            true => m.soft(),
            false => String::new(),
        };
        close.push_str(&" { intro; { { apply saved >> assumption } | { ifs >> { arith | { apply saved >> assumption } } } | STILL | { simp [UPDATE_def]; ifs >> { arith | { apply saved >> assumption } } }SOFT } } { simp [UPDATE_def] }".replace("STILL", &m.still(&[30], self.manner.fueled())).replace("SOFT", &soft));
        if self.tall {
            close.push_str(&format!(" {{ {{ rewrite [select_yes, select_no, reflexive{rules}]; {{ arith | simp | assumption }} }} | assumption | arith | {{ simp [UPDATE_def{rules}] >> arith }} }} {{ assumption }}"));
        }
        self.line(close);
        let _ = vars;
        Ok(())
    }
}
