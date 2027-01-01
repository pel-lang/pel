use super::{
    place, plain, Claim, Code, Data, End, Fact, Flow, Goal, Insn, Item, Node, Part, Term, Writer,
    FORMAL,
};
use crate::arm::Vector;
use crate::flow::act::Act;
use crate::flow::solve::{choice, conjunction};
use crate::model::{Cmp, Declaration, Size, Test, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Clone, Copy)]
pub(super) struct SearchByte {
    pub(super) literal: u16,
    broadcast: usize,
    compare: usize,
    operand: Term,
    spread: Term,
}

impl SearchByte {
    fn shared_literal(part: &Part, data: &Data) -> Option<Self> {
        let (flow, law, code) = (&part.flow, &part.law, &part.code);
        if data.name() != "body"
            || !data.gaps.is_empty()
            || !data.entry.is_empty()
            || !flow.bare
            || !flow.titles.formal.is_empty()
            || flow.answers != 1
            || !flow.specs.is_empty()
            || !flow.lemmas.is_empty()
            || flow.ids.contains_key(&Node::Arg(FORMAL))
            || !flow.ensures.is_empty()
            || !flow.patterns.is_empty()
            || !flow.found.is_empty()
            || !law.requires.is_empty()
            || law.reduction.is_some()
            || law.derived.is_some()
            || law.signature.has_writes()
            || law.signature.placed().any(|b| b.table())
            || law.signature.crew().is_some()
            || code.frame != 0
            || code.linked
            || super::super::adopt::window().is_some()
        {
            return None;
        }
        let mut broadcast = None;
        let mut compare = None;
        for (i, pair) in code.flat.windows(2).enumerate() {
            let (site, at, n) = match pair {
                [Insn::Movz(d, n), Insn::Vector(Vector::Spread(Size::Byte, _, r))] if d == r => {
                    (&mut broadcast, 4 * i, *n)
                }
                [Insn::Load(t, _, _, Size::Byte), Insn::Cmpi(r, n)] if t == r => {
                    (&mut compare, 4 * i + 4, *n)
                }
                _ => continue,
            };
            if site.replace((at, n)).is_some() {
                return None;
            }
        }
        let (broadcast, literal) = broadcast?;
        let (compare, other) = compare?;
        if literal != other || !(1..=u16::from(u8::MAX)).contains(&literal) {
            return None;
        }
        let operand = *flow.ids.get(&Node::Num(literal.into()))?;
        let zero = *flow.ids.get(&Node::Num(0))?;
        let vector = Node::Lane(Act::Spread, Size::Byte, [operand, zero, zero]);
        let spread = *flow.ids.get(&vector)?;
        let search = Self {
            literal,
            broadcast,
            compare,
            operand,
            spread,
        };
        let compared = flow.nodes.iter().any(|node| matches!(*node, Node::Lane(Act::Equal, Size::Byte, [_, key, _]) if key == spread));
        (compared && search.covered(law)).then_some(search)
    }

    fn covered(self, law: &Declaration) -> bool {
        let scalar = |x| {
            matches!(
                law.value(x),
                Value::Num(_) | Value::Argument(_) | Value::Answer(_) | Value::Bound
            )
        };
        let plain = |Test(a, _, b)| scalar(a) && scalar(b);
        let mut hit = None;
        let mut prefix = None;
        for clause in &law.laws {
            if !clause.assumptions.iter().copied().all(plain) {
                return false;
            }
            let test = clause.goal;
            if plain(test) {
                continue;
            }
            if !self.matches(law, test) {
                return false;
            }
            let Value::Read(_, region, index, _) = law.value(test.0) else {
                return false;
            };
            match (law.value(index), clause.range.is_some()) {
                (Value::Answer(_), false) => hit = Some((region, test.1)),
                (Value::Bound, true) => prefix = Some((region, test.1.invert())),
                _ => return false,
            }
        }
        hit.is_some() && hit == prefix
    }

    fn matches(self, law: &Declaration, Test(a, op, b): Test) -> bool {
        matches!(op, Cmp::Eq | Cmp::Ne)
            && matches!(law.value(a), Value::Read(_, _, _, Size::Byte))
            && law.value(b) == Value::Num(self.literal.into())
    }

    pub(super) fn generalized(self, original: &Flow) -> Flow {
        let mut flow = original.clone();
        flow.memory = std::cell::RefCell::default();
        let arg = flow.term(Node::Arg(FORMAL));
        flow.titles.literal = Some((arg, self.literal));
        let width = flow.constant(256);
        flow.globals.push(Fact(arg, Cmp::Lt, width));
        let vector = &mut flow.nodes[self.spread.0];
        flow.ids.remove(vector);
        let Node::Lane(_, _, [operand, ..]) = vector else {
            unreachable!()
        };
        *operand = arg;
        flow.ids.insert(*vector, self.spread);
        let replace = |Fact(a, op, b): &mut Fact| {
            if *b == self.operand
                && matches!(op, Cmp::Eq | Cmp::Ne)
                && matches!(flow.nodes[a.0], Node::Load(_, _, _, Size::Byte))
            {
                *b = arg;
            }
        };
        for block in &mut flow.blocks {
            if let Some(fact) = &mut block.via {
                replace(fact);
            }
            if let End::Branch(fact, ..) = &mut block.end {
                replace(fact);
            }
            for (_, claim) in &mut block.stated {
                replace(&mut claim.goal);
            }
            for item in &mut block.items {
                if let Item::Need(_, _, claim) = item {
                    replace(&mut claim.goal);
                }
            }
        }
        for claim in &mut flow.asked {
            replace(&mut claim.goal);
        }
        flow
    }
}

#[derive(Default)]
pub(super) struct Positions {
    pub(super) byte: Option<SearchByte>,
    sites: BTreeMap<usize, Site>,
    definitions: BTreeMap<String, usize>,
}

struct Site {
    block: usize,
    index: usize,
    branch: Option<String>,
}

impl Positions {
    pub(super) fn parameter(&self) -> &'static str {
        if self.byte.is_some() {
            " a0"
        } else {
            ""
        }
    }

    pub(super) fn binder(&self) -> &'static str {
        if self.byte.is_some() {
            " (a0:num)"
        } else {
            ""
        }
    }

    pub(super) fn value(&self) -> String {
        self.byte
            .map_or(String::new(), |b| format!(" {}", b.literal))
    }

    pub(super) fn bound(&self) -> Option<String> {
        self.byte.map(|_| "a0 < 256".to_string())
    }

    pub(super) fn lifted(&self, at: usize) -> bool {
        self.byte
            .is_some_and(|b| at == b.broadcast || at == b.compare)
    }

    pub(super) fn result(&self, flow: &Flow, at: usize, x: Term) -> String {
        match self.byte {
            Some(b) if at == b.broadcast && x == b.operand => plain(super::Slot::Arg(FORMAL)),
            _ => flow.show(x, &plain),
        }
    }

    pub(super) fn immediate(&self, at: usize, n: u16) -> String {
        if self.lifted(at) {
            "a0".into()
        } else {
            n.to_string()
        }
    }

    pub(super) fn clauses(&self, law: &Declaration) -> Vec<String> {
        let mut terms = law.clauses();
        if let Some(byte) = self.byte {
            for (text, o) in terms.iter_mut().zip(&law.laws) {
                if byte.matches(law, o.goal) {
                    let quantified = if o.range.is_some() { "!j. " } else { "" };
                    let mut tests = o
                        .assumptions
                        .iter()
                        .map(|&t| law.predicate(t))
                        .collect::<Vec<_>>();
                    tests.push(crate::contract::comparison(
                        o.goal.1,
                        &law.formula(o.goal.0),
                        "a0",
                    ));
                    *text = format!("({quantified}{})", tests.join(" ==> "));
                }
            }
        }
        terms
    }

    pub(super) fn postcondition(
        &self,
        flow: &mut Flow,
        law: &Declaration,
        i: usize,
        claim: &mut Claim,
    ) {
        if let Some(byte) = self.byte {
            if law.laws.get(i).is_some_and(|o| byte.matches(law, o.goal)) {
                claim.goal.2 = flow.term(Node::Arg(FORMAL));
            }
        }
    }

    pub(super) fn for_root(parts: &[Part], data: &Data, goal: Goal, named: bool) -> Self {
        let [part] = parts else {
            return Self::default();
        };
        let code = &part.code;
        if named
            || !matches!(goal, Goal::Proof | Goal::Apart)
            || part.system.is_some()
            || part.inner.is_some()
            || code.base != 0
            || !code.raw.is_empty()
        {
            return Self::default();
        }
        if !code.flat.is_empty() {
            return Self {
                byte: SearchByte::shared_literal(part, data),
                ..Self::default()
            };
        }
        if code.placed.len() < 3 || part.flow.order.iter().any(|&k| part.flow.repeats(k)) {
            return Self::default();
        }
        Self::placed_sites(code).unwrap_or_default()
    }

    fn placed_sites(code: &Code) -> Option<Self> {
        let mut out = Self::default();
        out.definitions.insert("finish_offset".into(), code.own);
        let mut jumps = 0;
        for &k in &code.placed {
            let segment = &code.segments[&k];
            if segment.offset != 4 * out.sites.len()
                || !segment.passed.is_empty()
                || !segment.hops.is_empty()
                || segment.chain.is_some()
                || segment.table.is_some()
                || segment.code.is_empty()
            {
                return None;
            }
            if segment.offset != 0 {
                out.definitions.insert(format!("loc{k}"), segment.offset);
            }
            let mut order = 0;
            for (index, &op) in segment.code.iter().enumerate() {
                let at = segment.offset + index * 4;
                let distance = match op {
                    Insn::Bhs(d)
                    | Insn::Blo(d)
                    | Insn::Bne(d)
                    | Insn::Beq(d)
                    | Insn::Jump(d)
                    | Insn::Empty(_, d)
                    | Insn::Filled(_, d) => d as usize,
                    Insn::Movz(..)
                    | Insn::Movk(..)
                    | Insn::Movn(..)
                    | Insn::Mov(..)
                    | Insn::Cmp(..)
                    | Insn::Cmpi(..)
                    | Insn::Ret
                    | Insn::Add(..)
                    | Insn::Addi(..)
                    | Insn::Sub(..)
                    | Insn::Subi(..)
                    | Insn::Mul(..)
                    | Insn::High(..)
                    | Insn::Div(..)
                    | Insn::And(..)
                    | Insn::Or(..)
                    | Insn::Xor(..)
                    | Insn::Not(..)
                    | Insn::Masked(..)
                    | Insn::Fill(..)
                    | Insn::Field(..)
                    | Insn::Lslv(..)
                    | Insn::Lsrv(..)
                    | Insn::Reverse(..)
                    | Insn::Zeros(..)
                    | Insn::Spin(..)
                    | Insn::Spread(..)
                    | Insn::Slide(..)
                    | Insn::Share(..)
                    | Insn::Blend(..) => 4,
                    Insn::Select(_, _, _, n, _) if !matches!(n, 10 | 11) => 4,
                    _ => return None,
                };
                if distance == 0
                    || distance % 4 != 0
                    || !matches!(op, Insn::Ret) && at.checked_add(distance)? >= code.own
                {
                    return None;
                }
                let branch = (distance != 4).then(|| {
                    let name = format!("dst{k}_{order}");
                    order += 1;
                    jumps += 1;
                    out.definitions.insert(name.clone(), distance);
                    name
                });
                out.sites.insert(
                    at,
                    Site {
                        block: k,
                        index,
                        branch,
                    },
                );
            }
        }
        (jumps >= 2 && 4 * out.sites.len() == code.own).then_some(out)
    }

    fn origin_label(&self, at: usize) -> Option<String> {
        let site = self.sites.get(&at)?;
        (at > 4 * site.index).then(|| format!("loc{}", site.block))
    }

    pub(super) fn address(&self, at: usize) -> String {
        match self.origin_label(at) {
            None => place(at),
            Some(loc) => match 4 * self.sites[&at].index {
                0 => format!("(p + {loc})"),
                n => format!("(p + ({loc} + {n}))"),
            },
        }
    }

    pub(super) fn label(&self, at: usize) -> String {
        match self.sites.get(&at) {
            None => at.to_string(),
            Some(s) => format!("{}_{}", s.block, s.index),
        }
    }

    fn branch(&self, at: usize) -> Option<&str> {
        self.sites.get(&at)?.branch.as_deref()
    }

    pub(super) fn instruction(&self, at: usize, op: Insn) -> String {
        if let Some(t) = super::super::adopt::through() {
            if at == t.call {
                let offset = (t.other as u64).wrapping_sub(t.address(at) as u64);
                return format!("Ext (Bl {offset})");
            }
            if t.resumes.contains(&at) {
                return "Ret".into();
            }
        }
        if let Some(b) = self.byte {
            match op {
                Insn::Movz(d, _) if at == b.broadcast => return format!("Movz {d} a0"),
                Insn::Cmpi(n, _) if at == b.compare => {
                    return format!("Ext (AddI 1 1 1 31 {n} a0)")
                }
                _ => {}
            }
        }
        let Some(d) = self.branch(at) else {
            return op.term();
        };
        match op {
            Insn::Bhs(_) => format!("Bhs {d}"),
            Insn::Blo(_) => format!("Blo {d}"),
            Insn::Bne(_) => format!("Bne {d}"),
            Insn::Jump(_) => format!("Branch {d}"),
            Insn::Beq(_) => format!("Ext (Bcond 0 {d})"),
            Insn::Empty(n, _) => format!("Cbz {n} {d}"),
            Insn::Filled(n, _) => format!("Ext (Cbr 1 1 {n} {d})"),
            _ => op.term(),
        }
    }

    pub(super) fn distance(&self, at: usize, delta: u64) -> String {
        if delta != 4 {
            if let Some(name) = self.branch(at) {
                return name.into();
            }
        }
        delta.to_string()
    }

    fn lemma(&self, at: usize, to: usize) -> String {
        let prefix = if to == at + 4 { "ahead" } else { "jump" };
        format!("{prefix}{}", self.label(at))
    }

    pub(super) fn travel(&self, at: usize, to: usize) -> String {
        if self.sites.is_empty() {
            "apply wadd_small >> arith".into()
        } else {
            format!("apply {}; assumption", self.lemma(at, to))
        }
    }

    pub(super) fn limit(&self, n: usize) -> String {
        let n = super::super::adopt::through().map_or(n, |t| t.span);
        match self.sites.is_empty() {
            true => format!("p + {n} < WORD"),
            false => "p + finish_offset < WORD".into(),
        }
    }

    pub(super) fn space(&self) -> &'static str {
        match self.sites.is_empty() {
            true => "",
            false => "\n  have space \"p + finish_offset < WORD\" { unfold [finish_offset_def]; assumption }",
        }
    }

    pub(super) fn unfold(&self) -> impl Iterator<Item = String> + '_ {
        self.definitions.keys().map(|x| format!("{x}_def"))
    }

    pub(super) fn declarations(&self, code: &Code, out: &mut String) {
        for (name, value) in &self.definitions {
            writeln!(out, "define {name} = {value};").unwrap();
        }
        for (&at, site) in &self.sites {
            let op = code.segments[&site.block].code[site.index];
            let next =
                (!matches!(op, Insn::Ret | Insn::Jump(_)) || op == Insn::Jump(4)).then_some(4);
            let far = site.branch.as_ref().map(|name| self.definitions[name]);
            for delta in next.into_iter().chain(far) {
                let to = at + delta;
                let mut aliases = BTreeSet::new();
                aliases.extend(self.origin_label(at));
                aliases.extend(self.origin_label(to));
                if delta != 4 {
                    aliases.extend(site.branch.clone());
                }
                let rules = aliases
                    .iter()
                    .map(|a| format!("{a}_def"))
                    .collect::<Vec<_>>();
                let extra = if rules.is_empty() {
                    String::new()
                } else {
                    format!("unfold [{}]; ", rules.join(", "))
                };
                writeln!(out,"theorem {}: !p. p + finish_offset < WORD ==> WADD {} {} = {}\nproof intro; unfold_at h1 [finish_offset_def]; {extra}apply wadd_small >> arith qed",
                    self.lemma(at,to),self.address(at),self.distance(at,delta as u64),self.address(to)).unwrap();
            }
        }
    }
}

impl Writer<'_> {
    pub(super) fn merged(&self, k: usize) -> bool {
        let block = &self.flow.blocks[k];
        let simple = |t| match self.flow.node(t) {
            Node::Num(_) => true,
            Node::Arg(n) => n < crate::model::DIRECT,
            _ => false,
        };
        self.flow.rich
            && !self.positions.sites.is_empty()
            && block.cases.len() >= 2
            && block.cases.len() == block.entries.len()
            && block.cases.iter().all(|path| {
                path.claims.is_empty()
                    && path.inner.is_empty()
                    && !path.facts.is_empty()
                    && path
                        .facts
                        .iter()
                        .all(|&Fact(a, _, b)| simple(a) && simple(b))
            })
    }

    pub(super) fn merge_rules(&mut self, k: usize) {
        if !self.merged(k) {
            return;
        }
        let paths = &self.flow.blocks[k].cases;
        let predicate = choice(self.flow, paths, &plain);
        writeln!(self.out, "define merge{k} (r:num -> num) = {predicate};").unwrap();
        for (i, path) in paths.iter().enumerate() {
            let arm = conjunction(self.flow, path, &plain);
            let skip = "right; ".repeat(i);
            let turn = if i + 1 == paths.len() { "" } else { "left; " };
            writeln!(self.out,"theorem join{k}_{i}: !r. {arm} ==> merge{k} r\nproof intro; unfold [merge{k}_def]; {skip}{turn}conjs >> assumption qed").unwrap();
        }
    }
}
