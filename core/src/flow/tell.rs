use super::solve::Known;
use super::spec::{Actual, Tree, FORMAL};
use super::{Claim, Fact, Flow, Logic, Node, Term};
use crate::model::{Cmp, Count, Region, Size, GHOST};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

const MOST: usize = 8;

#[derive(Clone, Default, Debug)]
pub(super) struct Titles {
    pub args: BTreeMap<usize, String>,
    pub seats: BTreeMap<usize, String>,
    pub values: BTreeMap<usize, String>,
    pub states: BTreeMap<usize, (usize, Option<String>)>,
    pub formal: Vec<String>,
    pub literal: Option<(Term, u16)>,
    pub fields: HashMap<Fact, String>,
    pub cells: BTreeMap<usize, Vec<(u64, String)>>,
    pub exits: Vec<(usize, usize)>,
    pub snapshots: Vec<(Claim, Claim, String)>,
    pub steps: BTreeMap<usize, Vec<String>>,
    pub steady: BTreeSet<usize>,
    pub turn: Option<String>,
    pub roles: BTreeMap<usize, Vec<String>>,
}

impl Titles {
    fn literal_of(&self, x: Term) -> Option<u16> {
        let (term, value) = self.literal?;
        (x == term).then_some(value)
    }

    fn bound(&self) -> String {
        let names = self.args.values().chain(self.values.values());
        let names = names.chain(&self.formal);
        let names = names.map(|t| t.split(['@', '.', '\'']).next().unwrap_or_default());
        let names = names.collect::<BTreeSet<_>>();
        let letters = ('j'..='z').chain('a'..='i').map(String::from);
        let mut free = letters.filter(|l| !names.contains(l.as_str()));
        free.next().unwrap_or_else(|| "j".into())
    }
}

impl Flow {
    pub(super) fn followed(&self, x: Term) -> Option<String> {
        let Node::Load(_, region, index, _) = self.node(x) else {
            return None;
        };
        let name = self.titles.args.get(&region.0)?;
        let unit = self.unit(region).stride;
        let at = self.number(index)?;
        let cells = self.titles.cells.get(&region.0);
        let found = cells.and_then(|all| all.iter().find(|c| c.0 == at % unit));
        let part = found.map_or(String::new(), |c| format!(".{}", c.1));
        Some(format!("{name}[{}]{part}", at / unit))
    }

    fn entire(&self, x: Term, count: Count) -> bool {
        let mut x = x;
        if count.plus != 0 {
            match self.node(x) {
                Node::Add(a, b) if self.number(b) == Some(count.plus) => x = a,
                _ => return false,
            }
        }
        if count.times != 1 {
            match self.node(x) {
                Node::Mul(a, b) if self.number(b) == Some(count.times) => x = a,
                _ => return false,
            }
        }
        self.node(x) == Node::Arg(count.slot)
    }

    pub(super) fn entitle(&mut self, x: Term, name: &str) {
        if let Node::Param(p) = self.node(x) {
            let old = self.titles.values.get(&p);
            let free = old.is_none_or(|t| t.contains('@') && !name.starts_with("value@"));
            if free {
                self.titles.values.insert(p, name.into());
            }
        }
    }

    pub(super) fn explain(&self, known: &Known, base: &[Fact], goal: &Claim) -> String {
        let mut own = Seen::default();
        self.look_claim(goal, &mut own);
        let now = own.states.iter().copied().max_by_key(|&m| self.age(m));
        let now = known.live.last().copied().or(now);
        let voice = Voice::new(self, now);
        let globals = base.iter().map(|&f| Claim::from(f)).collect::<Vec<_>>();
        let mut all = Vec::new();
        for claim in globals.iter().chain(&known.claims) {
            let mut seen = Seen::default();
            self.look_claim(claim, &mut seen);
            if seen.specs.iter().any(|&k| self.specs[k].locates()) {
                continue;
            }
            let score = 4 * seen.specs.intersection(&own.specs).count()
                + 2 * seen.cells.intersection(&own.cells).count()
                + seen.names.intersection(&own.names).count();
            let text = voice.claim(claim);
            if score > 0 && !self.obvious(claim) && !all.iter().any(|(_, _, t, _)| *t == text) {
                all.push((score, all.len(), text, seen.terms));
            }
        }
        all.sort_by_key(|&(score, at, ..)| (std::cmp::Reverse(score), at));
        all.truncate(MOST);
        all.sort_by_key(|x| x.1);
        let mut out = voice.claim(goal);
        if let Some(field) = self.titles.fields.get(&goal.goal) {
            out = format!("{field} needs {out}");
        }
        let hints = self.hints(known, &own, &voice);
        let mut terms = own.terms;
        for (_, _, text, more) in all {
            out.push('\u{1f}');
            out.push_str(&text);
            terms.extend(more);
        }
        for (h, g) in &self.twins {
            let [a, b] = [h, g].map(|slot| self.ids.get(&Node::Arg(*slot)).copied());
            let same = a.zip(b).map(|(h, g)| Fact(g, Cmp::Eq, h));
            let names = [h, g].map(|slot| self.titles.args.get(slot).map_or("", String::as_str));
            if same.is_some_and(|f| base.contains(&f) || known.facts().contains(&f)) {
                write!(
                    out,
                    "\u{1f}{} and {} are the same memory",
                    names[0], names[1]
                )
                .unwrap();
            }
        }
        if let Some(text) = voice.twin(&terms) {
            write!(out, "\u{1f}hint: `{text}` stands for two different values above, at two moments or of two variables").unwrap();
        }
        for hint in hints {
            out.push_str("\u{1f}hint: ");
            out.push_str(&hint);
        }
        for hint in self.legend(&out) {
            out.push_str("\u{1f}hint: ");
            out.push_str(&hint);
        }
        out.replace(['\t', '\n'], " ")
    }

    pub(super) fn restated(&self, known: &Known, goal: &Claim) -> String {
        let now = known.live.last().copied();
        let mut out = Voice::new(self, now).claim(goal);
        for hint in self.legend(&out) {
            out.push_str("\u{1f}hint: ");
            out.push_str(&hint);
        }
        out.replace(['\t', '\n'], " ")
    }

    pub(super) fn claimed(&self, claim: &Claim) -> String {
        let now = None;
        Voice { flow: self, now }.claim(claim)
    }

    fn legend(&self, text: &str) -> Vec<String> {
        let letter = |c: char| c.is_alphanumeric() || c == '_';
        let mut out = Vec::new();
        for (at, mark) in text.match_indices(['@', '\'']) {
            let name = text[..at].rsplit(|c| !letter(c)).next().unwrap_or("");
            let rest = &text[at + 1..];
            let line = &rest[..rest.find(|c| !letter(c)).unwrap_or(rest.len())];
            let own = format!("{name}@{line}");
            let result = self.titles.values.iter().any(|(_, t)| *t == own);
            let quoted = text[..at - name.len()].ends_with('\'');
            let told = match mark {
                _ if name.is_empty() || mark == "'" && quoted => continue,
                "'" => format!("{name}' means '{name}' at another moment, between two writes"),
                _ if line.is_empty() => continue,
                _ if name == "value" => {
                    format!("{own} means a value without a name on line {line}")
                }
                _ if result => format!("{own} means what '{name}' returned on line {line}"),
                _ => format!("{own} means the contents of '{name}' at line {line}"),
            };
            if !out.contains(&told) {
                out.push(told);
            }
        }
        out
    }

    pub(super) fn spelled(&self, x: Term) -> String {
        Voice::new(self, None).term(x, false)
    }

    pub(super) fn voiced(&self, known: &Known, claim: &Claim) -> String {
        Voice::new(self, known.live.last().copied()).claim(claim)
    }

    pub(super) fn clear(&self, claim: &Claim) -> String {
        Voice::new(self, None).claim(claim)
    }

    pub(super) fn doubtful(&self) -> BTreeMap<usize, usize> {
        let mut out = BTreeMap::new();
        for (k, def) in self.specs.iter().enumerate() {
            let paths = def.base.iter().chain([&def.step]).flat_map(Tree::paths);
            let mut inner = Seen::default();
            let own = paths.into_iter().any(|(guards, x)| {
                let mut seen = Seen::default();
                self.look(x, &mut seen);
                let mut near = Vec::new();
                let mut loose = false;
                for (fact, side) in guards {
                    let mut test = Seen::default();
                    self.look(fact.0, &mut test);
                    self.look(fact.2, &mut test);
                    loose |= self.untested(&near, &test);
                    seen.specs.extend(test.specs);
                    near.push(if side { fact } else { fact.invert() });
                }
                loose |= self.untested(&near, &seen);
                inner.specs.extend(seen.specs);
                loose
            });
            let below = || inner.specs.iter().find_map(|k| out.get(k).copied());
            if let Some(at) = if own { Some(k) } else { below() } {
                out.insert(k, at);
            }
        }
        out
    }

    pub(super) fn warn(
        &self,
        doubtful: &BTreeMap<usize, usize>,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
    ) -> String {
        self.doubt(doubtful, (known, base, goal), false)
            .unwrap_or_else(|| self.explain(known, base, goal))
    }

    fn untested(&self, near: &[Fact], seen: &Seen) -> bool {
        let mut gaps = seen.gaps.iter();
        gaps.any(|&(a, b)| !self.entails(near, Fact(b, Cmp::Le, a)))
    }

    pub(super) fn doubt(
        &self,
        doubtful: &BTreeMap<usize, usize>,
        (known, base, goal): (&Known, &[Fact], &Claim),
        solved: bool,
    ) -> Option<String> {
        let mut own = Seen::default();
        self.look_claim(goal, &mut own);
        let mut near = base.to_vec();
        near.extend(known.facts());
        near.extend(&goal.guards);
        if let Some((p, lo, hi)) = goal.bound {
            let x = self.ids.get(&Node::Param(p)).copied()?;
            near.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
        }
        let voice = Voice::new(self, known.live.last().copied());
        let gap = |&&(a, b): &&(Term, Term)| !self.entails(&near, Fact(b, Cmp::Le, a));
        let why = if let Some(&(a, b)) = own.gaps.iter().find(gap) {
            let [a, b] = [a, b].map(|x| voice.term(x, true));
            format!("`{a} - {b}` counts as 0 if {b} is larger; state `{b} <= {a}`")
        } else {
            let mut all = own.specs.clone();
            for claim in &known.claims {
                let mut seen = Seen::default();
                self.look_claim(claim, &mut seen);
                all.extend(seen.specs);
            }
            let k = all.iter().find_map(|k| doubtful.get(k).copied())?;
            let (name, line) = (&self.specs[k].name, self.specs[k].line);
            let name = name.trim_start_matches("spec_");
            format!("'{name}' (line {line}) has a difference `a - b` without a test, which counts as 0 if b is larger; test `a >= b` there first")
        };
        let text = match solved {
            true => voice.claim(goal).replace(['\t', '\n'], " "),
            false => self.explain(known, base, goal),
        };
        Some(format!("{text}\u{1f}hint: {why}"))
    }

    pub(super) fn age(&self, memory: Term) -> usize {
        match self.node(memory) {
            Node::Memory => 0,
            Node::Param(p) => 2 * p + 2,
            Node::Store(from, ..) => self.age(from) + 1,
            _ => usize::MAX,
        }
    }

    fn hints(&self, known: &Known, own: &Seen, voice: &Voice) -> Vec<String> {
        let mut out = Vec::new();
        let mut others = Seen::default();
        for claim in &known.claims {
            self.look_claim(claim, &mut others);
        }
        for &(k, memory) in &own.reads {
            let before = others.reads.iter().filter(|r| r.0 == k && r.1 != memory);
            let Some(&(_, before)) = before.max_by_key(|r| self.age(r.1)) else {
                continue;
            };
            let kept = self.titles.snapshots.iter().find(|(raw, local, _)| {
                let mut seen = Seen::default();
                self.look_claim(local, &mut seen);
                known.claims.contains(raw)
                    && seen
                        .terms
                        .intersection(&own.terms)
                        .any(|&x| matches!(self.node(x), Node::Spec(j, _) if j == k))
            });
            if let Some((_, _, why)) = kept {
                out.push(why.clone());
                continue;
            }
            if others.reads.contains(&(k, memory)) {
                continue;
            }
            let def = &self.specs[k];
            let name = match def.equates() || def.locates() {
                true => "==",
                false => def.name.trim_start_matches("spec_"),
            };
            if self
                .lemmas
                .iter()
                .any(|l| l.joins.is_none() && l.keeps.is_some_and(|w| w.0 == k))
            {
                continue;
            }
            if def.reach.is_none() && def.carry.near.is_none() {
                out.push(def.case_limit().unwrap_or_else(|| format!("'{name}' (line {}) reads places the compiler cannot bound, so a write does not keep its value; state a lemma", def.line)));
                continue;
            }
            let inside = matches!(self.node(memory), Node::Store(..));
            if inside && def.carry.near.is_none() && def.carry.same.is_some() {
                out.push(format!("the cells that '{name}' (line {}) reads are not one range the compiler can compute, so a store into its slice does not keep its value; state a lemma", def.line));
                continue;
            }
            let from = voice.moment(before);
            let cause = match self.root(memory) {
                Some((line, Some(call))) => format!("; '{call}', called on line {line}, must say in its contract which cells it keeps, such as `forall j in 0..at: d[j] == old(d[j])`"),
                Some((line, None)) => format!("; the loop or branch on line {line} must state it"),
                None => "; the store may touch a cell it reads".into(),
            };
            out.push(format!(
                "'{name}' is known {from}, not for the current contents{cause}"
            ));
        }
        out.truncate(2);
        out
    }

    fn root(&self, memory: Term) -> Option<(usize, Option<String>)> {
        match self.node(memory) {
            Node::Param(p) => self.titles.states.get(&p).cloned(),
            _ => None,
        }
    }

    fn obvious(&self, claim: &Claim) -> bool {
        let Fact(a, op, b) = claim.goal;
        let large = |x: Term| self.number(x).is_some_and(|n| n >= u64::from(u32::MAX));
        claim.is_plain()
            && (a == b
                || op == Cmp::Le && (large(b) || self.number(a) == Some(0))
                || self.entails(&[], claim.goal))
    }

    pub(super) fn look_claim(&self, claim: &Claim, out: &mut Seen) {
        for fact in claim.guards.iter().chain([&claim.goal]) {
            self.look(fact.0, out);
            self.look(fact.2, out);
        }
        if let Some((_, lo, hi)) = claim.bound {
            self.look(lo, out);
            self.look(hi, out);
        }
    }

    fn look(&self, x: Term, out: &mut Seen) {
        if self.titles.literal_of(x).is_some() {
            return;
        }
        match self.node(x) {
            Node::Arg(_) | Node::Param(_) | Node::Answer(_) => {
                out.names.insert(x);
                out.terms.insert(x);
            }
            Node::Load(memory, region, index, _) | Node::Scan(memory, region, index, ..) => {
                out.terms.insert(x);
                out.states.insert(memory);
                out.cells.insert(region.0);
                self.look(index, out);
            }
            Node::Spec(k, list) => {
                out.specs.insert(k);
                out.terms.insert(x);
                for actual in &self.lists[list] {
                    match *actual {
                        Actual::Scalar(y) => self.look(y, out),
                        Actual::Slice(memory, region, start, _) => {
                            out.states.insert(memory);
                            out.reads.insert((k, memory));
                            out.cells.insert(region.0);
                            self.look(start, out);
                        }
                    }
                }
            }
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b)
            | Node::Decide(a, _, b) => {
                if let Node::Sub(..) = self.node(x) {
                    out.gaps.insert((a, b));
                }
                self.look(a, out);
                self.look(b, out);
            }
            Node::Wrap(a) | Node::Pow2(a) => self.look(a, out),
            Node::Lane(_, _, all) => all.iter().for_each(|&a| self.look(a, out)),
            _ => {}
        }
    }

    fn ratio(&self, x: Term, n: u64, voice: &Voice) -> Option<String> {
        if n == 1 {
            return Some(voice.term(x, false));
        }
        match self.node(x) {
            Node::Num(k) => (k % n == 0).then(|| (k / n).to_string()),
            Node::Mul(a, b) => {
                let times = self.number(b)?;
                match times / n {
                    _ if times % n != 0 => None,
                    1 => Some(voice.term(a, false)),
                    k => Some(format!("{} * {k}", voice.term(a, true))),
                }
            }
            Node::Add(a, b) => Some(format!(
                "{} + {}",
                self.ratio(a, n, voice)?,
                self.ratio(b, n, voice)?
            )),
            _ => None,
        }
    }
}

#[derive(Default)]
pub(super) struct Seen {
    gaps: BTreeSet<(Term, Term)>,
    names: BTreeSet<Term>,
    cells: BTreeSet<usize>,
    specs: BTreeSet<usize>,
    pub states: BTreeSet<Term>,
    terms: BTreeSet<Term>,
    reads: BTreeSet<(usize, Term)>,
}

pub(super) struct Voice<'a> {
    flow: &'a Flow,
    now: Option<Term>,
}

impl<'a> Voice<'a> {
    pub fn new(flow: &'a Flow, now: Option<Term>) -> Self {
        Self { flow, now }
    }

    fn twin(&self, terms: &BTreeSet<Term>) -> Option<String> {
        let mut told = BTreeSet::new();
        let bound = self.flow.titles.bound();
        let texts = terms.iter().map(|&x| self.term(x, false));
        let mut texts =
            texts.filter(|t| !t.split(|c: char| !c.is_alphanumeric()).any(|w| w == bound));
        texts.find(|text| !told.insert(text.clone()))
    }

    fn part(&self, name: &str, region: Region, start: Term, len: Term) -> String {
        let unit = self.flow.unit(region).stride;
        let zero = self.flow.number(start) == Some(0);
        let fixed = self.flow.fixed.get(&region.0);
        let whole = match fixed {
            Some(&n) => self.flow.number(len) == Some(n),
            None => self.flow.entire(len, self.flow.size(region)),
        };
        if zero && whole {
            return name.into();
        }
        let from = self.flow.ratio(start, unit, self);
        let from = from.unwrap_or_else(|| self.term(start, false));
        let to = match self.flow.node(len) {
            _ if zero => self.term(len, false),
            Node::Sub(to, by) if by == start => self.term(to, false),
            _ => format!("{from} + {}", self.term(len, false)),
        };
        format!("{name}[{from}..{to}]")
    }

    fn moment(&self, memory: Term) -> String {
        match self.flow.node(memory) {
            Node::Memory => "on entry".into(),
            Node::Param(p) => match self.flow.titles.states.get(&p) {
                Some((line, _)) => format!("for the contents at line {line}"),
                None => "for earlier contents".into(),
            },
            _ => "before the last write".into(),
        }
    }

    fn slice(&self, memory: Term, region: Region) -> (String, bool) {
        let titles = &self.flow.titles;
        let name = match titles.args.get(&region.0) {
            Some(name) => name.clone(),
            None => match titles.formal.get(region.0.wrapping_sub(FORMAL)) {
                Some(name) => name.clone(),
                None => format!("slice{}", region.0),
            },
        };
        let mark = match self.flow.node(memory) {
            _ if region.shade() || Some(memory) == self.now => return (name, false),
            Node::Memory => {
                let twin = self.flow.twins.iter().any(|t| t.1 == region.0);
                let old = self.now.is_some() && (twin || !titles.steady.contains(&region.0));
                return (name, old);
            }
            Node::Param(p) => match titles.states.get(&p) {
                Some((line, _)) => format!("@{line}"),
                None => "'".into(),
            },
            Node::Store(..) => "'".into(),
            _ => String::new(),
        };
        (name + &mark, false)
    }

    fn load(&self, memory: Term, region: Region, index: Term, size: Size) -> String {
        let (name, old) = self.slice(memory, region);
        let unit = match region.0 >= FORMAL {
            true => size.bytes(),
            false => self.flow.unit(region).stride,
        };
        let place = match (unit == size.bytes()).then(|| self.flow.ratio(index, unit, self)) {
            Some(Some(at)) => format!("{name}[{at}]"),
            _ if size == Size::Byte => format!("{name}[{}]", self.term(index, false)),
            _ => format!(
                "{name}.read_u{}_le({})",
                8 * size.bytes(),
                self.term(index, false)
            ),
        };
        if old {
            format!("old({place})")
        } else {
            place
        }
    }

    fn equal(&self, list: usize, op: &str) -> String {
        let sides = self.flow.lists[list].iter().map(|actual| match *actual {
            Actual::Scalar(x) => self.term(x, false),
            Actual::Slice(memory, region, start, len) => {
                let (name, old) = self.slice(memory, region);
                let text = self.part(&name, region, start, len);
                match old {
                    true => format!("old({text})"),
                    false => text,
                }
            }
        });
        sides.collect::<Vec<_>>().join(&format!(" {op} "))
    }

    fn applied(&self, k: usize, list: usize) -> String {
        if self.flow.specs[k].equates() {
            return format!("({})", self.equal(list, "=="));
        }
        let mut past = false;
        let mut words = Vec::new();
        for actual in &self.flow.lists[list] {
            words.push(match *actual {
                Actual::Scalar(x) => self.term(x, false),
                Actual::Slice(memory, region, start, len) => {
                    let (name, old) = self.slice(memory, region);
                    past |= old;
                    self.part(&name, region, start, len)
                }
            });
        }
        let def = &self.flow.specs[k];
        let name = def.name.trim_start_matches("spec_");
        let field = match self.flow.lists[list].last() {
            Some(Actual::Scalar(x)) => match self.flow.node(*x) {
                Node::Num(at) => def.fields.get(at as usize),
                _ => None,
            },
            _ => None,
        };
        let part = field.map_or(String::new(), |f| format!(".{}", f.0));
        if field.is_some() {
            words.pop();
        }
        let text = format!("{name}({}){part}", words.join(", "));
        if past {
            format!("old({text})")
        } else {
            text
        }
    }

    pub fn term(&self, x: Term, tight: bool) -> String {
        let titles = &self.flow.titles;
        if let Some(value) = titles.literal_of(x) {
            return value.to_string();
        }
        let join = |a: Term, op: &str, b: Term, close: bool| {
            let text = format!("{} {op} {}", self.term(a, close), self.term(b, true));
            if tight {
                format!("({text})")
            } else {
                text
            }
        };
        match self.flow.node(x) {
            Node::Num(n) => n.to_string(),
            Node::Arg(k) if k >= FORMAL => {
                let name = titles.formal.get(k - FORMAL).cloned();
                name.unwrap_or_else(|| format!("a{}", k - FORMAL))
            }
            Node::Arg(k) => titles
                .seats
                .get(&k)
                .or_else(|| titles.args.get(&k))
                .cloned()
                .unwrap_or_else(|| format!("argument {k}")),
            Node::Param(p) => match (titles.values.get(&p), self.flow.labels.get(&p)) {
                (Some(name), _) | (None, Some(name)) => name.clone(),
                _ => self.flow.titles.bound(),
            },
            Node::Answer(0) => "result".into(),
            Node::Answer(k) if k >= GHOST && titles.args.contains_key(&k) => {
                titles.args[&k].clone()
            }
            Node::Answer(k) => format!("result.{k}"),
            Node::Load(memory, region, index, size) => self.load(memory, region, index, size),
            Node::Spec(k, list) => self.applied(k, list),
            Node::Decide(a, op, b) => format!("({})", self.fact(Fact(a, op, b))),
            Node::Add(a, b) => join(a, "+", b, false),
            Node::Sub(a, b) => join(a, "-", b, false),
            Node::Mul(a, b) => join(a, "*", b, true),
            Node::Div(a, b) => join(a, "/", b, true),
            Node::Mod(a, b) => join(a, "%", b, true),
            Node::Bits(Logic::Mirror, a, _) => format!("reverse bits of {}", self.term(a, true)),
            Node::Bits(Logic::Leading, a, _) => {
                format!("{}.leading_zeros()", self.term(a, true))
            }
            Node::Bits(Logic::Trailing, a, _) => {
                format!("{}.trailing_zeros()", self.term(a, true))
            }
            Node::Bits(Logic::Minus, a, b) => {
                let (a, b) = (self.term(a, true), self.term(b, false));
                format!("{a}.wrapping_sub({b})")
            }
            Node::Bits(Logic::Flip, a, _) => format!("({} as i64 + 2^63)", self.term(a, true)),
            Node::Bits(Logic::Extend, a, b) => {
                let bits = self.flow.number(b).unwrap_or(0);
                format!("({} as i{bits})", self.term(a, true))
            }
            Node::Bits(Logic::Slide, a, b) => {
                format!("({} as i64 >> {})", self.term(a, true), self.term(b, true))
            }
            Node::Bits(Logic::Share, a, b) => {
                format!("({} as i64 / {})", self.term(a, true), self.term(b, true))
            }
            Node::Bits(Logic::Swap, a, _) => format!("{}.swap_bytes()", self.term(a, true)),
            Node::Bits(Logic::Carry, a, b) => {
                let (a, b) = (self.term(a, true), self.term(b, false));
                format!("{a}.add_high({b})")
            }
            Node::Bits(op, a, b) => {
                let op = match op {
                    Logic::And => "&",
                    Logic::Or => "|",
                    _ => "^",
                };
                join(a, op, b, true)
            }
            Node::Pow2(a) => format!("(1 << {})", self.term(a, true)),
            Node::Wrap(a) => format!("({} modulo 2^64)", self.term(a, false)),
            Node::Lane(act, _, [a, ..]) => format!("{}({}, ..)", act.name(), self.term(a, false)),
            Node::Memory | Node::After | Node::Link | Node::Store(..) => "memory".into(),
            Node::Scan(_, region, index, ..) => {
                let name = titles.args.get(&region.0).cloned().unwrap_or_default();
                format!("scan({name}, {})", self.term(index, false))
            }
        }
    }

    fn fact(&self, Fact(a, op, b): Fact) -> String {
        for (x, y) in [(a, b), (b, a)] {
            let (Node::Spec(k, list), Some(n @ 0..=1)) = (self.flow.node(x), self.flow.number(y))
            else {
                continue;
            };
            if self.flow.specs[k].equates() && matches!(op, Cmp::Eq | Cmp::Ne) {
                let same = (n == 1) == (op == Cmp::Eq);
                return self.equal(list, if same { "==" } else { "!=" });
            }
        }
        let op = match op {
            Cmp::Eq => "==",
            Cmp::Ne => "!=",
            Cmp::Lt => "<",
            Cmp::Le => "<=",
            Cmp::Gt => ">",
            Cmp::Ge => ">=",
        };
        let truth = |x: Term, n: Option<u64>| match (self.flow.node(x), n) {
            (Node::Spec(k, _), Some(n @ 0..=1)) if self.flow.narrows(k) => Some(n == 1),
            _ => None,
        };
        let side = |x: Term, other: Term| match truth(other, self.flow.number(x)) {
            Some(value) => value.to_string(),
            None => self.term(x, false),
        };
        format!("{} {op} {}", side(a, b), side(b, a))
    }

    pub fn claim(&self, claim: &Claim) -> String {
        let mut out = String::new();
        if let Some((p, lo, hi)) = claim.bound {
            let j = self.flow.ids.get(&Node::Param(p));
            let j = j.map_or_else(|| self.flow.titles.bound(), |&j| self.term(j, false));
            let (lo, hi) = (self.term(lo, true), self.term(hi, true));
            out = format!("forall {j} in {lo}..{hi}: ");
        }
        for &guard in &claim.guards {
            out.push_str(&self.fact(guard));
            out.push_str(" ==> ");
        }
        out + &self.fact(claim.goal)
    }
}
