mod interval;
mod laws;
mod memory;
pub(crate) mod page;
mod relations;
mod search;
mod told;
use crate::arm::{cell, input, word};
use crate::model::*;
use crate::narrow::Narrow;
use crate::shade;
use relations::Consequences;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Abi {
    Leaf,
    Caller,
}
impl Abi {
    pub(crate) fn preserved(self) -> u8 {
        match self {
            Self::Leaf => 16,
            Self::Caller => 18,
        }
    }
    pub(crate) fn from(saved: &str) -> Result<Self, String> {
        match saved {
            "16" => Ok(Self::Leaf),
            "18" => Ok(Self::Caller),
            _ => Err("expected registers to be preserved from x16 or x18".into()),
        }
    }
}

pub struct Contract {
    pub reference: String,
    pub demands: String,
    pub proof: String,
    pub origins: String,
}

use std::fmt::Write;

pub(crate) fn comparison(op: Cmp, a: &str, b: &str) -> String {
    match op {
        Cmp::Eq => format!("({a} = {b})"),
        Cmp::Ne => format!("~({a} = {b})"),
        Cmp::Lt => format!("({a} < {b})"),
        Cmp::Le => format!("({a} <= {b})"),
        Cmp::Gt => format!("({b} < {a})"),
        Cmp::Ge => format!("({b} <= {a})"),
    }
}

pub fn address(base: usize, offset: &str) -> String {
    indexed(format!("({})", word(base)), offset)
}

fn indexed(ptr: String, offset: &str) -> String {
    if offset == "0" {
        ptr
    } else {
        format!("({ptr} + {offset})")
    }
}

pub(crate) fn call_law(values: impl Iterator<Item = String>) -> String {
    let mut regs = "r".to_string();
    for (slot, arg) in values.enumerate() {
        if arg != format!("(r {slot})") {
            regs = format!("(UPDATE {regs} {slot} {arg})");
        }
    }
    if regs == "r" {
        "import_law".into()
    } else {
        format!(r"(rebind (\r h. {regs}) import_law)")
    }
}

pub(crate) const IMPOSSIBLE: &str = "  apply on_continue\n";

pub(crate) fn branch_proof(
    buf: &mut String,
    body: &Outcome,
    advance: &str,
    stop: &str,
) -> Result<(), String> {
    if buf.len() > 1 << 20 {
        return Err("branch proof exceeds the expansion budget".into());
    }
    match body {
        Outcome::Case(_, a, b) => {
            buf.push_str("  apply on_branch\n  { intro\n");
            branch_proof(buf, a, advance, stop)?;
            buf.push_str("  }\n  { intro\n");
            branch_proof(buf, b, advance, stop)?;
            buf.push_str("  }\n");
        }
        Outcome::Next(..) => buf.push_str(advance),
        Outcome::Return(..) | Outcome::Tail(_) | Outcome::Resume(..) => buf.push_str(stop),
        Outcome::Enter | Outcome::Traverse { .. } => return Err("nested traversal".into()),
    }
    Ok(())
}

impl<E> Graph<E> {
    pub fn memory(&self, version: Version) -> String {
        if version == Version::Final {
            return "after".into();
        }
        let mut h = if self.base(version) == Version::Loop {
            "m"
        } else {
            "h"
        }
        .to_string();
        for store in self.writes(version) {
            let at = address(store.region.0, &self.formula(store.index));
            let value = self.formula(store.value);
            h = if store.size == Size::Byte {
                format!("(UPDATE {h} {at} {value})")
            } else {
                format!("(store {} {h} {at} {value})", store.size.bytes())
            };
        }
        h
    }
    pub fn formula(&self, x: Id) -> String {
        Terms::local(self).formula(x)
    }
    pub fn predicate(&self, t: Test) -> String {
        Terms::local(self).predicate(t)
    }
}

struct Terms<'a, E> {
    source: &'a Graph<E>,
    arguments: Option<&'a [String]>,
    at_header: bool,
}

impl<'a, E> Terms<'a, E> {
    fn local(source: &'a Graph<E>) -> Self {
        Self {
            source,
            arguments: None,
            at_header: false,
        }
    }
    fn loop_entry(source: &'a Graph<E>) -> Self {
        Self {
            at_header: true,
            ..Self::local(source)
        }
    }
    fn register(&self, i: usize) -> String {
        match self.arguments {
            Some(values) => values[i].clone(),
            None => format!("({})", cell("r", input(i))),
        }
    }
    fn memory(&self, version: Version) -> String {
        if self.at_header && self.source.base(version) == Version::Loop {
            "m".into()
        } else if self.arguments.is_some() && version == Version::Final {
            "h".into()
        } else {
            self.source.memory(version)
        }
    }
    fn address(&self, base: usize, index: Id) -> String {
        indexed(self.register(base), &self.formula(index))
    }
    fn formula(&self, x: Id) -> String {
        match self.source.value(x) {
            Value::Num(n) | Value::Variant(_, n) => n.to_string(),
            Value::Argument(i) => self.register(i),
            Value::Answer(_) if self.arguments.is_some() => "reply".into(),
            Value::Answer(_) => "answer".into(),
            Value::Decoded => "decoded".into(),
            Value::Reply => "reply".into(),
            Value::And(t, tail) => format!(
                "(if {} then {} else 0)",
                self.predicate(t),
                self.formula(tail)
            ),
            Value::Decide(t) => format!("(if {} then 1 else 0)", self.predicate(t)),
            Value::Find(v, needle) => {
                let h = shade::memory(v.region, self.memory(v.version));
                let p = self.address(v.region.0, v.start);
                let n = self.formula(v.length);
                let x = self.formula(needle);
                format!(
                    r"(@pos. pos <= {n} /\ (pos < {n} ==> {h} ({p} + pos) = {x}) /\ (!k. k < pos ==> ~({h} ({p} + k) = {x})))"
                )
            }
            Value::Same(a, b) => format!(
                "(same_bytes {} {} {} {} {} {})",
                shade::memory(a.region, self.memory(a.version)),
                self.address(a.region.0, a.start),
                self.formula(a.length),
                shade::memory(b.region, self.memory(b.version)),
                self.address(b.region.0, b.start),
                self.formula(b.length)
            ),
            Value::Read(v, region, i, size) if size != Size::Byte => format!(
                "(load {} {} {})",
                size.bytes(),
                shade::memory(region, self.memory(v)),
                self.address(region.0, i)
            ),
            Value::Read(v, region, i, _) => {
                let memory = shade::memory(region, self.memory(v));
                format!("({memory} {})", self.address(region.0, i))
            }
            Value::Index => "i".into(),
            Value::Carried(k, _) => format!("(a {k})"),
            Value::Bound => "j".into(),
            Value::Minus(a, b) => format!("(DIFF {} {})", self.formula(a), self.formula(b)),
            Value::Times(a, b) => format!("({} * {})", self.formula(a), self.formula(b)),
            Value::Plus(a, b) => format!("({} + {})", self.formula(a), self.formula(b)),
        }
    }
    fn predicate(&self, t: Test) -> String {
        if t.1 == Cmp::Eq
            && matches!(self.source.value(t.2), Value::Same(..))
            && !matches!(self.source.value(t.0), Value::Same(..))
        {
            return self.predicate(Test(t.2, Cmp::Eq, t.0));
        }
        let a = self.formula(t.0);
        let b = self.formula(t.2);
        comparison(t.1, &a, &b)
    }
}

impl Model {
    fn transition(&self, e: &Outcome) -> String {
        match e {
            Outcome::Next(values, v) => {
                let mut steps = Vec::new();
                for (j, x) in values[1..].iter().enumerate() {
                    steps.push(format!("b {j} = {}", self.formula(*x)));
                }
                steps.push(format!("k = {}", self.formula(values[0])));
                steps.push(format!("n = {}", self.memory(*v)));
                format!("({})", steps.join(" /\\ "))
            }
            Outcome::Return(..) | Outcome::Tail(_) | Outcome::Resume(..) => "F".into(),
            Outcome::Case(t, x, y) => format!(
                "(if {} then {} else {})",
                self.predicate(*t),
                self.transition(x),
                self.transition(y)
            ),
            Outcome::Enter | Outcome::Traverse { .. } => unreachable!(),
        }
    }

    pub(crate) fn meaning(&self, saved: u8) -> String {
        let mut terms = String::new();
        let mut expected = &self.effect;
        if let Outcome::Traverse {
            entry,
            header,
            step,
            finish,
        } = &self.effect
        {
            writeln!(
                terms,
                "define origin (r:num -> num) (h:num -> num) = {};",
                self.formula(header.initial[0])
            )
            .unwrap();
            let mut begin = vec!["i = origin r h".to_string(), "m = h".into()];
            for (j, x) in header.initial[1..].iter().enumerate() {
                begin.push(format!("a {j} = {}", self.formula(*x)));
            }
            let memory = self
                .signature
                .write_set()
                .map_or_else(|| "m = h".into(), |w| format!("live {w} h m"));
            let mut bounds = vec!["origin r h <= i".to_string(), memory];
            bounds.extend(
                header
                    .assumptions
                    .iter()
                    .skip(self.requires.len())
                    .map(|&t| self.predicate(t)),
            );
            bounds.extend(header.bounds.iter().map(|&t| self.predicate(t)));
            let length = header.length;
            let transition = self.transition(step);
            writeln!(
                terms,
                r#"define initial (r:num -> num) (h:num -> num) (i:num) (a:num -> num) (m:num -> num) = {};
define stride (r:num -> num) (h:num -> num) (i:num) (a:num -> num) (m:num -> num) (k:num) (b:num -> num) (n:num -> num) =
  i < r {length} /\ {transition};
define limits (r:num -> num) (h:num -> num) (i:num) (a:num -> num) (m:num -> num) = {};"#,
                begin.join(" /\\ "),
                bounds.join(" /\\ ")
            )
            .unwrap();
            writeln!(
                terms,
                "define early (r:num -> num) (h:num -> num) (t:mach) (i:num) (a:num -> num) (m:num -> num) = {};",
                self.effect_term(step,saved)
            )
            .unwrap();
            writeln!(
                terms,
                "define final_state (r:num -> num) (h:num -> num) (t:mach) (i:num) (a:num -> num) (m:num -> num) = {};",
                self.effect_term(finish,saved)
            )
            .unwrap();
            writeln!(
                terms,
                "define loop_result (r:num -> num) (h:num -> num) t = {};",
                self.effect_term(&self.effect, saved)
            )
            .unwrap();
            expected = entry;
        }
        writeln!(
            terms,
            "define expected (r:num -> num) (h:num -> num) t = {};",
            self.effect_term(expected, saved)
        )
        .unwrap();
        terms
    }
    fn effect_term(&self, e: &Outcome, saved: u8) -> String {
        match e {
            Outcome::Enter => "loop_result r h t".into(),
            Outcome::Next(..) => "F".into(),
            Outcome::Traverse { header, .. } => {
                format!(
                    r"(?i a m. tracked (initial r h) (stride r h) (limits r h) i a m /\
   (if i < r {} then early r h t i a m else final_state r h t i a m))",
                    header.length
                )
            }
            Outcome::Resume(args, next) => format!(
                "through {} r h (\\reply. {})",
                call_law(args.iter().map(|&arg| self.formula(arg))),
                self.effect_term(next, saved)
            ),
            Outcome::Tail(args) => {
                let projected = call_law(args.iter().map(|&arg| self.formula(arg)));
                format!("promises {saved} {projected} r h t")
            }
            Outcome::Return(x, v) => {
                format!(
                    "observed t {saved} r {} {}",
                    self.formula(*x),
                    self.memory(*v)
                )
            }
            Outcome::Case(t, a, b) => format!(
                "(if {} then {} else {})",
                self.predicate(*t),
                self.effect_term(a, saved),
                self.effect_term(b, saved)
            ),
        }
    }
}

impl<E> Graph<E> {
    pub(crate) fn ends(&self) -> String {
        let mut out = String::new();
        for (_, slot) in self.signature.places() {
            let (base, len) = (word(slot), self.signature.room(Region(slot)));
            writeln!(out, "  have end{slot} \"({base}) + ({len}) < WORD\" {{ have fits \"ordinary ({base}) ({len}) h\" {{ assumption }}; unfold_at fits [ordinary_def]; assumption }}").unwrap();
        }
        out
    }
    pub(crate) fn domain(&self) -> Vec<String> {
        let mut facts = vec![];
        for (pos, b) in self.signature.buffers.iter().enumerate() {
            let base = b.region.0;
            let rbase = word(base);
            let len = self.signature.room(b.region);
            let memory = shade::memory(b.region, "h".into());
            facts.push(format!("ordinary ({rbase}) ({len}) {memory}"));
            if b.fixed.is_none() {
                facts.push(format!("{len} < {LONGEST}"));
            }
            for prev in &self.signature.buffers[..pos] {
                let apart = !b.shade() && !prev.shade();
                if apart && (b.access == Access::Write || prev.access == Access::Write) {
                    let gap = format!(
                        "separate ({}) ({}) ({rbase}) ({len})",
                        word(prev.region.0),
                        self.signature.room(prev.region)
                    );
                    facts.push(match self.signature.twin(prev.region.0, base) {
                        Some((h, g)) => format!("(({}) = ({}) \\/ {gap})", word(g), word(h)),
                        None => gap,
                    });
                }
            }
        }
        for arg in &self.signature.scalars {
            let limit = self
                .limit(arg.width)
                .map_or_else(|| "WORD".to_string(), |n| n.to_string());
            facts.push(format!("{} < {limit}", cell("r", input(arg.slot))));
        }
        if facts.is_empty() {
            facts.push("T".to_string());
        }
        facts
    }
    pub(crate) fn admitted(&self) -> String {
        let mut pre = vec![self.entry()];
        if let Some(n) = self.signature.stack {
            let base = format!("(DIFF (r 31) {n})");
            pre.push("MOD (r 31) 16 = 0".into());
            pre.push("r 31 < WORD".into());
            pre.push(format!("{n} <= r 31"));
            pre.push(format!("permits R {base} {n}"));
            pre.push(format!("permits W {base} {n}"));
            pre.push(format!("ordinary {base} {n} h"));
            for buffer in self.signature.placed() {
                let len = self.signature.room(buffer.region);
                pre.push(format!(
                    "separate ({}) ({len}) {base} {n}",
                    word(buffer.region.0)
                ));
            }
        }
        if self.signature.cleared {
            pre.push("r 30 < WORD".into());
        }
        pre.join(" /\\ ")
    }
    pub(crate) fn published(&self, clauses: &[String]) -> String {
        let laws = clauses.join(" /\\ ");
        let Some(n) = self.signature.stack else {
            return laws;
        };
        let names = HashMap::from([("after", "rest".to_string())]);
        let laws = crate::module::rename(&names, &laws);
        format!("?rest. (!x. ~byte_in (DIFF (r 31) {n}) {n} x ==> after x = rest x) /\\ {laws}")
    }
    pub(crate) fn noted(&self, region: Region) -> String {
        let (base, count) = (word(region.0), word(region.length()));
        let place = format!("({base} + {}) 8", 8 * crate::SLOW);
        let least = crate::SLOW + 1;
        format!("{least} <= {count} ==> permits R {place} /\\ permits W {place}")
    }
    pub(crate) fn entry(&self) -> String {
        let mut pre = self.domain();
        pre.extend(self.requires.iter().map(|&t| self.predicate(t)));
        pre.extend(self.library.needs.iter().cloned());
        for buffer in &self.signature.buffers {
            let base = buffer.region.0;
            let rbase = word(base);
            let len = self.signature.room(buffer.region);
            if buffer.crew {
                pre.push(format!("({})", self.noted(buffer.region)));
            }
            if buffer.stream() || buffer.shade() || buffer.crew {
                continue;
            }
            pre.push(format!("permits R ({rbase}) ({len})"));
            if buffer.access == Access::Write {
                pre.push(format!("permits W ({rbase}) ({len})"));
            }
        }
        pre.join(" /\\ ")
    }
}

impl<E> Graph<E> {
    fn dependencies(&self, x: Id, seen: &mut BTreeSet<Id>, guarded: bool) {
        if !seen.insert(x) {
            return;
        }
        match self.value(x) {
            Value::Find(v, needle) => {
                self.dependencies(v.start, seen, guarded);
                self.dependencies(v.length, seen, guarded);
                self.dependencies(needle, seen, guarded);
            }
            Value::Same(a, b) => {
                for v in [a, b] {
                    self.dependencies(v.start, seen, guarded);
                    self.dependencies(v.length, seen, guarded);
                }
            }
            Value::Read(v, _, i, _) => {
                self.dependencies(i, seen, guarded);
                for w in self.writes(v) {
                    self.dependencies(w.index, seen, guarded);
                    self.dependencies(w.value, seen, guarded);
                }
            }
            Value::And(Test(a, _, b), rest) if guarded => {
                self.dependencies(a, seen, guarded);
                self.dependencies(b, seen, guarded);
                self.dependencies(rest, seen, guarded);
            }
            Value::Decide(Test(a, _, b))
            | Value::Plus(a, b)
            | Value::Minus(a, b)
            | Value::Times(a, b) => {
                self.dependencies(a, seen, guarded);
                self.dependencies(b, seen, guarded);
            }
            _ => {}
        }
    }
    fn references(&self, c: &Obligation, seen: &mut BTreeSet<Id>) {
        for t in c.assumptions.iter().chain([&c.goal]) {
            self.dependencies(t.0, seen, false);
            self.dependencies(t.2, seen, false);
        }
    }
    fn value_basis(&self, id: Id, s: &mut String, rewrite: &mut String) {
        self.read_basis(id, s, rewrite);
        if let Value::Find(view, _) = self.value(id) {
            writeln!(
                s,
                "  have upper{} \"{} <= {}\" {{ apply find_bounded }}",
                id.0,
                self.formula(id),
                self.formula(view.length)
            )
            .unwrap();
        }
        if let Value::Minus(a, b) = self.value(id) {
            let (x, y) = (self.formula(a), self.formula(b));
            writeln!(
                s,
                "  have sub{} \"{x} = {y} + DIFF {x} {y}\" {{ apply diff_spec; {{ arith | close }} }}",
                id.0
            )
            .unwrap();
        }
    }
    pub(crate) fn path_basis(
        &self,
        operands: &[Id],
        version: Version,
        proof: &mut String,
    ) -> String {
        let mut seen = BTreeSet::new();
        for &value in operands {
            self.dependencies(value, &mut seen, false);
        }
        for store in self.writes(version) {
            self.dependencies(store.index, &mut seen, false);
            self.dependencies(store.value, &mut seen, false);
        }
        let mut rewrite = "UPDATE_def".to_string();
        for id in seen {
            self.value_basis(id, proof, &mut rewrite);
        }
        rewrite
    }
    fn obligation(
        &self,
        c: &Obligation,
        number: &str,
        law: Option<usize>,
        facts_from_calls: &Consequences,
        facts_at_loop: &search::LoopFacts,
    ) -> (String, String) {
        let mut facts = self.domain();
        let mut vars = String::new();
        let cursor = matches!(c.phase, Phase::Step | Phase::Finish);
        let imported = (c.phase == Phase::Resume)
            .then(|| call_law(c.arguments.iter().map(|&arg| self.formula(arg))));
        if let Some(input) = &imported {
            vars.push_str(" reply");
            facts.push(format!("{input} r h reply h"));
        }
        if cursor {
            vars.push_str(" i (a:num -> num) (m:num -> num)");
            facts.push("tracked (initial r h) (stride r h) (limits r h) i a m".into());
        }
        if c.range.is_some() {
            vars.push_str(" j");
        }
        let mut seen = BTreeSet::new();
        facts.extend(c.assumptions.iter().map(|&t| self.predicate(t)));
        self.references(c, &mut seen);
        let condition = format!(
            "!(r:num -> num) (h:num -> num){vars}. {} ==> {}",
            facts.join(" ==> "),
            self.predicate(c.goal)
        );
        let definition = format!("define obligation_{number} = {condition};\n");
        let mut s = String::new();
        writeln!(s, "theorem checked_{number}: {condition}\nproof\n  intro").unwrap();
        if let Some(input) = imported {
            writeln!(s, "  have contract \"{input} r h reply h\" {{ assumption }}\n  unfold_at contract [rebind_def, import_law_def, UPDATE_def, select_yes, select_no, reflexive]").unwrap();
        }
        if matches!(
            c.why,
            Reason::Addition | Reason::Subtraction | Reason::Multiplication
        ) || matches!(self.value(c.goal.2), Value::Num(u64::MAX))
            || self.signature.addressed
        {
            writeln!(
                s,
                "  have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}"
            )
            .unwrap();
        }
        s.push_str(&self.ends());
        if let Some(k) = law {
            writeln!(s,r#"  have history "{}" {{ apply established_{k} "r" "h" "i" "a" "m" "j" >> {{ assumption | arith }} }}"#,Terms::loop_entry(self).predicate(c.goal)).unwrap();
        }
        let active = self.signature.write_set().filter(|_| cursor);
        if let Some(mask) = &active {
            writeln!(s,r#"  have region "live {mask} h m" {{ have bound "limits r h i a m" {{ apply at_visit "initial r h" "stride r h" "limits r h" "i" "a" "m"; assumption }}
    unfold_at bound [limits_def]; assumption }}"#).unwrap();
        }
        for (k, &t) in c.assumptions.iter().enumerate() {
            if matches!(self.value(t.0), Value::And(..))
                && self.value(t.2) == Value::Variant(Width::Bool, 1)
            {
                if t.1 == Cmp::Ne {
                    writeln!(s, r#"  have boolean{k} "{} < 2" {{ repeat {{ apply conditional_flag }}; arith }}"#, self.formula(t.0)).unwrap();
                }
                let rule = if t.1 == Cmp::Eq {
                    "unfold_at"
                } else {
                    "simp_at"
                };
                writeln!(
                    s,
                    r#"  have flag{k} "{}" {{ assumption }}; {rule} flag{k} [flag_set]"#,
                    self.predicate(t)
                )
                .unwrap();
            }
        }
        let mut rewrite = "UPDATE_def".to_string();
        let products = seen
            .iter()
            .any(|&arg| matches!(self.value(arg), Value::Times(..)));
        let mut packed = Vec::new();
        let mut simplify = String::new();
        for &id in &seen {
            self.after_writes(id, &mut simplify, &mut packed);
            self.value_basis(id, &mut s, &mut rewrite);
        }
        let mut extra = facts_from_calls.establish(self, c, &mut s);
        if cursor {
            facts_at_loop.locate(&seen, c.phase, &mut s);
        } else if seen
            .iter()
            .any(|id| matches!(self.value(*id), Value::Find(..)))
        {
            extra.push_str(" | { apply find_nonbyte >> { assumption | arith } }");
        }
        if !packed.is_empty() {
            write!(
                extra,
                " | {{\n{simplify}  rewrite [{}]; {{ assumption | arith | simp }} }}",
                packed.join(", ")
            )
            .unwrap();
        }
        if products {
            extra.push_str(" | close");
        }
        writeln!(
            s,
            "  {{ assumption | arith{extra} | {{ diffs; arith }} | {{ simp [{rewrite}] >> {{ arith | {{ diffs; arith }} | {{ ifs >> {{ arith | simp }} }} }} }} }}\nqed\n"
        )
        .unwrap();
        writeln!(s,"theorem fact_{number}: obligation_{number}\nproof apply transfer_fact \"obligation_{number}\" \"{condition}\" {{ apply obligation_{number}_def }} {{ note checked checked_{number}; assumption }} qed\n").unwrap();
        (definition, s)
    }
}

impl Model {
    pub fn contract(&self) -> Result<Contract, String> {
        self.for_abi(Abi::Leaf, None)
    }
    pub(crate) fn for_abi(
        &self,
        abi: Abi,
        import: Option<&Declaration>,
    ) -> Result<Contract, String> {
        let saved = abi.preserved();
        let mut calls = HashMap::new();
        let none = Consequences::default();
        let reference=format!("define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};\n\n{}\ndefine request image = conforms admitted expected image;\n",self.admitted(),self.meaning(saved));
        let mut seen = HashMap::new();
        let mut demands = "define possible = ?r h. admitted (\\i. T) (\\i. T) r h;\n".to_string();
        let mut proof = self.witness("inhabited", "possible", "admitted", 0)?;
        let loop_facts = self.loop_facts(&mut demands, &mut proof)?;
        let mut properties = HashMap::new();
        let mut origins = String::new();
        let mut conclusions = Vec::new();
        let mut terms = vec!["possible".to_owned()];
        let mut proofs = vec!["definition_ok_def".to_owned(), "inhabited".to_owned()];
        for (i, c) in self.checks.iter().enumerate() {
            let number = *seen
                .entry((c.phase, &c.arguments, c.range, &c.assumptions, c.goal))
                .or_insert(i);
            writeln!(
                origins,
                "{number}\t{}\t{:?}\t{}",
                c.line,
                c.why,
                self.told(c)
            )
            .unwrap();
            if c.published {
                conclusions.push(number);
            }
            if i == number {
                let used = if let Some(rule) = self.interval(c) {
                    let k = *properties.entry(rule).or_insert(i);
                    if k == i {
                        self.establish(rule, k, &mut demands, &mut proof)?;
                    }
                    Some(k)
                } else {
                    None
                };
                let consequences = match import {
                    Some(decl) if c.phase == Phase::Resume => {
                        calls.entry(&c.arguments).or_insert_with(|| {
                            let words = c
                                .arguments
                                .iter()
                                .map(|&arg| self.formula(arg))
                                .collect::<Vec<_>>();
                            Consequences::from(decl, &words)
                        })
                    }
                    _ => &none,
                };
                let (d, p) = self.obligation(c, &i.to_string(), used, consequences, &loop_facts);
                demands.push_str(&d);
                proof.push_str(&p);
                terms.push(format!("obligation_{i}"));
                proofs.push(format!("fact_{i}"));
            }
        }
        let (definitions, derivation) = self.public_laws(conclusions, saved, &loop_facts)?;
        demands.push_str(&definitions);
        proof.push_str(&derivation);
        writeln!(demands, "define safe_steps = {};", terms.join(" /\\ ")).unwrap();
        demands.push_str("define definition_ok = safe_steps /\\ offered;\n");
        proofs.push("safe_steps_def".into());

        proofs.push("public_valid".into());

        writeln!(
            proof,
            "theorem source_valid: definition_ok\nproof simp [{}] qed",
            proofs.join(", ")
        )
        .unwrap();
        Ok(Contract {
            reference,
            demands,
            proof,
            origins,
        })
    }
}

impl Declaration {
    pub fn interface(&self, prove: bool) -> Result<(String, Option<String>), String> {
        self.declare_interface(prove, Abi::Leaf, prove)
    }
    pub(crate) fn declare_interface(
        &self,
        prove: bool,
        abi: Abi,
        leaf: bool,
    ) -> Result<(String, Option<String>), String> {
        if self.signature.crew().is_some() {
            return Err("a function with threads cannot be handed on by its declaration".into());
        }
        let own = |text: &str| {
            let names = crate::module::declared(&self.library.definitions)
                .map(|name| (name, format!("policy_{name}")))
                .collect();
            crate::module::rename(&names, text)
        };
        let mut policy = format!(
            r#"define asked (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};
define wanted (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};
define available = ?r h. asked (\i. T) (\i. T) r h;
"#,
            own(&self.admitted()),
            own(&self.published(&self.clauses()))
        );
        policy.insert_str(0, &own(&self.library.definitions));
        let mut proof = String::new();
        let mut terms = vec!["available".to_string()];
        let mut verified = vec!["callable_def".to_string(), "witness_request".to_string()];
        for (i, c) in self.checks.iter().enumerate() {
            let (d, p) = self.obligation(
                c,
                &format!("input_{i}"),
                None,
                &Consequences::default(),
                &search::LoopFacts::default(),
            );
            policy.push_str(&d);
            proof.push_str(&p);
            terms.push(format!("obligation_input_{i}"));
            verified.push(format!("fact_input_{i}"));
        }
        writeln!(policy, "define callable = {};", terms.join(" /\\ ")).unwrap();
        writeln!(
            policy,
            "define policy image = callable /\\ complete {} asked wanted image;",
            abi.preserved()
        )
        .unwrap();
        let narrow = Narrow::arguments(&self.signature, false);
        if let Some(narrow) = &narrow {
            policy = narrow.policy(&policy, abi.preserved());
        }
        if !prove {
            return Ok((policy, None));
        }
        proof.push_str(&own(&self.witness(
            "witness_request",
            "available",
            "asked",
            0,
        )?));
        let all = crate::module::declared(&self.library.definitions)
            .map(|name| format!("policy_{name}_def, {name}_def"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut same = Vec::new();
        for (name, formals) in &self.library.functions {
            writeln!(proof, "theorem same_{name}: !{formals}. policy_{name} {formals} = {name} {formals}\nproof intro; unfold [{all}] >> simp qed").unwrap();
            same.push(format!("same_{name}"));
        }
        let expand = if same.is_empty() {
            String::new()
        } else {
            format!("rewrite [{}]; ", same.join(", "))
        };
        let mut given = vec!["asked_def".to_string()];
        given.extend(same);
        let given = given.join(", ");
        let rest = match self.signature.stack {
            Some(_) => "exists \"rest\"; ",
            None => "",
        };
        let known = verified.join(", ");
        let settle = "assumption | arith | simp";
        let enter = |k: usize| {
            format!("unfold_at h{k} [{given}]; unfold [admitted_def]; conjs >> {{ {settle} }}")
        };
        let leave = |k: usize| {
            format!("unfold_at h{k} [{given}]; unfold_at h{} [laws_def]; unfold [wanted_def]; {rest}{expand}conjs >> {{ {settle}{} }}", k + 1, self.exhibit())
        };
        if let Some(narrow) = narrow {
            if !leaf {
                return Err("a separately proved caller takes its numbers as usize".into());
            }
            let proof = narrow.client(&proof, &enter(1), &leave(1), &known);
            return Ok((policy, Some(proof)));
        }
        writeln!(proof,r#"theorem instance: !image. guaranteed image ==> policy image
proof
  intro; unfold [policy_def]; split {{ simp [{known}] }}
  apply replace_contract "admitted" "expected" "laws"
  {{ unfold_at h1 [guaranteed_def]; assumption }}
  {{ unfold [viable_def]; note live witness_request; unfold_at live [available_def]; exists "r"; exists "h"; assumption }}
  {{ intro; {} }}
  {{ intro; {} }}
qed"#, enter(2), leave(2)).unwrap();
        if leaf {
            proof.push_str(
                "\n\ntheorem applies: policy body\nproof apply instance; apply delivered qed\n",
            );
        }
        Ok((policy, Some(proof)))
    }
}
