mod interval;
mod laws;
mod relations;
use crate::model::*;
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
    indexed(format!("(r {base})"), offset)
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
        Outcome::Traverse { .. } => return Err("nested traversal".into()),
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
            h = format!(
                "(UPDATE {h} {} {})",
                address(store.region.0, &self.formula(store.index)),
                self.formula(store.value)
            );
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
}

impl<'a, E> Terms<'a, E> {
    fn local(source: &'a Graph<E>) -> Self {
        Self {
            source,
            arguments: None,
        }
    }
    fn register(&self, i: usize) -> String {
        match self.arguments {
            Some(values) => values[i].clone(),
            None => format!("(r {i})"),
        }
    }
    fn memory(&self, version: Version) -> String {
        if self.arguments.is_some() && version == Version::Final {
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
            Value::Reply => "reply".into(),
            Value::And(t, tail) => format!(
                "(if {} then {} else 0)",
                self.predicate(t),
                self.formula(tail)
            ),
            Value::Decide(t) => format!("(if {} then 1 else 0)", self.predicate(t)),
            Value::Same(a, b) => format!(
                "(same_bytes {} {} {} {} {} {})",
                self.memory(a.version),
                self.address(a.region.0, a.start),
                self.formula(a.length),
                self.memory(b.version),
                self.address(b.region.0, b.start),
                self.formula(b.length)
            ),
            Value::Read(v, region, i, size) if size != Size::Byte => format!(
                "(load {} {} {})",
                size.bytes(),
                self.memory(v),
                self.address(region.0, i)
            ),
            Value::Read(v, region, i, _) => {
                format!("({} {})", self.memory(v), self.address(region.0, i))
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
            Outcome::Traverse { .. } => unreachable!(),
        }
    }

    fn meaning(&self, saved: u8) -> String {
        let mut terms = String::new();
        if let Outcome::Traverse {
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
        }
        writeln!(
            terms,
            "define expected (r:num -> num) (h:num -> num) t = {};",
            self.effect_term(&self.effect, saved)
        )
        .unwrap();
        terms
    }
    fn effect_term(&self, e: &Outcome, saved: u8) -> String {
        match e {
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
    fn domain(&self) -> Vec<String> {
        let mut facts = vec![];
        for (pos, b) in self.signature.buffers.iter().enumerate() {
            let base = b.region.0;
            let len = b.region.length();
            facts.push(format!("ordinary (r {base}) (r {len}) h"));
            facts.push(format!("r {len} < WORD"));
            for prev in &self.signature.buffers[..pos] {
                if b.access == Access::Write || prev.access == Access::Write {
                    facts.push(format!(
                        "separate (r {}) (r {}) (r {base}) (r {len})",
                        prev.region.0,
                        prev.region.length()
                    ));
                }
            }
        }
        for arg in &self.signature.scalars {
            let limit = self
                .limit(arg.width)
                .map_or_else(|| "WORD".to_string(), |n| n.to_string());
            facts.push(format!("r {} < {limit}", arg.slot));
        }
        if facts.is_empty() {
            facts.push("T".to_string());
        }
        facts
    }
    fn admitted(&self) -> String {
        let mut pre = self.domain();
        pre.extend(self.requires.iter().map(|&t| self.predicate(t)));
        for buffer in &self.signature.buffers {
            let base = buffer.region.0;
            let len = buffer.region.length();
            pre.push(format!("permits R (r {base}) (r {len})"));
            if buffer.access == Access::Write {
                pre.push(format!("permits W (r {base}) (r {len})"));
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
    fn obligation(
        &self,
        c: &Obligation,
        number: &str,
        law: Option<usize>,
        facts_from_calls: &Consequences,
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
        for t in c.assumptions.iter().chain([&c.goal]) {
            self.dependencies(t.0, &mut seen, false);
            self.dependencies(t.2, &mut seen, false);
        }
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
        {
            writeln!(
                s,
                "  have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}"
            )
            .unwrap();
        }
        if let Some(k) = law {
            writeln!(s,r#"  have history "{}" {{ apply established_{k} "r" "h" "i" "a" "m" "j" >> {{ assumption | arith }} }}"#,self.predicate(c.goal)).unwrap();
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
        for id in seen {
            if let Value::Read(version, region, k, size) = self.value(id) {
                let index = self.formula(k);
                let base = region.0;
                let len = region.length();
                if size != Size::Byte {
                    let width = size.bytes();
                    let limit = size.limit();
                    writeln!(s,r#"  have packed{} "load {width} h (r {base} + {index}) < {limit}" {{ apply read_bound "r {base}" "r {len}" >> {{ assumption | arith | {{ rewrite [read_limits]; simp }} }} }}"#,id.0).unwrap();
                    if index == "0" {
                        writeln!(s, "  unfold_at packed{} [add_zero]", id.0).unwrap();
                    }
                    continue;
                }
                writeln!(s,"  have byte{} \"h (r {base} + {index}) < 256\" {{ apply typed_at \"r {base}\" \"r {len}\" >> {{ assumption | arith | close }} }}",id.0).unwrap();
                for (position, store) in self.writes(version).iter().enumerate() {
                    if store.region == region {
                        continue;
                    }
                    let other = store.region.0;
                    let last = store.region.length();
                    let read = address(base, &index);
                    let written = address(other, &self.formula(store.index));
                    let label = format!("distinct{}_{position}", id.0);
                    writeln!(s,"  have {label} \"~({read} = {written})\" {{ apply separate_points \"r {base}\" \"r {len}\" \"r {other}\" \"r {last}\" >> {{ assumption | {{ apply separate_reverse; assumption }} | {{ unfold [byte_in_def]; split >> arith [arith_zero_le] }} }} }}").unwrap();
                    write!(rewrite, ", {label}").unwrap();
                }
                if index == "0" {
                    writeln!(s, "  unfold_at byte{} [add_zero]", id.0).unwrap();
                }
                if self.base(version) == Version::Loop {
                    if let Some(mask) = &active {
                        let at = address(base, &index);
                        writeln!(s,"  have current{} \"m {at} < 256\" {{ apply live_byte \"{mask}\" \"h\" >> assumption }}",id.0).unwrap();
                    }
                }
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
        let mut extra = facts_from_calls.establish(self, c, &mut s);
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
        let mut proof = self.witness("inhabited", "possible", "admitted")?;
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
                self.predicate(c.goal)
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
                let (d, p) = self.obligation(c, &i.to_string(), used, consequences);
                demands.push_str(&d);
                proof.push_str(&p);
                terms.push(format!("obligation_{i}"));
                proofs.push(format!("fact_{i}"));
            }
        }
        let (definitions, derivation) = self.public_laws(conclusions, saved)?;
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
        self.declare_interface(prove, Abi::Leaf)
    }
    pub(crate) fn declare_interface(
        &self,
        prove: bool,
        abi: Abi,
    ) -> Result<(String, Option<String>), String> {
        let mut policy = format!(
            r#"define asked (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};
define wanted (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};
define available = ?r h. asked (\i. T) (\i. T) r h;
"#,
            self.admitted(),
            self.clauses().join(" /\\ ")
        );
        let mut proof = String::new();
        let mut terms = vec!["available".to_string()];
        let mut verified = vec!["callable_def".to_string(), "witness_request".to_string()];
        for (i, c) in self.checks.iter().enumerate() {
            let (d, p) = self.obligation(c, &format!("input_{i}"), None, &Consequences::default());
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
        if !prove {
            return Ok((policy, None));
        }
        proof.push_str(&self.witness("witness_request", "available", "asked")?);
        writeln!(proof,r#"theorem instance: !image. guaranteed image ==> policy image
proof
  intro; unfold [policy_def]; split {{ simp [{}] }}
  apply replace_contract "admitted" "expected" "laws"
  {{ unfold_at h1 [guaranteed_def]; assumption }}
  {{ unfold [viable_def]; note live witness_request; unfold_at live [available_def]; exists "r"; exists "h"; assumption }}
  {{ intro; unfold_at h2 [asked_def]; unfold [admitted_def]; conjs >> {{ assumption | arith | simp }} }}
  {{ intro; unfold_at h2 [asked_def]; unfold_at h3 [laws_def]; unfold [wanted_def]; conjs >> {{ assumption | arith | simp }} }}
qed"#,verified.join(", ")).unwrap();
        if abi == Abi::Leaf {
            proof.push_str(
                "\n\ntheorem applies: policy body\nproof apply instance; apply delivered qed\n",
            );
        }
        Ok((policy, Some(proof)))
    }
}
