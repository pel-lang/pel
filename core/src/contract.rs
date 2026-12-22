mod laws;
use crate::model::*;
use std::collections::{BTreeSet, HashMap, HashSet};

pub struct Contract {
    pub reference: String,
    pub demands: String,
    pub proof: String,
    pub origins: String,
}

use std::fmt::Write;

pub fn address(i: u64) -> String {
    if i == 0 {
        "(r 0)".into()
    } else {
        format!("(r 0 + {i})")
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
        Outcome::Next(_) => buf.push_str(advance),
        Outcome::Return(..) => buf.push_str(stop),
        Outcome::Traverse { .. } => return Err("nested traversal".into()),
    }
    Ok(())
}

impl Model {
    fn sequential(&self) -> Option<&Outcome> {
        match &self.effect {
            Outcome::Traverse { header, step, .. } if header.unit && header.initial.len() == 1 => {
                Some(step)
            }
            _ => None,
        }
    }

    pub fn memory(&self, version: Version) -> String {
        let mut h = "h".to_string();
        for store in self.writes(version) {
            h = format!(
                "(UPDATE {h} {} {})",
                address(store.index),
                self.formula(store.value)
            );
        }
        h
    }
    pub fn formula(&self, x: Id) -> String {
        match self.value(x) {
            Value::Num(n) | Value::Variant(_, n) => n.to_string(),
            Value::Argument(i) => format!("(r {i})"),
            Value::Read(v, i) => format!("({} {})", self.memory(v), address(i)),
            Value::Index => "i".into(),
            Value::Carried(k, _) => format!("(a {k})"),
            Value::Bound => "j".into(),
            Value::Element(k) => format!("(h (r 0 + {}))", self.formula(k)),
            Value::Minus(a, b) => format!("(DIFF {} {})", self.formula(a), self.formula(b)),
            Value::Plus(a, b) => format!("({} + {})", self.formula(a), self.formula(b)),
        }
    }
    pub fn predicate(&self, t: Test) -> String {
        let a = self.formula(t.0);
        let b = self.formula(t.2);
        match t.1 {
            Cmp::Eq => format!("({a} = {b})"),
            Cmp::Ne => format!("~({a} = {b})"),
            Cmp::Lt => format!("({a} < {b})"),
            Cmp::Le => format!("({a} <= {b})"),
            Cmp::Gt => format!("({b} < {a})"),
            Cmp::Ge => format!("({b} <= {a})"),
        }
    }
    fn passes(&self, e: &Outcome) -> String {
        match e {
            Outcome::Next(_) => "T".into(),
            Outcome::Return(..) => "F".into(),
            Outcome::Case(t, a, b) => {
                let (l, r) = (self.passes(a), self.passes(b));
                let guard = self.predicate(*t);
                match (l.as_str(), r.as_str()) {
                    ("F", "T") => format!("~({guard})"),
                    ("F", "F") => "F".into(),
                    ("T", "T") => "T".into(),
                    ("F", _) => format!("(~({guard}) /\\ {r})"),
                    ("T", "F") => guard,
                    (_, "F") => format!("({guard} /\\ {l})"),
                    _ => format!("(if {guard} then {l} else {r})"),
                }
            }
            Outcome::Traverse { .. } => unreachable!(),
        }
    }

    fn transition(&self, e: &Outcome) -> String {
        match e {
            Outcome::Next(values) => {
                let mut steps = vec![format!("k = {}", self.formula(values[0]))];
                for (j, x) in values[1..].iter().enumerate() {
                    steps.push(format!("b {j} = {}", self.formula(*x)));
                }
                format!("({})", steps.join(" /\\ "))
            }
            Outcome::Return(..) => "F".into(),
            Outcome::Case(t, x, y) => format!(
                "(if {} then {} else {})",
                self.predicate(*t),
                self.transition(x),
                self.transition(y)
            ),
            Outcome::Traverse { .. } => unreachable!(),
        }
    }

    fn meaning(&self) -> String {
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
            let mut begin = vec!["i = origin r h".to_string()];
            for (j, x) in header.initial[1..].iter().enumerate() {
                begin.push(format!("a {j} = {}", self.formula(*x)));
            }
            let mut bounds = vec!["origin r h <= i".to_string()];
            bounds.extend(header.bounds.iter().map(|&t| self.predicate(t)));
            let transition = self.transition(step);
            writeln!(
                terms,
                r#"define initial (r:num -> num) (h:num -> num) (i:num) (a:num -> num) = {};
define stride (r:num -> num) (h:num -> num) (i:num) (a:num -> num) (k:num) (b:num -> num) =
  i < r 1 /\ {transition};
define limits (r:num -> num) (h:num -> num) (i:num) (a:num -> num) = {};"#,
                begin.join(" /\\ "),
                bounds.join(" /\\ ")
            )
            .unwrap();
            writeln!(
                terms,
                "define early (r:num -> num) (h:num -> num) (t:mach) (i:num) (a:num -> num) = {};",
                self.effect_term(step)
            )
            .unwrap();
            writeln!(
                terms,
                "define final_state (r:num -> num) (h:num -> num) (t:mach) (i:num) (a:num -> num) = {};",
                self.effect_term(finish)
            )
            .unwrap();
        }
        writeln!(
            terms,
            "define expected (r:num -> num) (h:num -> num) t = {};",
            self.effect_term(&self.effect)
        )
        .unwrap();
        terms
    }
    fn effect_term(&self, e: &Outcome) -> String {
        match e {
            Outcome::Next(_) => "F".into(),
            Outcome::Traverse { .. } => {
                r"(?i a. tracked (initial r h) (stride r h) (limits r h) i a /\
   (if i < r 1 then early r h t i a else final_state r h t i a))"
                    .into()
            }
            Outcome::Return(x, v) => {
                format!("observed t r {} {}", self.formula(*x), self.memory(*v))
            }
            Outcome::Case(t, a, b) => format!(
                "(if {} then {} else {})",
                self.predicate(*t),
                self.effect_term(a),
                self.effect_term(b)
            ),
        }
    }
    fn domain(&self) -> Vec<String> {
        let mut facts = vec![];
        if self.memory.is_some() {
            facts.push("ordinary r h".to_string());
            facts.push("r 1 < WORD".to_string());
        }
        for (i, w) in self.args.iter().enumerate() {
            let limit = self
                .limit(*w)
                .map_or_else(|| "WORD".to_string(), |n| n.to_string());
            facts.push(format!("r {} < {limit}", i + self.first_arg()));
        }
        if facts.is_empty() {
            facts.push("T".to_string());
        }
        facts
    }
    fn reads(&self, x: Id, seen: &mut HashSet<Id>, indices: &mut BTreeSet<u64>) {
        if !seen.insert(x) {
            return;
        }
        match self.value(x) {
            Value::Read(v, i) => {
                indices.insert(i);
                for w in self.writes(v) {
                    self.reads(w.value, seen, indices);
                }
            }
            Value::Element(i) => self.reads(i, seen, indices),
            Value::Plus(a, b) | Value::Minus(a, b) => {
                self.reads(a, seen, indices);
                self.reads(b, seen, indices);
            }
            _ => {}
        }
    }
    fn obligation(&self, c: &Obligation, number: usize) -> (String, String) {
        let mut facts = self.domain();
        let mut vars = String::new();
        let cursor = c.phase != Phase::Entry;
        if cursor {
            vars.push_str(" i (a:num -> num)");
            facts.push("tracked (initial r h) (stride r h) (limits r h) i a".into());
        }
        if c.range.is_some() {
            vars.push_str(" j");
        }
        let mut seen = HashSet::new();
        let mut indices = BTreeSet::new();
        facts.extend(c.assumptions.iter().map(|&t| self.predicate(t)));
        for t in c.assumptions.iter().chain([&c.goal]) {
            self.reads(t.0, &mut seen, &mut indices);
            self.reads(t.2, &mut seen, &mut indices);
        }
        let condition = format!(
            "!(r:num -> num) (h:num -> num){vars}. {} ==> {}",
            facts.join(" ==> "),
            self.predicate(c.goal)
        );
        let definition = format!("define obligation_{number} = {condition};\n");
        let mut s = String::new();
        writeln!(s, "theorem checked_{number}: {condition}\nproof\n  intro").unwrap();
        if matches!(c.why, Reason::Addition | Reason::Subtraction) {
            writeln!(
                s,
                "  have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}"
            )
            .unwrap();
        }
        if matches!(
            c.why,
            Reason::Byte
                | Reason::Addition
                | Reason::Subtraction
                | Reason::Invariant
                | Reason::Postcondition
                | Reason::Assertion
        ) {
            for i in indices {
                writeln!(s,"  have byte{i} \"h (r 0 + {i}) < 256\" {{ apply typed_at >> {{ assumption | arith }} }}").unwrap();
                if i == 0 {
                    writeln!(s, "  unfold_at byte0 [add_zero]").unwrap();
                }
            }
        }
        if cursor
            && self.sequential().is_some()
            && c.range.is_some()
            && c.why == Reason::Postcondition
        {
            writeln!(s,r#"  have prior "earlier (origin r h) (passes r h) i" {{ apply prefix_visited "r" "h" "i" "a"; assumption }}
  have visited "passes r h j" {{ apply earlier_at "origin r h" "passes r h" "i" "j" {{ assumption }} {{ unfold [origin_def] >> arith }} {{ arith }} }}
  unfold_at visited [passes_def]"#).unwrap();
        }
        let mut dependencies = seen.into_iter().collect::<Vec<_>>();
        dependencies.sort();
        for id in dependencies {
            if let Value::Element(k) = self.value(id) {
                let index = self.formula(k);
                writeln!(s,"  have digit{} \"h (r 0 + {index}) < 256\" {{ apply typed_at >> {{ assumption | arith }} }}",id.0).unwrap();
            }
            if let Value::Minus(a, b) = self.value(id) {
                let (x, y) = (self.formula(a), self.formula(b));
                writeln!(
                    s,
                    "  have sub{} \"{x} = {y} + DIFF {x} {y}\" {{ apply diff_spec; arith }}",
                    id.0
                )
                .unwrap();
            }
        }
        writeln!(
            s,
            "  {{ assumption | arith | {{ diffs; arith }} | {{ simp [UPDATE_def] >> {{ arith | {{ diffs; arith }} | {{ ifs >> {{ arith | simp }} }} }} }} }}\nqed\n"
        )
        .unwrap();
        writeln!(s,"theorem fact_{number}: obligation_{number}\nproof apply transfer_fact \"obligation_{number}\" \"{condition}\" {{ apply obligation_{number}_def }} {{ note checked checked_{number}; assumption }} qed\n").unwrap();
        (definition, s)
    }
    pub fn contract(&self) -> Result<Contract, String> {
        let mut pre = self.domain();
        pre.extend(self.requires.iter().map(|&t| self.predicate(t)));
        if self.memory.is_some() {
            pre.push("permits R r".into());
        }
        if self.memory == Some(Access::Write) {
            pre.push("permits W r".into());
        }
        let reference=format!("define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};\n\n{}\ndefine request image = conforms admitted expected image;\n",pre.join(" /\\ "),self.meaning());
        let mut seen = HashMap::new();
        let mut demands = "define possible = ?r h. admitted (\\i. T) (\\i. T) r h;\n".to_string();
        let mut proof = self.witness()?;
        if let Some(step) = self
            .sequential()
            .filter(|_| self.checks.iter().any(|c| c.range.is_some()))
        {
            writeln!(
                demands,
                "define passes (r:num -> num) (h:num -> num) (i:num) = {};",
                self.passes(step)
            )
            .unwrap();
            proof.push_str(
                r#"theorem unit_stride: !r h i a k b.
  entails (stride r h i a k b) (k = i + 1 /\ passes r h i)
proof
  intro; unfold [stride_def]; apply on_guard; intro
"#,
            );
            branch_proof(&mut proof,step,"  unfold [entails_def]; intro; split { assumption }\n  simp [passes_def] >> { conjs >> { arith | simp | { ifs >> { arith | simp } } } }\n",IMPOSSIBLE)?;
            proof.push_str("qed\n\n");
            proof.push_str(r#"theorem prefix_visited: !r h i a.
  tracked (initial r h) (stride r h) (limits r h) i a ==> earlier (origin r h) (passes r h) i
proof
  intro; apply before_visit "initial r h" "stride r h" "limits r h" "origin r h" "passes r h" "i" "a"
  { intro; unfold_at h2 [initial_def]; assumption }
  { intro; note one unit_stride; unfold_at one [entails_def]; apply h3 "r" "h" "k" "u" "j" "b"; assumption }
  { assumption }
qed

"#);
        }
        let mut origins = String::new();
        let mut conclusions = Vec::new();
        let mut terms = vec!["possible".to_owned()];
        let mut proofs = vec!["definition_ok_def".to_owned(), "inhabited".to_owned()];
        for (i, c) in self.checks.iter().enumerate() {
            let number = *seen
                .entry((c.phase, c.range, &c.assumptions, c.goal))
                .or_insert(i);
            writeln!(
                origins,
                "{number}\t{}\t{:?}\t{}",
                c.line,
                c.why,
                self.predicate(c.goal)
            )
            .unwrap();
            if c.why == Reason::Postcondition {
                conclusions.push(number);
            }
            if i == number {
                let (d, p) = self.obligation(c, i);
                demands.push_str(&d);
                proof.push_str(&p);
                terms.push(format!("obligation_{i}"));
                proofs.push(format!("fact_{i}"));
            }
        }
        let (definitions, derivation) = self.public_laws(conclusions)?;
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
