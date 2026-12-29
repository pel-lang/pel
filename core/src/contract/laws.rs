use crate::arm::word;
use crate::model::*;
use std::fmt::Write;

impl<E> Graph<E> {
    pub(crate) fn clauses(&self) -> Vec<String> {
        super::Terms::local(self).clauses()
    }
    fn named(&self) -> bool {
        self.reduction.as_ref().is_some_and(|r| r.named)
    }
    pub(super) fn exhibit(&self) -> &'static str {
        if self.named() {
            r#" | { exists "decoded"; conjs >> { assumption | arith | simp } }"#
        } else {
            ""
        }
    }
}

impl<E> super::Terms<'_, E> {
    fn relation(&self) -> Option<String> {
        let Reduction { rule, view, named } = self.source.reduction.as_ref()?;
        let answer = if *named {
            "decoded".into()
        } else if self.arguments.is_some() {
            "reply".into()
        } else {
            String::from("answer")
        };
        Some(rule.claim(
            &self.address(view.region.0, view.start),
            &self.formula(view.length),
            &answer,
        ))
    }
    fn stated(&self) -> Vec<String> {
        self.source
            .laws
            .iter()
            .map(|law| {
                let mut pred = law
                    .assumptions
                    .iter()
                    .map(|&a| self.predicate(a))
                    .collect::<Vec<_>>();
                pred.push(self.predicate(law.goal));
                let quantified = if law.range.is_some() { "!j. " } else { "" };
                format!("({quantified}{})", pred.join(" ==> "))
            })
            .collect()
    }
    fn frame(&self) -> String {
        self.source
            .signature
            .write_set()
            .map_or_else(|| "(after = h)".into(), |w| format!("framed {w} h after"))
    }
    pub(crate) fn clauses(&self) -> Vec<String> {
        let mut terms = self.stated();
        let derived = self.source.derived.map(|t| self.predicate(t));
        if self.source.named() {
            terms.extend(self.relation());
            terms = vec![format!(r"(?decoded:num. {})", terms.join(" /\\ "))];
            terms.extend(derived);
        } else {
            terms.extend(derived);
            terms.extend(self.relation());
        }
        terms.extend(self.source.library.clauses.iter().cloned());
        terms.push(self.frame());
        terms
    }
}

impl Model {
    pub(crate) fn frame_proof(&self, version: Version) -> Result<String, String> {
        let mut proof = String::new();
        for store in self.writes(version).into_iter().rev() {
            let member = self.signature.allows(store.region)?;
            if store.size == Size::Byte {
                writeln!(proof, "    apply frame_store {{ {member} }}").unwrap();
            } else {
                writeln!(proof, "    apply frame_packed {{ intro; {member} }}").unwrap();
            }
        }
        if self.base(version) == Version::Loop {
            proof.push_str("    apply live_frame; assumption");
        } else {
            proof.push_str("    apply frame_empty");
        }
        Ok(proof)
    }
}

struct Derivation<'a> {
    model: &'a Model,
    phase: Phase,
    facts: &'a super::search::LoopFacts,
    published: super::BTreeSet<Id>,
    proof: String,
    claims: std::vec::IntoIter<usize>,
    related: bool,
    imported: Option<String>,
}

impl Derivation<'_> {
    fn exit(&mut self, value: Id, version: Version) -> Result<(), String> {
        self.proof.push_str("  apply on_return; apply satisfy_laws");
        if self.model.named() {
            write!(
                self.proof,
                r#" "r" "h" "{}" "{}" "reply""#,
                self.model.formula(value),
                self.model.memory(version)
            )
            .unwrap();
        }
        self.proof.push('\n');
        for law in &self.model.laws {
            let id = self.claims.next().ok_or("missing public obligation")?;
            let c = &self.model.checks[id];
            let cursor = if c.phase == Phase::Resume {
                " \"reply\""
            } else if c.phase == Phase::Entry {
                ""
            } else {
                " \"i\" \"a\" \"m\""
            };
            let index = if c.range.is_some() { " \"j\"" } else { "" };
            let intro = if law.assumptions.is_empty() {
                ""
            } else {
                "intro; "
            };
            writeln!(self.proof,"  {{ {intro}apply checked_{id} \"r\" \"h\"{cursor}{index} >> {{ assumption | arith | {{ apply affirmative; assumption }} | simp | close }} }}").unwrap();
        }
        if self.related {
            self.proof.push_str("  { ");
            if let Some(input) = &self.imported {
                write!(self.proof,r#"have contract "{input} r h reply h" {{ assumption }}; unfold_at contract [rebind_def, import_law_def, UPDATE_def, select_yes, select_no, reflexive, add_assoc]; "#).unwrap();
            }
            self.proof
                .push_str("{ assumption | { rewrite [reflexive, add_assoc]; assumption } | { left; split >> { arith | simp } } } }\n");
        }
        if self.model.signature.has_writes() {
            self.proof.push_str("  {\n");
            self.proof.push_str(&self.model.frame_proof(version)?);
            self.proof.push_str(" }\n");
        } else {
            self.proof.push_str("  { simp | close }\n");
        }
        Ok(())
    }
    fn forward(&mut self, args: &[Id]) {
        let projected = args
            .iter()
            .enumerate()
            .any(|(slot, &arg)| self.model.value(arg) != Value::Argument(slot));
        self.proof.push_str("  have full \"WORD = 18446744073709551616\" { simp [WORD_def] }\n  apply refine_result; unfold [import_law_def, laws_def, rebind_def]; ");
        if self.phase != Phase::Entry {
            self.facts
                .locate(&self.published, self.phase, &mut self.proof);
        }
        if projected {
            let mut end = "";
            if self.phase == Phase::Finish && !self.facts.searches.is_empty() {
                if let Outcome::Traverse { header, .. } = &self.model.effect {
                    writeln!(
                        self.proof,
                        r#"  have end_index "i = r {}" {{ arith }}"#,
                        header.length
                    )
                    .unwrap();
                    end = ", end_index";
                }
            }
            write!(
                self.proof,
                "rewrite [UPDATE_def, select_yes, select_no, reflexive, add_assoc{end}]; "
            )
            .unwrap();
        }
        let mut frames = String::new();
        let mut unchanged = String::new();
        if let Some(mask) = self.model.borrowed(args) {
            write!(frames,r#" | {{ apply frame_widen "{mask}" {{ assumption }} {{ unfold [byte_in_def]; intro; split >> {{ arith [arith_zero_le] | {{ diffs; arith [arith_zero_le] }} }} }} }}"#).unwrap();
            write!(unchanged,r#" | {{ apply frame_at "{mask}" {{ assumption }} {{ unfold [byte_in_def]; intro; {{ arith [arith_zero_le] | {{ diffs; arith [arith_zero_le] }} }} }} }}"#).unwrap();
        }
        writeln!(self.proof,"intro; conjs >> {{ assumption | arith | {{ diffs; arith }}{frames} | {{ intro; {{ assumption | arith | {{ diffs; arith }} | absurd{unchanged} | simp | close }} }}{} | close }}", self.model.exhibit()).unwrap();
    }
    fn derive(&mut self, effect: &Outcome) -> Result<(), String> {
        match effect {
            Outcome::Enter => self.proof.push_str("  assumption\n"),
            Outcome::Traverse { step, finish, .. } => {
                self.proof
                    .push_str("  unfold [loop_result_def]; apply on_range\n");
                for (body, name, phase) in [
                    (step, "early", Phase::Step),
                    (finish, "final_state", Phase::Finish),
                ] {
                    self.phase = phase;
                    writeln!(self.proof,r#"  {{ intro
    have bounds "limits r h i a m" {{ apply at_visit "initial r h" "stride r h" "limits r h" "i" "a" "m"; assumption }}
    unfold_at bounds [limits_def, origin_def]
    unfold [{name}_def]"#).unwrap();
                    self.derive(body)?;
                    self.proof.push_str("  }\n");
                }
            }
            Outcome::Next(..) => self.proof.push_str("  apply on_continue\n"),
            Outcome::Resume(args, next) => {
                self.proof.push_str("  apply on_call; intro\n");
                self.imported = Some(super::call_law(
                    args.iter().map(|&arg| self.model.formula(arg)),
                ));
                self.derive(next)?;
                self.imported = None;
            }
            Outcome::Tail(args) => self.forward(args),
            Outcome::Return(x, v) => self.exit(*x, *v)?,
            Outcome::Case(_, a, b) => {
                self.proof.push_str("  apply on_branch\n  { intro\n");
                self.derive(a)?;
                self.proof.push_str("  }\n  { intro\n");
                self.derive(b)?;
                self.proof.push_str("  }\n");
            }
        }
        Ok(())
    }
}

impl Signature {
    fn writable(&self) -> impl Iterator<Item = &Buffer> {
        self.buffers.iter().filter(|b| b.access == Access::Write)
    }
    pub(crate) fn write_set(&self) -> Option<String> {
        let spans = self
            .writable()
            .map(|b| {
                let base = b.region.0;
                let rbase = word(base);
                let len = self.room(b.region);
                format!("byte_in ({rbase}) ({len})")
            })
            .collect::<Vec<_>>();
        match spans.as_slice() {
            [] => None,
            [one] => Some(format!("({one})")),
            _ => {
                let choices = spans
                    .iter()
                    .map(|s| format!("{s} x"))
                    .collect::<Vec<_>>()
                    .join(r" \/ ");
                Some(format!(r"(\x. {choices})"))
            }
        }
    }
    pub(crate) fn writes(&self, region: Region) -> bool {
        self.writable().any(|b| b.region == region)
    }
    pub(crate) fn allows(&self, region: Region) -> Result<String, String> {
        let pos = self
            .writable()
            .position(|b| b.region == region)
            .ok_or("write outside the declared ranges")?;
        let right = "right; ".repeat(pos);
        let left = if pos + 1 == self.writable().count() {
            ""
        } else {
            "left; "
        };
        Ok(format!(
            "{right}{left}unfold [byte_in_def]; split >> {{ arith [arith_zero_le] | {{ diffs; arith [arith_zero_le] }} }}"
        ))
    }
    pub(crate) fn excludes(&self, region: Region) -> String {
        let rbase = word(region.0);
        let len = self.room(region);
        let proof = format!(
            r#"apply apart_from "{rbase}" "{len}" >> {{ assumption | {{ apply separate_reverse; assumption }} | {{ unfold [byte_in_def]; split >> arith [arith_zero_le] }} }}"#
        );
        let left = format!("apply neither {{ {proof} }} ");
        left.repeat(self.writable().count().saturating_sub(1)) + &proof
    }
}

impl Model {
    fn borrowed(&self, args: &[Id]) -> Option<String> {
        let mut regions = self
            .signature
            .writable()
            .map(|b| b.region)
            .filter(|r| r.length() < args.len());
        let first = regions.next()?;
        if regions.next().is_some() {
            return None;
        }
        let base = self.formula(args[first.0]);
        let len = self.formula(args[first.length()]);
        Some(format!("byte_in {base} {len}"))
    }

    pub(super) fn public_laws(
        &self,
        claims: Vec<usize>,
        saved: u8,
        facts: &super::search::LoopFacts,
    ) -> Result<(String, String), String> {
        let clauses = self.clauses();
        let source = super::Terms::local(self);
        let relation = source.relation();
        let direct = self
            .reduction
            .as_ref()
            .filter(|_| !self.effect.calls())
            .map(|Reduction { rule, view, .. }| {
                let whole = self.signature.buffers.first().is_some_and(|b| {
                    view.region == b.region
                        && self.value(view.start) == Value::Num(0)
                        && self.value(view.length) == Value::Argument(b.region.length())
                });
                if !whole {
                    return Err(format!(
                        "fold '{}' must cover the whole input without a call",
                        rule.name()
                    ));
                }
                Ok(rule)
            })
            .transpose()?;
        let definitions = format!(
            r#"define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};
define guaranteed image = certified {saved} admitted expected laws image;
define offered = !image. request image ==> guaranteed image;
"#,
            clauses.join(" /\\ ")
        );
        let mut terms = source.stated();
        let mut basic = String::new();
        let law = if direct.is_some() {
            let plain = clauses
                .into_iter()
                .filter(|term| Some(term) != relation.as_ref())
                .collect::<Vec<_>>();
            writeln!(basic, "define basic (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};\n", plain.join(" /\\ ")).unwrap();
            "basic"
        } else {
            terms.extend(relation);
            "laws"
        };
        terms.push(source.frame());
        let decoded = if self.named() { " decoded" } else { "" };
        let mut published = super::BTreeSet::new();
        if !facts.searches.is_empty() {
            if let Some(Reduction { view: v, .. }) = &self.reduction {
                self.dependencies(v.start, &mut published, true);
                self.dependencies(v.length, &mut published, true);
            }
            for law in &self.laws {
                self.references(law, &mut published);
            }
        }
        let mut d = Derivation {
            published,
            model: self,
            phase: Phase::Entry,
            facts,
            claims: claims.into_iter(),
            related: self.reduction.is_some() && direct.is_none(),
            imported: None,
            proof: format!(
                r#"{basic}theorem satisfy_laws: !r h answer after{decoded}. {} ==> {law} r h answer after
proof unfold [{law}_def]; intro; conjs >> {{ assumption | simp | arith{} }} qed

theorem direct: !R W r h t. admitted R W r h ==> entails (expected r h t) (promises {saved} {law} r h t)
proof
  intro; unfold_at h1 [admitted_def]; unfold [expected_def]
"#,
                terms.join(" ==> "),
                self.exhibit()
            ),
        };
        if let Outcome::Traverse { entry, .. } = &self.effect {
            let start = d.proof.len();
            d.derive(entry)?;
            let prefix = d.proof.split_off(start);
            writeln!(
                d.proof,
                r#"  have exit_law "entails (loop_result r h t) (promises {saved} {law} r h t)" {{"#
            )
            .unwrap();
            d.derive(&self.effect)?;
            d.proof.push_str("  }\n");
            d.proof.push_str(&prefix);
        } else {
            d.derive(&self.effect)?;
        }
        if d.claims.next().is_some() {
            return Err("unexpected public obligation".into());
        }
        d.proof.push_str("qed\n\n");
        let theorem = if let Some(rule) = direct {
            d.proof.push_str(&rule.evidence(self)?);
            "source_combined"
        } else {
            "direct"
        };
        writeln!(
            d.proof,
            r#"
theorem public_valid: offered
proof
  unfold [offered_def, guaranteed_def, request_def]; intro
  apply certify {{ intro; apply {theorem} "R" "W"; assumption }} {{ assumption }}
qed
"#
        )
        .unwrap();
        Ok((definitions, d.proof))
    }
}
