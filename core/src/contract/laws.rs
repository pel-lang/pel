use crate::model::*;
use std::fmt::Write;

impl<E> Graph<E> {
    pub(super) fn clauses(&self) -> Vec<String> {
        super::Terms::local(self).clauses()
    }
}

impl<E> super::Terms<'_, E> {
    pub(super) fn clauses(&self) -> Vec<String> {
        let mut terms = Vec::new();
        for law in &self.source.laws {
            let mut pred = law
                .assumptions
                .iter()
                .map(|&a| self.predicate(a))
                .collect::<Vec<_>>();
            pred.push(self.predicate(law.goal));
            let quantified = if law.range.is_some() { "!j. " } else { "" };
            terms.push(format!("({quantified}{})", pred.join(" ==> ")));
        }
        if let Some(condition) = self.source.derived {
            terms.push(self.predicate(condition));
        }
        terms.push(
            self.source
                .signature
                .write_set()
                .map_or_else(|| "(after = h)".into(), |w| format!("framed {w} h after")),
        );
        terms
    }
}

struct Derivation<'a> {
    model: &'a Model,
    proof: String,
    claims: std::vec::IntoIter<usize>,
}

impl Derivation<'_> {
    fn exit(&mut self, version: Version) -> Result<(), String> {
        self.proof
            .push_str("  apply on_return; apply satisfy_laws\n");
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
            writeln!(self.proof,"  {{ {intro}apply checked_{id} \"r\" \"h\"{cursor}{index} >> {{ assumption | arith | {{ apply affirmative; assumption }} | simp }} }}").unwrap();
        }
        if self.model.signature.has_writes() {
            self.proof.push_str("  {\n");
            for store in self.model.writes(version).into_iter().rev() {
                let member = self.model.signature.allows(store.region)?;
                if store.size == Size::Byte {
                    writeln!(self.proof, "    apply frame_store {{ {member} }}").unwrap();
                } else {
                    writeln!(self.proof, "    apply frame_packed {{ intro; {member} }}").unwrap();
                }
            }
            if self.model.base(version) == Version::Loop {
                self.proof.push_str("    apply live_frame; assumption }\n");
            } else {
                self.proof.push_str("    apply frame_empty }\n");
            }
        } else {
            self.proof.push_str("  { simp }\n");
        }
        Ok(())
    }
    fn forward(&mut self, args: &[Id]) {
        let projected = args
            .iter()
            .enumerate()
            .any(|(slot, &arg)| self.model.value(arg) != Value::Argument(slot));
        self.proof.push_str("  have full \"WORD = 18446744073709551616\" { simp [WORD_def] }\n  apply refine_result; unfold [import_law_def, laws_def, rebind_def]; ");
        if projected {
            self.proof
                .push_str("rewrite [UPDATE_def, select_yes, select_no, reflexive, add_assoc]; ");
        }
        let mut frames = String::new();
        let mut unchanged = String::new();
        if let Some(mask) = self.model.borrowed(args) {
            write!(frames,r#" | {{ apply frame_widen "{mask}" {{ assumption }} {{ unfold [byte_in_def]; intro; split >> {{ arith [arith_zero_le] | {{ diffs; arith [arith_zero_le] }} }} }} }}"#).unwrap();
            write!(unchanged,r#" | {{ apply frame_at "{mask}" {{ assumption }} {{ unfold [byte_in_def]; intro; {{ arith [arith_zero_le] | {{ diffs; arith [arith_zero_le] }} }} }} }}"#).unwrap();
        }
        writeln!(self.proof,"intro; conjs >> {{ assumption | arith | {{ diffs; arith }}{frames} | {{ intro; {{ assumption | arith | {{ diffs; arith }} | absurd{unchanged} | simp | close }} }} | close }}").unwrap();
    }
    fn derive(&mut self, effect: &Outcome) -> Result<(), String> {
        match effect {
            Outcome::Enter => self.proof.push_str("  assumption\n"),
            Outcome::Traverse { step, finish, .. } => {
                self.proof
                    .push_str("  unfold [loop_result_def]; apply on_range\n");
                for (body, name) in [(step, "early"), (finish, "final_state")] {
                    writeln!(self.proof,r#"  {{ intro
    have bounds "limits r h i a m" {{ apply at_visit "initial r h" "stride r h" "limits r h" "i" "a" "m"; assumption }}
    unfold_at bounds [limits_def, origin_def]
    unfold [{name}_def]"#).unwrap();
                    self.derive(body)?;
                    self.proof.push_str("  }\n");
                }
            }
            Outcome::Next(..) => self.proof.push_str("  apply on_continue\n"),
            Outcome::Resume(_, next) => {
                self.proof.push_str("  apply on_call; intro\n");
                self.derive(next)?;
            }
            Outcome::Tail(args) => self.forward(args),
            Outcome::Return(_, v) => self.exit(*v)?,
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
                let len = b.region.length();
                format!("byte_in (r {base}) (r {len})")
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
        let base = region.0;
        let len = region.length();
        let proof = format!(
            r#"apply apart_from "r {base}" "r {len}" >> {{ assumption | {{ apply separate_reverse; assumption }} | {{ unfold [byte_in_def]; split >> arith [arith_zero_le] }} }}"#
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
    ) -> Result<(String, String), String> {
        let mut terms = self.clauses();
        let definitions = format!(
            r#"define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};
define guaranteed image = certified {saved} admitted expected laws image;
define offered = !image. request image ==> guaranteed image;
"#,
            terms.join(" /\\ ")
        );
        if self.derived.is_some() {
            terms.remove(self.laws.len());
        }
        let mut d = Derivation {
            model: self,
            claims: claims.into_iter(),
            proof: format!(
                r#"theorem satisfy_laws: !r h answer after. {} ==> laws r h answer after
proof intro; rewrite [laws_def]; conjs >> {{ assumption | simp | arith }} qed

"#,
                terms.join(" ==> ")
            ) + r#"theorem public_valid: offered
proof
  unfold [offered_def, guaranteed_def, request_def]; intro
  apply certify
  { intro; unfold_at h2 [admitted_def]; unfold [expected_def]
"#,
        };
        if let Outcome::Traverse { entry, .. } = &self.effect {
            let start = d.proof.len();
            d.derive(entry)?;
            let prefix = d.proof.split_off(start);
            writeln!(
                d.proof,
                r#"  have exit_law "entails (loop_result r h t) (promises {saved} laws r h t)" {{"#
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
        d.proof.push_str("  }\n  { assumption }\nqed\n\n");
        Ok((definitions, d.proof))
    }
}
