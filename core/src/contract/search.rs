use super::{branch_proof, IMPOSSIBLE};
use crate::model::*;
use std::collections::BTreeSet;
use std::fmt::Write;

#[derive(Default)]
pub(super) struct LoopFacts {
    pub(super) searches: Vec<Search>,
    stable: bool,
}

pub(super) struct Search {
    id: Id,
    name: String,
    term: String,
    position: [String; 2],
    start: Option<String>,
    prior: Option<(String, String)>,
    version: Version,
    hit: String,
}

fn every_advance(step: &Outcome, test: &impl Fn(Test) -> bool) -> bool {
    match step {
        Outcome::Next(..) => false,
        Outcome::Case(t, yes, no) => {
            (test(*t) || every_advance(yes, test)) && (test(t.invert()) || every_advance(no, test))
        }
        _ => true,
    }
}

impl Model {
    fn misses(&self, step: &Outcome, region: Region, needle: Id) -> bool {
        let indexed = |id| {
            matches!(self.value(id), Value::Read(Version::Entry | Version::Loop, r, cursor, Size::Byte)
                if r == region && self.value(cursor) == Value::Index)
        };
        let mut deps = BTreeSet::new();
        self.dependencies(needle, &mut deps, true);
        !deps.into_iter().any(|id| {
            matches!(
                self.value(id),
                Value::Index | Value::Carried(..) | Value::Bound | Value::Reply | Value::Answer(_)
            )
        }) && every_advance(step, &|Test(a, cmp, b)| {
            cmp == Cmp::Ne && (a == needle && indexed(b) || b == needle && indexed(a))
        })
    }
    pub(super) fn loop_facts(
        &self,
        demands: &mut String,
        proof: &mut String,
    ) -> Result<LoopFacts, String> {
        let mut facts = LoopFacts::default();
        let Outcome::Traverse { header, step, .. } = &self.effect else {
            return Ok(facts);
        };
        if self.signature.has_writes() && !step.writes_on_advance() {
            facts.stable = true;
            proof.push_str(
                r#"theorem unchanged_heap: !r h i a m.
  tracked (initial r h) (stride r h) (limits r h) i a m ==> m = h
proof
  intro1; intro1
  apply retained_memory "initial r h" "stride r h" "limits r h" "h"
  { intro; unfold_at h1 [initial_def]; assumption }
  { intro; unfold [stride_def]; apply on_guard; intro
"#,
            );
            let mut advance = "  apply on_guard; intro\n".repeat(header.initial.len() - 1);
            advance.push_str("  unfold [entails_def]; intro; assumption\n");
            branch_proof(proof, step, &advance, IMPOSSIBLE)?;
            proof.push_str("  }\nqed\n");
        }
        if !header.unit_step || step.writes_on_advance() {
            return Ok(facts);
        }
        for (index, value) in self.values.iter().enumerate() {
            let Value::Find(view, needle) = *value else {
                continue;
            };
            let end = Value::Argument(header.length);
            let start = (self.value(view.start) != Value::Num(0)).then(|| self.formula(view.start));
            let to_end = match self.value(view.length) {
                Value::Minus(n, first) => {
                    start.is_some() && self.value(n) == end && first == view.start
                }
                length => start.is_none() && length == end,
            };
            if view.region.length() != header.length
                || !matches!(view.version, Version::Entry | Version::Loop)
                || view.start != header.initial[0]
                || !to_end
                || !self.misses(step, view.region, needle)
            {
                continue;
            }
            let name = format!("search_{index}");
            let x = self.formula(needle);
            let base = view.region.0;
            let claim = format!("~(h (r {base} + j) = {x})");
            let first = start.as_deref().unwrap_or("0");
            let point = format!("{first} <= j ==> j < i ==> {claim}");
            self.history(&name, &point, &claim, demands, proof)?;
            facts.searches.push(Search {
                id: Id(index),
                name,
                term: self.formula(Id(index)),
                position: [
                    start
                        .as_ref()
                        .map_or_else(|| "i".into(), |s| format!("(DIFF i {s})")),
                    self.formula(view.length),
                ],
                prior: match self.value(needle) {
                    Value::Read(Version::Entry, region, offset, Size::Byte)
                        if region == view.region && start.is_none() =>
                    {
                        Some((self.formula(offset), format!(r#""h" "r {base}" "{x}""#)))
                    }
                    _ => None,
                },
                start,
                version: view.version,
                hit: format!("m (r {base} + i) = {x}"),
            });
        }
        Ok(facts)
    }
}

impl LoopFacts {
    pub(super) fn locate(&self, used: &BTreeSet<Id>, phase: Phase, proof: &mut String) {
        if self.stable {
            proof.push_str(
                r#"  have unchanged "m = h" { apply unchanged_heap "r" "h" "i" "a" "m"; assumption }
"#,
            );
        }
        for Search {
            id,
            name,
            term,
            position,
            start,
            prior,
            version,
            hit,
        } in &self.searches
        {
            let intro = if start.is_some() {
                "intro1; intro1; intro1"
            } else {
                "intro1; intro1"
            };
            let history = format!(
                r#"{intro}; apply established_{name} "r" "h" "i" "a" "m" "j" >> {{ assumption | arith }}"#
            );
            if let Some((at, args)) = prior {
                writeln!(proof,r#"  have first_{name} "i <= {at}" {{ apply before_hit {args} {{ {history} }} {{ simp }} }}"#).unwrap();
            }
            if !used.contains(id) {
                continue;
            }
            let mut prefix = String::new();
            let mut matching = String::new();
            if self.stable {
                if *version == Version::Loop {
                    prefix.push_str("rewrite [unchanged]; ");
                } else if phase == Phase::Step {
                    matching = format!(
                        r#" | {{ have found "{hit}" {{ assumption }}; unfold_at found [unchanged]; assumption }}"#
                    );
                }
            }
            let position = &position[usize::from(phase != Phase::Step)];
            let (rule, lower) = if start.is_some() {
                ("find_from_start", "{ arith } ")
            } else {
                ("find_exact", "")
            };
            writeln!(
                proof,
                r#"  have {name} "{term} = {position}"
  {{ apply {rule} {lower}
    {{ arith }}
    {{ intro; {{ assumption | arith | absurd{matching} }} }}
    {{ {prefix}{history} }} }}
  rewrite [{name}]"#
            )
            .unwrap();
        }
    }
}
