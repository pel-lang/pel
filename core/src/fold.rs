use crate::contract::{branch_proof, comparison, IMPOSSIBLE};
use crate::model::{Access, Model, Outcome, Value, Width};
use crate::parse::{fold, Condition, Expr, Fold, Guard};
use std::fmt::Write;

pub struct Rule {
    first: u64,
    empty: u64,
    bad: u64,
    equation: String,
}

impl Fold {
    fn formula(&self, value: &Expr, terms: &mut Vec<String>) -> Result<String, String> {
        Ok(match value {
            Expr::Name(name) => {
                let pos = self
                    .fields
                    .iter()
                    .position(|field| field == name)
                    .ok_or_else(|| format!("unknown fold parameter '{name}'"))?;
                ["v", "c", "w"][pos].into()
            }
            Expr::Num(n) => n.to_string(),
            Expr::Plus(a, b) | Expr::Minus(a, b) | Expr::Times(a, b) => {
                let x = self.formula(a, terms)?;
                let y = self.formula(b, terms)?;
                match value {
                    Expr::Plus(..) => format!("({x} + {y})"),
                    Expr::Times(..) => format!("({x} * {y})"),
                    _ => {
                        terms.push(format!("({y} <= {x})"));
                        format!("(DIFF {x} {y})")
                    }
                }
            }
            _ => return Err("expected a numeric expression in a fold".into()),
        })
    }

    fn conditions(&self, guard: &Guard, terms: &mut Vec<String>) -> Result<(), String> {
        match guard {
            Guard::And(x, y) => {
                self.conditions(x, terms)?;
                self.conditions(y, terms)?;
            }
            Guard::Test(_, Condition(a, op, b)) => {
                let x = self.formula(a, terms)?;
                let y = self.formula(b, terms)?;
                terms.push(comparison(*op, &x, &y));
            }
            _ => return Err("expected a conjunction of fold conditions".into()),
        }
        Ok(())
    }
}

fn returned_slot(model: &Model, body: &Outcome) -> Option<usize> {
    match body {
        Outcome::Case(_, a, b) => returned_slot(model, a).or_else(|| returned_slot(model, b)),
        Outcome::Return(id, _) => match model.value(*id) {
            Value::Carried(slot, _) => Some(slot),
            _ => None,
        },
        _ => None,
    }
}

impl Rule {
    pub fn parse(source: &str) -> Result<Self, String> {
        let fold = fold(source)?;
        let mut terms = Vec::new();
        fold.conditions(&fold.guard, &mut terms)?;
        let equation = terms.join(" /\\ ");
        if equation.len() > 1 << 18 {
            return Err("fold exceeds the expression budget".into());
        }
        Ok(Self {
            first: fold.initial,
            empty: fold.empty,
            bad: fold.invalid,
            equation,
        })
    }

    pub fn policy(&self) -> String {
        format!("define change (v:num) (c:num) (w:num) = {};\ndefine policy image = fold_policy change {} {} {} image;\n", self.equation, self.first, self.empty, self.bad)
    }

    pub fn proof(&self, m: &Model) -> Result<String, String> {
        let Outcome::Traverse {
            entry,
            header,
            step,
            finish,
        } = &m.effect
        else {
            return Err("expected a traversal for a fold proof".into());
        };
        if !matches!(**entry, Outcome::Enter)
            || m.signature.buffers.len() != 1
            || m.signature.buffers[0].access != Access::Read
            || !m.signature.scalars.is_empty()
            || m.result != Width::Word
            || !m.requires.is_empty()
        {
            return Err("a fold accepts every immutable byte slice and returns a word".into());
        }
        let slot = returned_slot(m, finish)
            .or_else(|| (header.initial.len() == 2).then_some(0))
            .ok_or("a fold proof requires an accumulator")?;
        let (first, empty, bad) = (self.first, self.empty, self.bad);
        let path = format!(
            r"folded change h (r 0) {first} i (a {slot}) /\ ((i = 0 /\ a {slot} = {first}) \/ (0 < i /\ ~(a {slot} = {bad})))"
        );
        let mut proof = format!(
            r#"theorem transition: !r h i a m k b n. ordinary (r 0) (r 1) h ==> entails (stride r h i a m k b n)
  (k = i + 1 /\ change (a {slot}) (h (r 0 + i)) (b {slot}) /\ ~(b {slot} = {bad}))
proof
  intro; unfold [stride_def, flag_set]; apply on_guard; intro
  have byte "h (r 0 + i) < 256" {{ apply typed_at "r 0" "r 1" >> assumption }}
"#
        );
        let advance = "  unfold [entails_def, change_def]; intro; diffs; conjs >> { assumption | arith | close }\n";
        branch_proof(&mut proof, step, advance, IMPOSSIBLE)?;
        writeln!(
            proof,
            r#"qed

theorem reduced: !r h t. ordinary (r 0) (r 1) h ==> entails (expected r h t)
  (promises 16 (fold_law change {first} {empty} {bad}) r h t)
proof
  intro
  have accumulated "!i a m. tracked (initial r h) (stride r h) (limits r h) i a m ==> {path}"
  {{ apply folded_path
    {{ intro; unfold_at h2 [initial_def, origin_def]; conjs >> {{ assumption | arith }} }}
    {{ intro; apply transition; assumption }} }}
  unfold [expected_def, loop_result_def]; apply on_range
  {{ intro; unfold [early_def, flag_set]
    have path "{path}" {{ apply accumulated "i" "a" "m"; assumption }}
    cases path"#
        )
        .unwrap();
        let reject = format!(
            r#"  apply on_return; unfold [fold_law_def]; split {{ simp }}
  right; right; split {{ {{ arith | simp }} }}
  exists "i"; exists "a {slot}"
  split {{ assumption }}; split {{ assumption }}
  intro1; unfold [change_def]; intro; diffs; {{ arith | close }}
"#
        );
        branch_proof(&mut proof, step, IMPOSSIBLE, &reject)?;
        writeln!(proof, r#"  }}
  {{ intro; unfold [final_state_def, flag_set]
    have limit "limits r h i a m" {{ apply at_visit "initial r h" "stride r h" "limits r h" "i" "a" "m"; assumption }}
    unfold_at limit [limits_def, origin_def]
    have end "i = r 1" {{ arith }}
    have path "{path}" {{ apply accumulated "i" "a" "m"; assumption }}
    unfold_at path [end]
    have stage "(r 1 = 0 /\ a {slot} = {first}) \/ (0 < r 1 /\ ~(a {slot} = {bad}))" {{ assumption }}"#).unwrap();
        let done = r#"  apply on_return; unfold [fold_law_def]; split { simp }
  cases stage >> { { left; split >> { arith | simp } } | { right; left; conjs >> { assumption | arith | simp } } }
"#;
        branch_proof(&mut proof, finish, IMPOSSIBLE, done)?;
        proof.push_str(
            r#"  }
qed

theorem applies: policy body
proof
  unfold [policy_def, fold_policy_def]
  apply project_call "admitted" "expected" "laws"
  { note checked delivered; unfold_at checked [guaranteed_def]; assumption }
  { intro; unfold_at h1 [fold_input_def]; unfold [admitted_def]
    conjs >> { assumption | { apply length_bound "r 0" "r 1" "h"; assumption } } }
  { intro; unfold_at h1 [fold_input_def]; apply reduced; assumption }
qed
"#,
        );
        Ok(proof)
    }
}
