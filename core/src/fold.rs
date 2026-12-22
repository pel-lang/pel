use crate::contract::{branch_proof, comparison, IMPOSSIBLE};
use crate::model::{Access, Cmp, Model, Outcome, Value, Width};
use crate::module::{declared, rename};
use crate::parse::{fold, Condition, Expr, Fold, Guard};
use std::fmt::Write;

#[derive(Debug, Clone)]
pub struct Rule {
    first: u64,
    empty: u64,
    bad: u64,
    fold: Fold,
}

impl Expr {
    fn uses(&self, name: &str) -> usize {
        match self {
            Self::Name(x) => usize::from(x == name),
            Self::Plus(a, b) | Self::Minus(a, b) | Self::Times(a, b) => a.uses(name) + b.uses(name),
            _ => 0,
        }
    }
}

impl Fold {
    fn formula(
        &self,
        value: &Expr,
        values: [&str; 3],
        terms: &mut Vec<String>,
    ) -> Result<String, String> {
        Ok(match value {
            Expr::Name(name) => {
                let pos = self
                    .fields
                    .iter()
                    .position(|field| field == name)
                    .ok_or_else(|| format!("unknown fold parameter '{name}'"))?;
                values[pos].into()
            }
            Expr::Num(n) => n.to_string(),
            Expr::Plus(a, b) | Expr::Minus(a, b) | Expr::Times(a, b) => {
                let x = self.formula(a, values, terms)?;
                let y = self.formula(b, values, terms)?;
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

    fn conditions(
        &self,
        guard: &Guard,
        values: [&str; 3],
        terms: &mut Vec<String>,
    ) -> Result<(), String> {
        match guard {
            Guard::And(x, y) => {
                self.conditions(x, values, terms)?;
                self.conditions(y, values, terms)?;
            }
            Guard::Test(_, Condition(a, op, b)) => {
                let x = self.formula(a, values, terms)?;
                let y = self.formula(b, values, terms)?;
                terms.push(comparison(*op, &x, &y));
            }
            _ => return Err("expected a conjunction of fold conditions".into()),
        }
        Ok(())
    }
    fn leaves<'a>(&self, guard: &'a Guard, terms: &mut Vec<&'a Condition>) {
        match guard {
            Guard::And(a, b) => {
                self.leaves(a, terms);
                self.leaves(b, terms);
            }
            Guard::Test(_, condition) => terms.push(condition),
            _ => unreachable!("validated fold"),
        }
    }
    fn count(&self, guard: &Guard, name: &str) -> usize {
        let mut terms = Vec::new();
        self.leaves(guard, &mut terms);
        terms
            .iter()
            .map(|Condition(a, _, b)| a.uses(name) + b.uses(name))
            .sum()
    }
    fn number(
        &self,
        expr: &Expr,
        value: u128,
        byte: u8,
        next: u128,
    ) -> Result<Option<u128>, String> {
        let result = match expr {
            Expr::Num(n) => u128::from(*n),
            Expr::Name(n) if *n == self.fields[0] => value,
            Expr::Name(n) if *n == self.fields[1] => u128::from(byte),
            Expr::Name(_) => next,
            Expr::Plus(a, b) | Expr::Times(a, b) | Expr::Minus(a, b) => {
                let (Some(x), Some(y)) = (
                    self.number(a, value, byte, next)?,
                    self.number(b, value, byte, next)?,
                ) else {
                    return Ok(None);
                };
                match expr {
                    Expr::Plus(..) => x.checked_add(y),
                    Expr::Times(..) => x.checked_mul(y),
                    _ => {
                        return Ok(x.checked_sub(y));
                    }
                }
                .ok_or_else(|| format!("evaluating fold '{}' exceeds 128 bits", self.name))?
            }
            _ => unreachable!("validated fold"),
        };
        Ok(Some(result))
    }
    fn equation(&self, values: [&str; 3]) -> Result<String, String> {
        let mut terms = Vec::new();
        self.conditions(&self.guard, values, &mut terms)?;
        Ok(terms.join(" /\\ "))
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
        Self::from_fold(fold(source)?)
    }
    pub(crate) fn from_fold(fold: Fold) -> Result<Self, String> {
        let equation = fold.equation(["v", "c", "w"])?;
        if equation.len() > 1 << 18 {
            return Err("fold exceeds the expression budget".into());
        }
        Ok(Self {
            first: fold.initial,
            empty: fold.empty,
            bad: fold.invalid,
            fold,
        })
    }

    pub(crate) fn claim(&self, addr: &str, len: &str, answer: &str) -> String {
        let Self {
            first,
            empty,
            bad,
            fold,
        } = self;
        let step = fold
            .equation(["(trace j)", &format!("(h ({addr} + j))"), "(trace (j + 1))"])
            .expect("validated fold");
        let fails = fold
            .equation(["partial", &format!("(h ({addr} + index))"), "out"])
            .expect("validated fold");
        let chain = |n: &str, result: &str| {
            format!(
                r"(?trace:num -> num. trace 0 = {first} /\ trace {n} = {result} /\ (!j. j < {n} ==> {step}))"
            )
        };
        let valid = chain(len, answer);
        let prefix = chain("index", "partial");
        format!(
            r"(({len} = 0 /\ {answer} = {empty}) \/ (0 < {len} /\ ~({answer} = {bad}) /\ {valid}) \/ ({answer} = {bad} /\ ?index partial. index < {len} /\ {prefix} /\ (!out. ({fails}) ==> F)))"
        )
    }

    fn change(&self) -> String {
        format!(
            "define change (v:num) (c:num) (w:num) = {};\n",
            self.fold.equation(["v", "c", "w"]).expect("validated fold")
        )
    }

    pub fn policy(&self) -> String {
        format!(
            "{}define policy image = fold_policy change {} {} {} image;\n",
            self.change(),
            self.first,
            self.empty,
            self.bad
        )
    }

    pub fn proof(&self, m: &Model) -> Result<String, String> {
        let mut proof = self.reduce(m)?;
        proof.push_str(
            r#"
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

    pub(crate) fn name(&self) -> &str {
        &self.fold.name
    }

    pub(crate) fn uses(&self) -> [usize; 2] {
        let reads = self.fold.count(&self.fold.guard, &self.fold.fields[1]);
        [3 * reads, 5]
    }

    pub(crate) fn evidence(&self, m: &Model) -> Result<String, String> {
        let law = format!(
            "(fold_law change {} {} {})",
            self.first, self.empty, self.bad
        );
        let text = [
            include_str!("../proof/fold.thy"),
            include_str!("../proof/reduction.thy"),
            include_str!("../proof/sequences.thy"),
            &self.change(),
            &self.reduce(m)?,
            &format!(
                r#"theorem combined: !R W r h t. admitted R W r h ==> entails (expected r h t) (promises 16 laws r h t)
proof
  intro; apply join_laws "basic" "{law}"
  {{ apply direct "R" "W"; assumption }}
  {{ unfold_at h1 [admitted_def]; apply reduced; assumption }}
  intro
  have value "matches_fold change {} {} {} h (r 0) (r 1) v" {{ apply extract_fold "change" "{}" "{}" "{}" "r" "h" "v" "m"; assumption }}
  unfold_at value [matches_fold_def, chain_def, change_def]
  have plain "basic r h v m" {{ assumption }}
  unfold_at plain [basic_def]
  unfold [laws_def]; conjs >> {{ assumption | arith | simp }}
qed
"#,
                self.first, self.empty, self.bad, self.first, self.empty, self.bad
            ),
        ]
        .join("\n");
        let bindings = declared(&text)
            .map(|name| (name, format!("source_{name}")))
            .collect();
        Ok(rename(&bindings, &text))
    }

    fn successor(&self, value: u128, byte: u8) -> Result<Option<u128>, String> {
        let next = &self.fold.fields[2];
        let mut terms = Vec::new();
        self.fold.leaves(&self.fold.guard, &mut terms);
        let rule = terms
            .iter()
            .find_map(|Condition(a, op, b)| match (a, op, b) {
                (Expr::Name(x), Cmp::Eq, e) | (e, Cmp::Eq, Expr::Name(x))
                    if x == next && e.uses(next) == 0 =>
                {
                    Some(e)
                }
                _ => None,
            })
            .ok_or_else(|| {
                format!(
                    "evaluating fold '{}' requires an equation for '{next}'",
                    self.name()
                )
            })?;
        let Some(target) = self.fold.number(rule, value, byte, 0)? else {
            return Ok(None);
        };
        for Condition(a, op, b) in terms {
            let (Some(x), Some(y)) = (
                self.fold.number(a, value, byte, target)?,
                self.fold.number(b, value, byte, target)?,
            ) else {
                return Ok(None);
            };
            if !op.test(x, y) {
                return Ok(None);
            }
        }
        Ok(Some(target))
    }

    pub(crate) fn decode(&self, bytes: &[u8]) -> Result<Option<u64>, String> {
        if bytes.is_empty() {
            return Ok(Some(self.empty));
        }
        let mut value = u128::from(self.first);
        for &byte in bytes {
            let Some(next) = self.successor(value, byte)? else {
                return Ok(Some(self.bad));
            };
            value = next;
        }
        Ok(u64::try_from(value).ok().filter(|&n| n != self.bad))
    }

    fn reduce(&self, m: &Model) -> Result<String, String> {
        let Outcome::Traverse {
            entry,
            header,
            step,
            finish,
        } = &m.effect
        else {
            return Err("a fold result requires a loop over the input or a call".into());
        };
        if !matches!(**entry, Outcome::Enter)
            || m.signature.buffers.len() != 1
            || m.signature.buffers[0].access != Access::Read
            || !m.signature.scalars.is_empty()
            || m.result != Width::Word
            || !m.requires.is_empty()
        {
            return Err(
                "a fold loop takes one shared byte slice without preconditions and returns usize"
                    .into(),
            );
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
        proof.push_str("  }\nqed\n");
        Ok(proof)
    }
}
