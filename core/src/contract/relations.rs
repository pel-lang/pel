use crate::model::*;
use std::fmt::Write;

fn specialize(text: &str) -> String {
    text.replace("answer", "reply").replace("after", "h")
}

#[derive(Default)]
pub(super) struct Consequences {
    facts: Vec<(String, String)>,
    witnesses: Vec<String>,
}

impl Consequences {
    pub(super) fn from(import: &Declaration) -> Self {
        let mut result = Self::default();
        for (i, (check, clause)) in import.laws.iter().zip(import.clauses()).enumerate() {
            if !matches!(check.why, Reason::Postcondition) {
                continue;
            }
            if check.range.is_none() {
                for id in [check.goal.0, check.goal.2] {
                    if let Value::Read(_, _, index, _) = import.value(id) {
                        let term = specialize(&import.formula(index));
                        if !result.witnesses.contains(&term) {
                            result.witnesses.push(term);
                        }
                    }
                }
            }
            if !check.assumptions.is_empty() {
                result
                    .facts
                    .push((format!("imported_{i}"), specialize(&clause)));
            }
        }
        result
    }

    fn discharge(&self) -> String {
        let mut steps = vec!["assumption".into(), "arith".into(), "simp".into()];
        for (name, _) in &self.facts {
            steps.push(format!(
                "{{ apply {name} >> {{ assumption | arith | simp }} }}"
            ));
        }
        steps.join(" | ")
    }

    pub(super) fn establish<E>(
        &self,
        source: &Graph<E>,
        check: &Obligation,
        out: &mut String,
    ) -> String {
        let Test(a, op, b) = check.goal;
        let same = matches!(source.value(a), Value::Same(..))
            || matches!(source.value(b), Value::Same(..));
        let lifted = matches!(source.value(a), Value::Decide(_) | Value::And(..))
            || matches!(source.value(b), Value::Decide(_) | Value::And(..));
        let mut extra = String::new();
        if matches!(source.value(a), Value::And(..))
            && op == Cmp::Lt
            && source.value(b) == Value::Num(2)
        {
            extra.push_str(" | { repeat { apply conditional_flag }; arith }");
        }
        if lifted {
            extra.push_str(" | { ifs >> { assumption | arith | simp } }");
        }
        if check
            .assumptions
            .iter()
            .any(|&Test(x, op, _)| op == Cmp::Ne && matches!(source.value(x), Value::And(..)))
        {
            extra.push_str(" | absurd");
        }
        if same && op == Cmp::Eq {
            extra.push_str(" | { apply different_size; { assumption | arith } }");
        }
        if check.phase != Phase::Resume {
            return extra;
        }
        for (name, statement) in &self.facts {
            writeln!(out, "  have {name} \"{statement}\" {{ assumption }}").unwrap();
        }
        let solve = self.discharge();
        if same && op == Cmp::Eq {
            write!(
                extra,
                " | {{ apply equal_contents {{ arith }} {{ intro; {{ {solve} }} }} }}"
            )
            .unwrap();
            for index in &self.witnesses {
                write!(extra," | {{ apply different_contents \"{index}\" {{ arith }} {{ arith }} {{ {solve} }} }}").unwrap();
            }
        }
        if !self.facts.is_empty() {
            write!(extra, " | {{ {solve} }}").unwrap();
        }
        extra
    }
}
