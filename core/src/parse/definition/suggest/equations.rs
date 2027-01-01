use super::expression::{Condition, Expr};
use super::walk::{self, Observer};
use super::{generate, scan};
use crate::parse::{
    declaration,
    definition::{result, Input},
};
use std::fmt::Write;

const LIMIT: &str = "too many cases for a flat declaration";
const PURE: &str = "equations need one or two results, read-only inputs and a loop-free body";

#[derive(PartialEq, Eq)]
struct Gate(String, String);

struct Clause {
    guards: Vec<Gate>,
    goal: String,
}

impl Clause {
    fn merge(&self, guards: &[Gate], goal: &str) -> Option<usize> {
        if self.goal != goal || self.guards.len() != guards.len() {
            return None;
        }
        let mut pivot = None;
        for (i, (a, b)) in self.guards.iter().zip(guards).enumerate() {
            if a != b {
                if pivot.is_some() || a.0 != b.1 || a.1 != b.0 {
                    return None;
                }
                pivot = Some(i);
            }
        }
        pivot
    }

    fn text(&self) -> String {
        if self.guards.is_empty() {
            return self.goal.clone();
        }
        let prefix = self
            .guards
            .iter()
            .map(|g| g.0.as_str())
            .collect::<Vec<_>>()
            .join(" && ");
        format!("{prefix} ==> {}", self.goal)
    }
}

#[derive(Default)]
struct Clauses(Vec<Clause>);

impl Clauses {
    fn add(&mut self, when: &[Condition], goal: String) -> Result<(), String> {
        let mut guards = when
            .iter()
            .map(|test| Ok(Gate(test.text()?, test.inverse().text()?)))
            .collect::<Result<Vec<_>, String>>()?;
        let mut at = self.0.len();
        loop {
            if self
                .0
                .iter()
                .any(|c| c.goal == goal && guards.starts_with(&c.guards))
            {
                return Ok(());
            }
            let pair = self
                .0
                .iter()
                .enumerate()
                .find_map(|(i, c)| c.merge(&guards, &goal).map(|pivot| (i, pivot)));
            let Some((i, pivot)) = pair else { break };
            self.0.remove(i);
            at = at.min(i);
            guards.remove(pivot);
        }
        if self.0.len() >= 128 {
            return Err(LIMIT.into());
        }
        self.0.insert(at, Clause { guards, goal });
        Ok(())
    }

    fn append(&self, parts: &mut Vec<String>) {
        for c in &self.0 {
            if c.guards.iter().any(|gate| gate.0 == c.goal) {
                continue;
            }
            let text = c.text();
            if !parts.contains(&text) {
                parts.push(text);
            }
        }
    }
}

struct Equations {
    needs: Clauses,
    outputs: Vec<(String, Clauses)>,
}

impl Observer for Equations {
    fn implies(&self, previous: &Condition, next: &Condition) -> bool {
        matches!((previous.text(), next.text()), (Ok(a), Ok(b)) if a == b)
    }

    fn require(&mut self, when: &[Condition], need: Condition) -> Result<(), String> {
        self.needs.add(when, need.text()?)
    }

    fn returns(&mut self, when: &[Condition], values: Vec<Expr>) -> Result<(), String> {
        if values.len() != self.outputs.len() {
            return Err(PURE.into());
        }
        for ((name, results), value) in self.outputs.iter_mut().zip(values) {
            if value.text().is_empty() {
                return Err("cannot express a return value on the original inputs".into());
            }
            results.add(when, format!("{name} == {}", value.text()))?;
        }
        Ok(())
    }
}

pub fn equations(src: &str) -> Result<String, String> {
    let model = generate(src)?;
    let head = &model.header;
    if model.graph.iteration.is_some()
        || model
            .params
            .iter()
            .any(|p| matches!(p, Input::Slice(s) if s.writable))
        || !(1..=2).contains(&head.results.len())
        || head
            .given
            .iter()
            .any(|group| group.len() != 1 || !group[0].0.is_empty())
        || model.function.signature.stack.unwrap_or(0) != 0
    {
        return Err(PURE.into());
    }
    let (start, end) = head.offsets(src)?;
    let mut page = format!("{}\n    stack 0", &src[start..end]);
    let mut before = vec![];
    let mut after = vec![];
    let tokens = scan(src)?;
    for (kind, range) in &head.clauses {
        let parts = match *kind {
            "requires" => &mut before,
            "ensures" => &mut after,
            _ => return Err(format!("equations cannot express '{kind}'")),
        };
        let last = tokens[range.end - 1];
        parts.push(src[tokens[range.start].2..last.2 + last.1.len()].to_string());
    }
    let mut equations = Equations {
        needs: Clauses::default(),
        outputs: result::names(head)
            .into_iter()
            .map(|name| (name, Clauses::default()))
            .collect(),
    };
    walk::visit(&model.graph, &model.params, &model.body, &mut equations)?;
    equations.needs.append(&mut before);
    for (_, cases) in equations.outputs {
        if cases.0.is_empty() {
            return Err("no returning path for the proposed equations".into());
        }
        cases.append(&mut after);
    }
    for (label, parts) in [("requires", before), ("ensures", after)] {
        if !parts.is_empty() {
            write!(page, "\n    {label} {}", parts.join(",\n        ")).unwrap();
        }
    }
    page.push_str(";\n");
    if page.len() > 32768 {
        return Err(LIMIT.into());
    }
    declaration(&page)?;
    Ok(page)
}
