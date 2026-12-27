use super::affine::{Atom, Form};
use super::State;
use crate::ir::{Actual, Graph};
use crate::tree::Type;
use std::collections::BTreeMap;

#[derive(Debug)]
pub(super) struct Context {
    target: usize,
    actuals: Vec<(usize, Form)>,
    facts: Vec<Form>,
}

impl Context {
    pub(super) fn capture(
        g: &Graph,
        state: &State,
        target: usize,
        args: &[Actual],
    ) -> Option<Self> {
        let actuals = args
            .iter()
            .enumerate()
            .filter_map(|(i, a)| {
                let Actual::Value(v) = *a else { return None };
                matches!(g.regs[v].ty, Type::Number(_) | Type::View(..)).then(|| (i, state.get(v)))
            })
            .collect::<Vec<_>>();
        if actuals.is_empty()
            || state.facts.is_empty() && actuals.iter().all(|(_, f)| !f.factors.is_empty())
        {
            return None;
        }
        Some(Self {
            target,
            actuals,
            facts: state.facts.clone(),
        })
    }

    pub(super) fn project(&self, id: usize, g: &Graph) -> Vec<Form> {
        if id != self.target {
            return Vec::new();
        }
        let inputs = self.actuals.iter().filter(|(i, _)| {
            !g.sig.by_address[*i]
                && !g.places[*i].mutable
                && matches!(g.sig.inputs[*i], Type::Number(_) | Type::View(..))
        });
        let mut names = BTreeMap::new();
        for (i, actual) in inputs.clone() {
            if actual.constant == 0 && actual.factors.len() == 1 {
                let (&a, &factor) = actual.factors.first_key_value().unwrap();
                if factor == 1 {
                    names.entry(a).or_insert(Atom::Input(*i));
                }
            }
        }
        let mut rename = |form: &Form| Form {
            constant: form.constant,
            factors: form
                .factors
                .iter()
                .map(|(&a, &k)| {
                    let key = Atom::Captured(names.len());
                    (*names.entry(a).or_insert(key), k)
                })
                .collect(),
        };
        let mut facts = Vec::new();
        for (i, actual) in inputs {
            let from = rename(actual);
            let to = Form::argument(Atom::Input(*i));
            if from != to {
                facts.extend(to.minus(&from));
                facts.extend(from.minus(&to));
            }
        }
        for f in &self.facts {
            let fact = rename(f);
            if fact.factors.keys().any(|a| matches!(a, Atom::Input(_))) {
                facts.push(fact);
            }
        }
        facts
    }
}
