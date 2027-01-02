use super::{encode, machine::Body, Object};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Comparison<T> {
    Frame,
    Projection,
    Slice,
    Call(T),
}

struct Trial {
    original: Body,
    candidate: Body,
    callee: Option<Body>,
    accepted: bool,
}

type Decisions = BTreeMap<(String, Comparison<String>), Trial>;

#[derive(Default)]
pub(super) struct History {
    constants: Vec<String>,
    decisions: Decisions,
}

pub(super) struct Trials<'a> {
    previous: Decisions,
    next: Option<&'a mut Decisions>,
}

impl<'a> Trials<'a> {
    pub(super) fn new(image: &Object, history: Option<&'a mut History>) -> Self {
        let mut previous = Decisions::new();
        let next = history.map(|history| {
            let names = image.constants.iter().map(|s| &s.name);
            if history.constants.iter().eq(names.clone()) {
                previous = std::mem::take(&mut history.decisions);
            } else {
                history.constants = names.cloned().collect();
                history.decisions.clear();
            }
            &mut history.decisions
        });
        Self { previous, next }
    }

    pub(super) fn accepts(
        &mut self,
        image: &mut Object,
        test: Comparison<&Body>,
        original: &Body,
        candidate: &Body,
    ) -> bool {
        let evaluate = || match test {
            Comparison::Frame => encode::reduces_frame(image, original, candidate),
            Comparison::Projection | Comparison::Slice => {
                encode::cheaper_projection(image, original, candidate)
            }
            Comparison::Call(callee) => encode::cheaper_call(image, original, callee, candidate),
        };
        self.compare(test, original, candidate, evaluate)
    }

    fn compare(
        &mut self,
        test: Comparison<&Body>,
        original: &Body,
        candidate: &Body,
        evaluate: impl FnOnce() -> bool,
    ) -> bool {
        let Some(next) = &mut self.next else {
            return evaluate();
        };
        let (kind, callee) = match test {
            Comparison::Frame => (Comparison::Frame, None),
            Comparison::Projection => (Comparison::Projection, None),
            Comparison::Slice => (Comparison::Slice, None),
            Comparison::Call(b) => (Comparison::Call(b.name.clone()), Some(b)),
        };
        let key = (original.name.clone(), kind);
        let trial = self
            .previous
            .remove(&key)
            .filter(|t| {
                &t.original == original && &t.candidate == candidate && t.callee.as_ref() == callee
            })
            .unwrap_or_else(|| Trial {
                original: original.clone(),
                candidate: candidate.clone(),
                callee: callee.cloned(),
                accepted: evaluate(),
            });
        let accepted = trial.accepted;
        next.insert(key, trial);
        accepted
    }
}

#[cfg(test)]
mod tests {
    use super::{Body, Comparison, Comparison::*, History, Object, Trials};
    use crate::object::Symbol;

    #[test]
    fn a_decision_needs_the_same_comparison_and_all_its_inputs() {
        let mut history = History::default();
        let mut image = Object::default();
        let mut caller = Body::new("caller", false);
        let mut helper = Body::new("helper", false);
        let mut proposed = caller.clone();
        let mut run =
            |image: &Object, test: Comparison<&Body>, caller: &Body, proposal: &Body, expected| {
                let mut evaluated = false;
                let mut trials = Trials::new(image, Some(&mut history));
                let result = trials.compare(test, caller, proposal, || {
                    evaluated = true;
                    expected
                });
                assert_eq!(result, expected);
                evaluated
            };
        assert!(run(&image, Call(&helper), &caller, &proposed, true));
        assert!(!run(&image, Call(&helper), &caller, &proposed, true));
        caller.frame += 8;
        assert!(run(&image, Call(&helper), &caller, &proposed, false));
        assert!(!run(&image, Call(&helper), &caller, &proposed, false));
        proposed.argument();
        assert!(run(&image, Call(&helper), &caller, &proposed, true));
        helper.input_bits[0] = 32;
        assert!(run(&image, Call(&helper), &caller, &proposed, false));
        assert!(run(&image, Frame, &caller, &proposed, true));
        assert!(run(&image, Projection, &caller, &proposed, false));
        assert!(run(&image, Slice, &caller, &proposed, true));
        image.constants.push(Symbol {
            name: "literal".into(),
            offset: 0,
            size: 1,
            public: false,
        });
        assert!(run(&image, Slice, &caller, &proposed, false));
        assert_eq!(history.decisions.len(), 1);
        Trials::new(&image, Some(&mut history));
        assert!(history.decisions.is_empty());
    }
}
