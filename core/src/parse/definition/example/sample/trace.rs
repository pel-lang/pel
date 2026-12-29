use super::super::super::{
    path::{Failure, Iteration},
    recurrence, Arithmetic, Binary, Call, Graph, Input, Path, Slice, Test, Value, Word,
};
use super::super::{Argument, Frame, Issue, LIMIT, UNKNOWN};
use super::search::{Priority, Source, Trace};
use std::collections::BTreeMap;

type Origins = BTreeMap<Word, usize>;

impl Trace<'_> {
    pub fn slot(&self, frame: &Frame, slice: &Slice) -> Result<usize, Issue> {
        let data = *frame.slices.get(slice).ok_or(UNKNOWN)?;
        self.values
            .iter()
            .position(|v| matches!(v,Argument::Slice(c) if std::ptr::eq(c,data)))
            .ok_or(UNKNOWN)
    }

    fn origin(&mut self, frame: &Frame, origins: &Origins, word: &Word) -> Result<usize, Issue> {
        if let Some(id) = origins.get(word) {
            return Ok(*id);
        }
        let from = match word {
            Word::Length(s) => Source::Length(self.slot(frame, s)?),
            _ => Source::Fixed,
        };
        Ok(self.node(frame.number(word)?, from))
    }

    fn bind(&mut self, frame: &Frame, origins: &Origins, value: &Value) -> Result<Source, Issue> {
        let source = match value {
            Value::Predicate(x, cmp, y) => Source::Predicate(
                self.origin(frame, origins, x)?,
                *cmp,
                self.origin(frame, origins, y)?,
            ),
            Value::Math(Binary(x, op, y)) => Source::Math(
                self.origin(frame, origins, x)?,
                *op,
                self.origin(frame, origins, y)?,
            ),
            Value::Read(s, index, width) => {
                Source::Cell(self.slot(frame, s)?, frame.number(index)?, *width)
            }
            Value::Initial(_) | Value::Contract(_) => Source::Fixed,
            Value::Select(width, args) => {
                let [at, index, value, prior] = args.as_ref();
                let d = frame.number(at)?.checked_sub(frame.number(index)?);
                let offset = match (width, d) {
                    (None, Some(0)) => {
                        let id = self.origin(frame, origins, value)?;
                        return Ok(self.nodes[id].source);
                    }
                    (Some(size), Some(i)) if i < size.bytes() => i,
                    _ => {
                        let id = self.origin(frame, origins, prior)?;
                        return Ok(self.nodes[id].source);
                    }
                };
                let id = self.origin(frame, origins, value)?;
                let shift = self.node(8 * offset, Source::Fixed);
                let high = self.node(
                    frame.number(value)? >> (8 * offset),
                    Source::Math(id, Arithmetic::Shr, shift),
                );
                let mask = self.node(255u64, Source::Fixed);
                Source::Math(high, Arithmetic::And, mask)
            }
        };
        Ok(source)
    }

    fn decision(
        &mut self,
        frame: &Frame,
        origins: &Origins,
        test: &Test,
        yes: &Path,
        no: &Path,
    ) -> Result<bool, Issue> {
        let holds = frame.decide(test, no)?;
        let (Test::Compare(x, _, y) | Test::Sum(x, y) | Test::Product(x, y)) = test else {
            return Ok(holds);
        };
        let a = self.origin(frame, origins, x)?;
        let b = self.origin(frame, origins, y)?;
        match test {
            Test::Contract(_) => (),
            Test::Compare(_, cmp, _) => {
                let opposite = if holds { no } else { yes };
                let goal = if matches!(opposite, Path::Fail(Failure::Check(_))) {
                    if matches!(x, Word::Length(_)) || matches!(y, Word::Length(_)) {
                        Priority::Access
                    } else {
                        Priority::Check
                    }
                } else if self.path <= u64::MAX / 2 {
                    let alt = self.path * 2 + u64::from(!holds);
                    self.path = self.path * 2 + u64::from(holds);
                    self.search.visited.insert(self.path);
                    if self.search.visited.contains(&alt) {
                        return Ok(holds);
                    }
                    Priority::Branch(alt)
                } else {
                    Priority::Check
                };
                self.satisfy(a, if holds { cmp.invert() } else { *cmp }, b, goal, 0)
            }
            Test::Sum(..) | Test::Product(..) => {
                let max = u128::from(u64::MAX);
                let zero = u128::from(matches!(test, Test::Product(..)));
                let both_small = self.nodes[a].value <= zero && self.nodes[b].value <= zero;
                for (id, other) in [(b, a), (a, b)] {
                    let other = self.nodes[other].value;

                    let fit = if matches!(test, Test::Sum(..)) {
                        max.checked_sub(other)
                    } else {
                        max.checked_div(other)
                    };
                    if let Some(n) = fit.filter(|&m| m < max) {
                        self.wish(id, n + 1, Priority::Check, 0);
                    } else if both_small {
                        self.wish(id, max, Priority::Check, 0);
                    }
                }
            }
        }
        Ok(holds)
    }

    fn enter(
        &mut self,
        frame: &Frame,
        origins: &Origins,
        graph: &Graph,
        Call(id, args): &Call,
    ) -> Result<Origins, Issue> {
        let (formal, _, _) = graph.parts.get(*id).ok_or(UNKNOWN)?;
        let mut next = Origins::new();
        for (param, arg) in formal.iter().zip(args) {
            if let (Input::Scalar(to), Input::Scalar(from)) = (param, arg) {
                next.insert(to.clone(), self.origin(frame, origins, from)?);
            }
        }
        Ok(next)
    }

    fn walk<'g>(
        &mut self,
        mut frame: Frame,
        mut origins: Origins,
        graph: &'g Graph,
        mut path: &'g Path,
        depth: usize,
    ) -> Result<Vec<usize>, Issue> {
        if depth > 64 {
            return Err(LIMIT);
        }
        loop {
            self.fuel = self.fuel.checked_sub(1).ok_or(LIMIT)?;
            match path {
                Path::Done(Some(answer)) => {
                    return answer
                        .values
                        .iter()
                        .map(|w| self.origin(&frame, &origins, w))
                        .collect();
                }
                Path::Done(None) | Path::Fail(_) => return Err(UNKNOWN),
                Path::If(test, yes, no, _) => {
                    path = if self.decision(&frame, &origins, test, yes, no)? {
                        yes
                    } else {
                        no
                    };
                }
                Path::Bind(id, value, rest) => {
                    let n = frame.value(value)?;
                    let source = self.bind(&frame, &origins, value)?;
                    origins.insert(value.local(*id), self.node(n, source));
                    frame.words.insert(value.local(*id), n);
                    path = rest;
                }
                Path::Tail(call) => {
                    origins = self.enter(&frame, &origins, graph, call)?;
                    (path, frame) = frame.call(graph, call)?;
                }
                Path::Invoke(id, call, rest, kind) => {
                    let (body, next) = frame.call(graph, call)?;
                    let args = self.enter(&frame, &origins, graph, call)?;
                    let result = self.walk(next, args, graph, body, depth + 1)?;
                    if result.len() != kind.0.len() {
                        return Err(UNKNOWN);
                    }
                    for (slot, node) in kind.locals(*id).zip(result) {
                        frame
                            .words
                            .insert(slot.clone(), self.nodes[node].value as u64);
                        origins.insert(slot, node);
                    }
                    path = rest;
                }
            }
        }
    }

    pub fn body(&mut self, frame: Frame) -> Result<(), Issue> {
        let model = self.model;
        let mut origins = Origins::new();
        for (i, param) in model.params.iter().enumerate() {
            if let Input::Scalar(w) = param {
                origins.insert(w.clone(), self.node(frame.number(w)?, Source::Word(i)));
            }
        }
        if let Some(Iteration::Fold { initial, end }) = &model.graph.iteration {
            let mut state = self.origin(&frame, &origins, initial)?;
            let count = frame.number(end)?;
            if count == 0 {
                let zero = self.node(0u64, Source::Fixed);
                let limit = self.origin(&frame, &origins, end)?;
                self.satisfy(zero, crate::model::Cmp::Lt, limit, Priority::Check, 0);
            }
            for index in 0..count {
                let mut turn = frame.clone();
                turn.query = index;
                turn.words.insert(
                    recurrence::state(),
                    u64::try_from(self.nodes[state].value).map_err(|_| UNKNOWN)?,
                );
                let mut inputs = origins.clone();
                inputs.insert(recurrence::state(), state);
                let result = self.walk(turn, inputs, &model.graph, &model.body, 0)?;
                let [id] = result.as_slice() else {
                    return Err(UNKNOWN);
                };
                state = *id;
            }
        } else if let Some(Iteration::First(low, high)) = &model.graph.iteration {
            let start = frame.number(low)?;
            let end = frame.number(high)?;
            if start >= end {
                let a = self.origin(&frame, &origins, low)?;
                let b = self.origin(&frame, &origins, high)?;
                self.satisfy(a, crate::model::Cmp::Lt, b, Priority::Check, 0);
            }
            for index in start..end {
                let mut turn = frame.clone();
                turn.query = index;
                let result = self.walk(turn, origins.clone(), &model.graph, &model.body, 0)?;
                let [id] = result.as_slice() else {
                    return Err(UNKNOWN);
                };
                if self.nodes[*id].value != 0 {
                    break;
                }
            }
        } else {
            self.walk(frame, origins, &model.graph, &model.body, 0)?;
        }
        Ok(())
    }
}
