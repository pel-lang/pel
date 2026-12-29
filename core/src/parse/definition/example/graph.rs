use super::super::{path::Failure, Binary, Call, Graph, Input, Path, Slice, Test, Value, Word};
use super::super::{path::Iteration, recurrence};
use super::input::Cells;
use super::{Argument, Generated, Issue, LIMIT, UNKNOWN};
use std::collections::BTreeMap;

#[derive(Clone, Default)]
pub(super) struct Frame<'a> {
    pub(super) words: BTreeMap<Word, u64>,
    pub(super) slices: BTreeMap<Slice, &'a Cells>,
    pub(super) query: u64,
}

impl<'a> Frame<'a> {
    pub(super) fn start(params: &[Input], values: &'a [Argument]) -> Result<Self, Issue> {
        let mut frame = Self::default();
        for (param, value) in params.iter().zip(values) {
            match (param, value) {
                (Input::Scalar(word), Argument::Word(value)) => {
                    frame.words.insert(word.clone(), *value);
                }
                (Input::Scalar(word), Argument::Bool(value)) => {
                    frame.words.insert(word.clone(), u64::from(*value));
                }
                (Input::Slice(slice), Argument::Slice(data)) => {
                    frame.slices.insert(slice.clone(), data);
                }
                _ => return Err(UNKNOWN),
            }
        }
        Ok(frame)
    }

    pub(super) fn number(&self, word: &Word) -> Result<u64, Issue> {
        match word {
            Word::Number(n) => Ok(*n),
            Word::Truth(b) => Ok(u64::from(*b)),
            Word::Length(slice) => Ok(self.slices.get(slice).ok_or(UNKNOWN)?.len),
            Word::Query => Ok(self.query),
            _ => self.words.get(word).copied().ok_or(UNKNOWN),
        }
    }

    pub(super) fn call<'g>(
        &self,
        graph: &'g Graph,
        Call(id, actual): &Call,
    ) -> Result<(&'g Path, Self), Issue> {
        let (formal, body, _) = graph.parts.get(*id).ok_or(UNKNOWN)?;
        if formal.len() != actual.len() {
            return Err(UNKNOWN);
        }
        let mut next = Self {
            query: self.query,
            ..Self::default()
        };
        for (param, argument) in formal.iter().zip(actual) {
            match (param, argument) {
                (Input::Scalar(a), Input::Scalar(b)) => {
                    next.words.insert(a.clone(), self.number(b)?);
                }
                (Input::Slice(a), Input::Slice(b)) => {
                    next.slices
                        .insert(a.clone(), self.slices.get(b).ok_or(UNKNOWN)?);
                }
                _ => return Err(UNKNOWN),
            }
        }
        Ok((body, next))
    }

    pub(super) fn value(&self, value: &Value) -> Result<u64, Issue> {
        match value {
            Value::Contract(formula) => formula
                .evaluate(|word| self.number(word).ok())
                .ok_or(UNKNOWN),
            Value::Predicate(a, cmp, b) => {
                Ok(u64::from(cmp.test(self.number(a)?, self.number(b)?)))
            }
            Value::Math(Binary(a, op, b)) => {
                op.apply(self.number(a)?, self.number(b)?).ok_or(UNKNOWN)
            }
            Value::Read(s, index, wide) => self
                .slices
                .get(s)
                .ok_or(UNKNOWN)?
                .read(self.number(index)?, *wide)
                .ok_or(UNKNOWN),
            Value::Initial(s) => Ok(self
                .slices
                .get(s)
                .ok_or(UNKNOWN)?
                .get(self.query)
                .unwrap_or(0)),
            Value::Select(size, args) => {
                let [at, index, value, prior] = args.as_ref();
                let distance = self.number(at)?.checked_sub(self.number(index)?);
                match (size, distance) {
                    (None, Some(0)) => self.number(value),
                    (Some(width), Some(offset)) if offset < width.bytes() => {
                        Ok((self.number(value)? >> (8 * offset)) & 255)
                    }
                    _ => self.number(prior),
                }
            }
        }
    }

    pub(super) fn decide(&self, test: &Test, no: &Path) -> Result<bool, Issue> {
        use Word::Number;
        let holds = match test {
            Test::Contract(formula) => {
                formula.evaluate(|w| self.number(w).ok()).ok_or(UNKNOWN)? != 0
            }
            Test::Compare(a, cmp, b) => cmp.test(self.number(a)?, self.number(b)?),
            Test::Sum(a, b) => self.number(a)?.checked_add(self.number(b)?).is_some(),
            Test::Product(a, b) => self.number(a)?.checked_mul(self.number(b)?).is_some(),
        };
        if !holds {
            if let Path::Fail(Failure::Check(line)) = no {
                let check = match test {
                    Test::Compare(a, cmp, b) => {
                        Test::Compare(Number(self.number(a)?), *cmp, Number(self.number(b)?))
                            .to_string()
                    }
                    Test::Sum(a, b) => {
                        format!("{} + {} <= {}", self.number(a)?, self.number(b)?, u64::MAX)
                    }
                    Test::Product(a, b) => {
                        format!("{} * {} <= {}", self.number(a)?, self.number(b)?, u64::MAX)
                    }
                    Test::Contract(..) => return Err(UNKNOWN),
                };
                return Err(Issue::Undefined(*line, format!("required {check}")));
            }
        }
        Ok(holds)
    }

    fn evaluate<'g>(
        mut self,
        graph: &'g Graph,
        mut path: &'g Path,
        fuel: &mut usize,
        depth: usize,
    ) -> Result<(Vec<u64>, Vec<u64>), Issue> {
        if depth > 64 {
            return Err(LIMIT);
        }
        loop {
            *fuel = fuel.checked_sub(1).ok_or(LIMIT)?;
            match path {
                Path::Done(Some(answer)) => {
                    let cells = answer
                        .cells
                        .iter()
                        .map(|w| self.number(w))
                        .collect::<Result<_, _>>()?;
                    let values = answer
                        .values
                        .iter()
                        .map(|w| self.number(w))
                        .collect::<Result<_, _>>()?;
                    return Ok((values, cells));
                }
                Path::Fail(Failure::Constant(line)) => {
                    return Err(Issue::Undefined(*line, "invalid constant operation".into()));
                }
                Path::Fail(Failure::Requires(line)) => {
                    return Err(Issue::Undefined(*line, "helper requires failed".into()));
                }
                Path::Done(None) | Path::Fail(Failure::Check(_)) => return Err(UNKNOWN),
                Path::If(test, yes, no, _) => {
                    if let Test::Contract(formula) = test {
                        *fuel = fuel.checked_sub(formula.steps()).ok_or(LIMIT)?;
                    }
                    path = if self.decide(test, no)? { yes } else { no };
                }
                Path::Bind(id, value, rest) => {
                    if let Value::Contract(formula) = value {
                        *fuel = fuel.checked_sub(formula.steps()).ok_or(LIMIT)?;
                    }
                    self.words.insert(value.local(*id), self.value(value)?);
                    path = rest;
                }
                Path::Tail(call) => (path, self) = self.call(graph, call)?,
                Path::Invoke(id, call, rest, kind) => {
                    let (body, next) = self.call(graph, call)?;
                    let (values, _) = next.evaluate(graph, body, fuel, depth + 1)?;
                    if kind.0.len() != values.len() {
                        return Err(UNKNOWN);
                    }
                    self.words.extend(kind.locals(*id).zip(values));
                    path = rest;
                }
            }
        }
    }

    pub(super) fn run(&self, model: &Generated, fuel: &mut usize) -> Result<String, Issue> {
        if let Some(Iteration::Fold { initial, end }) = &model.graph.iteration {
            let mut value = self.number(initial)?;
            for index in 0..self.number(end)? {
                let mut turn = self.clone();
                turn.query = index;
                turn.words.insert(recurrence::state(), value);
                let (values, _) = turn.evaluate(&model.graph, &model.body, fuel, 0)?;
                let [next] = values.as_slice() else {
                    return Err(UNKNOWN);
                };
                value = *next;
            }
            return Ok(format!("value {value}"));
        }
        if let Some(Iteration::First(low, high)) = &model.graph.iteration {
            let end = self.number(high)?;
            for index in self.number(low)?..end {
                let mut turn = self.clone();
                turn.query = index;
                let (values, _) = turn.evaluate(&model.graph, &model.body, fuel, 0)?;
                match values.as_slice() {
                    [0] => {}
                    [1] => return Ok(format!("value {index}")),
                    _ => return Err(UNKNOWN),
                }
            }
            return Ok(format!("value {end}"));
        }
        let outputs = model
            .params
            .iter()
            .filter_map(|input| match input {
                Input::Slice(s) if s.writable => Some(s),
                _ => None,
            })
            .collect::<Vec<_>>();
        let count = outputs
            .iter()
            .map(|s| self.slices[*s].len)
            .max()
            .unwrap_or(0);
        if count > 4096 {
            return Err(Issue::Inconclusive(
                "more than 4096 cells in a writable slice",
            ));
        }
        let mut result = None;
        let mut edits = vec![];
        let mut changed = 0;
        for index in 0..count.max(1) {
            let mut frame = self.clone();
            frame.query = index;
            let (value, after) = frame.evaluate(&model.graph, &model.body, fuel, 0)?;
            if result.as_ref().is_some_and(|prior| *prior != value) {
                return Err(UNKNOWN);
            }
            result = Some(value);
            for (i, slice) in outputs.iter().enumerate() {
                if let Some(old) = self.slices[*slice].get(index) {
                    let &new = after.get(i).ok_or(UNKNOWN)?;
                    if u128::from(new) >= slice.size.limit() {
                        return Err(UNKNOWN);
                    }
                    if old != new {
                        changed += 1;
                        if edits.len() < 8 {
                            edits.push(format!("{}[{index}]={new}", slice.name));
                        }
                    }
                }
            }
        }
        let values = result.ok_or(UNKNOWN)?;
        if values.len() != model.graph.result.0.len() {
            return Err(UNKNOWN);
        }
        let values = values
            .into_iter()
            .zip(&model.graph.result.0)
            .map(|(value, kind)| match kind {
                super::super::Scalar::Bool => (value != 0).to_string(),
                _ => value.to_string(),
            })
            .collect::<Vec<_>>();
        let mut summary = match values.as_slice() {
            [one] => format!("value {one}"),
            _ => format!("value ({})", values.join(", ")),
        };
        if !outputs.is_empty() {
            if changed > edits.len() {
                edits.push(format!("and {} more", changed - edits.len()));
            }
            if edits.is_empty() {
                edits.push("no changes".into());
            }
            summary += &format!(", {}", edits.join(", "));
        }
        Ok(summary)
    }
}
