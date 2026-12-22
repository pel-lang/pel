use super::*;

impl Builder<'_> {
    pub(super) fn pattern(
        &mut self,
        s: &State,
        name: &str,
        offset: &Expr,
        bytes: &[u8],
        mode: Mode,
    ) -> Result<Id, String> {
        let (region, version) = self.region(s, name, mode)?;
        let start = self.expr(s, offset, mode)?;
        self.number(start)?;
        let length = self.term(Value::Argument(region.length()));
        let mut tests = if bytes.is_empty() {
            vec![Test(start, Cmp::Le, length)]
        } else if let Value::Num(at) = self.values[start.0] {
            let Some(end) = at.checked_add(bytes.len() as u64) else {
                return Ok(self.term(Value::Variant(Width::Bool, 0)));
            };
            let end = self.term(Value::Num(end));
            vec![Test(end, Cmp::Le, length)]
        } else {
            let count = self.term(Value::Num(bytes.len() as u64));
            let remaining = self.term(Value::Minus(length, count));
            vec![
                Test(count, Cmp::Le, length),
                Test(start, Cmp::Le, remaining),
            ]
        };
        if !bytes.is_empty() {
            let mut guarded = s.clone();
            guarded.path.extend_from_slice(&tests);
            let count = self.term(Value::Num(bytes.len() as u64));
            let end = self.shift(start, count);
            self.need(&guarded, Reason::Access, Test(end, Cmp::Le, length))?;
        }
        for (at, &byte) in bytes.iter().enumerate() {
            let index = if let Value::Num(n) = self.values[start.0] {
                self.term(Value::Num(n + at as u64))
            } else {
                let delta = self.term(Value::Num(at as u64));
                self.shift(start, delta)
            };
            let found = self.term(Value::Read(version, region, index, Size::Byte));
            let wanted = self.term(Value::Num(u64::from(byte)));
            tests.push(Test(found, Cmp::Eq, wanted));
        }
        let mut value = self.term(Value::Variant(Width::Bool, 1));
        for t in tests.into_iter().rev() {
            value = self.term(Value::And(t, value));
        }
        Ok(value)
    }

    pub(super) fn facts(&self, test: Test) -> impl Iterator<Item = Test> + '_ {
        let mut single = Some(test);
        let mut cursor = match self.match_flag(test) {
            Some((id, true)) => Some(id),
            _ => None,
        };
        std::iter::from_fn(move || {
            let Some(id) = cursor else {
                return single.take();
            };
            let Value::And(t, next) = self.values[id.0] else {
                return None;
            };
            cursor = Some(next);
            Some(t)
        })
    }

    pub(super) fn assume(&self, state: &mut State, test: Test) {
        let before = state.path.len();
        state.path.extend(self.facts(test));
        if let Some(range) = state.range.as_mut() {
            range.guards += state.path.len() - before;
        }
    }

    pub(super) fn match_flag(&self, test: Test) -> Option<(Id, bool)> {
        for (left, right) in [(test.0, test.2), (test.2, test.0)] {
            if let (Value::And(..), Value::Variant(Width::Bool, tag)) =
                (self.values[left.0], self.values[right.0])
            {
                return Some((left, test.1.test(1, tag)));
            }
        }
        None
    }
}
