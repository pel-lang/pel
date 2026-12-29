use crate::model::{Cmp, Id, Model, Outcome, Test, Value, Width};

pub(super) struct Facts<'a> {
    model: &'a Model,
    path: Vec<Test>,
}

impl<'m> Facts<'m> {
    pub(super) fn entry(model: &'m Model) -> Self {
        Self {
            model,
            path: model.requires.clone(),
        }
    }

    pub(super) fn bounds(&self, x: Id) -> (u64, u64) {
        let (mut lo, mut hi) = match self.model.value(x) {
            Value::Num(n) | Value::Variant(_, n) => (n, n),
            Value::Argument(k) if self.model.signature.scalar(k) == Some(Width::Bool) => (0, 1),
            Value::Argument(k) if self.model.signature.scalar(k) == Some(Width::Byte) => (0, 255),
            _ => (0, u64::MAX),
        };
        for &Test(a, op, b) in &self.path {
            let (other, order) = if a == x {
                (b, op)
            } else if b == x {
                (a, op.reverse())
            } else {
                continue;
            };
            if let Value::Num(n) | Value::Variant(_, n) = self.model.value(other) {
                match order {
                    Cmp::Lt => hi = hi.min(n.saturating_sub(1)),
                    Cmp::Le => hi = hi.min(n),
                    Cmp::Gt => lo = lo.max(n.saturating_add(1)),
                    Cmp::Ge => lo = lo.max(n),
                    Cmp::Eq => {
                        lo = lo.max(n);
                        hi = hi.min(n);
                    }
                    Cmp::Ne => {}
                }
            }
        }
        (lo, hi)
    }
    fn decide(&self, Test(a, op, b): Test) -> Option<bool> {
        let (la, ha) = self.bounds(a);
        let (lb, hb) = self.bounds(b);
        let mut known = None;
        for (x, y, overlap) in [
            (0, 1, la < hb),
            (1, 1, la <= hb && lb <= ha),
            (1, 0, lb < ha),
        ] {
            if !overlap || (a == b && x != y) {
                continue;
            }
            if self.path.iter().any(|&Test(i, c, j)| {
                (i == a && j == b && !c.test(x, y)) || (i == b && j == a && !c.test(y, x))
            }) {
                continue;
            }
            let value = op.test(x, y);
            if known.is_some_and(|prior| prior != value) {
                return None;
            }
            known = Some(value);
        }
        known
    }
    fn assuming(&mut self, t: Test, e: &Outcome) -> Box<Outcome> {
        self.path.push(t);
        let result = Box::new(self.fold(e));
        self.path.pop();
        result
    }
    fn fold(&mut self, e: &Outcome) -> Outcome {
        match e {
            Outcome::Enter => Outcome::Enter,
            Outcome::Next(items, v) => Outcome::Next(items.clone(), *v),
            Outcome::Tail(args) => Outcome::Tail(args.clone()),
            Outcome::Resume(args, x) => Outcome::Resume(args.clone(), Box::new(self.fold(x))),
            Outcome::Return(x, v) => Outcome::Return(*x, *v),
            Outcome::Case(t, a, b) => {
                if let Some(yes) = self.decide(*t) {
                    return self.fold(if yes { a } else { b });
                }
                Outcome::Case(*t, self.assuming(*t, a), self.assuming(t.invert(), b))
            }
            Outcome::Traverse {
                entry,
                header,
                step,
                finish,
            } => {
                let prefix = Box::new(self.fold(entry));
                let original = self.path.len();
                self.path.extend_from_slice(&header.assumptions);
                self.path.extend_from_slice(&header.bounds);
                let body = Box::new(self.fold(step));
                let tail = Box::new(self.fold(finish));
                self.path.truncate(original);
                Outcome::Traverse {
                    entry: prefix,
                    header: header.clone(),
                    step: body,
                    finish: tail,
                }
            }
        }
    }
}

pub(super) fn simplify(m: &Model) -> Outcome {
    Facts::entry(m).fold(&m.effect)
}
