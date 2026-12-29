use super::*;

pub(super) struct Pending<'a> {
    site: &'a Line,
    state: State,
    rest: Vec<Task<'a>>,
    name: &'a str,
    first: Option<Id>,
    length: usize,
    body: &'a [Line],
}

pub(super) struct Bindings {
    cursor: String,
    rest: Vec<String>,
    implicit: bool,
}

pub(super) struct Edge {
    next: Vec<Id>,
    line: usize,
    path: Vec<Test>,
}

#[derive(Default)]
struct Difference {
    offset: i128,
    terms: BTreeMap<Id, i128>,
}

impl Difference {
    fn expand(&mut self, values: &[Value], x: Id, sign: i128, budget: &mut usize) -> Option<()> {
        *budget = budget.checked_sub(1)?;
        match values[x.0] {
            Value::Plus(l, r) | Value::Minus(l, r) => {
                self.expand(values, l, sign, budget)?;
                self.expand(
                    values,
                    r,
                    if matches!(values[x.0], Value::Plus(..)) {
                        sign
                    } else {
                        -sign
                    },
                    budget,
                )?;
            }
            Value::Num(n) => self.offset += i128::from(n) * sign,
            _ => *self.terms.entry(x).or_default() += sign,
        }
        Some(())
    }
    fn inequality(values: &[Value], Test(lhs, op, rhs): Test) -> Option<Self> {
        let mut out = Self::default();
        let mut budget = 128;
        let sign = match op {
            Cmp::Le | Cmp::Lt | Cmp::Eq => 1,
            Cmp::Ge | Cmp::Gt => -1,
            Cmp::Ne => return None,
        };
        out.offset = i128::from(matches!(op, Cmp::Lt | Cmp::Gt));
        out.expand(values, lhs, sign, &mut budget)?;
        out.expand(values, rhs, -sign, &mut budget)?;
        out.terms.retain(|_, v| *v != 0);
        Some(out)
    }
}

fn implied(
    values: &[Value],
    function: &Function,
    goal: Test,
    facts: impl Iterator<Item = Test>,
) -> bool {
    if let (Test(id, Cmp::Lt, _), Value::Num(bound)) = (goal, values[goal.2 .0]) {
        let fits = match values[id.0] {
            Value::Num(n) | Value::Variant(_, n) => n < bound,
            Value::Read(_, _, _, size) => size.limit() <= u128::from(bound),
            Value::Argument(k) => match function.signature.scalar(k).unwrap_or(Width::Word) {
                Width::Byte => 1 << 8 <= bound,
                Width::Half => 1 << 16 <= bound,
                Width::Long => 1 << 32 <= bound,
                Width::Bool => 2 <= bound,
                Width::Enum(n) => function.enums[n].variants.len() as u64 <= bound,
                Width::Word | Width::Vector(_) | Width::Signed(_) => false,
            },
            _ => false,
        };
        if fits {
            return true;
        }
    }
    let Some(wanted) = Difference::inequality(values, goal) else {
        return false;
    };
    if wanted.offset <= 0 && wanted.terms.values().all(|x| *x <= 0) {
        return true;
    }
    let mut parts = BTreeMap::new();
    for fact in facts {
        let Some(diff) = Difference::inequality(values, fact) else {
            continue;
        };
        if diff.terms == wanted.terms && diff.offset >= wanted.offset {
            return true;
        }
        let mut rest = wanted.terms.clone();
        for (&id, d) in &diff.terms {
            *rest.entry(id).or_default() -= d;
        }
        rest.retain(|_, d| *d != 0);
        if parts
            .get(&rest)
            .is_some_and(|v: &i128| v + diff.offset >= wanted.offset)
        {
            return true;
        }
        let v = parts.entry(diff.terms).or_insert(diff.offset);
        *v = (*v).max(diff.offset);
    }
    false
}

fn replace(values: &[Value], Test(a, p, b): Test, vars: &[Id]) -> Test {
    let value = |x: Id| match values[x.0] {
        Value::Index => vars[0],
        Value::Carried(k, _) => vars[1 + k],
        _ => x,
    };
    Test(value(a), p, value(b))
}

impl<'a> Builder<'a> {
    pub(super) fn again(&mut self, s: &State) -> Result<Outcome, String> {
        let Some(vars) = s.loop_vars.as_ref() else {
            return Err("continue outside a traversal".into());
        };
        let current = self.term(Value::Index);
        let next = if vars.implicit {
            let one = self.term(Value::Num(1));
            self.term(Value::Plus(current, one))
        } else {
            let Binding::Mutable(x) = s.names[&vars.cursor] else {
                return Err("missing mutable cursor".into());
            };
            x
        };
        self.need(s, Reason::Progress, Test(current, Cmp::Lt, next))?;
        let mut slots = vec![next];
        for name in &vars.rest {
            let Binding::Mutable(x) = s.names[name] else {
                return Err("missing loop variable".into());
            };
            slots.push(x);
        }
        self.edges.push(Edge {
            line: self.line,
            next: slots.clone(),
            path: s.path.clone(),
        });
        Ok(Outcome::Next(slots, s.version))
    }

    pub(super) fn enter(
        &mut self,
        s: State,
        rest: Vec<Task<'a>>,
        site: &'a Line,
    ) -> Result<Outcome, String> {
        let (name, first, length, body) = match &site.1 {
            Stmt::For(n, lo, hi, body) => {
                let start = self.expr(&s, lo, Mode::Runtime)?;
                let end = self.expr(&s, hi, Mode::Runtime)?;
                self.number(start)?;
                let Value::Argument(length) = self.values[end.0] else {
                    return Err("the traversal must end at a range length".into());
                };
                if !self
                    .function
                    .signature
                    .buffers
                    .iter()
                    .any(|b| b.region.length() == length)
                {
                    return Err("the traversal must end at a range length".into());
                }
                (n.as_str(), Some(start), length, body)
            }
            Stmt::While(crate::parse::Pace::Test(c), body) => {
                let (Expr::Name(n), Cmp::Lt, Expr::Length(region)) = (&c.0, c.1, &c.2) else {
                    return Err(
                        "a loop condition needs a part such as 'i < n' that shows its progress"
                            .into(),
                    );
                };
                let (range, _) = self.region(&s, region, Mode::Runtime)?;
                (n.as_str(), None, range.length(), body)
            }
            _ => return Err("expected a traversal".into()),
        };
        if s.phase != Phase::Entry || s.version != Version::Entry {
            return Err("a traversal needs a single header before the first write".into());
        }
        if let Some(prior) = &mut self.pending {
            if !std::ptr::eq(site, prior.site) {
                return Err("expected a single traversal".into());
            }
            if prior.state.names != s.names
                || prior.state.mutables != s.mutables
                || prior.first != first
            {
                return Err("loop inputs differ between entry paths".into());
            }
            prior.state.path.retain(|t| s.path.contains(t));
        } else {
            self.pending = Some(Pending {
                site,
                state: s,
                rest,
                name,
                first,
                length,
                body,
            });
        }
        Ok(Outcome::Enter)
    }

    pub(super) fn traverse(&mut self, entry: Outcome) -> Result<Outcome, String> {
        let Some(Pending {
            site,
            state: mut s,
            rest,
            name,
            first,
            length: length_slot,
            body,
        }) = self.pending.take()
        else {
            return Ok(entry);
        };
        self.line = site.0;
        let assumptions = s.path.clone();
        let at = self.line;
        let implicit = first.is_some();
        let start = match first {
            Some(x) => x,
            None => {
                let Some(&Binding::Mutable(x)) = s.names.get(name) else {
                    return Err("the cursor must be a mutable scalar".into());
                };
                self.number(x)?;
                x
            }
        };
        let mut initial = vec![start];
        let index = self.term(Value::Index);
        self.titles.insert(index.0, name.into());
        let length = self.term(Value::Argument(length_slot));
        let mut candidates = Vec::new();
        let max = self.term(Value::Num(u64::MAX));
        let mut representable = vec![Test(index, Cmp::Le, max)];
        for buf in &self.function.signature.buffers {
            let end = self.term(Value::Argument(buf.region.length()));
            candidates.push(Test(index, Cmp::Le, end));
        }
        let mut names = Vec::new();
        let mut state = s.clone();
        if self.function.signature.has_writes() {
            state.version = Version::Loop;
        }
        for n in &s.mutables {
            if !implicit && n == name {
                continue;
            }
            let Binding::Mutable(id) = s.names[n] else {
                return Err("missing carried value".into());
            };
            let tag = self.tag(id);
            let local = self.term(Value::Carried(names.len(), tag));
            self.titles.insert(local.0, n.clone());
            representable.push(Test(local, Cmp::Le, max));
            if tag.is_none() {
                candidates.extend([Test(local, Cmp::Le, index), Test(local, Cmp::Le, length)]);
            }
            let bound = match tag {
                Some(Width::Enum(i)) => self.function.enums[i].variants.len() as u64,
                Some(Width::Bool) => 2,
                _ => 256,
            };
            let limit = self.term(Value::Num(bound));
            candidates.push(Test(local, Cmp::Lt, limit));
            initial.push(id);
            names.push(n.clone());
            state.names.insert(n.clone(), Binding::Mutable(local));
        }
        if implicit {
            self.bind(&mut state, name, Binding::Scalar(index))?;
        } else {
            state.names.insert(name.into(), Binding::Mutable(index));
        }
        let mut done = state.clone();
        if implicit {
            done.names.remove(name);
        }
        state.loop_vars = Some(Rc::new(Bindings {
            cursor: name.into(),
            rest: names,
            implicit,
        }));
        state.phase = Phase::Step;
        state
            .path
            .extend([Test(start, Cmp::Le, index), Test(index, Cmp::Lt, length)]);
        let base = self.checks.len();
        let exit = Rc::new((done.names.clone(), rest.clone()));
        let mut tasks = vec![Task::BackEdge(exit)];
        tasks.extend(body.iter().rev().map(Task::Statement));
        let step = self.block(state, tasks)?;
        candidates.retain(|&t| {
            implied(
                &self.values,
                self.function,
                replace(&self.values, t, &initial),
                s.path.iter().copied(),
            )
        });
        loop {
            let before = candidates.clone();
            candidates.retain(|&t| {
                self.edges.iter().all(|edge| {
                    implied(
                        &self.values,
                        self.function,
                        replace(&self.values, t, &edge.next),
                        edge.path.iter().chain(&before).flat_map(|&t| self.facts(t)),
                    )
                })
            });
            if candidates.len() == before.len() {
                break;
            }
        }
        for width in representable {
            if !candidates.iter().any(|&Test(x, _, limit)| {
                x == width.0 && matches!(self.values[limit.0], Value::Argument(_) | Value::Num(_))
            }) {
                candidates.push(width);
            }
        }
        for c in &mut self.checks[base..] {
            c.assumptions.splice(0..0, candidates.iter().copied());
        }
        self.line = at;
        for &t in &candidates {
            self.need(&s, Reason::Invariant, replace(&self.values, t, &initial))?;
        }
        s.phase = Phase::Step;
        let unit_step = !self.edges.is_empty()
            && self.edges.iter().all(|edge| {
                matches!(self.values[edge.next[0].0], Value::Plus(i, step)
                if i == index && self.values[step.0] == Value::Num(1))
            });
        for mut edge in std::mem::take(&mut self.edges) {
            self.line = edge.line;
            edge.path.extend_from_slice(&candidates);
            s.path = edge.path;
            for &t in &candidates {
                self.need(&s, Reason::Invariant, replace(&self.values, t, &edge.next))?;
            }
        }
        done.phase = Phase::Finish;
        done.path
            .extend([Test(start, Cmp::Le, index), Test(length, Cmp::Le, index)]);
        done.path.extend_from_slice(&candidates);
        let finish = self.block(done, rest)?;
        let header = Header {
            length: length_slot,
            initial,
            bounds: candidates,
            assumptions,
            unit_step,
        };
        Ok(Outcome::Traverse {
            entry: Box::new(entry),
            header,
            step: Box::new(step),
            finish: Box::new(finish),
        })
    }
}
