use super::{checked_success, derive, operation, relation, Atom, Condition, Form, State};
use crate::contracts::{Node, Term};
use crate::ir::{End, Graph, Op, WORD};
use crate::tree::{Binary, Effects, ResultType, Type};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Operand {
    Input(usize),
    Literal(u64),
}

impl Operand {
    fn read(value: &Form) -> Option<Self> {
        if value.factors.is_empty() {
            let n = u64::try_from(value.constant).ok()?;
            return Some(Self::Literal(n));
        }
        let (&Atom::Input(i), &1) = value.factors.first_key_value()? else {
            return None;
        };
        (value.factors.len() == 1 && value.constant == 0).then_some(Self::Input(i))
    }

    fn form(self) -> Form {
        match self {
            Self::Input(i) => Form::argument(Atom::Input(i)),
            Self::Literal(n) => Form::lit(n.into()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Predicate(pub Binary, pub Value, pub Value);

impl Predicate {
    fn read(c: &Condition) -> Option<Self> {
        use Binary::*;
        match c.0 {
            Lt | Le | Gt | Ge | Eq | Ne => Some(Self(c.0, Value::read(&c.1)?, Value::read(&c.2)?)),
            _ => None,
        }
    }

    fn normalized(c: &Condition) -> Option<Self> {
        let delta = c.1.minus(&c.2)?;
        let mut divisor = delta.constant.checked_abs()?;
        for k in delta.factors.values() {
            let mut next = k.checked_abs()?;
            while next != 0 {
                (divisor, next) = (next, divisor % next);
            }
        }
        if divisor == 0 {
            return None;
        }
        let positive = |value: &Form| {
            let mut side = Form::lit(value.constant.max(0) / divisor);
            for (&atom, &k) in &value.factors {
                if k > 0 {
                    side.factors.insert(atom, k / divisor);
                }
            }
            Value::read(&side)
        };
        Some(Self(c.0, positive(&delta)?, positive(&delta.scale(-1)?)?))
    }

    fn condition(self) -> Option<Condition> {
        Some(Condition(self.0, self.1.form()?, self.2.form()?))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plan {
    Return(Value),
    Select(Predicate, Value, Value),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Value {
    Read(Operand),
    Add(Operand, Operand),
    Sub(Operand, Operand),
}

impl Value {
    fn read(value: &Form) -> Option<Self> {
        use Atom::Input;
        use Operand::{Input as Arg, Literal};
        if let Some(x) = Operand::read(value) {
            return Some(Self::Read(x));
        }
        let terms = value
            .factors
            .iter()
            .map(|(&a, &k)| (a, k))
            .collect::<Vec<_>>();
        let c = value.constant;
        match *terms.as_slice() {
            [(Input(i), 1)] if c > 0 => Some(Self::Add(Arg(i), Literal(c.try_into().ok()?))),
            [(Input(i), 1)] if c < 0 => Some(Self::Sub(
                Arg(i),
                Literal(c.unsigned_abs().try_into().ok()?),
            )),
            [(Input(i), 2)] if c == 0 => Some(Self::Add(Arg(i), Arg(i))),
            [(Input(i), 1), (Input(j), 1)] if c == 0 => Some(Self::Add(Arg(i), Arg(j))),
            [(Input(i), 1), (Input(j), -1)] if c == 0 => Some(Self::Sub(Arg(i), Arg(j))),
            [(Input(i), -1), (Input(j), 1)] if c == 0 => Some(Self::Sub(Arg(j), Arg(i))),
            _ => None,
        }
    }

    fn form(self) -> Option<Form> {
        match self {
            Self::Read(v) => Some(v.form()),
            Self::Add(x, y) => x.form().plus(&y.form()),
            Self::Sub(x, y) => x.form().minus(&y.form()),
        }
    }
}

struct Budget(usize);

impl Budget {
    fn proves(&mut self, known: &[Form], goal: &Form) -> bool {
        if self.0 == 0 {
            return false;
        }
        self.0 -= 1;
        derive(known, goal).is_some()
    }

    fn equal(&mut self, known: &[Form], a: &Form, b: &Form) -> bool {
        a == b
            || (a.minus(b).is_some_and(|f| self.proves(known, &f))
                && b.minus(a).is_some_and(|f| self.proves(known, &f)))
    }
}

struct Path {
    facts: Vec<Form>,
    value: Form,
}

impl Path {
    fn alternatives(&self) -> Vec<Form> {
        let equalities = self
            .facts
            .iter()
            .filter(|f| {
                !f.factors.is_empty()
                    && f.scale(-1)
                        .is_some_and(|other| **f < other && self.facts.contains(&other))
            })
            .take(8)
            .collect::<Vec<_>>();
        if equalities.is_empty() {
            return Vec::new();
        }
        let mut queue = vec![self.value.clone()];
        let mut i = 0;
        while i < queue.len() {
            for equality in &equalities {
                for (atom, &factor) in &equality.factors {
                    let Some(k) = queue[i]
                        .factors
                        .get(atom)
                        .and_then(|v| v.checked_div(factor))
                    else {
                        continue;
                    };
                    if k == 0 {
                        continue;
                    }
                    if let Some(next) = equality.scale(k).and_then(|term| queue[i].minus(&term)) {
                        if !next.factors.contains_key(atom) && !queue.contains(&next) {
                            queue.push(next);
                            if queue.len() == 12 {
                                return queue;
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        queue
    }
}

#[derive(Default)]
struct Search {
    paths: Vec<Path>,
    tests: Vec<Predicate>,
    values: Vec<Value>,
}

impl Search {
    fn suggest(&mut self, value: &Form) {
        if let Some(plan) = Value::read(value) {
            if self.values.len() < 10 && !self.values.contains(&plan) {
                self.values.push(plan);
            }
        }
    }

    fn predicate(&mut self, c: &Condition) {
        for p in [Predicate::normalized(c), Predicate::read(c)]
            .into_iter()
            .flatten()
        {
            if self.tests.len() < 8 && !self.tests.contains(&p) {
                self.tests.push(p);
            }
        }
    }

    fn hint(&mut self, g: &Graph, term: &Term) {
        match &term.node {
            Node::Binary(Binary::And | Binary::Or, a, b) => {
                self.hint(g, a);
                self.hint(g, b);
            }
            Node::Not(t) => self.hint(g, t),
            _ => {
                let Some(cases) = relation::comparisons(g, term) else {
                    return;
                };
                for (_, cond) in cases {
                    self.predicate(&cond);
                    for mut f in cond.facts(true) {
                        match f.factors.remove(&Atom::Result) {
                            Some(-1) => self.suggest(&f),
                            Some(1) => {
                                if let Some(neg) = f.scale(-1) {
                                    self.suggest(&neg);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    fn trace(&mut self, g: &Graph, budget: &mut Budget) -> Option<()> {
        let mut entry = State::default();
        for i in 0..g.sig.inputs.len() {
            entry.places.insert(i, Form::argument(Atom::Input(i)));
        }
        let mut pending = vec![(0, entry, false)];
        let mut visits = 0;
        while let Some((id, mut state, mut body)) = pending.pop() {
            visits += 1;
            if visits > 48 || self.paths.len() >= 8 {
                return None;
            }
            let block = &g.blocks[id];
            let checked = match block.end {
                End::Branch(test, yes, no) => checked_success(block, test).map(|s| (s, yes, no)),
                _ => None,
            };
            let count = block.steps.len() - if checked.is_some() { 3 } else { 0 };
            for (i, step) in block.steps[..count].iter().enumerate() {
                body |= (id, i) == g.body;
                if step.error.is_some() {
                    return None;
                }
                use Binary::*;
                match step.op {
                    Op::Load(p) if state.places.contains_key(&p) => {}
                    Op::Binary(Eq | Ne | Lt | Le | Gt | Ge, a, b)
                        if g.regs[a].ty.number() && g.regs[b].ty.number() => {}
                    Op::Constant(_) | Op::Len(_) | Op::Bind(..) | Op::Not(_) => {}
                    Op::Guard(_) if !body => {}
                    _ => return None,
                }
                state.simple(step);
            }
            body |= (id, count) == g.body;
            if let Some((s, yes, no)) = checked {
                let fail = &g.blocks[no];
                if !fail.steps.is_empty() || !matches!(fail.end, End::Fail(v) if Some(v) == s.error)
                {
                    return None;
                }
                let Op::Binary(op, a, b) = s.op else {
                    return None;
                };
                if g.regs[s.value?].ty != WORD {
                    return None;
                }
                let value = operation(op, &state.get(a), &state.get(b))?;
                for goal in state.checks(g, s)? {
                    if body && !budget.proves(&state.facts, &goal) {
                        return None;
                    }
                    state.bound(goal);
                }
                state.put(s.value?, value);
                pending.push((yes, state, body));
                continue;
            }
            match block.end {
                End::Jump(to) => pending.push((to, state, body)),
                End::Branch(test, yes, no) => {
                    if body {
                        if let Some((c, _)) = state.conditions.get(&test) {
                            self.predicate(c);
                        }
                    }
                    for (target, truth) in [(no, false), (yes, true)] {
                        if let Some((condition, sign)) = state.conditions.get(&test) {
                            let holds = *sign == truth;
                            let facts = condition.facts(holds);
                            if matches!(
                                (condition.0, holds),
                                (Binary::Eq, false) | (Binary::Ne, true)
                            ) && facts.is_empty()
                            {
                                let Condition(_, a, b) = condition;
                                for fact in [a.greater(b)?, b.greater(a)?] {
                                    let mut side = state.clone();
                                    side.bound(fact);
                                    pending.push((target, side, body));
                                }
                                continue;
                            }
                            if facts.iter().any(|fact| {
                                relation::opposite(fact)
                                    .is_some_and(|neg| state.facts.contains(&neg))
                            }) {
                                continue;
                            }
                        }
                        let mut side = state.clone();
                        side.refine(test, truth);
                        pending.push((target, side, body));
                    }
                }
                End::Return(Some(v), None) if body => {
                    let value = state.regs.get(&v)?.clone();
                    self.suggest(&value);
                    self.paths.push(Path {
                        facts: state.facts,
                        value,
                    });
                }
                _ => return None,
            }
        }
        for i in 0..self.paths.len() {
            for alternative in self.paths[i].alternatives() {
                self.suggest(&alternative);
            }
        }
        (!self.paths.is_empty()).then_some(())
    }

    fn arm(&self, condition: &Condition, truth: bool, budget: &mut Budget) -> Option<Value> {
        let extra = condition.facts(truth);
        let mut regions = Vec::new();
        for path in &self.paths {
            let disjoint = extra.iter().any(|goal| {
                relation::opposite(goal).is_some_and(|f| budget.proves(&path.facts, &f))
            });
            let separates = !extra.is_empty()
                && !disjoint
                && path.facts.iter().rev().any(|f| {
                    f.factors.values().any(|k| k.unsigned_abs() > 1)
                        && relation::opposite(f).is_some_and(|opp| budget.proves(&extra, &opp))
                });
            if !disjoint && !separates {
                let mut facts = path.facts.clone();
                facts.extend_from_slice(&extra);
                regions.push((facts, &path.value));
            }
        }
        self.values.iter().find_map(|&value| {
            let v = value.form()?;
            regions
                .iter()
                .all(|(facts, y)| budget.equal(facts, &v, y))
                .then_some(value)
        })
    }

    fn fits(&self, value: &Form, budget: &mut Budget) -> bool {
        if Operand::read(value).is_some() {
            return true;
        }
        let Some(upper) = value.fits(u64::MAX.into()) else {
            return false;
        };
        self.paths
            .iter()
            .all(|path| budget.proves(&path.facts, value) && budget.proves(&path.facts, &upper))
    }

    fn plans(&self, budget: &mut Budget) -> Vec<Plan> {
        let mut found = Vec::new();
        for &plan in &self.values {
            if let Some(v) = plan.form() {
                if self
                    .paths
                    .iter()
                    .all(|p| budget.equal(&p.facts, &p.value, &v))
                {
                    found.push(Plan::Return(plan));
                }
            }
        }
        if self.paths.len() > 1 {
            for &test in &self.tests {
                let Some(c) = test.condition() else {
                    continue;
                };
                if !self.fits(&c.1, budget) || !self.fits(&c.2, budget) {
                    continue;
                }
                if let Some(yes) = self.arm(&c, true, budget) {
                    if let Some(no) = self.arm(&c, false, budget) {
                        if yes != no {
                            found.push(Plan::Select(test, yes, no));
                        }
                    }
                }
            }
        }
        found.sort_by_key(|plan| match plan {
            Plan::Return(Value::Read(Operand::Input(_))) => 0,
            Plan::Return(Value::Read(_)) => 1,
            Plan::Return(_) => 2,
            Plan::Select(..) => 3,
        });
        found.truncate(3);
        found
    }
}

fn small(term: &Term, remaining: &mut usize) -> bool {
    if *remaining == 0 {
        return false;
    }
    *remaining -= 1;
    match &term.node {
        Node::Binary(_, a, b) => small(a, remaining) && small(b, remaining),
        Node::Not(t) | Node::Length(t) => small(t, remaining),
        Node::Input(_) | Node::Literal(_) | Node::Result => true,
        _ => false,
    }
}

pub(crate) fn plans(g: &Graph) -> Option<Vec<Plan>> {
    let sig = &g.sig;
    if !sig.public
        || sig.effects != Effects::Pure
        || sig.result != ResultType::Value(WORD)
        || sig.output.is_some()
        || sig.cleanup.is_some()
        || g.interface.is_some()
        || !g.iterations.is_empty()
        || !g.cleanup.is_empty()
        || g.blocks.len() < 2
        || g.blocks.len() > 32
        || g.regs.len() > 96
        || g.blocks.iter().map(|b| b.steps.len()).sum::<usize>() > 96
        || sig.inputs.len() != sig.parameters.len()
        || sig.by_address.contains(&true)
    {
        return None;
    }
    for (p, &ty) in sig.parameters.iter().zip(&sig.inputs) {
        if p.ty != ty
            || !(ty == WORD
                || matches!(ty, Type::View(u, false) if u.layers == 0 && u.base_record().is_none()))
        {
            return None;
        }
    }
    let mut search = Search::default();
    let mut budget = Budget(96);
    search.trace(g, &mut budget)?;
    for term in g.contract.post.iter().take(6) {
        if small(term, &mut 20) {
            search.hint(g, term);
        }
    }
    Some(search.plans(&mut budget))
}
