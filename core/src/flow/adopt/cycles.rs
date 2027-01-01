use super::*;

#[derive(Clone, Copy)]
struct Prefix {
    function: usize,
    list: usize,
    seed: Option<Term>,
    rate: u64,
}

impl Prefix {
    fn inferred(flow: &Flow) -> Option<Self> {
        flow.ensures.iter().find_map(|clause| {
            if !clause.is_plain() {
                return None;
            }
            let Fact(a, Cmp::Eq, b) = clause.goal else {
                return None;
            };
            let term = match (flow.node(a), flow.node(b)) {
                (Node::Answer(0), _) => b,
                (_, Node::Answer(0)) => a,
                _ => return None,
            };
            let (term, seed) = match flow.node(term) {
                Node::Add(a, b) if matches!(flow.node(b), Node::Spec(..)) => (b, Some(a)),
                Node::Add(a, b) => (a, Some(b)),
                _ => (term, None),
            };
            let Node::Spec(function, list) = flow.node(term) else {
                return None;
            };
            let index = flow.specs[function].descent?;
            let args = &flow.lists[list];
            let (Actual::Scalar(n), others) = args.split_last()? else {
                return None;
            };
            let width: usize = others
                .iter()
                .map(|v| match v {
                    Actual::Slice(..) => 3,
                    Actual::Scalar(_) => 1,
                })
                .sum();
            if seed.is_some_and(|x| x != *n && flow.number(x).is_none()) {
                return None;
            }
            let rate = flow.specs[function]
                .step
                .terms()
                .into_iter()
                .filter_map(|x| {
                    let Node::Add(a, b) = flow.node(x) else {
                        return None;
                    };
                    match (flow.node(a), flow.node(b)) {
                        (Node::Spec(k, _), Node::Num(n)) | (Node::Num(n), Node::Spec(k, _))
                            if k == function =>
                        {
                            Some(n)
                        }
                        _ => None,
                    }
                })
                .max()
                .unwrap_or(1)
                .max(1);
            (index == width
                && others
                    .iter()
                    .any(|v| matches!(v, Actual::Slice(.., len) if len == n)))
            .then_some(Self {
                function,
                list,
                seed,
                rate,
            })
        })
    }

    fn at(self, flow: &mut Flow, cursor: Term) -> Term {
        let mut args = flow.lists[self.list].clone();
        *args.last_mut().unwrap() = Actual::Scalar(cursor);
        let list = flow.list(args);
        let value = flow.term(Node::Spec(self.function, list));
        match self.seed {
            Some(seed) => flow.term(Node::Add(value, seed)),
            None => value,
        }
    }
}

impl Flow {
    fn selected_prefix(
        &mut self,
        region: Region,
        current: Term,
        cursor: Term,
        total: Term,
    ) -> Vec<Claim> {
        let initial = self.term(Node::Memory);
        let room = self.extent(region);
        let j = self.params;
        self.params += 1;
        let at = self.term(Node::Param(j));
        let now = self.term(Node::Load(current, region, at, Size::Byte));
        let then = self.term(Node::Load(initial, region, at, Size::Byte));
        let mut claims = vec![Claim {
            bound: Some((j, total, room)),
            guards: vec![],
            goal: Fact(now, Cmp::Eq, then),
        }];
        let goals = self
            .ensures
            .iter()
            .chain(&self.asked)
            .cloned()
            .collect::<Vec<_>>();
        for clause in goals {
            let Some((i, start, stop)) = clause.bound else {
                continue;
            };
            if self.number(start) != Some(0) || stop != room {
                continue;
            }
            let mut claim = self.finished(&clause, &[total], current);
            claim.bound = Some((i, start, cursor));
            let read = |x| match self.node(x) {
                Node::Load(m, r, offset, Size::Byte) if m == current && r == region => Some(offset),
                _ => None,
            };
            if let Some(offset) = read(claim.goal.0).or_else(|| read(claim.goal.2)) {
                if cursor != total || self.node(offset) != Node::Param(i) {
                    claims.push(Claim {
                        goal: Fact(offset, Cmp::Lt, total),
                        ..claim.clone()
                    });
                }
                claims.push(claim);
            }
        }

        claims
    }
}

#[derive(Default)]
pub(super) struct Scan {
    registers: Vec<Reg>,
    limits: BTreeSet<Reg>,
    broadcasts: BTreeSet<(Reg, u64)>,
    block: Option<usize>,
    checks_only: bool,
    updates: bool,
    fold: Option<(Reg, u64)>,
    prefix: Option<Prefix>,
    bounds: Vec<(Reg, u64)>,
}

impl Walk<'_> {
    pub(super) fn holds_input(&self, x: Term) -> bool {
        self.scans
            .values()
            .filter_map(|s| s.prefix)
            .any(|prefix| self.flow.lists[prefix.list].contains(&Actual::Scalar(x)))
    }

    pub(super) fn scans(&self) -> BTreeMap<usize, Scan> {
        let sig = &self.law.signature;
        if !self.flow.bare
            || sig.buffers.is_empty()
            || sig.has_writes()
                && (sig.buffers.len() != 1 || sig.buffers[0].unit != crate::model::Unit::BYTE)
            || !sig.twins.is_empty()
            || !sig.returned.is_empty()
            || !(1..=2).contains(&self.flow.answers)
            || self.flow.words != 0
        {
            return BTreeMap::new();
        }
        let mut scans = self
            .heads
            .iter()
            .copied()
            .filter_map(|head| Some((head, self.scan(head)?)))
            .collect::<BTreeMap<_, _>>();
        if sig.has_writes() && self.heads.len() > 1 {
            let mut all = scans.values();
            if scans.len() != self.heads.len()
                || !all.next_back().is_some_and(|s| s.updates)
                || !all.all(|s| s.checks_only)
            {
                return BTreeMap::new();
            }
        }
        let bounds = scans
            .values()
            .filter(|s| s.prefix.is_some())
            .filter_map(|s| s.fold)
            .filter(|&(_, stride)| stride > 1)
            .collect::<BTreeSet<_>>();
        for (&head, scan) in &mut scans {
            if scan.prefix.is_some() {
                for &(bound, stride) in &bounds {
                    if self.live[head].contains(&bound) && !scan.registers.contains(&bound) {
                        scan.bounds.push((bound, stride));
                        scan.registers.push(bound);
                    }
                }
            }
        }
        scans
    }

    fn scan(&self, head: usize) -> Option<Scan> {
        let cycle = self.cycle(head);
        if cycle.intersection(&self.heads).count() != 1 {
            return None;
        }
        let mut updates = false;
        let mut changed = BTreeSet::new();
        for &i in &cycle {
            let step = self.steps[i];
            match step {
                Scalar::Memory(0, 0, ..) if self.law.signature.has_writes() => updates = true,
                Scalar::Memory(_, 0, ..)
                | Scalar::Pair(_, false, ..)
                | Scalar::Quads(_, false, ..)
                | Scalar::StoreLane(..) => return None,
                _ => {}
            }
            changed.extend(step.written());
        }
        let registers = changed
            .intersection(&self.live[head])
            .copied()
            .collect::<Vec<_>>();
        if registers.iter().any(|&r| r >= SLOT) {
            return None;
        }
        if self.flow.answers == 1 && registers.len() == 2 {
            if let Some(prefix) = Prefix::inferred(self.flow) {
                let (cursor, stop) = self.loop_bounds(head, &cycle)?;
                if !registers.contains(&cursor) || changed.contains(&stop) {
                    return None;
                }
                let total = *registers.iter().find(|&&r| r != cursor)?;
                let stride = self.stride(head, &cycle, cursor)?;
                if updates && (stride != 1 || prefix.seed.is_some() || prefix.rate != 1) {
                    return None;
                }
                return Some(Scan {
                    registers: vec![cursor, total],
                    fold: Some((stop, stride)),
                    prefix: Some(prefix),
                    updates,
                    ..Scan::default()
                });
            }
        }
        if updates
            && (self.flow.answers != 1
                || registers.len() != 1
                || self.stride(head, &cycle, registers[0]) != Some(1))
        {
            return None;
        }
        if self.flow.answers == 2 {
            let window = window()?;
            let (cursor, stop) = self.loop_bounds(head, &cycle)?;
            let [total, end] = *window.outputs.as_slice() else {
                return None;
            };
            if end != cursor
                || registers.len() != 2
                || !registers.contains(&cursor)
                || !registers.contains(&total)
                || changed.contains(&stop)
            {
                return None;
            }
            let rate = paces(cycle.iter().map(|&i| self.steps[i]));
            let stride = u64::try_from(*rate.get(&cursor)?).ok().filter(|&n| n > 0)?;
            return Some(Scan {
                registers: vec![cursor, total],
                fold: Some((stop, stride)),
                ..Scan::default()
            });
        }
        let &[cursor] = registers.as_slice() else {
            return Some(Scan {
                registers: self.interval(head, &cycle, registers)?,
                ..Scan::default()
            });
        };
        let checks_only = !updates && self.checks_only(&cycle, cursor);
        let paced = paces(cycle.iter().map(|&i| self.steps[i]));
        let mut limits = BTreeSet::new();
        let mut broadcasts = BTreeSet::new();
        for i in cycle {
            if let Scalar::Lanes(crate::arm::Vector::Spread(size, _, r)) = self.steps[i] {
                if !changed.contains(&r) && size.bytes() < 8 {
                    broadcasts.insert((r, (size.limit() - 1) as u64));
                }
            }
            let Scalar::Sum(true, true, true, 31, a, Second::Reg(b, 0, 0)) = self.steps[i] else {
                continue;
            };
            if !matches!(self.steps.get(i + 1), Some(Scalar::Test(2 | 3 | 8 | 9, _))) {
                continue;
            }
            for (index, bound) in [(a, b), (b, a)] {
                if (index == cursor || paced.contains_key(&index))
                    && !changed.contains(&bound)
                    && self.live[head].contains(&bound)
                {
                    limits.insert(bound);
                }
            }
        }
        (!limits.is_empty()).then_some(Scan {
            registers,
            limits,
            broadcasts,
            block: None,
            checks_only,
            updates,
            fold: None,
            prefix: None,
            bounds: Vec::new(),
        })
    }

    pub(super) fn cursor_facts(&mut self, k: usize) {
        if self.scans.is_empty() || !self.law.signature.has_writes() {
            return;
        }
        let Some(h) = self.flow.blocks[k].above else {
            return;
        };
        let [id] = self.flow.blocks[h].params[..] else {
            return;
        };
        let cursor = self.flow.term(Node::Param(id));
        let first = self.flow.blocks[k].items.len();
        let region = self.law.signature.buffers[0].region;
        let old = self.flow.term(Node::Memory);
        let byte = self.flow.term(Node::Load(old, region, cursor, Size::Byte));
        self.read_whole(k, &[byte], &[]);
        for (line, claim) in self.flow.blocks[h].stated.clone() {
            let Some((j, lo, hi)) = claim.bound else {
                continue;
            };
            if !claim.guards.is_empty()
                || !self.flow.entails(&self.known, Fact(lo, Cmp::Le, cursor))
                || !self.flow.entails(&self.known, Fact(cursor, Cmp::Lt, hi))
            {
                continue;
            }
            let fact = self
                .flow
                .replace_fact(claim.goal, &BTreeMap::from([(j, cursor)]));
            self.flow.blocks[k]
                .items
                .push(Item::Need(line, Reason::Assertion, fact.into()));
        }
        self.known.extend(
            self.flow.blocks[k].items[first..]
                .iter()
                .filter_map(Item::fact),
        );
    }

    pub(super) fn loop_edge(
        &mut self,
        from: usize,
        head: usize,
        mut state: State,
    ) -> Result<(), Wrong> {
        let scan = &self.scans[&head];
        let initial = scan
            .registers
            .iter()
            .map(|&r| self.held(&state, r, head))
            .collect::<Result<Vec<_>, _>>()?;
        if initial.iter().any(|t| self.flow.wide.contains(t)) {
            return Err(Wrong::Not("the code repeats itself".into()));
        }
        state.retain(|r, _| self.live[head].contains(r));
        let line = self.flow.blocks[from].line;
        let k = if let Some(k) = scan.block {
            let link = &self.links[&k];
            if link
                .iter()
                .any(|(other, x)| !scan.registers.contains(other) && state.get(other) != Some(x))
            {
                return Err(Wrong::Not("a loop changes its other inputs".into()));
            }
            if self.flow.blocks[from].loops.contains(&k) {
                let next = self.flow.progress(k, &initial)?;
                self.flow.blocks[from]
                    .items
                    .push(Item::Need(line, Reason::Progress, next.into()));
            }
            k
        } else {
            let end = self.flow.blocks[from].end.clone();
            let k = self.flow.fork(None, None, from);
            let mut terms = Vec::new();
            let middle = if scan.fold.is_some() { "total" } else { "end" };
            let roles =
                ["index", middle]
                    .into_iter()
                    .chain(std::iter::repeat(if scan.prefix.is_some() {
                        "bound"
                    } else {
                        "candidate"
                    }));
            for (&r, role) in scan.registers.iter().zip(roles) {
                let id = self.flow.params;
                self.flow.params += 1;
                let x = self.flow.term(Node::Param(id));
                self.flow
                    .entitle(x, &format!("{role}_at_byte_{}", 4 * head));
                self.flow.blocks[k].params.push(id);
                state.insert(r, x);
                terms.push(x);
            }
            let p = terms[0];
            let max = self.flow.constant(u64::MAX);
            let mut facts = vec![Fact(p, Cmp::Le, max)];
            if matches!(self.flow.node(initial[0]), Node::Arg(_))
                || scan.checks_only && self.flow.number(initial[0]).is_some_and(|x| x > 0)
            {
                facts.push(Fact(initial[0], Cmp::Le, p));
            }
            let mut required = Vec::new();
            if let Some(prefix) = scan.prefix {
                let [buffer] = self.law.signature.buffers.as_slice() else {
                    return Err(Wrong::Not("expected a single reduction input".into()));
                };
                let room = self.flow.extent(buffer.region);
                let seed = prefix.seed.unwrap_or_else(|| self.flow.constant(0));
                let rate = self.flow.constant(prefix.rate);
                let distance = if prefix.rate == 1 {
                    p
                } else {
                    self.flow.term(Node::Mul(p, rate))
                };
                let top = self.flow.term(Node::Add(seed, distance));
                let fixed = self.flow.number(seed);
                let ceiling = self.flow.constant(
                    (TOP - 1)
                        .saturating_mul(prefix.rate)
                        .saturating_add(fixed.unwrap_or(TOP - 1)),
                );
                facts.push(Fact(p, Cmp::Le, room));
                facts.push(Fact(terms[1], Cmp::Le, top));
                facts.push(Fact(terms[1], Cmp::Le, ceiling));
                let zero = self.flow.constant(0);
                for (&(_, stride), &bound) in scan.bounds.iter().zip(&terms[2..]) {
                    let margin = self.flow.constant(stride - 1);
                    let limit = self.flow.term(Node::Add(bound, margin));
                    facts.push(Fact(limit, Cmp::Le, max));
                    required.push(Claim {
                        bound: None,
                        guards: vec![Fact(bound, Cmp::Gt, zero)],
                        goal: Fact(limit, Cmp::Le, room),
                    });
                    if let Some(seed) = fixed.filter(|&x| x > TOP) {
                        let room = ((u64::MAX - seed) / prefix.rate).saturating_sub(stride - 1);
                        let ceiling = self.flow.constant(room);
                        facts.push(Fact(bound, Cmp::Le, ceiling));
                    }
                }
            } else if let Some((bound, stride)) = scan.fold {
                let end = self.held(&state, bound, head)?;
                let extra = self.flow.constant(stride - 1);
                let cap = self.flow.term(Node::Add(end, extra));
                facts.push(Fact(cap, Cmp::Le, max));
                facts.push(Fact(p, Cmp::Le, cap));
                if let [buffer] = self.law.signature.buffers.as_slice() {
                    let room = self.flow.extent(buffer.region);
                    facts.push(Fact(p, Cmp::Le, room));
                }
                let width = self.flow.constant(stride);
                let residue = self.flow.term(Node::Mod(p, width));
                let zero = self.flow.constant(0);
                facts.push(Fact(residue, Cmp::Eq, zero));
                let top = self.flow.term(Node::Add(initial[1], p));
                facts.push(Fact(terms[1], Cmp::Le, top));
            } else if terms.len() > 1 {
                for pair in terms.windows(2) {
                    facts.push(Fact(pair[0], Cmp::Le, pair[1]));
                }
                let cap = initial[1];
                let stable = self.flow.free[cap.0].is_empty();
                let last = terms[terms.len() - 1];
                facts.push(Fact(last, Cmp::Le, if stable { cap } else { max }));
            }
            for &fact @ Fact(a, op, b) in &self.known {
                if op == Cmp::Eq
                    && matches!(
                        (self.flow.node(a), self.flow.node(b)),
                        (Node::Arg(_), Node::Arg(_))
                    )
                {
                    facts.push(fact);
                }
            }
            for &(reg, limit) in &scan.broadcasts {
                let x = self.held(&state, reg, head)?;
                let bound = self.flow.constant(limit);
                let fact = Fact(x, Cmp::Le, bound);
                if self.flow.entails(&self.known, fact) {
                    facts.push(fact);
                }
            }
            for &bound in &scan.limits {
                let upper = self.held(&state, bound, head)?;
                if let Node::Sub(n, step) = self.flow.node(upper) {
                    let next = self.flow.term(Node::Add(p, step));
                    facts.push(Fact(next, Cmp::Le, n));
                } else if self
                    .flow
                    .entails(&self.known, Fact(initial[0], Cmp::Le, upper))
                {
                    facts.push(Fact(p, Cmp::Le, upper));
                }
            }
            let mut stated = if scan.fold.is_some() || self.law.signature.has_writes() {
                self.flow.blocks[self.flow.order[0]].stated.clone()
            } else {
                Vec::new()
            };
            if let Some(law) = self.agreement {
                required.push(law.prefix(self.flow, p));
            }
            stated.extend(required.into_iter().map(|c| (line, c)));
            stated.extend(facts.into_iter().map(|f| (line, Claim::from(f))));
            let memory = self.flow.term(Node::Memory);
            let goals = self.flow.asked.iter().chain(&self.flow.ensures);
            let goals = goals
                .filter(|c| {
                    scan.fold.is_none()
                        && !scan.checks_only
                        && c.bound
                            .is_some_and(|(_, _, hi)| matches!(self.flow.node(hi), Node::Answer(0)))
                })
                .cloned()
                .collect::<Vec<_>>();
            for goal in goals {
                let prefix = self.flow.finished(&goal, &[p], memory);
                stated.push((line, prefix));
                if let [_, hi, best] = terms[..] {
                    let mut suffix = self.flow.finished(&goal, &[best], memory);
                    if let Some((_, start, _)) = &mut suffix.bound {
                        *start = hi;
                        stated.push((line, suffix));
                    }
                }
            }
            if let Some(prefix) = scan.prefix {
                let expected = prefix.at(self.flow, p);
                stated.push((line, Fact(terms[1], Cmp::Eq, expected).into()));
            } else if scan.fold.is_some() {
                let goals = self.flow.ensures.clone();
                for clause in goals {
                    if clause.is_plain() && clause.goal.1 == Cmp::Eq {
                        let invariant = self.flow.finished(&clause, &[terms[1], p], memory);
                        if !stated.iter().any(|(_, c)| *c == invariant) {
                            stated.push((line, invariant));
                        }
                    }
                }
            } else if let [_, hi] = terms[..] {
                let upper = self
                    .flow
                    .asked
                    .iter()
                    .filter(|c| {
                        c.bound.is_none()
                            && matches!(c.guards.as_slice(),
                        [Fact(x, Cmp::Lt, n)] | [Fact(n, Cmp::Gt, x)]
                            if *n == initial[1] && matches!(self.flow.node(*x), Node::Answer(0)))
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                for goal in upper {
                    let invariant = self.flow.finished(&goal, &[hi], memory);
                    stated.push((line, invariant));
                }
            }
            if scan.updates {
                let region = self.law.signature.buffers[0].region;
                let current = self.flow.renew_memory(k, line, None);
                let total = terms.get(1).copied().unwrap_or(p);
                let claims = self.flow.selected_prefix(region, current, p, total);
                stated.extend(claims.into_iter().map(|claim| (line, claim)));
            }
            let block = &mut self.flow.blocks[k];
            block.end = end;
            block.line = line;
            block.loops = vec![k];
            block.rank = Some((
                terms
                    .get(1)
                    .copied()
                    .filter(|_| scan.fold.is_none())
                    .unwrap_or(max),
                p,
            ));
            block.stated = stated;
            self.flow.order.push(k);
            self.links.insert(k, state.clone());
            self.open.push((k, head, state));
            self.scans.get_mut(&head).unwrap().block = Some(k);
            k
        };
        self.flow.settle(from, k, initial);
        Ok(())
    }
}
