use super::*;

#[derive(Default)]
pub(super) struct Scan {
    registers: Vec<Reg>,
    limits: BTreeSet<Reg>,
    broadcasts: BTreeSet<(Reg, u64)>,
    block: Option<usize>,
    checks_only: bool,
}

impl Walk<'_> {
    pub(super) fn scans(&self) -> BTreeMap<usize, Scan> {
        let sig = &self.law.signature;
        if !self.flow.bare
            || sig.buffers.is_empty()
            || sig.has_writes()
            || !sig.twins.is_empty()
            || !sig.returned.is_empty()
            || self.flow.answers != 1
            || self.flow.words != 0
        {
            return BTreeMap::new();
        }
        self.heads
            .iter()
            .copied()
            .filter_map(|head| Some((head, self.scan(head)?)))
            .collect()
    }

    fn scan(&self, head: usize) -> Option<Scan> {
        let cycle = self.cycle(head);
        if cycle.intersection(&self.heads).count() != 1 {
            return None;
        }
        let mut changed = BTreeSet::new();
        for &i in &cycle {
            let step = self.steps[i];
            if matches!(
                step,
                Scalar::Memory(_, 0, ..) | Scalar::Pair(_, false, ..) | Scalar::Quads(_, false, ..)
            ) {
                return None;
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
        let &[cursor] = registers.as_slice() else {
            return Some(Scan {
                registers: self.interval(head, &cycle, registers)?,
                ..Scan::default()
            });
        };
        let checks_only = self.checks_only(&cycle, cursor);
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
        })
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
            for (&r, role) in scan.registers.iter().zip(["index", "end", "candidate"]) {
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
            if terms.len() > 1 {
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
            let mut stated = facts
                .into_iter()
                .map(|f| (line, Claim::from(f)))
                .collect::<Vec<_>>();
            let memory = self.flow.term(Node::Memory);
            let goals = self.flow.asked.iter().chain(&self.flow.ensures);
            let goals = goals
                .filter(|c| {
                    !scan.checks_only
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
            if let [_, hi] = terms[..] {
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
            let block = &mut self.flow.blocks[k];
            block.end = end;
            block.line = line;
            block.loops = vec![k];
            block.rank = Some((terms.get(1).copied().unwrap_or(max), p));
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
