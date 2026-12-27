use super::{
    behind, lands, versioned, BTreeMap, BTreeSet, End, Fact, Flow, Segment, State, Stop, Walk,
    Wrong,
};

impl Walk<'_> {
    pub(super) fn dispatch(&self, k: usize, stop: &Stop, test: Fact) -> Result<(), Wrong> {
        let block = &self.flow.blocks[k];
        if versioned()
            && block.loops.is_empty()
            && !self.heads.contains(&stop.at)
            && block.memory == block.left
            && block.memory == stop.memory
            && !self.flow.entails(&self.known, test)
            && !self.flow.entails(&self.known, test.invert())
        {
            return Err(Wrong::Dispatch(k, test));
        }
        Ok(())
    }

    pub(super) fn exit(
        &mut self,
        k: usize,
        at: usize,
        state: &State,
        segment: &mut Segment,
    ) -> Result<bool, Wrong> {
        let Some((to, true)) = lands(self.steps, at) else {
            return Ok(false);
        };
        if to >= self.steps.len() || to == at || behind(self.steps, to).contains(&at) {
            return Ok(false);
        }
        let stop = Stop {
            at,
            state: state.clone(),
            memory: self.flow.blocks[k].memory,
            flags: None,
        };
        self.hop(k, at, to, stop, segment)?;
        Ok(true)
    }
}

impl Flow {
    pub(super) fn version(&mut self, from: usize, test: Fact, limit: usize) -> Result<(), String> {
        let mut work = self.blocks[from].targets();
        let mut group = BTreeSet::new();
        while let Some(k) = work.pop() {
            if group.insert(k) {
                work.extend(self.blocks[k].targets());
            }
        }
        if self.blocks.len() + 2 + group.len() > limit {
            return Err("too many blocks in the loop versions".into());
        }
        let inside = |x: &usize| group.contains(x) || *x == from;
        if group.contains(&from)
            || !group.iter().any(|&k| self.repeats(k))
            || group.iter().any(|&k| {
                let b = &self.blocks[k];
                !b.entries.iter().all(inside)
                    || !b.loops.iter().all(|i| group.contains(i))
                    || !b.above.as_ref().is_some_and(inside)
                    || matches!(b.end, End::Call(..) | End::Open)
            })
        {
            return Err("the loop has no separate version for this test".into());
        }
        let [yes, no] = [test, test.invert()].map(|via| {
            let own = self.fork(Some(from), Some(via), from);
            self.blocks[own].line = self.blocks[from].line;
            self.blocks[own].entries = vec![from];
            self.blocks[own].end = self.blocks[from].end.clone();
            own
        });
        let mut copy = BTreeMap::from([(from, no)]);
        for &k in &group {
            copy.insert(k, self.blocks.len());
            self.blocks.push(self.blocks[k].clone());
        }
        for (&k, &i) in &copy {
            let b = &mut self.blocks[i];
            if k != from {
                b.above = b.above.map(|j| copy[&j]);
                for slot in b.entries.iter_mut().chain(&mut b.loops) {
                    *slot = copy[slot];
                }
            }
            match &mut b.end {
                End::Jump(j, _) => *j = copy[j],
                End::Branch(_, l, r) => {
                    *l = copy[l];
                    *r = copy[r];
                }
                _ => {}
            }
        }
        for &k in &group {
            let b = &mut self.blocks[k];
            if b.above == Some(from) {
                b.above = Some(yes);
            }
            for slot in &mut b.entries {
                if *slot == from {
                    *slot = yes;
                }
            }
        }
        self.blocks[from].end = End::Branch(test, yes, no);
        let mut order = Vec::new();
        for &k in &self.order {
            order.push(k);
            if k == from {
                order.extend([yes, no]);
            } else if group.contains(&k) {
                order.push(copy[&k]);
            }
        }
        self.order = order;
        Ok(())
    }
}
