use super::{Builder, Cursor, Origin, Slot};
use crate::flow::{Claim, Fact, Node, Term};
use crate::model::{Cmp, Reason, Region, Size, Width};
use crate::parse::{used_slices, Expr, Line, Stmt};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Interval = (Region, Term, Term);

#[derive(Clone, Copy)]
pub(super) struct View {
    pub(super) interval: Interval,
    parent: Option<usize>,
    writable: bool,
}

pub(super) fn releases(lines: &[Line]) -> BTreeMap<usize, Vec<&str>> {
    let mut ends = BTreeMap::<usize, Vec<&str>>::new();
    let views = lines
        .iter()
        .enumerate()
        .filter_map(|(at, line)| match &line.1 {
            Stmt::Let(n, Expr::Slice(..), _, None) => Some((at, n.as_str())),
            _ => None,
        });
    let mut last = BTreeMap::new();
    for (at, name) in views {
        if last.is_empty() {
            let mut used = BTreeSet::new();
            for (i, stmt) in lines.iter().enumerate().skip(at + 1) {
                used_slices(stmt, &mut used);
                while let Some(n) = used.pop_first() {
                    last.insert(n, i);
                }
            }
        }
        let end = last.get(name).copied().unwrap_or(at).max(at);
        ends.entry(end + 1).or_default().push(name);
    }
    ends
}

fn label(name: &str) -> String {
    if name.starts_with('#') {
        "the returned slice".to_owned()
    } else {
        format!("'{name}'")
    }
}

impl Cursor {
    pub(super) fn release(&mut self, name: &str) {
        if let Some(Origin::Borrow(_, live)) =
            self.names.get_mut(name).and_then(|s| s.origin.as_mut())
        {
            *live = false;
        }
    }

    fn view(&self, name: &str) -> Option<(usize, bool)> {
        match self.names.get(name)?.origin? {
            Origin::Borrow(k, live) => Some((k, live)),
            Origin::Snapshot(_) => None,
        }
    }
}

impl Builder<'_> {
    fn derived(&self, mut child: Option<usize>, parent: usize) -> bool {
        while let Some(k) = child {
            if k == parent {
                return true;
            }
            child = self.views[k].parent;
        }
        false
    }

    pub(super) fn access(
        &mut self,
        s: &Cursor,
        name: &str,
        (region, lo, hi): Interval,
        write: bool,
    ) -> Result<(), String> {
        let own = s.view(name);
        if let Some((_, false)) = own {
            return Err(format!("the borrow of {} has ended", label(name)));
        }
        let owner = own.map(|x| x.0);
        let root = self.signature.writes(region);
        if write && (!root || owner.is_some_and(|k| !self.views[k].writable)) {
            return Err(format!("{} is not a writable range", label(name)));
        }
        if !root || self.views.is_empty() || lo == hi {
            return Ok(());
        }
        for (other, slot) in &s.names {
            let Some(Origin::Borrow(k, true)) = slot.origin else {
                continue;
            };
            let view = self.views[k];
            let (from, first, last) = view.interval;
            if region != from
                || !(write || view.writable)
                || first == last
                || self.derived(owner, k)
            {
                continue;
            }
            self.separate(s.block, (lo, hi), (first, last), || {
                format!(
                    "access to {} overlaps the live borrow {}",
                    label(name),
                    label(other)
                )
            })?;
        }
        Ok(())
    }

    pub(super) fn separate(
        &mut self,
        block: usize,
        (lo, hi): (Term, Term),
        (first, last): (Term, Term),
        overlap: impl FnOnce() -> String,
    ) -> Result<(), String> {
        if lo == hi || first == last {
            return Ok(());
        }
        let before = Fact(hi, Cmp::Le, first);
        let after = Fact(last, Cmp::Le, lo);
        let facts = self.flow.facts_after(block);
        let holds = |f| self.flow.entails(&facts, f);
        if holds(before) {
            self.need(block, Reason::Disjoint, before);
        } else if holds(after) {
            self.need(block, Reason::Disjoint, after);
        } else {
            let used = [Fact(lo, Cmp::Lt, hi), Fact(first, Cmp::Lt, last)];
            if used.into_iter().all(holds) && holds(before.invert()) && holds(after.invert()) {
                return Err(overlap());
            }
            let claim = Claim {
                bound: None,
                guards: vec![used[0], used[1], before.invert()],
                goal: after,
            };
            self.require(block, self.line, Reason::Disjoint, claim);
        }
        Ok(())
    }

    pub(super) fn element_access(
        &mut self,
        s: &Cursor,
        name: &str,
        (region, base, index): Interval,
        size: Size,
        write: bool,
    ) -> Result<(), String> {
        if self.views.is_empty() || !self.signature.writes(region) {
            if write && !self.signature.writes(region) {
                return Err(format!("{} is not a writable range", label(name)));
            }
            return Ok(());
        }
        let count = size.bytes().div_ceil(self.flow.unit(region).stride);
        let count = self.flow.constant(count);
        let lo = self.flow.term(Node::Add(base, index));
        let hi = self.flow.term(Node::Add(lo, count));
        self.access(s, name, (region, lo, hi), write)
    }

    pub(super) fn borrow(
        &mut self,
        s: &mut Cursor,
        name: &str,
        e: &Expr,
        writable: bool,
    ) -> Result<(), String> {
        let interval = self.interval(s, e)?;
        let source = base(e)?;
        self.access(s, source, interval, writable)?;
        self.attach(s, name, source, interval, writable)
    }

    pub(super) fn attach(
        &mut self,
        s: &mut Cursor,
        name: &str,
        source: &str,
        interval: Interval,
        writable: bool,
    ) -> Result<(), String> {
        self.fresh(s, name)?;
        let parent = s.view(source).map(|x| x.0);
        let k = self.views.len();
        self.views.push(View {
            interval,
            parent,
            writable,
        });
        s.names.insert(
            name.to_string(),
            Slot {
                term: interval.1,
                tag: None,
                mutable: false,
                origin: Some(Origin::Borrow(k, true)),
                width: Width::Word,
            },
        );
        Ok(())
    }
}

pub(super) fn base(e: &Expr) -> Result<&str, String> {
    match e {
        Expr::Name(name) | Expr::Slice(name, ..) => Ok(name),
        _ => Err("expected a slice".into()),
    }
}
