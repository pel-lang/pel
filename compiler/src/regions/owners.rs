use crate::ir::{Label, Slot};
use std::collections::BTreeMap;
use std::ops::Range;

#[derive(Debug, Default)]
pub(crate) struct Obligations {
    pub exits: BTreeMap<Label, Vec<Range<Slot>>>,
    pub local: BTreeMap<Label, Releases>,
    pub conditional: LiveOwners,
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(crate) struct LiveOwners(BTreeMap<Slot, Slot>);

impl LiveOwners {
    pub fn ranges(&self) -> impl Iterator<Item = Range<Slot>> + '_ {
        self.0.iter().map(|(&start, &end)| start..end)
    }

    fn left(&self, p: Slot) -> Option<(Slot, Slot)> {
        self.0.range(..=p).next_back().map(|(&a, &b)| (a, b))
    }

    pub fn contains(&self, p: Slot) -> bool {
        self.left(p).is_some_and(|(_, end)| p < end)
    }

    pub fn insert(&mut self, p: Slot) -> bool {
        let mut first = p;
        if let Some((start, end)) = self.left(p) {
            if p < end {
                return false;
            }
            if p == end {
                first = start;
            }
        }
        let last = self.0.remove(&(p + 1)).unwrap_or(p + 1);
        self.0.insert(first, last);
        true
    }

    pub fn remove(&mut self, p: Slot) -> bool {
        let Some((start, end)) = self.left(p).filter(|&(_, end)| p < end) else {
            return false;
        };
        if p == start {
            self.0.remove(&start);
        } else {
            self.0.insert(start, p);
        }
        if p + 1 < end {
            self.0.insert(p + 1, end);
        }
        true
    }

    fn combine(&self, other: &Self, include: impl Fn(bool, bool) -> bool) -> Self {
        let mut a = self.ranges().flat_map(|r| [r.start, r.end]).peekable();
        let mut b = other.ranges().flat_map(|r| [r.start, r.end]).peekable();
        let (mut left, mut right) = (false, false);
        let mut start = None;
        let mut result = Self::default();
        while let Some(&p) = a.peek().into_iter().chain(b.peek()).min() {
            left ^= a.next_if_eq(&p).is_some();
            right ^= b.next_if_eq(&p).is_some();
            if include(left, right) {
                start.get_or_insert(p);
            } else if let Some(first) = start.take() {
                result.0.insert(first, p);
            }
        }
        debug_assert_eq!((left, right, start), (false, false, None));
        result
    }

    #[cfg(test)]
    pub fn difference(&self, other: &Self) -> Option<Slot> {
        let missing = |a: &Self, b: &Self| a.ranges().flatten().find(|&p| !b.contains(p));
        missing(self, other)
            .into_iter()
            .chain(missing(other, self))
            .min()
    }
}

#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub(super) struct Ownership {
    definite: LiveOwners,
    conditional: LiveOwners,
}

impl Ownership {
    pub fn contains(&self, p: Slot) -> bool {
        self.definite.contains(p)
    }

    pub fn insert(&mut self, p: Slot) -> bool {
        !self.conditional.contains(p) && self.definite.insert(p)
    }

    pub fn remove(&mut self, p: Slot) -> bool {
        self.definite.remove(p)
    }

    pub fn release(&mut self, p: Slot) -> bool {
        self.remove(p) || self.conditional.remove(p)
    }

    pub fn remaining(&self) -> Vec<Range<Slot>> {
        if self.conditional.0.is_empty() {
            self.definite.ranges().collect()
        } else {
            self.definite
                .combine(&self.conditional, |a, b| a || b)
                .ranges()
                .collect()
        }
    }

    pub fn join(&mut self, other: &Self, uncertain: &mut LiveOwners) -> bool {
        if self == other {
            return false;
        }
        let mut changed = false;
        if self.definite != other.definite {
            let difference = self.definite.combine(&other.definite, |a, b| a != b);
            let both = self.definite.combine(&other.definite, |a, b| a && b);
            changed = self.definite != both;
            self.definite = both;
            *uncertain = uncertain.combine(&difference, |a, b| a || b);
            let partial = self.conditional.combine(&difference, |a, b| a || b);
            changed |= self.conditional != partial;
            self.conditional = partial;
        }
        if !other.conditional.0.is_empty() {
            let partial = self.conditional.combine(&other.conditional, |a, b| a || b);
            changed |= self.conditional != partial;
            self.conditional = partial;
        }
        changed
    }
}

type Releases = Vec<(usize, Range<Slot>)>;

impl Obligations {
    pub(super) fn release(&mut self, label: Label, step: usize, slot: Slot) {
        let rows = self.local.entry(label).or_default();
        if let Some((i, range)) = rows.last_mut() {
            if step == *i + range.len() && slot + 1 == range.start {
                range.start = slot;
                return;
            }
        }
        rows.push((step, slot..slot + 1));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn branch_meets_and_conditional_cleanup() {
        let state = |mask: usize| {
            let mut s = Ownership::default();
            for i in 0..7 {
                if mask & (1 << i) != 0 {
                    assert!(s.insert(i));
                }
            }
            s
        };
        for a in 0..128 {
            for b in 0..128 {
                let mut uncertain = LiveOwners::default();
                let mut s = state(a);
                assert_eq!(s.join(&state(b), &mut uncertain), a != b);
                assert_eq!(s.definite, state(a & b).definite);
                assert_eq!(s.conditional, state(a ^ b).definite);
                assert_eq!(uncertain, s.conditional);
                assert!(!s.join(&state(a), &mut uncertain));
                assert!(!s.join(&state(b), &mut uncertain));
                for c in [0, 75, 127] {
                    let mut t = s.clone();
                    let old = t.clone();
                    assert_eq!(t.join(&state(c), &mut uncertain.clone()), old != t);
                    assert_eq!(t.definite, state(a & b & c).definite);
                    assert_eq!(t.remaining(), state(a | b | c).remaining());
                    for i in 0..7 {
                        let maybe = (a | b | c) & (1 << i) != 0;
                        assert_eq!(t.clone().insert(i), !maybe);
                        assert_eq!(t.release(i), maybe);
                        assert!(!t.release(i));
                    }
                    assert_eq!(t, Ownership::default());
                }
            }
        }
    }

    #[test]
    fn every_partial_shape_and_operation() {
        for mask in 0..1024 {
            let mut set = LiveOwners::default();
            for bit in (0..10).rev() {
                if mask & (1 << bit) != 0 {
                    assert!(set.insert(bit));
                }
            }
            for bit in 0..10 {
                let mut edit = set.clone();
                let present = mask & (1 << bit) != 0;
                assert_eq!(edit.contains(bit), present);
                assert_eq!(edit.insert(bit), !present);
                assert_eq!(edit.difference(&set), (!present).then_some(bit));
                assert!(edit.remove(bit));
                assert!(!edit.remove(bit));
                assert_eq!(edit.difference(&set), present.then_some(bit));
                if present {
                    assert!(edit.insert(bit));
                }
                assert_eq!(edit, set);
            }
            assert!(set
                .ranges()
                .flatten()
                .eq((0..10).filter(|b| mask & (1 << b) != 0)));
        }
    }
}
