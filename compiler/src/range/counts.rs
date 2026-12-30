use super::{Atom, Form, State};
use crate::ir::*;
use crate::tree::Type;

impl State {
    pub(super) fn quotient_limit(&mut self, numerator: Value, divisor: Value, quotient: &Form) {
        let width = self.get(divisor);
        if width.factors.is_empty() && width.constant > 1 {
            if let Some(limit) = quotient
                .scale(width.constant)
                .and_then(|n| self.get(numerator).minus(&n))
            {
                self.bound(limit);
            }
        }
    }

    fn capacity(&mut self, g: &Graph, before: &Self, extent: Form) -> Option<Form> {
        for (&p, term) in &before.places {
            let slot = &g.places[p];
            if term == &extent
                && matches!(slot.ty, Type::View(..))
                && !slot.mutable
                && slot.home.is_none()
                && slot.address.is_none()
            {
                let length = self
                    .places
                    .entry(p)
                    .or_insert_with(|| Form::argument(Atom::Place(p)));
                return Some(length.clone());
            }
        }
        extent
            .factors
            .keys()
            .all(|a| matches!(a, Atom::Input(_)))
            .then_some(extent)
    }

    pub(super) fn counted(&mut self, g: &Graph, before: &Self, high: Value) {
        let count = before.get(high);
        let Some((&atom, &1)) = count.factors.first_key_value() else {
            return;
        };
        if count.constant != 0 || count.factors.len() != 1 || !matches!(atom, Atom::Value(_)) {
            return;
        }
        for fact in &before.facts {
            let Some(&factor) = fact.factors.get(&atom).filter(|&&k| k < -1) else {
                continue;
            };
            let mut extent = fact.clone();
            extent.factors.remove(&atom);
            let Some(capacity) = self.capacity(g, before, extent) else {
                continue;
            };
            if let Some(limit) = self
                .get(high)
                .scale(factor)
                .and_then(|term| capacity.plus(&term))
            {
                self.bound(limit);
            }
        }
    }
}
