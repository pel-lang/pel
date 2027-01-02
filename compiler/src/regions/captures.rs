use super::{Label, Live, Set, Slot};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy)]
pub(crate) struct Capture {
    first: usize,
    end: usize,
}

#[derive(Debug)]
enum Event {
    Live(Slot),
    Begin(Capture),
    Read(Capture),
}

#[derive(Default, Debug)]
pub(crate) struct Captures {
    slots: Vec<Slot>,
    points: BTreeMap<(Label, usize), Vec<Event>>,
}

impl Captures {
    pub(crate) fn keep_live(&mut self, point: (Label, usize), slot: Slot) {
        self.points
            .entry(point)
            .or_default()
            .push(Event::Live(slot));
    }
    pub(crate) fn begin(&mut self, point: (Label, usize), slots: Vec<Slot>) -> Capture {
        let first = self.slots.len();
        self.slots.extend(slots);
        let capture = Capture {
            first,
            end: self.slots.len(),
        };
        self.points
            .entry(point)
            .or_default()
            .push(Event::Begin(capture));
        capture
    }
    pub(crate) fn read(&mut self, point: (Label, usize), capture: Capture) {
        self.points
            .entry(point)
            .or_default()
            .push(Event::Read(capture));
    }
    pub(super) fn slot(&self, id: usize) -> Slot {
        self.slots[id]
    }
    pub(super) fn active(&self) -> bool {
        !self.slots.is_empty()
    }
    pub(super) fn previous(&self, label: Label, index: usize, live: &mut Set) {
        if let Some(events) = self.points.get(&(label, index)) {
            for event in events.iter().rev() {
                match event {
                    Event::Live(p) => {
                        live.insert(Live::Name(*p));
                    }
                    Event::Read(c) => live.extend((c.first..c.end).map(Live::Saved)),
                    Event::Begin(c) => {
                        for i in c.first..c.end {
                            live.remove(&Live::Saved(i));
                        }
                    }
                }
            }
        }
    }
}
