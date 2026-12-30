use super::{Cc, Source, SP, ZERO};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Difference(pub Source, pub Source);

impl Difference {
    fn reads_stack(self) -> bool {
        matches!(self.0, Source::Stack(_)) || matches!(self.1, Source::Stack(_))
    }

    fn reads_register(self, r: u32) -> bool {
        [self.0, self.1].iter().any(|operand| match *operand {
            Source::Cpu(n) => n == r,
            Source::Stack(_) | Source::Address(_) => r == SP,
            Source::Literal(_) => false,
        })
    }
}

pub(super) enum Effect {
    Register,
    Memory,
    Pair,
    Subtract(Difference),
    Flags,
    Branch,
    Boundary,
}

#[derive(Default)]
pub(super) struct State {
    comparison: Option<Difference>,
    empty_successor: bool,
    pub(super) literal: Option<(u32, u64)>,
}

impl State {
    pub fn enter(&mut self, fallthrough: bool, incoming: usize, empty: bool) {
        self.literal = None;
        if !fallthrough || incoming != 1 {
            self.comparison = None;
        }
        self.empty_successor = empty;
    }

    fn written(&mut self, r: u32) {
        if self.literal.is_some_and(|(d, _)| d == r) {
            self.literal = None;
        }
        if self.comparison.is_some_and(|c| c.reads_register(r)) {
            self.comparison = None;
        }
    }

    pub fn observe(&mut self, word: u32, effect: Effect) {
        self.empty_successor = false;
        let d = word & 31;
        match effect {
            Effect::Register => self.written(d),
            Effect::Memory | Effect::Pair => {
                if word & (1 << 22) != 0 {
                    self.written(d);
                    if matches!(effect, Effect::Pair) {
                        self.written((word >> 10) & 31);
                    }
                } else if self.comparison.is_some_and(Difference::reads_stack) {
                    self.comparison = None;
                }
            }
            Effect::Subtract(comparison) => {
                self.comparison = Some(comparison);
                if d != ZERO {
                    self.written(d);
                }
            }
            Effect::Flags | Effect::Boundary => {
                self.comparison = None;
                self.literal = None;
            }
            Effect::Branch => self.literal = None,
        }
    }

    pub fn reuse(&self, cmp: Difference, cc: Cc) -> Option<Cc> {
        let prior = self.comparison?;
        if cmp.reads_stack() && !self.empty_successor {
            return None;
        }
        if prior == cmp {
            return Some(cc);
        }
        (prior == Difference(cmp.1, cmp.0)).then(|| cc.swap())
    }
}
