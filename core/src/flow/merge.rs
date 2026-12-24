use super::{exponent, End, Flow, Logic, Node, Term};
use crate::arm::{Gate, Mesh};
use crate::model::Size;
use std::collections::BTreeMap;

const PAIRS: u16 = 63;

#[derive(Clone, Copy, Debug)]
pub(super) struct Turned {
    pub right: bool,
    pub by: u8,
    pub cut: bool,
    pub first: bool,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Joint {
    pub mesh: Mesh,
    pub plain: Term,
    pub shift: Term,
    pub from: Term,
    pub wraps: bool,
    pub turned: Turned,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Arms {
    pub first: Option<Term>,
    pub second: Option<Term>,
    pub next: bool,
    pub turned: bool,
}

impl Flow {
    pub(super) fn arms(&self, k: usize, [x, y]: [Term; 2]) -> Arms {
        let signed = |fact| self.ordered(fact).is_some();
        if matches!(self.blocks[k].end, End::Branch(fact, ..) if signed(fact)) {
            return Arms {
                first: Some(x),
                second: Some(y),
                next: false,
                turned: false,
            };
        }
        let plain = |x: Term| (self.number(x) != Some(0)).then_some(x);
        let before = |x: Term| match self.node(x) {
            Node::Num(1) => Some(None),
            Node::Add(a, n) if self.number(n) == Some(1) => Some(Some(a)),
            _ => None,
        };
        let (first, second, next, turned) = match (before(x), before(y)) {
            (_, Some(a)) => (plain(x), a, true, false),
            (Some(a), None) => (plain(y), a, true, true),
            _ => (plain(x), plain(y), false, false),
        };
        Arms {
            first,
            second,
            next,
            turned,
        }
    }

    fn leaning(&self, x: Term, first: bool) -> Option<(Term, Turned)> {
        let left = |x: Term| match self.node(x) {
            Node::Mul(a, n) => Some((a, n)),
            _ => None,
        };
        let ((from, n), right, cut) = match self.node(x) {
            _ if self.upper(x).is_some() || self.spun(x).is_some() => return None,
            _ if self.insert(x).is_some() => return None,
            Node::Div(a, n) => ((a, n), true, false),
            Node::Wrap(y) => (left(y)?, false, true),
            _ => (left(x)?, false, false),
        };
        let by = self.number(n).and_then(exponent)?;
        let turned = Turned {
            right,
            by,
            cut,
            first,
        };
        (by > 0 && self.number(from).is_none()).then_some((from, turned))
    }

    fn joint(&self, x: Term, uses: &BTreeMap<Term, usize>) -> Option<Joint> {
        if self.upper(x).is_some() || self.spun(x).is_some() || self.carried_sum(x).is_some() {
            return None;
        }
        let (whole, wraps) = match self.node(x) {
            Node::Wrap(y) => (y, true),
            _ => (x, false),
        };
        let (mesh, a, b) = match self.node(whole) {
            Node::Add(a, b) if self.small(b).is_none() => (Mesh::Add, a, b),
            Node::Bits(op, a, b) if !wraps && self.masked(b).is_none() => {
                let gate = match op {
                    Logic::And => Gate::And,
                    Logic::Or => Gate::Or,
                    Logic::Xor => Gate::Xor,
                    _ => return None,
                };
                (Mesh::Gate(gate), a, b)
            }
            _ => return None,
        };
        let only = |x: Term| uses.get(&x) == Some(&1) && !self.wide.contains(&x);
        let (plain, shift, (from, turned)) = [(a, b, false), (b, a, true)]
            .into_iter()
            .filter(|&(_, y, _)| only(y))
            .find_map(|(x, y, first)| Some((x, y, self.leaning(y, first)?)))?;
        Some(Joint {
            mesh,
            plain,
            shift,
            from,
            wraps,
            turned,
        })
    }

    pub(super) fn pair_loads(&self, computed: &mut Vec<Term>, twins: &mut BTreeMap<Term, Term>) {
        for x in computed.clone() {
            let taken = |x: Term| twins.contains_key(&x) || twins.values().any(|&y| y == x);
            if !matches!(self.node(x), Node::Load(..)) || taken(x) {
                continue;
            }
            let mut rest = computed.iter().copied();
            let Some(y) = rest.find(|&y| !taken(y) && self.beside(x, y).is_some()) else {
                continue;
            };
            let index = self.beside(x, y).expect("a pair").0;
            let place = |z: Term| computed.iter().position(|&c| c == z);
            let (Some(px), Some(py)) = (place(x), place(y)) else {
                continue;
            };
            let at = px.min(py);
            let late = place(index).filter(|&p| p > at);
            computed.retain(|&z| z != x && z != y && (late.is_none() || z != index));
            let own = late.map(|_| index);
            computed.splice(at..at, own.into_iter().chain([x, y]));
            twins.insert(x, y);
        }
    }

    pub(super) fn settle_joints(&mut self) {
        self.joints = BTreeMap::new();
        let wanted = self.wanted();
        let mut uses = BTreeMap::<Term, usize>::new();
        let read = wanted.iter().flat_map(|&x| self.operands(x));
        let ends = self.order.iter().flat_map(|&k| self.roots(k));
        for x in read.chain(ends) {
            *uses.entry(x).or_default() += 1;
        }
        let found = wanted.iter().filter(|x| !self.spots.contains_key(x));
        let found = found.filter_map(|&x| Some((x, self.joint(x, &uses)?)));
        self.joints = found.collect();
    }

    pub(super) fn steady(&self, index: Term, size: Size) -> Option<u16> {
        let n = self.number(index)?;
        let whole = !matches!(size, Size::Byte | Size::Quad) && n.is_multiple_of(size.bytes());
        let k = n / size.bytes();
        (whole && k < 4096).then_some(k as u16)
    }

    pub(super) fn beyond(&self, index: Term) -> bool {
        self.steady(index, Size::Double).is_some_and(|k| k > PAIRS)
    }

    pub(super) fn insert(&self, x: Term) -> Option<(Term, u8, u8)> {
        let whole = match self.node(x) {
            Node::Wrap(y) => y,
            _ => x,
        };
        let Node::Mul(low, step) = self.node(whole) else {
            return None;
        };
        let Node::Mod(from, size) = self.node(low) else {
            return None;
        };
        let [by, width] = [step, size].map(|n| self.number(n).and_then(exponent));
        let (by, width) = (by?, width?);
        (by > 0 && width > 0 && by + width < 64).then_some((from, 64 - by, width - 1))
    }

    pub(super) fn distance(&self, b: Term) -> Term {
        match self.node(b) {
            Node::Mod(from, size) if self.number(size) == Some(64) && self.middle(b).is_none() => {
                from
            }
            _ => b,
        }
    }

    pub(super) fn stored(&self, value: Term, size: Size) -> Term {
        let mut out = value;
        while let Node::Mod(from, n) = self.node(out) {
            let whole = self.number(n).and_then(exponent);
            let small = !matches!(size, Size::Double | Size::Quad);
            if !small || whole.is_none_or(|k| u64::from(k) < 8 * size.bytes()) {
                break;
            }
            out = from;
        }
        out
    }

    pub(super) fn middle(&self, x: Term) -> Option<(Term, u8, u8)> {
        let Node::Mod(shifted, size) = self.node(x) else {
            return None;
        };
        let Node::Div(whole, step) = self.node(shifted) else {
            return None;
        };
        if self.upper(shifted).is_some() {
            return None;
        }
        let [low, width] = [step, size].map(|n| self.number(n).and_then(exponent));
        let (low, width) = (low?, width?);
        (low > 0 && width > 0 && low + width < 64).then_some((whole, low, low + width - 1))
    }
}
