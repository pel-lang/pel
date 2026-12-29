use super::super::super::{Arithmetic, Size};
use super::{Argument, Generated, Input, LONGEST, STEPS};
use crate::model::Cmp;
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy)]
pub(super) enum Source {
    Fixed,
    Word(usize),
    Length(usize),
    Cell(usize, u64, Option<Size>),
    Math(usize, Arithmetic, usize),
    Predicate(usize, Cmp, usize),
}

#[derive(Clone, Copy)]
pub(super) struct Node {
    pub value: u128,
    pub source: Source,
}

#[derive(Clone, Copy)]
pub(super) enum Priority {
    Repair,
    Branch(u64),
    Check,
    Access,
}

impl Priority {
    fn rank(self) -> usize {
        match self {
            Self::Repair => 0,
            Self::Branch(_) => 1,
            Self::Check => 2,
            Self::Access => 3,
        }
    }
}

struct Candidate {
    goal: Priority,
    args: Vec<Argument>,
}

pub(super) struct Search {
    pending: [VecDeque<Candidate>; 4],
    pub visited: BTreeSet<u64>,
    pub fuel: usize,
}

impl Search {
    pub(super) fn new() -> Self {
        Self {
            pending: Default::default(),
            visited: BTreeSet::new(),
            fuel: STEPS,
        }
    }

    pub(super) fn pending(&self) -> bool {
        self.pending.iter().any(|queue| !queue.is_empty())
    }

    pub(super) fn next(&mut self) -> Option<Vec<Argument>> {
        for queue in &mut self.pending {
            while let Some(candidate) = queue.pop_front() {
                if matches!(candidate.goal, Priority::Branch(k) if self.visited.contains(&k)) {
                    continue;
                }
                return Some(candidate.args);
            }
        }
        None
    }

    fn submit(&mut self, goal: Priority, args: Vec<Argument>) {
        let queue = &mut self.pending[goal.rank()];
        if queue.len() >= 64 {
            queue.pop_back();
        }
        queue.push_front(Candidate { goal, args });
    }
}

pub(super) struct Trace<'a> {
    pub model: &'a Generated,
    pub values: &'a [Argument],
    pub search: &'a mut Search,
    pub nodes: Vec<Node>,
    pub fuel: usize,
    pub path: u64,
}

impl Trace<'_> {
    pub fn node(&mut self, n: impl Into<u128>, source: Source) -> usize {
        self.nodes.push(Node {
            value: n.into(),
            source,
        });
        self.nodes.len() - 1
    }

    fn edit(&mut self, slot: usize, kind: Source, target: u128, goal: Priority) {
        let input = &self.model.params[slot];
        let mut args = self.values.to_vec();
        match (kind, input, &mut args[slot]) {
            (Source::Word(_), Input::Scalar(word), value) => {
                let shape = word.shape();
                let n = target.min(u128::from(shape.most())) as u64;
                let Ok(scalar) = Argument::scalar(shape, n) else {
                    return;
                };
                *value = scalar;
            }
            (Source::Length(_), Input::Slice(s), Argument::Slice(data)) => {
                let max = LONGEST / s.size.bytes() - 1;
                if target > u128::from(max) {
                    return;
                }
                data.resize(target as u64);
            }
            (Source::Cell(_, at, wide), Input::Slice(s), Argument::Slice(data)) => {
                let value = target.min(wide.unwrap_or(s.size).limit() - 1) as u64;
                if let Some(width) = wide {
                    for i in 0..width.bytes() {
                        let Some(index) = at.checked_add(i) else {
                            return;
                        };
                        if !data.change(index, (value >> (8 * i)) & 255) {
                            return;
                        }
                    }
                } else if !data.change(at, value) {
                    return;
                }
            }
            _ => return,
        }
        if args != self.values {
            self.search.submit(goal, args);
        }
    }

    pub fn wish(&mut self, id: usize, target: u128, goal: Priority, depth: usize) {
        if depth >= 24 || self.fuel == 0 {
            return;
        }
        let node = self.nodes[id];
        if node.value == target {
            return;
        }
        self.fuel -= 1;
        match node.source {
            Source::Word(slot) | Source::Length(slot) | Source::Cell(slot, ..) => {
                self.edit(slot, node.source, target, goal);
            }
            Source::Fixed => (),
            Source::Predicate(a, cmp, b) => {
                let test = if target == 0 { cmp.invert() } else { cmp };
                self.satisfy(a, test, b, goal, depth + 1);
            }
            Source::Math(a, op, b) => {
                let x = self.nodes[a].value;
                let y = self.nodes[b].value;
                let [left, right] = inverse(x, op, y, target);
                if let Some(v) = right {
                    self.wish(b, v, goal, depth + 1);
                }
                if let Some(v) = left {
                    self.wish(a, v, goal, depth + 1);
                }
            }
        }
    }

    pub fn satisfy(&mut self, a: usize, cmp: Cmp, b: usize, goal: Priority, depth: usize) {
        for (id, op, other) in [(b, cmp.reverse(), a), (a, cmp, b)] {
            let want = self.nodes[other].value;
            let value = match op {
                Cmp::Eq | Cmp::Le | Cmp::Ge => Some(want),
                Cmp::Gt => want.checked_add(1),
                Cmp::Lt => want.checked_sub(1),
                Cmp::Ne => Some(if want == 0 { 1 } else { want - 1 }),
            };
            if let Some(v) = value {
                self.wish(id, v, goal, depth);
            }
        }
    }
}

fn inverse(x: u128, op: Arithmetic, y: u128, z: u128) -> [Option<u128>; 2] {
    use Arithmetic::*;
    let q = |n: u128| (n != 0).then(|| z.div_ceil(n));
    match op {
        Add => [z.checked_sub(y), z.checked_sub(x)],
        Sub => [z.checked_add(y), x.checked_sub(z)],
        WrappingAdd => [
            Some((z as u64).wrapping_sub(y as u64).into()),
            Some((z as u64).wrapping_sub(x as u64).into()),
        ],
        WrappingSub => [
            Some((z as u64).wrapping_add(y as u64).into()),
            Some((x as u64).wrapping_sub(z as u64).into()),
        ],
        Mul | WrappingMul => [q(y), q(x)],
        Div if y != 0 => [
            z.checked_mul(y).and_then(|v| v.checked_add(x % y)),
            x.checked_div(z),
        ],
        Rem if z < y => [(x - x % y).checked_add(z), None],
        And => [Some((x & !y) | z), Some((y & !x) | z)],
        Or => [Some((x & y) | (z & !y)), Some((y & x) | (z & !x))],
        Xor => [Some(z ^ y), Some(z ^ x)],
        Not => [Some(u128::from(!(z as u64))), None],
        Shl if y < 64 => [Some(z >> y), None],
        Shr if y < 64 => [Some((z << y) | (x & ((1 << y) - 1))), None],
        Swap => [Some(u128::from((z as u64).swap_bytes())), None],
        Rotate => [Some(u128::from((z as u32).rotate_right(y as u32))), None],
        _ => [None, None],
    }
}
