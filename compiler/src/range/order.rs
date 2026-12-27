use super::{outgoing, Atom, Form, State};
use crate::ir::*;
use crate::tree::{Binary, Type};
use std::collections::{BTreeMap, VecDeque};

#[derive(Default, Clone)]
pub(super) struct Bounds(BTreeMap<(Slot, Slot), bool>);

impl Bounds {
    fn restrict(&mut self, other: &Self) -> bool {
        let mut change = false;
        self.0.retain(|pair, strict| {
            let Some(&common) = other.0.get(pair) else {
                change = true;
                return false;
            };
            change |= *strict && !common;
            *strict &= common;
            true
        });
        change
    }

    fn relate(&mut self, a: Slot, b: Slot, strict: bool) {
        if a == b {
            return;
        }
        let mut left = vec![(a, false)];
        let mut right = vec![(b, false)];
        for (&(x, y), &lt) in &self.0 {
            if y == a {
                left.push((x, lt));
            }
            if x == b {
                right.push((y, lt));
            }
        }
        for (x, u) in left {
            for &(y, v) in &right {
                if self.0.len() >= 96 {
                    return;
                }
                if x != y {
                    *self.0.entry((x, y)).or_default() |= strict || u || v;
                }
            }
        }
    }

    fn assume(&mut self, op: Binary, a: Slot, b: Slot, taken: bool) {
        use Binary::*;
        match (op, taken) {
            (Lt, true) | (Ge, false) => self.relate(a, b, true),
            (Le, true) | (Gt, false) => self.relate(a, b, false),
            (Gt, true) | (Le, false) => self.relate(b, a, true),
            (Ge, true) | (Lt, false) => self.relate(b, a, false),
            (Eq, true) | (Ne, false) => {
                self.relate(a, b, false);
                self.relate(b, a, false);
            }
            _ => {}
        }
    }

    fn transfer(&mut self, block: &Block, track: &[bool]) -> Option<(Binary, Slot, Slot)> {
        let mut aliases = BTreeMap::<Value, Slot>::new();
        for s in &block.steps {
            match s.op {
                Op::Load(p) if track[p] => {
                    aliases.insert(s.value?, p);
                }
                Op::Len(v) => {
                    if let Some(&p) = aliases.get(&v) {
                        aliases.insert(s.value?, p);
                    }
                }
                Op::Bind(p, v) if track[p] => {
                    let source = aliases.get(&v).copied();
                    if source == Some(p) {
                        continue;
                    }
                    self.0.retain(|&(a, b), _| a != p && b != p);
                    aliases.retain(|_, q| *q != p);
                    if let Some(q) = source {
                        self.relate(p, q, false);
                        self.relate(q, p, false);
                    } else {
                        aliases.insert(v, p);
                    }
                }
                _ => {}
            }
        }
        let End::Branch(test, _, _) = block.end else {
            return None;
        };
        let s = block.steps.last()?;
        let Op::Binary(op, x, y) = s.op else {
            return None;
        };
        if s.value != Some(test) {
            return None;
        }
        Some((op, *aliases.get(&x)?, *aliases.get(&y)?))
    }

    pub(super) fn seed(&self, state: &mut State) {
        for (&(a, b), &strict) in &self.0 {
            let mut term = |p| {
                state
                    .places
                    .entry(p)
                    .or_insert_with(|| Form::argument(Atom::Place(p)))
                    .clone()
            };
            let (x, y) = (term(a), term(b));
            if let Some(f) = if strict { y.greater(&x) } else { y.minus(&x) } {
                state.bound(f);
            }
        }
    }
}

fn direct(g: &Graph) -> Vec<bool> {
    let mut track = g
        .places
        .iter()
        .enumerate()
        .map(|(i, p)| {
            matches!(p.ty, Type::Number(_) | Type::View(..))
                && p.address.is_none()
                && p.home.is_none()
                && !g.sig.by_address.get(i).copied().unwrap_or(false)
        })
        .collect::<Vec<_>>();
    for s in g.blocks.iter().flat_map(|b| &b.steps) {
        match &s.op {
            Op::Call(_, args) | Op::Foreign(args) => {
                for arg in args {
                    if let Actual::Edit(p) | Actual::Transfer(p) | Actual::Out(p) = *arg {
                        track[p] = false;
                    }
                }
            }
            Op::Drop(p)
            | Op::New(p)
            | Op::Release(p)
            | Op::Resize(p, _)
            | Op::Project(p)
            | Op::Vacant(p)
            | Op::Adopt(p) => track[*p] = false,
            Op::Move(a, b) | Op::Install(a, b) => {
                track[*a] = false;
                track[*b] = false;
            }
            _ => {}
        }
    }
    track
}

pub(super) fn incoming(g: &Graph) -> Vec<Option<Bounds>> {
    let mut entries = vec![None; g.blocks.len()];
    entries[0] = Some(Bounds::default());
    let track = direct(g);
    let mut pending = VecDeque::from([0]);
    while let Some(i) = pending.pop_front() {
        let block = &g.blocks[i];
        let mut state = entries[i].clone().unwrap();
        let test = state.transfer(block, &track);
        for (edge, j) in outgoing(block.end).into_iter().enumerate() {
            let mut next = state.clone();
            if let Some((op, a, b)) = test {
                next.assume(op, a, b, edge == 0);
            }
            if let Some(prior) = &mut entries[j] {
                if !prior.restrict(&next) {
                    continue;
                }
            } else {
                entries[j] = Some(next);
            }
            pending.push_back(j);
        }
    }
    entries
}
