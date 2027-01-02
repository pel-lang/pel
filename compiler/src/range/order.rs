use super::{outgoing, Atom, Form, State};
use crate::ir::*;
use crate::tree::{Binary, Type};
use std::collections::{BTreeMap, VecDeque};

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Key {
    Local(Slot),
    Saved(Value),
}
use Key::{Local, Saved};

#[derive(Default, Clone)]
pub(super) struct Bounds(BTreeMap<(Key, Key), bool>);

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

    fn relate(&mut self, a: Key, b: Key, strict: bool) {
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

    fn assume(&mut self, op: Binary, a: Key, b: Key, taken: bool) {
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

    fn forget(&mut self, key: Key) {
        self.0.retain(|&(x, y), _| x != key && y != key);
    }

    fn bind(&mut self, key: Key, from: Option<Key>) {
        if from == Some(key) {
            return;
        }
        self.forget(key);
        if let Some(other) = from {
            self.relate(key, other, false);
            self.relate(other, key, false);
        }
    }

    pub(super) fn seed(&self, state: &mut State) {
        for (&(a, b), &strict) in &self.0 {
            let mut term = |key| match key {
                Saved(v) => state.get(v),
                Local(p) => state
                    .places
                    .entry(p)
                    .or_insert_with(|| Form::argument(Atom::Place(p)))
                    .clone(),
            };
            let (x, y) = (term(a), term(b));
            if let Some(f) = if strict { y.greater(&x) } else { y.minus(&x) } {
                state.bound(f);
            }
        }
    }
}

type Test = (Binary, Key, Key);

#[derive(Default)]
struct Transfer {
    changes: Vec<(Key, Option<Key>)>,
    branch: Option<Test>,
    success: Vec<Test>,
}

struct Names<'a> {
    direct: &'a [bool],
    saved: &'a [bool],
    reads: BTreeMap<Value, Key>,
    transfer: Transfer,
}

impl Names<'_> {
    fn key(&self, v: Value) -> Option<Key> {
        if self.saved[v] {
            Some(Saved(v))
        } else {
            self.reads.get(&v).copied()
        }
    }

    fn modify(&mut self, p: Slot, value: Option<Value>) {
        if !self.direct[p] {
            return;
        }
        let source = value.and_then(|v| self.key(v));
        if source == Some(Local(p)) {
            return;
        }
        self.transfer.changes.push((Local(p), source));
        self.reads.retain(|_, k| *k != Local(p));
        if let Some(v) = value {
            self.reads.entry(v).or_insert(Local(p));
        }
    }

    fn apply(&mut self, step: &Step) {
        let mut source = None;
        match &step.op {
            Op::Load(p) if self.direct[*p] => source = Some(Local(*p)),
            Op::Len(v) => source = self.key(*v),
            Op::Bind(p, v) => self.modify(*p, Some(*v)),
            Op::Call(_, args) | Op::Foreign(args) => {
                for arg in args {
                    if let Actual::Edit(p) | Actual::Transfer(p) | Actual::Out(p) = *arg {
                        self.modify(p, None)
                    }
                }
            }
            Op::Drop(p)
            | Op::New(p)
            | Op::LocalArray(p, _)
            | Op::Release(p)
            | Op::Resize(p, _)
            | Op::Project(p)
            | Op::Vacant(p)
            | Op::Adopt(p) => self.modify(*p, None),
            Op::Move(a, b) | Op::Take(a, b) | Op::Install(a, b) => {
                self.modify(*a, None);
                self.modify(*b, None);
            }
            _ => {}
        }
        if let Some(v) = step.value {
            if self.saved[v] {
                self.transfer.changes.push((Saved(v), source));
            } else if let Some(key) = source {
                self.reads.insert(v, key);
            }
        }
    }

    fn assume(&mut self, op: Binary, a: Value, b: Value) {
        if let (Some(a), Some(b)) = (self.key(a), self.key(b)) {
            self.transfer.success.push((op, a, b))
        }
    }

    fn finish(mut self, block: &Block) -> Transfer {
        for step in &block.steps {
            self.apply(step)
        }
        let End::Branch(test, _, _) = block.end else {
            return self.transfer;
        };
        if let Some(step) = super::checked_success(block, test) {
            match step.op {
                Op::Resize(p, n) if self.direct[p] => {
                    if let Some(x) = self.key(n) {
                        self.transfer.success.push((Binary::Eq, Local(p), x));
                    }
                }
                Op::Part(view, low, high) => {
                    self.assume(Binary::Le, low, high);
                    self.assume(Binary::Le, high, view);
                }
                Op::Locate(view, i, access) if access.extent > 0 => {
                    self.assume(Binary::Lt, i, view)
                }
                Op::Binary(Binary::Sub, a, b) => self.assume(Binary::Le, b, a),
                _ => {}
            }
        } else if let Some(Step {
            op: Op::Binary(op, x, y),
            value: Some(v),
            ..
        }) = block.steps.last()
        {
            if *v == test {
                self.transfer.branch = self.key(*x).zip(self.key(*y)).map(|(a, b)| (*op, a, b));
            }
        }
        self.transfer
    }
}

fn transfers(g: &Graph) -> Vec<Transfer> {
    let direct = g
        .places
        .iter()
        .enumerate()
        .map(|(i, p)| {
            matches!(p.ty, Type::Number(_) | Type::View(..) | Type::Buffer(_))
                && p.address.is_none()
                && p.home.is_none()
                && !g.sig.by_address.get(i).copied().unwrap_or(false)
        })
        .collect::<Vec<_>>();
    let mut saved = vec![false; g.regs.len()];
    for it in &g.iterations {
        saved[it.high] = true;
    }
    g.blocks
        .iter()
        .map(|b| {
            Names {
                direct: &direct,
                saved: &saved,
                reads: BTreeMap::new(),
                transfer: Transfer::default(),
            }
            .finish(b)
        })
        .collect()
}

fn input_order(f: &Form) -> Option<(Slot, Slot, bool)> {
    if f.factors.len() != 2 || f.constant > 0 {
        return None;
    }
    let mut low = None;
    let mut high = None;
    for (&atom, &coefficient) in &f.factors {
        let Atom::Input(i) = atom else { return None };
        match coefficient {
            -1 => low = Some(i),
            1 => high = Some(i),
            _ => return None,
        }
    }
    Some((low?, high?, f.constant < 0))
}

pub(super) fn incoming(g: &Graph, body: &State) -> Vec<Option<Bounds>> {
    let mut entries = vec![None; g.blocks.len()];
    entries[0] = Some(Bounds::default());
    let transfers = transfers(g);
    let mut pending = VecDeque::from([0]);
    while let Some(i) = pending.pop_front() {
        let block = &g.blocks[i];
        let mut state = entries[i].clone().unwrap();
        let transfer = &transfers[i];
        for &(key, from) in &transfer.changes {
            state.bind(key, from);
        }
        if i == g.body.0 {
            for (a, b, strict) in body.facts.iter().filter_map(input_order) {
                if body.places.contains_key(&a) && body.places.contains_key(&b) {
                    state.relate(Local(a), Local(b), strict);
                }
            }
        }
        for (edge, j) in outgoing(block.end).into_iter().enumerate() {
            let mut next = state.clone();
            if let Some((op, a, b)) = transfer.branch {
                next.assume(op, a, b, edge == 0);
            }
            if edge == 0 {
                for &(op, a, b) in &transfer.success {
                    next.assume(op, a, b, true);
                }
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
