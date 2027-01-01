use super::transfer::Scalar;
use super::{derive, Form, Phase, State};
use crate::ir::*;
use crate::tree::{Binary, Type, Unit};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(crate) enum Index {
    Current,
    Ahead(Scalar),
    Behind(Scalar),
}

#[derive(Clone, Copy)]
pub(crate) struct Access {
    pub storage: Slot,
    pub unit: Unit,
    pub index: Index,
}

#[derive(Clone, Copy)]
pub(crate) struct Read {
    pub at: Access,
    pub in_bounds: bool,
}

#[derive(Clone, Copy)]
pub(crate) enum Other {
    Stream(Read),
    Scalar(Scalar),
}

#[derive(Clone, Copy)]
pub(crate) struct Scan {
    pub iteration: Iteration,
    pub left: Read,
    pub right: Other,
    pub active: Comparison,
    pub action: Option<Label>,
    limit: u64,
}

#[derive(Clone, Copy)]
enum Term {
    Index(Index),
    Scalar(Scalar),
    View(Slot),
    Cell(Access),
    Item(Access),
    Test(Comparison, Value, Value),
}

fn bound(entry: &State, it: Iteration, at: Access) -> Option<()> {
    let proves = |goal: Form| {
        let proof = derive(&entry.facts, &goal)?;
        proof.validates(&entry.facts, &goal).then_some(())
    };
    let offset = |x| match x {
        Scalar::Slot(i) => entry.places.get(&i).cloned(),
        Scalar::Literal(n) => Some(Form::lit(n as i128)),
    };
    let extent = entry.places.get(&at.storage)?;
    let high = entry.regs.get(&it.high)?;
    let stop = match at.index {
        Index::Current => high.clone(),
        Index::Ahead(x) => high.plus(&offset(x)?)?,
        Index::Behind(x) => {
            let shift = offset(x)?;
            proves(entry.regs.get(&it.low)?.minus(&shift)?)?;
            high.minus(&shift)?
        }
    };
    proves(extent.minus(&stop)?)
}

pub(crate) fn skips(g: &Graph, mut at: Label, next: Label) -> bool {
    for _ in 0..8 {
        if next == at {
            return true;
        }
        let b = &g.blocks[at];
        if !b.steps.is_empty() || b.unwind.is_some() {
            return false;
        }
        let End::Jump(to) = b.end else {
            return false;
        };
        at = to;
    }
    false
}

fn limit(entry: &State, it: Iteration) -> u64 {
    let hi = entry.get(it.high);
    let mut max = entry.ceiling(&hi);
    if let Some(d) = hi.minus(&entry.get(it.low)) {
        if d.factors.is_empty() && d.constant <= 0 {
            return 0;
        }
        max = max.min(entry.ceiling(&d));
    }
    max
}

fn analyze(g: &Graph, it: Iteration, entry: &State) -> Option<Scan> {
    use Binary::*;
    let mut values = BTreeMap::new();
    let mut at = it.first;
    let mut accesses = 0;
    let mut offsets = 0;
    let mut reads = 0;
    let input = |at| Read {
        at,
        in_bounds: bound(entry, it, at).is_some(),
    };
    for _ in 0..16 {
        let b = &g.blocks[at];
        if b.unwind.is_some() || b.steps.len() > 40 {
            return None;
        }
        let checked = matches!(b.end,End::Branch(t,_,_) if checked_success(b,t).is_some());
        let steps = if checked {
            &b.steps[..b.steps.len() - 2]
        } else {
            b.steps.as_slice()
        };
        let (guard, steps) = match steps.split_last() {
            Some((
                Step {
                    op: Op::Guard(value),
                    error: None,
                    ..
                },
                prefix,
            )) if matches!(b.end,End::Jump(to) if to==it.next) => (Some(*value), prefix),
            _ => (None, steps),
        };
        for (index, s) in steps.iter().enumerate() {
            if s.error.is_some() != (checked && index + 1 == steps.len()) {
                return None;
            }
            let term = match s.op {
                Op::Load(p) if p == it.cursor => Term::Index(Index::Current),
                Op::Load(p) if g.places[p].address.is_none() && g.places[p].home.is_none() => {
                    match g.places[p].ty {
                        Type::View(u, false) if u.unsigned() => Term::View(p),
                        Type::Number(_) => Term::Scalar(Scalar::Slot(p)),
                        _ => return None,
                    }
                }
                Op::Constant(n) => Term::Scalar(Scalar::Literal(n)),
                Op::Fits(v) => {
                    let Term::Scalar(Scalar::Literal(n)) = *values.get(&v)? else {
                        return None;
                    };
                    if n > g.regs[s.value?].ty.maximum() {
                        return None;
                    }
                    Term::Scalar(Scalar::Literal(n))
                }
                Op::Binary(op @ (Add | Sub), x, y)
                    if s.error.is_some() && g.regs[s.value?].ty == WORD =>
                {
                    let shift = match (op, *values.get(&x)?, *values.get(&y)?) {
                        (Add, Term::Index(Index::Current), Term::Scalar(z))
                        | (Add, Term::Scalar(z), Term::Index(Index::Current)) => Index::Ahead(z),
                        (Sub, Term::Index(Index::Current), Term::Scalar(z)) => Index::Behind(z),
                        _ => return None,
                    };
                    offsets += 1;
                    Term::Index(shift)
                }
                Op::Locate(v, i, access)
                    if s.error.is_some() && !access.write && access.extent == 1 =>
                {
                    let Term::View(storage) = *values.get(&v)? else {
                        return None;
                    };
                    let Type::View(unit, false) = g.places[storage].ty else {
                        return None;
                    };
                    let Term::Index(index) = *values.get(&i)? else {
                        return None;
                    };
                    accesses += 1;
                    Term::Cell(Access {
                        storage,
                        index,
                        unit,
                    })
                }
                Op::Read(cell, lane) if lane.order.is_none() && lane.offset == 0 => {
                    let Term::Cell(access) = *values.get(&cell)? else {
                        return None;
                    };
                    if access.unit != lane.unit {
                        return None;
                    }
                    reads += 1;
                    Term::Item(access)
                }
                Op::Binary(op, x, y) if g.regs[x].ty.number() && g.regs[y].ty.number() => {
                    Term::Test(Comparison::from_binary(op)?, x, y)
                }
                _ => return None,
            };
            values.insert(s.value?, term);
        }
        let (test, invert, action) = match b.end {
            End::Jump(_) if guard.is_some() => (guard?, true, None),
            End::Jump(to) => {
                at = to;
                continue;
            }
            End::Branch(_, ok, _) if checked => {
                at = ok;
                continue;
            }
            End::Branch(t, yes, no) => match (skips(g, yes, it.next), skips(g, no, it.next)) {
                (true, false) => (t, true, Some(no)),
                (false, true) => (t, false, Some(yes)),
                _ => return None,
            },
            _ => return None,
        };
        let Term::Test(c, x, y) = *values.get(&test)? else {
            return None;
        };
        let (left, right, op) = match (*values.get(&x)?, *values.get(&y)?) {
            (Term::Item(l), Term::Item(r)) if l.unit == r.unit && x != y => {
                (l, Other::Stream(input(r)), c)
            }
            (Term::Item(l), Term::Scalar(v)) => (l, Other::Scalar(v), c),
            (Term::Scalar(v), Term::Item(r)) => (r, Other::Scalar(v), c.swap()),
            _ => return None,
        };
        let mut spans = 1;
        let mut shifted = usize::from(!matches!(left.index, Index::Current));
        if let Other::Stream(r) = right {
            spans += 1;
            shifted += usize::from(!matches!(r.at.index, Index::Current));
        }
        if accesses != spans || reads != spans || shifted != offsets {
            return None;
        }
        return Some(Scan {
            iteration: it,
            left: input(left),
            right,
            active: if invert { op.invert() } else { op },
            action,
            limit: limit(entry, it),
        });
    }
    None
}

impl Scan {
    pub(crate) fn masked(&self) -> bool {
        self.left.at.unit.width() == 1 && matches!(self.right, Other::Scalar(_))
    }

    pub(crate) fn fits(&self, bytes: usize) -> bool {
        let step = (bytes / self.left.at.unit.width()) as u64;
        let possible = |r: Read| !matches!(r.at.index,Index::Ahead(Scalar::Literal(n))|Index::Behind(Scalar::Literal(n)) if n>u64::MAX-step);
        self.limit >= step
            && possible(self.left)
            && match self.right {
                Other::Stream(r) => possible(r),
                Other::Scalar(Scalar::Literal(n)) => n <= self.left.at.unit.value_type().maximum(),
                Other::Scalar(Scalar::Slot(_)) => true,
            }
    }
}

pub(crate) fn collect(g: &Graph) -> BTreeMap<Label, Scan> {
    let mut scans = BTreeMap::new();
    let mut add = |it: Iteration, entry: &State| {
        if let Some(scan) = analyze(g, it, entry) {
            scans.insert(it.enter, scan);
        }
    };
    if !g.input_checks.is_empty() {
        let inputs = State::entry(g, Phase::Preconditions);
        for check in g.input_checks.values() {
            add(check.iteration, &inputs);
        }
    }
    if !g.iterations.is_empty() {
        let body = State::entry(g, Phase::Body);
        for &it in &g.iterations {
            add(it, &body);
        }
    }
    scans
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Mapping {
    Pattern(super::pattern::Pattern),
    Score(super::score::Score),
}

#[derive(Clone, Copy)]
pub(crate) struct Class {
    pub iteration: Iteration,
    pub input: Read,
    pub slot: Slot,
    pub checked: bool,
    pub map: Mapping,
}

fn classify(g: &Graph, it: Iteration, scan: Option<&Scan>) -> Option<(Slot, Slot, bool, Mapping)> {
    use super::increment::counter;
    if let Some(scan) = scan {
        if !scan.masked()
            || !matches!(scan.right, Other::Scalar(Scalar::Literal(_)))
            || counter(g, scan.action?, it.next).is_some()
        {
            return None;
        }
    } else if let Some(selection) = super::classify::classify(g, it) {
        if let Some(pattern) = super::pattern::Pattern::select(&selection.members) {
            let (slot, checked) = counter(g, selection.action, it.next)?;
            return Some((selection.storage, slot, checked, Mapping::Pattern(pattern)));
        }
    }
    let updates = super::classify::weighted(g, it)?;
    let score = super::score::Score::select(&updates.increments)?;
    Some((updates.storage, updates.slot, true, Mapping::Score(score)))
}

pub(crate) fn classes(g: &Graph, scans: &BTreeMap<Label, Scan>) -> Vec<Class> {
    let mut body = None;
    g.iterations
        .iter()
        .copied()
        .filter_map(|it| {
            let (storage, slot, checked, map) = classify(g, it, scans.get(&it.enter))?;
            let entry = body.get_or_insert_with(|| State::entry(g, Phase::Body));
            if limit(entry, it) < 16 {
                return None;
            }
            let at = Access {
                storage,
                unit: Unit::BYTE,
                index: Index::Current,
            };
            let input = Read {
                at,
                in_bounds: bound(entry, it, at).is_some(),
            };
            Some(Class {
                iteration: it,
                input,
                slot,
                checked,
                map,
            })
        })
        .collect()
}
