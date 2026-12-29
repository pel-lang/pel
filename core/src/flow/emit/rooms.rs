use std::collections::{BTreeMap, BTreeSet};

use super::super::{Cmp, End, Flow, Term};
use super::{Machine, Plan, Segment, Stop};
use crate::arm::Insn;

pub(in crate::flow) const LEAST: usize = 8;
const SPARSE: usize = 4;
const WIDEST: u8 = 7;
const LIMIT: u16 = 1024;

#[derive(Clone, Debug)]
pub(in crate::flow) struct Table {
    pub value: Term,
    pub choices: Vec<(usize, usize)>,
    pub other: (usize, usize),
    pub links: BTreeSet<usize>,
    pub packed: bool,
    pub shift: u8,
    pub base: usize,
}

impl Table {
    pub(super) fn leaves(&self) -> Vec<usize> {
        let mut seen = BTreeSet::new();
        let all = self.choices.iter().map(|c| c.1);
        all.filter(|&to| seen.insert(to)).collect()
    }
}

pub(in crate::flow) fn dense(count: u64, leaves: usize) -> bool {
    count <= u64::from(LIMIT) && count <= (SPARSE * leaves) as u64
}

pub(super) fn wanted() -> bool {
    crate::switch::on("PEL_JUMP")
}

#[derive(Default)]
pub(super) struct Order {
    pub placed: Vec<usize>,
    pub run: BTreeMap<usize, usize>,
    pub inside: BTreeSet<usize>,
}

impl Flow {
    pub(super) fn table(
        &self,
        k: usize,
        plans: &BTreeMap<usize, Plan>,
        fused: &BTreeSet<usize>,
    ) -> Option<Table> {
        self.mapping(k, |j| plans[&j].computed.is_empty() && !fused.contains(&j))
    }

    pub(super) fn mapping(&self, k: usize, allowed: impl Fn(usize) -> bool) -> Option<Table> {
        let End::Branch(fact, ..) = self.blocks[k].end else {
            return None;
        };
        let (value, ..) = self.immediate(fact)?;
        let hollow = |j: usize| {
            let block = &self.blocks[j];
            let plain = block.params.is_empty() && block.items.is_empty();
            let same = matches!(block.end, End::Branch(f, ..) if self.immediate(f).is_some_and(|i| i.0 == value));
            plain
                && same
                && block.entries.len() == 1
                && block.loops == self.blocks[k].loops
                && allowed(j)
        };
        let mut links = BTreeSet::new();
        let mut count = 0;
        let mut pending = vec![k];
        while let Some(j) = pending.pop() {
            let End::Branch(fact, yes, no) = self.blocks[j].end else {
                return None;
            };
            let (_, op, n) = self.immediate(fact)?;
            count = count.max(match op {
                Cmp::Eq | Cmp::Ne => n + 1,
                _ => n,
            });
            for to in [yes, no] {
                if hollow(to) && links.insert(to) {
                    pending.push(to);
                }
            }
        }
        if links.len() + 1 < LEAST || count > LIMIT {
            return None;
        }
        let walk = |x: u16| {
            let mut at = k;
            loop {
                let End::Branch(fact, yes, no) = self.blocks[at].end else {
                    return None;
                };
                let (_, op, n) = self.immediate(fact)?;
                let holds = match op {
                    Cmp::Eq => x == n,
                    Cmp::Ne => x != n,
                    Cmp::Lt => x < n,
                    _ => x >= n,
                };
                let to = if holds { yes } else { no };
                if !links.contains(&to) {
                    return Some((at, to));
                }
                at = to;
            }
        };
        let choices = (0..count).map(walk).collect::<Option<Vec<_>>>()?;
        let other = walk(count)?;
        let table = Table {
            value,
            choices,
            other,
            links,
            packed: false,
            shift: 0,
            base: 0,
        };
        let leaves = table.leaves();
        let distinct = leaves.len();
        let entered = leaves.iter().all(|&to| self.blocks[to].params.is_empty());
        let dense = dense(u64::from(count), distinct);
        (distinct >= LEAST && dense && entered).then_some(table)
    }

    pub(super) fn arrange(
        &self,
        placed: Vec<usize>,
        tables: &BTreeMap<usize, Table>,
        fused: &BTreeSet<usize>,
        apart: &BTreeSet<usize>,
    ) -> Order {
        if tables.is_empty() {
            return Order {
                run: placed.iter().map(|&k| (k, 0)).collect(),
                placed,
                inside: BTreeSet::new(),
            };
        }
        let links = tables.values().flat_map(|t| t.links.iter().copied());
        let links = links.collect::<BTreeSet<_>>();
        let heads = tables.iter().flat_map(|(k, t)| {
            let own = move |to: &usize| {
                let mut from = self.blocks[*to].entries.iter();
                from.all(|j| j == k || t.links.contains(j))
            };
            t.leaves().into_iter().filter(own)
        });
        let heads = heads.collect::<BTreeSet<_>>();
        let mut runs = Vec::<Vec<usize>>::new();
        let mut recent = Vec::<usize>::new();
        for k in placed.into_iter().filter(|k| !links.contains(k)) {
            let joined = recent
                .iter()
                .any(|&j| !tables.contains_key(&j) && self.blocks[j].targets().contains(&k));
            match runs.last_mut() {
                Some(run) if joined && !heads.contains(&k) => run.push(k),
                _ => {
                    runs.push(vec![k]);
                    recent.clear();
                }
            }
            if !fused.contains(&k) {
                recent.clear();
            }
            recent.push(k);
        }
        let starts = runs.iter().enumerate().map(|(i, run)| (run[0], i));
        let starts = starts.collect::<BTreeMap<_, _>>();
        let fits = |to: &usize| {
            heads.contains(to)
                && !apart.contains(to)
                && starts.get(to).is_some_and(|&i| {
                    let mut own = runs[i].iter();
                    !own.any(|k| tables.contains_key(k))
                })
        };
        let inside = tables.values().flat_map(Table::leaves);
        let inside = inside.filter(fits).collect::<BTreeSet<_>>();
        let mut order = Order::default();
        let push = |order: &mut Order, i: usize| {
            order.placed.extend(&runs[i]);
            order.run.extend(runs[i].iter().map(|&k| (k, i)));
        };
        for i in 0..runs.len() {
            if inside.contains(&runs[i][0]) {
                continue;
            }
            push(&mut order, i);
            let last = runs[i][runs[i].len() - 1];
            let Some(table) = tables.get(&last) else {
                continue;
            };
            order.placed.extend(&table.links);
            order.run.extend(table.links.iter().map(|&k| (k, i)));
            for to in table.leaves().into_iter().filter(|to| inside.contains(to)) {
                push(&mut order, starts[&to]);
            }
        }
        order.inside = inside;
        order
    }

    pub(super) fn leap(&self, m: &mut Machine, k: usize, table: &Table) -> Result<(), Stop> {
        let r = m.grab(table.value)?;
        let d = m.free(Term(usize::MAX))?;
        m.code.extend([
            Insn::Cmpi(r, table.choices.len() as u16),
            Insn::Bhs(table.other.1 as u32),
            Insn::Base(d, k as u32),
            Insn::Hop(d, d, r, 0),
            Insn::Leap(d),
        ]);
        Ok(())
    }
}

pub(super) fn furnish(
    order: &Order,
    segments: &mut BTreeMap<usize, Segment>,
) -> Result<(), BTreeSet<usize>> {
    let mut lengths = BTreeMap::<usize, usize>::new();
    for (k, i) in &order.run {
        *lengths.entry(*i).or_default() += segments[k].code.len();
    }
    let size = |to: &usize| 4 * lengths[&order.run[to]];
    let roots = segments
        .iter()
        .filter(|(_, s)| s.table.as_ref().is_some_and(|t| !t.packed));
    let roots = roots.map(|(&k, _)| k).collect::<Vec<_>>();
    let mut outside = BTreeSet::new();
    let mut shifts = BTreeMap::new();
    for &k in &roots {
        let leaves = segments[&k].table.as_ref().expect("a table").leaves();
        let inside = leaves.iter().filter(|to| order.inside.contains(to));
        let inside = inside.copied().collect::<Vec<_>>();
        let over = |shift: u8| inside.iter().filter(move |to| size(to) > 1 << shift);
        let enough = |shift: &u8| 8 * over(*shift).count() <= leaves.len();
        let shift = (2..=WIDEST).find(enough).unwrap_or(WIDEST);
        outside.extend(over(shift).copied());
        shifts.insert(k, shift);
    }
    if !outside.is_empty() {
        return Err(outside);
    }
    let mut places = order.placed.iter().copied().peekable();
    let mut at = 0;
    while let Some(k) = places.next() {
        at += 4 * segments[&k].code.len();
        let Some(&shift) = shifts.get(&k) else {
            continue;
        };
        let mut table = segments[&k].table.clone().expect("a table");
        while places.next_if(|j| table.links.contains(j)).is_some() {}
        table.base = at.next_multiple_of(16);
        table.shift = shift;
        let mut last = k;
        let mut seen = BTreeSet::new();
        for (i, &(_, to)) in table.choices.iter().enumerate() {
            let spot = table.base + (i << shift);
            let code = &mut segments.get_mut(&last).expect("a segment").code;
            while at < spot {
                code.push(Insn::Hole);
                at += 4;
            }
            if !order.inside.contains(&to) || !seen.insert(to) {
                code.push(Insn::Jump(to as u32));
                at += 4;
                continue;
            }
            while let Some(j) = places.next_if(|j| order.run[j] == order.run[&to]) {
                at += 4 * segments[&j].code.len();
                last = j;
            }
        }
        let segment = segments.get_mut(&k).expect("a segment");
        for op in &mut segment.code {
            if let Insn::Hop(.., s) = op {
                *s = shift;
            }
        }
        segment.table = Some(table);
    }
    Ok(())
}
