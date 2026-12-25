use super::{Place, Search, Seen, Turn, WIDTH};
use crate::flow::act::Act;
use crate::flow::turn::{Test, Value, Write};
use crate::flow::{Fact, Flow, Node, Term};
use crate::model::{Cmp, Region, Size};
use std::collections::{BTreeMap, BTreeSet};

const READS: u64 = 4;
const LEAST: u64 = 4;

#[derive(Clone, Copy)]
pub(super) struct Run {
    pub start: Term,
    pub turns: u64,
    pub part: u64,
}

#[derive(Clone, Copy)]
pub(super) struct Field {
    region: Region,
    pub base: Term,
    pub stride: u64,
    spot: u64,
    size: Size,
}

pub(super) struct Shape {
    pub size: Size,
    pub cell: Size,
    pub fields: BTreeMap<Term, Field>,
}

impl Search {
    pub(super) fn records(&self) -> bool {
        !self.fields.is_empty()
    }

    pub(super) fn turns(&self) -> u64 {
        WIDTH / self.cell.bytes()
    }

    pub(super) fn halves(&self) -> bool {
        let least = self.fields.values().map(|f| f.stride).min();
        let long = least.is_some_and(|by| self.turns() / 2 * by >= LEAST);
        self.size != self.cell && long && !self.rewrites()
    }

    fn rewrites(&self) -> bool {
        let read = |r: Region| self.fields.values().any(|f| f.region == r);
        self.writes.iter().any(|w| read(w.region))
    }
}

impl Flow {
    fn split_place(&mut self, at: Term) -> (Term, u64) {
        let none = (at, 0);
        match self.node(at) {
            Node::Num(n) => (self.constant(0), n),
            Node::Add(a, b) => {
                let ((a, n), (b, m)) = (self.split_place(a), self.split_place(b));
                match n.checked_add(m) {
                    Some(n) => (self.term(Node::Add(a, b)), n),
                    None => none,
                }
            }
            Node::Mul(a, b) => {
                let (x, unit, by) = match (self.number(a), self.number(b)) {
                    (_, Some(by)) => (a, b, by),
                    (Some(by), _) => (b, a, by),
                    _ => return none,
                };
                let (x, n) = self.split_place(x);
                match n.checked_mul(by) {
                    Some(n) => (self.term(Node::Mul(x, unit)), n),
                    None => none,
                }
            }
            _ => none,
        }
    }

    pub(super) fn quotients(&mut self, known: &[Fact]) -> Vec<Fact> {
        let mut left = known.iter().flat_map(|f| [f.0, f.2]).collect::<Vec<_>>();
        let mut seen = BTreeSet::new();
        let mut found = Vec::new();
        while let Some(x) = left.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.node(x) {
                Node::Div(a, k) if self.number(k).is_some_and(|k| k > 0) => {
                    let whole = self.term(Node::Mul(x, k));
                    found.push(Fact(whole, Cmp::Le, a));
                }
                Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => left.extend([a, b]),
                _ => {}
            }
        }
        found
    }

    fn field(&mut self, own: Term, x: Term) -> Option<Field> {
        let Node::Load(_, region, at, size) = self.node(x) else {
            return None;
        };
        let steps = [1, 2, 4, 8, 16];
        let stride = steps.into_iter().find(|&by| self.strides(own, at, by))?;
        let (rest, n) = self.split_place(at);
        let spot = n % stride;
        let start = self.constant(n - spot);
        let base = self.term(Node::Add(rest, start));
        (spot + size.bytes() <= stride).then_some(Field {
            region,
            base,
            stride,
            spot,
            size,
        })
    }

    pub(super) fn record_shape(
        &mut self,
        own: Term,
        (seen, writes, stop): (&Seen, &[Write], &Test),
    ) -> Option<Shape> {
        let cell = writes.first().map(|w| w.size);
        if *stop != Test::No || writes.iter().any(|w| Some(w.size) != cell) {
            return None;
        }
        let mut fields = BTreeMap::new();
        for &x in &seen.loads {
            let field = self.field(own, x)?;
            let Node::Load(_, _, at, _) = self.node(x) else {
                return None;
            };
            let mut same = writes.iter().filter(|w| w.region == field.region);
            if same.any(|w| w.at != at || field.stride != w.size.bytes()) {
                return None;
            }
            fields.insert(x, field);
        }
        let rooms = seen.rooms.iter().copied();
        let sizes = rooms.chain(fields.values().map(|f| f.size)).chain(cell);
        let widest = fields.values().map(|f| f.stride / READS).max()?;
        let least = sizes.map(Size::bytes).max()?.max(widest);
        let all = [Size::Byte, Size::Half, Size::Word];
        let size = all.into_iter().find(|s| s.bytes() >= least)?;
        let lane = size.bytes();
        let cell = cell.unwrap_or(size);
        let whole = |f: &Field| {
            let inside = f.spot % lane + f.size.bytes() <= lane;
            let wide = f.stride >= lane && f.stride <= READS * lane && inside;
            wide || f.stride < lane && WIDTH / cell.bytes() * f.stride >= LEAST
        };
        let good = !fields.is_empty() && fields.values().all(whole);
        good.then_some(Shape { size, cell, fields })
    }

    pub(super) fn field_lanes(&mut self, turn: &Turn, field: Field, at: Term, x: Term) -> Term {
        let size = turn.search.size;
        let zero = self.constant(0);
        let lane = size.bytes();
        let Node::Load(memory, _, _, _) = self.node(x) else {
            unreachable!("a read field");
        };
        if field.stride < lane {
            return self.widened_lanes(turn, field, memory);
        }
        let mut parts = Vec::new();
        for k in 0..field.stride / lane {
            let by = self.constant(k * WIDTH);
            let from = self.term(Node::Add(field.base, by));
            parts.push(self.block_at(turn, (memory, field.region, from), at));
        }
        let mut which = field.spot / lane;
        while parts.len() > 1 {
            let act = [Act::Even, Act::Odd][usize::from(which % 2 == 1)];
            let pairs = parts.chunks(2).map(|p| [p[0], p[1], zero]);
            let pairs = pairs.collect::<Vec<_>>();
            let lanes = pairs
                .into_iter()
                .map(|p| self.lane_of(turn.block, act, size, p));
            parts = lanes.collect();
            which /= 2;
        }
        self.cut_field(turn, parts[0], (field, field.spot % lane, lane))
    }

    fn cut_field(
        &mut self,
        turn: &Turn,
        mut out: Term,
        (field, shift, known): (Field, u64, u64),
    ) -> Term {
        let size = turn.search.size;
        let zero = self.constant(0);
        if shift > 0 {
            let act = Act::Right(u8::try_from(8 * shift).expect("a small shift"));
            out = self.lane_of(turn.block, act, size, [out, zero, zero]);
        }
        if shift + field.size.bytes() < known {
            let most = u64::try_from(field.size.limit() - 1).expect("a small size");
            let most = self.constant(most);
            let most = self.splat(turn, most);
            out = self.lane_of(turn.block, Act::And, size, [out, most, zero]);
        }
        out
    }

    fn widened_lanes(&mut self, turn: &Turn, field: Field, memory: Term) -> Term {
        let search = turn.search;
        let run = turn.run.expect("a run of turns");
        let zero = self.constant(0);
        let (lane, stride) = (search.size.bytes(), field.stride);
        let bytes = WIDTH.min(run.turns * stride);
        let parts = bytes * lane / (WIDTH * stride);
        let from = self.moved_by(run.start, run.part / parts * (bytes / stride));
        let place = (memory, field.region, field.base);
        let mut out = match bytes {
            WIDTH => self.block_at(turn, place, from),
            _ => {
                let size = match bytes {
                    8 => Size::Double,
                    _ => Size::Word,
                };
                let part = self.read_at(turn, place, from, size);
                self.typed_part(turn, part, size);
                self.lane_of(turn.block, Act::Join, search.size, [part, zero, zero])
            }
        };
        let none = self.splat(turn, zero);
        let mut left = lane / stride;
        let sizes = [Size::Byte, Size::Half];
        for size in sizes.into_iter().filter(|s| s.bytes() >= stride) {
            if left == 1 {
                break;
            }
            left /= 2;
            let high = run.part % parts / left % 2 == 1;
            let act = [Act::ZipLow, Act::ZipHigh][usize::from(high)];
            out = self.lane_of(turn.block, act, size, [out, none, zero]);
        }
        self.cut_field(turn, out, (field, field.spot, stride))
    }

    fn packed(&mut self, turn: &Turn, value: &Value, (starts, turns): (&[Term], u64)) -> Term {
        let search = turn.search;
        let zero = self.constant(0);
        let lanes = search.lanes();
        let mut parts = Vec::new();
        for start in starts {
            for part in 0..turns / lanes {
                let at = self.moved_by(*start, part * lanes);
                let run = Run {
                    start: *start,
                    turns,
                    part,
                };
                let here = Turn {
                    place: Place::Whole(at),
                    run: Some(run),
                    ..turn.inside(turn.block)
                };
                parts.push(self.lifted(&here, value));
            }
        }
        let mut size = search.size;
        while parts.len() > 1 {
            size = match size {
                Size::Word => Size::Half,
                _ => Size::Byte,
            };
            let pairs = parts.chunks(2).map(|p| [p[0], p[1], zero]);
            let pairs = pairs.collect::<Vec<_>>();
            let lanes = pairs
                .into_iter()
                .map(|p| self.lane_of(turn.block, Act::Even, size, p));
            parts = lanes.collect();
        }
        parts[0]
    }

    fn moved_by(&mut self, at: Term, count: u64) -> Term {
        let by = self.constant(count);
        self.term(Node::Add(at, by))
    }

    pub(super) fn store_records(&mut self, turn: &Turn, at: Term) {
        let search = turn.search;
        let writes = search.writes.iter();
        let whole = (&[at][..], search.turns());
        let values = writes.map(|w| self.packed(turn, &w.value, whole));
        let values = values.collect::<Vec<_>>();
        for (w, x) in search.writes.iter().zip(values) {
            self.put(turn, (w.region, w.at), at, Size::Quad, x);
        }
    }

    fn store_ends(&mut self, turn: &Turn, ends: [Term; 2]) {
        let search = turn.search;
        let zero = self.constant(0);
        let writes = search.writes.iter();
        let halves = (&ends[..], search.turns() / 2);
        let values = writes.map(|w| self.packed(turn, &w.value, halves));
        let values = values.collect::<Vec<_>>();
        for (w, x) in search.writes.iter().zip(values) {
            for (k, at) in (0..).zip(ends) {
                let k = self.constant(k);
                let part = self.lane_of(turn.block, Act::At, Size::Double, [x, k, zero]);
                self.typed_part(turn, part, Size::Double);
                self.put(turn, (w.region, w.at), at, Size::Double, part);
            }
        }
    }

    pub(super) fn last_records(
        &mut self,
        turn: &Turn,
        (at, rest): (Term, Term),
        enter: &dyn Fn(Term) -> Vec<Term>,
        placed: &mut Vec<usize>,
    ) {
        let search = turn.search;
        let (h, high) = (search.header, search.high);
        if search.rewrites() || !search.sums.is_empty() {
            self.settle(turn.block, h, enter(at));
            return;
        }
        let one = self.constant(1);
        let turns = self.constant(search.turns());
        let (some, none) = self.halved(turn.block, Fact(rest, Cmp::Ge, one), placed);
        self.settle(none, h, enter(at));
        let (long, short) = self.halved(some, Fact(high, Cmp::Ge, turns), placed);
        let back = self.term(Node::Sub(high, turns));
        self.store_records(&turn.inside(long), back);
        self.settle(long, h, enter(high));
        if !search.halves() {
            self.settle(short, h, enter(at));
            return;
        }
        let half = self.constant(search.turns() / 2);
        let (yes, no) = self.halved(short, Fact(rest, Cmp::Ge, half), placed);
        let back = self.term(Node::Sub(high, half));
        self.store_ends(&turn.inside(yes), [at, back]);
        self.settle(yes, h, enter(high));
        self.settle(no, h, enter(at));
    }
}
