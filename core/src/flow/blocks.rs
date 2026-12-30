use super::act::Act;
use super::facts::Licence;
use super::ratio;
use super::release::Spot;
use super::turn::{State, Summary, Test, Value, Walk, Work, Write, WAYS};
use super::{End, Fact, Flow, Item, Logic, Node, Term};
use crate::model::{Cmp, Reason, Region, Size};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

mod fills;
mod records;
use records::{Field, Run, Shape};

const FEW: u64 = 4;
const WIDTH: u64 = 16;

#[derive(Clone, Copy)]
enum Place {
    Whole(Term),
    Halves(Term, Term),
    Quarters(Term, Term),
    Part(Term, Size),
}

#[derive(Clone)]
pub(super) struct VectorLoop {
    pub outer: usize,
    pub header: usize,
    pub index: usize,
}

#[derive(Clone, Copy)]
enum Remainder {
    Scalar,
    Records,
    Partial,
    Stores,
    Overlap,
}

struct Search {
    climbs: bool,
    turned: bool,
    single: bool,
    header: usize,
    index: usize,
    own: Term,
    high: Term,
    size: Size,
    cell: Size,
    fields: BTreeMap<Term, Field>,
    stop: Rc<Test>,
    writes: Vec<Write>,
    sums: Vec<(usize, Rc<Value>)>,
    rounded: Vec<usize>,
    free: bool,
    ratios: BTreeMap<u64, ratio::Plan>,
}

struct Turn<'a> {
    search: &'a Search,
    place: Place,
    block: usize,
    outer: usize,
    memory: Option<Term>,
    run: Option<Run>,
}

impl Turn<'_> {
    fn inside(&self, block: usize) -> Self {
        Self { block, ..*self }
    }
}

struct Seen {
    loads: Vec<Term>,
    tables: Vec<Term>,
    steady: Vec<Term>,
    numbers: Vec<u64>,
    rooms: Vec<Size>,
    divisors: BTreeSet<u64>,
}

fn trial() -> bool {
    crate::switch::on("PEL_TRIAL")
}

pub(super) fn wanted() -> bool {
    super::adopt::given().is_none() && crate::switch::on("PEL_BLOCKS")
}

impl Value {
    fn counts(&self) -> bool {
        let number = |x: &Value| matches!(x, Value::Number(_));
        self.reckons() && matches!(self, Value::Pick(_, a, b) if number(a) && number(b))
    }

    fn settled(&self, climbs: bool) -> bool {
        !climbs || matches!(self, Value::Load(_)) || self.counts() && !self.slides()
    }

    fn reckons(&self) -> bool {
        let known = |x: &Value| matches!(x, Value::Number(_) | Value::Load(_));
        match self {
            Value::Pick(test, a, b) => matches!(**test, Test::Compare(..)) && known(a) && known(b),
            Value::Make(Work::Add, a, b, _) => a.reckons() && b.reckons(),
            x => matches!(x, Value::Load(_)),
        }
    }

    fn even(&self) -> bool {
        match self {
            Value::Make(_, a, b, _) => a.even() && b.even(),
            Value::Pick(test, a, b) => matches!(**test, Test::Compare(..)) && a.even() && b.even(),
            _ => true,
        }
    }

    fn adds(&self) -> bool {
        matches!(self, Value::Make(Work::Add, a, b, _) if a.counts() || b.counts() || a.adds())
    }

    fn roof(&self, size: Size) -> u128 {
        let most = size.limit() - 1;
        match self {
            Value::Number(n) => u128::from(*n),
            Value::Pick(_, a, b) => a.roof(size).max(b.roof(size)),
            Value::Make(Work::Add, a, b, _) => a.roof(size) + b.roof(size),
            Value::Make(Work::And, a, b, _) => a.roof(size).min(b.roof(size)),
            _ => most,
        }
    }

    fn masks(&self) -> bool {
        match self {
            Value::Make(Work::And | Work::Or | Work::Xor, ..) => true,
            Value::Make(_, a, b, _) => a.masks() || b.masks(),
            Value::Pick(test, a, b) => test.masks() || a.masks() || b.masks(),
            _ => false,
        }
    }

    fn slides(&self) -> bool {
        match self {
            Value::Make(Work::Right, ..) => true,
            Value::Make(_, a, b, _) => a.slides() || b.slides(),
            Value::Pick(test, a, b) => test.slides() || a.slides() || b.slides(),
            _ => false,
        }
    }
}

impl Test {
    fn masks(&self) -> bool {
        match self {
            Test::Yes | Test::No => false,
            Test::Compare(a, _, b) => a.masks() || b.masks(),
            Test::Both(a, b) | Test::Either(a, b) => a.masks() || b.masks(),
        }
    }

    fn slides(&self) -> bool {
        match self {
            Test::Yes | Test::No => false,
            Test::Compare(a, _, b) => a.slides() || b.slides(),
            Test::Both(a, b) | Test::Either(a, b) => a.slides() || b.slides(),
        }
    }

    fn picks(&self) -> bool {
        let value = |x: &Value| matches!(x, Value::Pick(..));
        match self {
            Test::Yes | Test::No => false,
            Test::Compare(a, _, b) => value(a) || value(b),
            Test::Both(a, b) | Test::Either(a, b) => a.picks() || b.picks(),
        }
    }
}

impl Search {
    fn remainder(&self) -> Remainder {
        if !self.ratios.is_empty() {
            Remainder::Scalar
        } else if self.records() {
            Remainder::Records
        } else if self.single || !self.sums.is_empty() {
            Remainder::Partial
        } else if self.writes.is_empty() {
            Remainder::Overlap
        } else {
            Remainder::Stores
        }
    }

    fn wraps(&self) -> bool {
        !self.turned && !self.rounded.is_empty()
    }

    fn lanes(&self) -> u64 {
        WIDTH / self.size.bytes()
    }

    fn leaps(&self) -> bool {
        self.sums.is_empty() && (self.writes.is_empty() || self.free)
    }

    fn stops(&self) -> bool {
        *self.stop != Test::No
    }
}

impl Seen {
    fn value(&mut self, x: &Value) {
        match x {
            Value::Number(n) => self.numbers.push(*n),
            Value::Given(_) | Value::Carried(_) => {}
            Value::Steady(x) => self.steady.push(*x),
            Value::Load(x) => self.loads.push(*x),
            Value::Look(table, _, x) => {
                self.tables.push(*table);
                self.value(x);
            }
            Value::Signed(x) | Value::Round(x) => self.value(x),
            Value::Make(Work::Right, a, _, _) => self.value(a),
            Value::Make(Work::Ratio(_), a, b, size) => {
                let Value::Number(d) = **b else {
                    unreachable!("a constant divisor")
                };
                self.divisors.insert(d);
                self.rooms.push(*size);
                self.value(a);
                self.value(b);
            }
            Value::Make(_, a, b, size) => {
                self.rooms.push(*size);
                self.value(a);
                self.value(b);
            }
            Value::Pick(c, a, b) => {
                self.test(c);
                self.value(a);
                self.value(b);
            }
        }
    }

    fn test(&mut self, x: &Test) {
        match x {
            Test::Yes | Test::No => {}
            Test::Compare(a, _, b) => {
                self.value(a);
                self.value(b);
            }
            Test::Both(a, b) | Test::Either(a, b) => {
                self.test(a);
                self.test(b);
            }
        }
    }
}

fn joined(sums: Vec<(usize, Rc<Value>)>, size: Size) -> Vec<(usize, Rc<Value>)> {
    let mut out = Vec::<(usize, Rc<Value>)>::new();
    for (k, x) in sums {
        let fits = |y: &Value| y.roof(size) + x.roof(size) < size.limit();
        match out.iter_mut().find(|(j, y)| *j == k && fits(y)) {
            Some((_, y)) => *y = Value::Make(Work::Add, y.clone(), x, size).into(),
            None => out.push((k, x)),
        }
    }
    out
}

fn fills(size: Size, mask: &Value) -> bool {
    matches!(mask, Value::Number(n) if u128::from(*n) + 1 == size.limit())
}

fn unproved(search: &Search) -> Option<&'static str> {
    fn value(x: &Value) -> Option<&'static str> {
        match x {
            Value::Number(_) | Value::Steady(_) | Value::Load(_) => None,
            Value::Given(_) | Value::Carried(_) => Some("a value of an earlier turn"),
            Value::Look(_, _, x) => value(x),
            Value::Signed(_) | Value::Round(_) => Some("a signed value"),
            Value::Pick(..) => Some("a choice for several values at once"),
            Value::Make(Work::And | Work::Or | Work::Xor, a, b, _) => value(a).or_else(|| value(b)),
            Value::Make(..) => Some("arithmetic with several values at once"),
        }
    }
    fn test(x: &Test) -> Option<&'static str> {
        match x {
            Test::Yes | Test::No => None,
            Test::Compare(a, _, b) => value(a).or_else(|| value(b)),
            Test::Both(a, b) | Test::Either(a, b) => test(a).or_else(|| test(b)),
        }
    }
    fn made(x: &Value) -> Option<&'static str> {
        match x {
            Value::Make(Work::Right, a, _, _) | Value::Look(_, _, a) => made(a),
            Value::Make(_, a, b, _) => made(a).or_else(|| made(b)),
            Value::Pick(c, a, b) => test(c).or_else(|| made(a)).or_else(|| made(b)),
            x => value(x),
        }
    }
    if search.wraps() {
        return Some("a sum that wraps around");
    }
    if !search.sums.is_empty() && !search.writes.is_empty() {
        return Some("a sum beside a write");
    }
    let mut writes = search.writes.iter();
    writes
        .find_map(|w| made(&w.value))
        .or_else(|| test(&search.stop))
}

fn between(test: &Test, most: u64) -> Option<(&Rc<Value>, u64, u64)> {
    match test {
        Test::Compare(a, op, b) => {
            let (x, op, n) = match (&**a, &**b) {
                (Value::Number(n), _) => (b, op.reverse(), *n),
                (_, Value::Number(n)) => (a, *op, *n),
                _ => return None,
            };
            match op {
                Cmp::Le => Some((x, 0, n)),
                Cmp::Lt => Some((x, 0, n.checked_sub(1)?)),
                Cmp::Ge => Some((x, n, most)),
                Cmp::Gt => Some((x, n + 1, most)),
                _ => None,
            }
        }
        Test::Both(a, b) => {
            let ((x, a, b), (y, c, d)) = (between(a, most)?, between(b, most)?);
            let (low, high) = (a.max(c), b.min(d));
            (x == y && low <= high).then_some((x, low, high))
        }
        _ => None,
    }
}

impl Flow {
    pub(super) fn moves_with(&self, x: Term, own: Term) -> bool {
        let Node::Param(p) = self.node(own) else {
            return false;
        };
        self.free[x.0].contains(&p)
    }

    fn at_place(&mut self, x: Term, own: Term, to: Term) -> Term {
        let Node::Param(p) = self.node(own) else {
            return x;
        };
        self.replace(x, &BTreeMap::from([(p, to)]))
    }

    fn strides(&mut self, own: Term, at: Term, by: u64) -> bool {
        let one = self.constant(1);
        let next = self.term(Node::Add(own, one));
        let after = self.at_place(at, own, next);
        let by = self.constant(by);
        let wanted = self.term(Node::Add(at, by));
        self.entails(&[], Fact(after, Cmp::Eq, wanted))
    }

    pub(super) fn read_in(&self, x: Term) -> bool {
        match self.node(x) {
            Node::Load(..) => true,
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                self.read_in(a) || self.read_in(b)
            }
            Node::Num(_) | Node::Arg(_) | Node::Param(_) => false,
            _ => true,
        }
    }

    fn search(&mut self, header: usize, opened: &[Summary]) -> Result<Search, String> {
        let loops = |b: &super::Block| b.loops.contains(&header) && b.loops.last() != Some(&header);
        if self.blocks.iter().any(loops) {
            return Err("another loop runs inside".into());
        }
        let Some((high, own)) = self.blocks[header].rank else {
            return Err("no count is known that rises to a fixed end".into());
        };
        let params = self.blocks[header].params.clone();
        let index = params
            .iter()
            .position(|&p| self.node(own) == Node::Param(p));
        let Some(index) = index.filter(|_| self.lasting(header, high)) else {
            return Err("no count is known that rises to a fixed end".into());
        };
        let mut walk = Walk {
            header: Some(header),
            own: Some((own, high)),
            opened,
            count: 0,
            why: None,
            within: None,
            until: None,
        };
        let Some(path) = self.walk(&mut walk, header, &State::default()) else {
            let other = || "a turn has a form that is not known".into();
            return Err(walk.why.unwrap_or_else(other));
        };
        let climbs = self.stepwise(header, own);
        let one = self.constant(1);
        let next = Value::Steady(self.term(Node::Add(own, one)));
        let mut rises = true;
        path.onward(&mut |all| {
            rises &= all[index].as_ref().is_some_and(|x| **x == next);
        });
        if !rises {
            return Err("the count does not rise by 1 in every turn".into());
        }
        let stop = path.stop();
        let mut sums = Vec::new();
        let mut rounded = Vec::new();
        for (i, &p) in params.iter().enumerate().filter(|x| x.0 != index) {
            let Some(result) = path.result(i, p).filter(|x| **x != Value::Carried(p)) else {
                continue;
            };
            let Some(gains) = result.gains(p).filter(|_| !stop.carries()) else {
                let own = self.term(Node::Param(p));
                let text = self.spelled(own);
                return Err(format!("'{text}' is carried from turn to turn"));
            };
            let own = self.term(Node::Param(p));
            let mut stated = self.blocks[header].stated.iter();
            let bound = |f: Fact| f.0 == own && matches!(f.1, Cmp::Le | Cmp::Lt);
            let rounds = result.rounds();
            if rounds {
                rounded.push(i);
            }
            if gains
                .iter()
                .any(|x| x.has_sign() && !(rounds && x.all_signed()))
            {
                return Err("a sum has signed and other parts".into());
            }
            let named = |f: Fact| {
                let spec = |x: Term| matches!(self.node(x), Node::Spec(..));
                f.1 == Cmp::Eq && (f.0 == own && spec(f.2) || f.2 == own && spec(f.0))
            };
            let counts = gains.iter().all(|x| x.counts());
            let bound = |f: Fact| bound(f) || counts && named(f);
            let told = stated.any(|(_, c)| c.is_plain() && bound(c.goal));
            let open = gains.iter().all(|x| x.even()) && self.promises();
            if !rounds && !trial() && !told && !open {
                let text = self.spelled(own);
                return Err(format!(
                    "no invariant bounds the sum '{text}', such as '{text} <= i'"
                ));
            }
            sums.extend(gains.into_iter().map(|gain| (i, gain)));
        }
        let Some(writes) = path.stored() else {
            return Err("only some turns write".into());
        };
        let Some(writes) = writes.filter(|_| *stop != Test::Yes) else {
            return Err("every turn leaves the loop".into());
        };
        if stop.carries() || writes.iter().any(|w| w.value.carries()) {
            return Err("a turn uses a value that an earlier turn made".into());
        }
        if stop.has_sign() || writes.iter().any(|w| w.value.has_sign()) {
            return Err("a turn compares or writes a signed value".into());
        }
        if *stop == Test::No && writes.is_empty() && sums.is_empty() {
            return Err("the loop neither writes nor looks for something".into());
        }
        let mut seen = Seen {
            loads: Vec::new(),
            tables: Vec::new(),
            steady: Vec::new(),
            numbers: Vec::new(),
            rooms: Vec::new(),
            divisors: BTreeSet::new(),
        };
        seen.test(&stop);
        writes.iter().for_each(|w| seen.value(&w.value));
        sums.iter().for_each(|(_, x)| seen.value(x));
        let plain = self.one_size(own, &seen, &writes);
        let shape = plain.or_else(|why| {
            let shape = self.record_shape(own, (&seen, &writes, &stop));
            let shape = shape
                .filter(|_| sums.is_empty() || writes.is_empty())
                .ok_or(why)?;
            match self.taught(header) {
                true => Err("each turn calls a lemma about its own record".to_string()),
                false => Ok(shape),
            }
        })?;
        let Shape { size, cell, fields } = shape;
        let mut ratios = BTreeMap::new();
        if !seen.divisors.is_empty() {
            if *stop != Test::No || !sums.is_empty() || writes.len() != 1 {
                return Err("division needs an independent write on every turn".into());
            }
            if !fields.is_empty() && !seen.tables.is_empty() {
                return Err("table indices need a single byte per element".into());
            }
            if seen.numbers.iter().any(|&n| u128::from(n) >= size.limit()) {
                return Err("a turn uses a number that is larger than a lane".into());
            }
            for &d in &seen.divisors {
                let plan = ratio::Plan::new(size, d)
                    .ok_or_else(|| format!("no exact lane multiplier for division by {d}"))?;
                ratios.insert(d, plan);
            }
        }
        let sums = joined(sums, size);
        let same = seen.loads.iter().all(|&x| x == seen.loads[0]);
        if size == Size::Byte && writes.is_empty() && sums.is_empty() && same {
            let on = (0..256).filter(|&n| stop.read_as(size, n) == Some(false));
            if (1..super::scan::COMMON).contains(&on.count()) {
                return Err("few values let the loop go on, so it ends soon".into());
            }
        }
        let long = self
            .number(high)
            .is_some_and(|n| n >= super::scan::COMMON as u64);
        if size != Size::Word && sums.iter().any(|(_, gain)| gain.has_sign()) {
            return Err("a sum of signed values needs elements of 32 bits".into());
        }
        if WIDTH / size.bytes() < FEW && !long {
            return Err(
                "a step takes only two turns, too little for a loop that may be short".into(),
            );
        }
        if self.shaded && !(climbs.is_empty() && sums.is_empty()) {
            return Err("a contract with ghost parameters speaks of what a turn carries on".into());
        }
        let known = self.climbable(header);
        let counted = sums.iter().all(|(_, gain)| gain.reckons());
        let whole = counted && climbs.iter().all(|x| known.contains(x));
        let more = !writes.is_empty() || !whole;
        let bits = self.constant(8 * size.bytes());
        let turned = writes.is_empty() && *stop == Test::No && rounded.len() == 1;
        let turned = turned && params.len() == 2 && sums.len() == 1;
        let turned = turned && sums[0].1.all_signed();
        let turned = turned && self.alone(&sums[0].1.clone(), Some(bits)).is_some();
        if let Some(&x) = climbs.first().filter(|_| more && !turned && !trial()) {
            let text = self.spelled(x);
            return Err(format!(
                "an invariant uses '{text}', which is known for one turn after the other"
            ));
        }
        let search = Search {
            climbs: !climbs.is_empty(),
            turned,
            single: !climbs.is_empty() || self.promises(),
            header,
            index,
            own,
            high,
            size,
            cell,
            fields,
            stop,
            writes,
            sums,
            rounded,
            free: false,
            ratios,
        };
        self.licensed(&search, &seen)?;
        let free = search.stops() && search.sums.is_empty() && self.whole_blocks(&search, &seen);
        Ok(Search { free, ..search })
    }

    fn taught(&self, header: usize) -> bool {
        let mut own = self.blocks.iter().filter(|b| b.loops.contains(&header));
        own.any(|b| b.items.iter().any(|i| matches!(i, Item::Learned(..))))
    }

    fn one_size(&mut self, own: Term, seen: &Seen, writes: &[Write]) -> Result<Shape, String> {
        let mut spots = Vec::new();
        let mut sizes = Vec::new();
        for &x in &seen.tables {
            let Node::Load(_, region, _, size) = self.node(x) else {
                return Err("a turn reads outside of the slices".into());
            };
            sizes.push(size);
            if writes.iter().any(|w| w.region == region) {
                return Err("a turn writes to the table that it reads".into());
            }
        }
        for &x in &seen.loads {
            let Node::Load(_, region, at, size) = self.node(x) else {
                return Err("a turn reads outside of the slices".into());
            };
            sizes.push(size);
            spots.push((at, size));
            let mut same = writes.iter().filter(|w| w.region == region);
            if same.any(|w| w.at != at) {
                let text = self.spelled(x);
                return Err(format!(
                    "'{text}' can be a value that an earlier turn wrote"
                ));
            }
        }
        sizes.extend(writes.iter().map(|w| w.size));
        let Some(&size) = sizes.first() else {
            return Err("a turn reads and writes nothing".into());
        };
        if sizes.iter().any(|&s| s != size) {
            return Err("a turn works on elements of different sizes".into());
        }
        let most = u64::try_from(size.limit() - 1).unwrap_or(u64::MAX);
        if seen.numbers.iter().any(|&n| n > most) {
            return Err("a turn uses a number that is larger than an element".into());
        }
        if seen.rooms.iter().any(|s| s.bytes() > size.bytes()) {
            return Err("range: a result inside a turn may be larger than an element".into());
        }
        spots.extend(writes.iter().map(|w| (w.at, w.size)));
        for (at, size) in spots {
            if !self.strides(own, at, size.bytes()) {
                return Err("the elements of a slice are not taken one after the other".into());
            }
        }
        Ok(Shape {
            size,
            cell: size,
            fields: BTreeMap::new(),
        })
    }

    fn whole_blocks(&mut self, search: &Search, seen: &Seen) -> bool {
        let mut told = Vec::new();
        for write in &search.writes {
            let own = |x: &Term| matches!(self.node(*x), Node::Load(_, r, ..) if r == write.region);
            if seen.loads.iter().any(own) {
                return false;
            }
            let spot = Spot {
                region: write.region,
                at: write.at,
            };
            match self.free_after(search.header, (search.own, search.high), &spot) {
                Some(fact) => told.push(fact),
                None => return false,
            }
        }
        for &fact in &told {
            self.told_of(search.header, Licence::Released, fact);
        }
        !told.is_empty()
    }

    fn licensed(&mut self, search: &Search, seen: &Seen) -> Result<(), String> {
        let mut known = self.known_at(search.header);
        if search.records() {
            let more = self.quotients(&known);
            known.extend(more);
        }
        let mut found = Vec::new();
        let mut spots = Vec::new();
        for &x in &seen.loads {
            let Node::Load(_, region, at, size) = self.node(x) else {
                continue;
            };
            let (at, by) = match search.fields.get(&x) {
                Some(field) => (field.base, field.stride),
                None => (at, size.bytes()),
            };
            spots.push((Licence::Readable, region, at, by));
        }
        let writes = search.writes.iter();
        spots.extend(writes.map(|w| (Licence::Writable, w.region, w.at, w.size.bytes())));
        for (kind, region, at, by) in spots {
            let end = self.at_place(at, search.own, search.high);
            let length = self.room_of(region);
            let fact = Fact(end, Cmp::Le, length);
            let dense = self.strides(search.own, at, by);
            if !dense {
                return Err("the elements of a slice are not taken one after the other".into());
            }
            self.demanded(kind, &known, fact)?;
            found.push((kind, fact));
        }
        let most = u64::try_from(search.size.limit() - 1).unwrap_or(u64::MAX);
        let most = self.constant(most);
        for &x in &seen.steady {
            let fact = Fact(x, Cmp::Le, most);
            self.demanded(Licence::Range, &known, fact)?;
            found.push((Licence::Range, fact));
        }
        let order = Fact(search.own, Cmp::Le, search.high);
        if self.grants(Licence::Order, &known, order) {
            found.push((Licence::Order, order));
        }
        found.dedup();
        for (kind, fact) in found {
            self.told_of(search.header, kind, fact);
        }
        Ok(())
    }

    fn climbable(&mut self, header: usize) -> BTreeSet<Term> {
        let one = self.constant(1);
        let told = self.blocks[header].stated.iter();
        let told = told.filter(|(_, claim)| claim.is_plain() && claim.goal.1 == Cmp::Eq);
        let sides = told.flat_map(|(_, claim)| {
            let Fact(a, _, b) = claim.goal;
            [(a, b), (b, a)]
        });
        let own = &self.blocks[header].params;
        let known = |x: Term| match self.node(x) {
            Node::Param(p) => own.contains(&p),
            _ => x == one,
        };
        sides.filter(|f| known(f.1)).map(|f| f.0).collect()
    }

    fn promises(&mut self) -> bool {
        let told = self.ensures.iter().flat_map(|c| c.parts());
        let mut left = told.flat_map(|f| [f.0, f.2]).collect::<Vec<_>>();
        let mut seen = BTreeSet::new();
        while let Some(x) = left.pop() {
            if !seen.insert(x) {
                continue;
            }
            if matches!(self.node(x), Node::Spec(..)) {
                return true;
            }
            self.children(x, &mut |_, y| {
                left.push(y);
                y
            });
        }
        false
    }

    fn stepwise(&mut self, header: usize, own: Term) -> Vec<Term> {
        let claims = self.blocks[header].stated.iter();
        let mut left = claims
            .flat_map(|(_, claim)| claim.parts().flat_map(|f| [f.0, f.2]).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let mut seen = BTreeSet::new();
        let mut found = Vec::new();
        while let Some(x) = left.pop() {
            if !self.moves_with(x, own) || !seen.insert(x) {
                continue;
            }
            if matches!(self.node(x), Node::Spec(..)) {
                found.push(x);
                continue;
            }
            self.children(x, &mut |_, y| {
                left.push(y);
                y
            });
        }
        found
    }

    fn demanded(&self, kind: Licence, known: &[Fact], fact: Fact) -> Result<(), String> {
        match self.grants(kind, known, fact) {
            true => Ok(()),
            false if !kind.open() => Err(format!("{}: switched off", kind.name())),
            false => Err(format!(
                "{}: '{}' is not known before the loop",
                kind.name(),
                self.claimed(&fact.into())
            )),
        }
    }

    pub(super) fn room_of(&mut self, region: Region) -> Term {
        let length = self.length(region);
        self.scaled(length, self.unit(region))
    }

    pub(super) fn weave(&mut self, opened: &[Summary]) -> bool {
        let mut any = false;
        if !Licence::Vectors.open() {
            return false;
        }
        let headers = self.order.iter().copied().filter(|&k| {
            self.blocks[k].loops.last() == Some(&k) && self.blocks[k].cases.is_empty()
        });
        for k in headers.collect::<Vec<_>>() {
            if let Some(row) = self.single.get(&self.blocks[k].line) {
                self.licences.push(row.clone());
                continue;
            }
            if self.fill_words_in(k) {
                any = true;
                continue;
            }
            let kept = self.licences.len();
            let promised = self.promises();
            let made = self.search(k, opened).and_then(|search| {
                match unproved(&search)
                    .filter(|_| search.wraps() || !search.climbs && !search.turned && !promised)
                {
                    Some(what) if !trial() => Err(format!("{what} has no proof yet")),
                    _ => Ok(search),
                }
            });
            let made = made.and_then(|search| self.block_loop(&search));
            match made {
                Ok(()) => any = true,
                Err(why) => {
                    self.licences.truncate(kept);
                    let line = self.blocks[k].line;
                    self.licences.push(format!("{line}\tone by one\t{why}\n"));
                }
            }
        }
        any
    }

    fn lane_of(&mut self, block: usize, act: Act, size: Size, all: [Term; 3]) -> Term {
        let x = self.term(Node::Lane(act, size, all));
        self.lane_item(block, x);
        if act.wide() {
            self.wide.insert(x);
        }
        x
    }

    fn lane_item(&mut self, block: usize, x: Term) {
        let items = &mut self.blocks[block].items;
        if !items.iter().any(|i| matches!(i, Item::Lane(y) if *y == x)) {
            items.push(Item::Lane(x));
        }
    }

    fn splat(&mut self, turn: &Turn, x: Term) -> Term {
        let zero = self.constant(0);
        self.lane_of(turn.outer, Act::Spread, turn.search.size, [x, zero, zero])
    }

    fn spot_at(&mut self, turn: &Turn, (region, at): (Region, Term), to: Term, size: Size) -> Term {
        let at = self.at_place(at, turn.search.own, to);
        let by = self.constant(size.bytes());
        let end = self.term(Node::Add(at, by));
        let room = self.room_of(region);
        let need = Item::Need(1, Reason::Access, Fact(end, Cmp::Le, room).into());
        self.blocks[turn.block].items.push(need);
        at
    }

    fn part_of(&mut self, turn: &Turn, x: Term, to: Term, size: Size) -> Term {
        let Node::Load(memory, region, at, _) = self.node(x) else {
            unreachable!("a lifted read");
        };
        let value = self.read_at(turn, (memory, region, at), to, size);
        self.typed_part(turn, value, size);
        value
    }

    fn read_at(
        &mut self,
        turn: &Turn,
        (memory, region, at): (Term, Region, Term),
        to: Term,
        size: Size,
    ) -> Term {
        let at = self.spot_at(turn, (region, at), to, size);
        let memory = match turn.memory {
            Some(now) if !self.lasting(turn.search.header, memory) => now,
            _ => memory,
        };
        self.term(Node::Load(memory, region, at, size))
    }

    fn block_at(&mut self, turn: &Turn, from: (Term, Region, Term), to: Term) -> Term {
        let value = self.read_at(turn, from, to, Size::Quad);
        self.wide.insert(value);
        self.lane_item(turn.block, value);
        value
    }

    fn table_of(&mut self, turn: &Turn, x: Term, from: u64) -> Term {
        let Node::Load(memory, region, ..) = self.node(x) else {
            unreachable!("a table in memory");
        };
        let [from, count] = [from, from + WAYS].map(|n| self.constant(n));
        let room = self.room_of(region);
        let block = match self.lasting(turn.search.header, memory) {
            true => turn.outer,
            false => turn.block,
        };
        let memory = match turn.memory {
            Some(now) if block == turn.block => now,
            _ => memory,
        };
        let need = Item::Need(1, Reason::Access, Fact(count, Cmp::Le, room).into());
        self.blocks[block].items.push(need);
        let value = self.term(Node::Load(memory, region, from, Size::Quad));
        self.wide.insert(value);
        self.lane_item(block, value);
        value
    }

    fn looked_up(&mut self, turn: &Turn, table: Term, count: u64, x: Term) -> Term {
        let (size, zero) = (Size::Byte, self.constant(0));
        let first = self.table_of(turn, table, 0);
        let mut all = self.lane_of(turn.block, Act::Look, size, [first, x, zero]);
        for from in (WAYS..count).step_by(WIDTH as usize) {
            let part = self.table_of(turn, table, from);
            let from = self.constant(from);
            let from = self.lane_of(turn.outer, Act::Spread, size, [from, zero, zero]);
            let own = self.lane_of(turn.block, Act::Sub, size, [x, from, zero]);
            let own = self.lane_of(turn.block, Act::Look, size, [part, own, zero]);
            all = self.lane_of(turn.block, Act::Or, size, [all, own, zero]);
        }
        all
    }

    fn typed_part(&mut self, turn: &Turn, x: Term, size: Size) {
        if let Ok(limit) = u64::try_from(size.limit() - 1) {
            let limit = self.constant(limit);
            let typed = Item::Typed(x, Fact(x, Cmp::Le, limit));
            self.blocks[turn.block].items.push(typed);
        }
    }

    fn read(&mut self, turn: &Turn, x: Term) -> Term {
        let size = turn.search.size;
        let zero = self.constant(0);
        match turn.place {
            Place::Whole(at) => {
                if let Some(&field) = turn.search.fields.get(&x) {
                    return self.field_lanes(turn, field, at, x);
                }
                let Node::Load(memory, region, from, _) = self.node(x) else {
                    unreachable!("a lifted read");
                };
                self.block_at(turn, (memory, region, from), at)
            }
            Place::Part(at, part) => {
                let x = self.part_of(turn, x, at, part);
                self.lane_of(turn.block, Act::Join, size, [x, zero, zero])
            }
            Place::Halves(a, b) => {
                let a = self.part_of(turn, x, a, Size::Double);
                let b = self.part_of(turn, x, b, Size::Double);
                self.lane_of(turn.block, Act::Join, size, [a, b, zero])
            }
            Place::Quarters(a, b) => {
                let a = self.part_of(turn, x, a, Size::Word);
                let b = self.part_of(turn, x, b, Size::Word);
                let up = self.constant(1 << 32);
                let b = self.term(Node::Mul(b, up));
                let both = self.term(Node::Add(a, b));
                let most = self.constant(u64::MAX);
                for (why, x) in [(Reason::Multiplication, b), (Reason::Addition, both)] {
                    let need = Item::Need(1, why, Fact(x, Cmp::Le, most).into());
                    self.blocks[turn.block].items.push(need);
                }
                self.lane_of(turn.block, Act::Join, size, [both, zero, zero])
            }
        }
    }

    fn lane_ratio(&mut self, turn: &Turn, input: Term, plan: ratio::Plan, remainder: bool) -> Term {
        let ratio::Plan {
            size,
            wide,
            factor,
            shift,
            divisor,
            ..
        } = plan;
        let zero = self.constant(0);
        let none = self.splat(turn, zero);
        let factor = self.constant(factor);
        let multiplier = self.splat(turn, factor);
        let factor = self.lane_of(turn.outer, Act::Spread, wide, [factor, zero, zero]);
        let [low, high] = [Act::ZipLow, Act::ZipHigh].map(|zip| {
            let x = self.lane_of(turn.block, zip, size, [input, none, zero]);
            let y = self.lane_of(turn.block, Act::Mul, wide, [x, factor, zero]);
            self.lane_steps.insert(
                y,
                ratio::Step::Product {
                    high: zip == Act::ZipHigh,
                    size,
                    input,
                    factor: multiplier,
                },
            );
            if plan.lower {
                self.lane_of(turn.block, Act::Add, wide, [factor, y, zero])
            } else {
                y
            }
        });
        let upper = self.lane_of(turn.block, Act::Odd, size, [low, high, zero]);
        let q = self.lane_of(turn.block, Act::Right(shift), size, [upper, zero, zero]);
        let output = if remainder {
            let d = self.constant(divisor);
            let by = self.splat(turn, d);
            let whole = self.lane_of(turn.block, Act::Mul, size, [q, by, zero]);
            self.lane_of(turn.block, Act::Sub, size, [input, whole, zero])
        } else {
            q
        };
        self.lane_steps.insert(
            output,
            ratio::Step::Divide {
                input,
                plan,
                remainder,
            },
        );
        output
    }

    fn lifted(&mut self, turn: &Turn, x: &Value) -> Term {
        let size = turn.search.size;
        let zero = self.constant(0);
        match x {
            Value::Given(_) | Value::Carried(_) | Value::Round(_) => {
                unreachable!("a value without lanes")
            }
            Value::Signed(x) => self.lifted(turn, x),
            Value::Number(n) => {
                let n = self.constant(*n);
                self.splat(turn, n)
            }
            Value::Steady(x) => self.splat(turn, *x),
            Value::Load(x) => self.read(turn, *x),
            Value::Look(table, count, x) => {
                let x = self.lifted(turn, x);
                self.looked_up(turn, *table, *count, x)
            }
            Value::Make(Work::Ratio(rest), a, b, _) => {
                let Value::Number(d) = **b else {
                    unreachable!("a constant divisor")
                };
                let input = self.lifted(turn, a);
                self.lane_ratio(turn, input, turn.search.ratios[&d], *rest)
            }
            Value::Make(Work::Right, a, k, _) => {
                let a = self.lifted(turn, a);
                match **k {
                    Value::Number(0) => a,
                    Value::Number(k) => {
                        let k = u8::try_from(k).expect("a small shift");
                        self.lane_of(turn.block, Act::Right(k), size, [a, zero, zero])
                    }
                    _ => unreachable!("a constant shift"),
                }
            }
            Value::Make(Work::And, a, b, _) if fills(size, b) => self.lifted(turn, a),
            Value::Make(op, a, b, _) => {
                let act = match op {
                    Work::And => Act::And,
                    Work::Or => Act::Or,
                    Work::Xor => Act::Xor,
                    Work::Add => Act::Add,
                    Work::Sub => Act::Sub,
                    _ => Act::Mul,
                };
                let (a, b) = (self.lifted(turn, a), self.lifted(turn, b));
                self.lane_of(turn.block, act, size, [a, b, zero])
            }
            Value::Pick(c, a, b)
                if turn.search.records()
                    && [a, b].iter().any(|x| matches!(***x, Value::Number(0))) =>
            {
                let (c, x) = match **b {
                    Value::Number(0) => (c.clone(), a),
                    _ => (c.not(), b),
                };
                let (c, x) = (self.masked_by(turn, &c), self.lifted(turn, x));
                self.lane_of(turn.block, Act::And, size, [x, c, zero])
            }
            Value::Pick(c, a, b) => {
                let (c, a, b) = match &**c {
                    Test::Compare(x, Cmp::Ne, y) => {
                        let same = Test::Compare(x.clone(), Cmp::Eq, y.clone());
                        (Rc::new(same), b, a)
                    }
                    _ => (c.clone(), a, b),
                };
                let c = self.masked_by(turn, &c);
                let (a, b) = (self.lifted(turn, a), self.lifted(turn, b));
                self.lane_of(turn.block, Act::Select, size, [c, a, b])
            }
        }
    }

    fn ranged_by(&mut self, turn: &Turn, test: &Test, inside: bool) -> Option<Term> {
        let size = turn.search.size;
        let most = u64::try_from(size.limit() - 1).ok()?;
        let (x, low, high) = between(test, most).filter(|r| r.1 > 0 && r.2 < most)?;
        let zero = self.constant(0);
        let [low, span] = [low, high - low].map(|n| self.constant(n));
        let (x, low) = (self.lifted(turn, x), self.splat(turn, low));
        let past = self.lane_of(turn.block, Act::Sub, size, [x, low, zero]);
        let span = self.splat(turn, span);
        let all = match inside {
            true => (Act::Least, [span, past, zero]),
            false => (Act::Above, [past, span, zero]),
        };
        Some(self.lane_of(turn.block, all.0, size, all.1))
    }

    fn masked_by(&mut self, turn: &Turn, test: &Rc<Test>) -> Term {
        let size = turn.search.size;
        let zero = self.constant(0);
        match &**test {
            Test::Yes | Test::No => unreachable!("a test without a value"),
            Test::Compare(a, op, b) => {
                if *op == Cmp::Ne {
                    let x = self.signal(turn, test);
                    let none = self.splat(turn, zero);
                    return self.lane_of(turn.block, Act::Above, size, [x, none, zero]);
                }
                let (a, b) = (self.lifted(turn, a), self.lifted(turn, b));
                let (act, a, b) = match op {
                    Cmp::Eq => (Act::Equal, a, b),
                    Cmp::Lt => (Act::Above, b, a),
                    Cmp::Le => (Act::Least, b, a),
                    Cmp::Gt => (Act::Above, a, b),
                    _ => (Act::Least, a, b),
                };
                self.lane_of(turn.block, act, size, [a, b, zero])
            }
            Test::Both(a, b) => {
                if let Some(x) = self.ranged_by(turn, test, true) {
                    return x;
                }
                let (a, b) = (self.masked_by(turn, a), self.masked_by(turn, b));
                self.lane_of(turn.block, Act::And, size, [a, b, zero])
            }
            Test::Either(a, b) => {
                if let Some(x) = self.ranged_by(turn, &test.not(), false) {
                    return x;
                }
                let (a, b) = (self.masked_by(turn, a), self.masked_by(turn, b));
                self.lane_of(turn.block, Act::Or, size, [a, b, zero])
            }
        }
    }

    fn signal(&mut self, turn: &Turn, test: &Rc<Test>) -> Term {
        let size = turn.search.size;
        let zero = self.constant(0);
        match &**test {
            Test::Compare(a, Cmp::Ne, b) => match (&**a, &**b) {
                (Value::Number(0), x) | (x, Value::Number(0)) => self.lifted(turn, x),
                _ => {
                    let (a, b) = (self.lifted(turn, a), self.lifted(turn, b));
                    self.lane_of(turn.block, Act::Xor, size, [a, b, zero])
                }
            },
            Test::Either(a, b) if self.ranged_by(turn, &test.not(), false).is_none() => {
                let (a, b) = (self.signal(turn, a), self.signal(turn, b));
                self.lane_of(turn.block, Act::Or, size, [a, b, zero])
            }
            _ => self.masked_by(turn, test),
        }
    }

    fn stop_mask(&mut self, turn: &Turn) -> Term {
        let x = self.signal(turn, &turn.search.stop);
        if self.mask_of(x) {
            return x;
        }
        let zero = self.constant(0);
        let none = self.splat(turn, zero);
        let size = turn.search.size;
        self.lane_of(turn.block, Act::Above, size, [x, none, zero])
    }

    fn bits_of(&mut self, block: usize, size: Size, mask: Term) -> Term {
        let zero = self.constant(0);
        let bits = self.lane_of(block, Act::Bits, size, [mask, zero, zero]);
        let most = self.constant(u64::MAX);
        let typed = Item::Typed(bits, Fact(bits, Cmp::Le, most));
        self.blocks[block].items.push(typed);
        bits
    }

    fn first_of(&mut self, block: usize, size: Size, mask: Term) -> Term {
        let zero = self.constant(0);
        let first = self.lane_of(block, Act::First, size, [mask, zero, zero]);
        let lanes = self.constant(WIDTH / size.bytes());
        let typed = Item::Typed(first, Fact(first, Cmp::Le, lanes));
        self.blocks[block].items.push(typed);
        first
    }

    fn put(&mut self, turn: &Turn, (region, at): (Region, Term), to: Term, size: Size, x: Term) {
        let at = self.spot_at(turn, (region, at), to, size);
        let memory = self.blocks[turn.block].left.expect("a memory");
        let store = self.term(Node::Store(memory, region, at, x, size));
        self.blocks[turn.block].items.push(Item::Write(store));
        self.blocks[turn.block].left = Some(store);
    }

    fn move_all(&mut self, turn: &Turn) -> bool {
        let (size, places) = match turn.place {
            Place::Whole(_) => return false,
            Place::Part(to, size) => (size, [to, to]),
            Place::Halves(a, b) => (Size::Double, [a, b]),
            Place::Quarters(a, b) => (Size::Word, [a, b]),
        };
        let writes = turn.search.writes.iter().map(|w| match *w.value {
            Value::Load(x) => Some((w, x)),
            _ => None,
        });
        let Some(writes) = writes.collect::<Option<Vec<_>>>() else {
            return false;
        };
        let mut read = Vec::new();
        for (w, x) in writes {
            let count = if matches!(turn.place, Place::Part(..)) {
                1
            } else {
                2
            };
            for to in places.into_iter().take(count) {
                read.push((w, to, self.part_of(turn, x, to, size)));
            }
        }
        for (w, to, part) in read {
            self.put(turn, (w.region, w.at), to, size, part);
        }
        true
    }

    fn store_all(&mut self, turn: &Turn) {
        if let Place::Whole(at) = turn.place {
            if turn.search.records() {
                self.store_records(turn, at);
                return;
            }
        }
        if self.move_all(turn) {
            return;
        }
        let search = turn.search;
        let zero = self.constant(0);
        let values = search.writes.iter().map(|w| self.lifted(turn, &w.value));
        let values = values.collect::<Vec<_>>();
        for (w, x) in search.writes.iter().zip(values) {
            let spot = (w.region, w.at);
            let (size, places) = match turn.place {
                Place::Whole(at) => {
                    self.put(turn, spot, at, Size::Quad, x);
                    continue;
                }
                Place::Part(at, size) => (size, [at, at]),
                Place::Halves(a, b) => (Size::Double, [a, b]),
                Place::Quarters(a, b) => (Size::Word, [a, b]),
            };
            let parts = [0, 1].map(|k| {
                let k = self.constant(k);
                let part = self.lane_of(turn.block, Act::At, size, [x, k, zero]);
                self.typed_part(turn, part, size);
                part
            });
            let count = if matches!(turn.place, Place::Part(..)) {
                1
            } else {
                2
            };
            for (part, to) in parts.into_iter().zip(places).take(count) {
                self.put(turn, spot, to, size, part);
            }
        }
    }

    fn halved(&mut self, from: usize, fact: Fact, order: &mut Vec<usize>) -> (usize, usize) {
        let yes = self.fork(Some(from), Some(fact), from);
        let no = self.fork(Some(from), Some(fact.invert()), from);
        let left = self.blocks[from].left;
        for k in [yes, no] {
            self.blocks[k].memory = left;
            self.blocks[k].left = left;
        }
        self.blocks[from].end = End::Branch(fact, yes, no);
        self.blocks[yes].entries.push(from);
        self.blocks[no].entries.push(from);
        order.extend([yes, no]);
        (yes, no)
    }

    fn enter_blocks(
        &mut self,
        search: &Search,
        (outer, top): (usize, usize),
        first: Vec<Term>,
        placed: &mut Vec<usize>,
    ) -> usize {
        let h = search.header;
        let least = match search.remainder() {
            Remainder::Records if search.halves() => search.turns() / 2,
            Remainder::Scalar | Remainder::Records => search.turns(),
            Remainder::Overlap => search.lanes(),
            Remainder::Partial | Remainder::Stores => 2.max(4 / search.size.bytes()),
        };
        let least = self.constant(least);
        let rest = self.term(Node::Sub(search.high, first[search.index]));
        let (long, short) = self.halved(outer, Fact(rest, Cmp::Ge, least), placed);
        for (from, to) in [(long, top), (short, h)] {
            self.blocks[from].end = End::Jump(to, first.clone());
            self.blocks[to].entries.push(from);
        }
        self.blocks[top].above = Some(long);
        self.blocks[h].above = Some(outer);
        long
    }

    fn block_loop(&mut self, search: &Search) -> Result<(), String> {
        let h = search.header;
        let entries = self.blocks[h].entries.clone();
        let inside = |f: &Self, k: usize| f.blocks[k].loops.contains(&h);
        let outer = entries.iter().copied().filter(|&k| !inside(self, k));
        let [outer] = outer.collect::<Vec<_>>()[..] else {
            return Err("the loop is entered from several places".into());
        };
        let around = self.blocks[outer].loops.clone();
        let params = self.blocks[h].params.clone();
        self.remember_passed(h);
        let known = self.known_at(h);
        let order = Fact(search.own, Cmp::Le, search.high);
        if !self.grants(Licence::Order, &known, order) {
            return Err("order: the loop may start behind its end".into());
        }
        let top = self.fork(self.blocks[h].above, None, outer);
        let mut map = BTreeMap::new();
        let mut memory = self.blocks[h].memory;
        let old = self.blocks[h].fresh;
        if let Some(p) = old {
            let q = self.params;
            self.params += 1;
            self.blocks[top].fresh = Some(q);
            let state = self.titles.states.get(&p).cloned();
            state.map(|s| self.titles.states.insert(q, s));
            let x = self.term(Node::Param(q));
            map.insert(p, x);
            memory = Some(x);
        }
        self.blocks[top].memory = memory;
        self.blocks[top].left = memory;
        self.blocks[top].loops.push(top);
        let mut held = Vec::new();
        for &p in &params {
            let q = self.params;
            self.params += 1;
            self.blocks[top].params.push(q);
            let x = self.term(Node::Param(q));
            map.insert(p, x);
            held.push(x);
        }
        if self.number(search.high).is_some() {
            let line = self.blocks[h].line;
            let within = Fact(held[search.index], Cmp::Le, search.high);
            self.blocks[top].stated.push((line, within.into()));
        }
        for (line, claim) in self.blocks[h].stated.clone() {
            let claim = self.replace_claim(&claim, &map);
            self.blocks[top].stated.push((line, claim));
        }
        for &k in &search.rounded {
            let most = self.constant(u64::MAX);
            let line = self.blocks[h].line;
            let small = Fact(held[k], Cmp::Le, most);
            self.blocks[top].stated.push((line, small.into()));
        }
        let at = held[search.index];
        self.blocks[top].rank = Some((search.high, at));
        let End::Jump(_, first) = self.blocks[outer].end.clone() else {
            return Err("the loop is entered from several places".into());
        };
        self.blocks[h].entries.retain(|&k| k != outer);
        let mut placed = Vec::new();
        let start = self.enter_blocks(search, (outer, top), first, &mut placed);
        placed.push(top);
        let from = top;
        let enter = |to: Term| {
            let mut args = held.clone();
            args[search.index] = to;
            args
        };
        let lanes = self.constant(search.turns());
        let zero = self.constant(0);
        let rest = self.term(Node::Sub(search.high, at));
        let (body, tail) = self.halved(from, Fact(rest, Cmp::Ge, lanes), &mut placed);
        self.blocks[tail].loops.clone_from(&around);
        let turn = Turn {
            search,
            place: Place::Whole(at),
            block: body,
            outer: start,
            memory: old.and(memory),
            run: Some(Run {
                start: at,
                turns: search.turns(),
                part: 0,
            }),
        };
        let next = self.term(Node::Add(at, lanes));
        let clean = if search.stops() {
            let mask = self.stop_mask(&turn);
            let bits = self.bits_of(body, search.size, mask);
            if search.free {
                self.store_all(&turn);
            }
            let (clean, slip) = self.halved(body, Fact(bits, Cmp::Eq, zero), &mut placed);
            self.blocks[slip].loops.clone_from(&around);
            if search.single {
                self.settle(slip, h, held.clone());
            } else {
                let found = self.first_of(slip, search.size, mask);
                let past = self.term(Node::Add(at, found));
                let part = (at, past, found, search.lanes());
                self.up_to_stop(&turn.inside(slip), part, &enter, &mut placed);
            }
            clean
        } else {
            body
        };
        if !search.free {
            self.store_all(&turn.inside(clean));
        }
        let mut args = enter(next);
        for (k, x) in self.sums_of(&turn.inside(clean), &held) {
            self.turn_by_turn(&turn.inside(clean), &held, (k, x), search.lanes());
            args[k] = x;
        }
        self.settle(clean, top, args);
        self.clean.insert(clean);
        let turn = turn.inside(tail);
        match search.remainder() {
            Remainder::Scalar => self.settle(tail, h, enter(at)),
            Remainder::Records => self.last_records(&turn, (at, rest), &enter, &mut placed),
            Remainder::Overlap => self.last_window(&turn, at, &enter, &mut placed),
            Remainder::Stores => self.last_step(&turn, (at, rest), &enter, &mut placed),
            Remainder::Partial => {
                self.parts_down(&turn, (held.clone(), rest), search.lanes() / 2, &mut placed)
            }
        }
        let spot = self.order.iter().position(|&k| k == h).expect("placed");
        self.vector_loops.insert(
            top,
            VectorLoop {
                outer,
                header: h,
                index: search.index,
            },
        );
        self.order.splice(spot..spot, placed);
        let ways = self.blocks[h].entries.iter().copied();
        if let [only] = ways.filter(|&k| !inside(self, k)).collect::<Vec<_>>()[..] {
            self.blocks[h].above = Some(only);
        }
        Ok(())
    }

    fn sums_of(&mut self, turn: &Turn, held: &[Term]) -> Vec<(usize, Term)> {
        let size = turn.search.size;
        let zero = self.constant(0);
        let mut out = Vec::<(usize, Term)>::new();
        for (k, gain) in &turn.search.sums {
            let past = out.iter().rfind(|(j, _)| j == k).map_or(held[*k], |x| x.1);
            let lanes = self.lifted(turn, gain);
            let part = matches!(turn.place, Place::Part(..));
            let empty = gain.read_as(size, 0);
            let empty = empty.filter(|&n| part && n == 0 && gain.settled(turn.search.single));
            let lanes = match turn.place {
                Place::Whole(_) => lanes,
                _ if empty.is_some() => lanes,
                Place::Halves(..) | Place::Quarters(..) | Place::Part(..) => {
                    let part = match turn.place {
                        Place::Halves(..) => Size::Double,
                        Place::Part(_, part) => part,
                        _ => Size::Word,
                    };
                    let low = self.lane_of(turn.block, Act::At, part, [lanes, zero, zero]);
                    self.lane_of(turn.block, Act::Join, size, [low, zero, zero])
                }
            };
            let act = [Act::Sum, Act::SumSigned][usize::from(gain.has_sign())];
            let sum = self.lane_of(turn.block, act, size, [lanes, zero, zero]);
            let made = self.term(Node::Add(past, sum));
            if turn.search.rounded.contains(k) {
                out.push((*k, self.term(Node::Wrap(made))));
                continue;
            }
            let most = self.constant(u64::MAX);
            let need = Fact(made, Cmp::Le, most).into();
            let need = Item::Need(1, Reason::Addition, need);
            self.blocks[turn.block].items.push(need);
            out.push((*k, made));
        }
        out
    }

    fn alone(&mut self, x: &Value, signed: Option<Term>) -> Option<Term> {
        let made = match x {
            Value::Signed(x) => return self.alone(x, signed),
            Value::Pick(test, a, b) => {
                let (test, value) = match (&**a, &**b) {
                    (_, Value::Number(0)) => (test.clone(), a),
                    (Value::Number(0), _) => (test.not(), b),
                    _ => return None,
                };
                let test = self.weighed_by(&test)?;
                if let Value::Number(1) = **value {
                    return Some(test);
                }
                let value = self.alone(value, signed)?;
                return Some(self.term(Node::Mul(test, value)));
            }
            Value::Number(n) => self.constant(*n),
            Value::Steady(x) | Value::Load(x) => *x,
            Value::Make(work @ (Work::And | Work::Or | Work::Xor), a, b, _) => {
                let (a, b) = (self.alone(a, None)?, self.alone(b, None)?);
                let logic = match work {
                    Work::And => Logic::And,
                    Work::Or => Logic::Or,
                    _ => Logic::Xor,
                };
                self.term(Node::Bits(logic, a, b))
            }
            Value::Make(Work::Add, a, b, _) if signed.is_none() => {
                let (a, b) = (self.alone(a, None)?, self.alone(b, None)?);
                self.term(Node::Add(a, b))
            }
            _ => return None,
        };
        Some(match signed {
            Some(bits) => self.term(Node::Bits(Logic::Extend, made, bits)),
            None => made,
        })
    }

    fn weighed_by(&mut self, test: &Test) -> Option<Term> {
        match test {
            Test::Yes => Some(self.constant(1)),
            Test::No => Some(self.constant(0)),
            Test::Compare(a, op, b) => {
                let (a, b) = (self.alone(a, None)?, self.alone(b, None)?);
                Some(self.decided(Fact(a, *op, b)))
            }
            Test::Both(a, b) => {
                let (a, b) = (self.weighed_by(a)?, self.weighed_by(b)?);
                Some(self.term(Node::Mul(a, b)))
            }
            Test::Either(..) => None,
        }
    }

    fn turn_by_turn(&mut self, turn: &Turn, held: &[Term], (k, made): (usize, Term), step: u64) {
        let search = turn.search;
        let gains = search
            .sums
            .iter()
            .map(|(_, x)| x.clone())
            .collect::<Vec<_>>();
        if held.len() != 2 || search.sums.iter().any(|x| x.0 != k) {
            return;
        }
        let (whole, wraps) = match self.node(made) {
            Node::Wrap(whole) => (whole, true),
            _ => (made, false),
        };
        let mut lanes = Vec::new();
        let mut past = whole;
        while let Node::Add(more, sum) = self.node(past) {
            let Node::Lane(act, _, [x, ..]) = self.node(sum) else {
                break;
            };
            lanes.insert(0, (act, x));
            past = more;
        }
        let signed = lanes.iter().any(|x| x.0 == Act::SumSigned);
        if lanes.len() != gains.len() || (signed || wraps) && gains.len() > 1 {
            return;
        }
        let open = match &gains[..] {
            [gain] => gain.masks() || gain.adds() || matches!(**gain, Value::Pick(..)),
            all => all.iter().any(|x| x.counts()),
        };
        if !signed && (search.records() || !open) {
            return;
        }
        let bits = self.constant(8 * search.size.bytes());
        let gains = gains.iter().map(|x| self.alone(x, signed.then_some(bits)));
        let Some(gains) = gains.collect::<Option<Vec<_>>>() else {
            return;
        };
        self.turning = true;
        let (h, block) = (search.header, turn.block);
        let zero = self.constant(0);
        let memory = self.blocks[h].fresh.zip(self.blocks[block].left);
        let params = self.blocks[h].params.clone();
        let mut sum = held[k];
        let (mut needs, mut lanes_are) = (Vec::new(), Vec::new());
        for j in 0..step {
            let mut all = held.to_vec();
            let place = self.constant(j);
            all[search.index] = self.term(Node::Add(held[search.index], place));
            let map = params.iter().copied().zip(all.iter().copied());
            let map = map.chain(memory).collect();
            let mut parts = None;
            for (&gain, &(_, lanes)) in gains.iter().zip(&lanes) {
                let part = self.replace(gain, &map);
                let lane = self.term(Node::Lane(Act::At, search.size, [lanes, place, zero]));
                let lane = match signed {
                    true => self.term(Node::Bits(Logic::Extend, lane, bits)),
                    false => lane,
                };
                lanes_are.push((1, Fact(lane, Cmp::Eq, part).into()));
                parts = Some(parts.map_or(part, |past| self.term(Node::Add(past, part))));
            }
            sum = self.term(Node::Add(sum, parts.expect("a sum adds something")));
            if wraps {
                sum = self.term(Node::Wrap(sum));
            }
            if signed || wraps {
                let most = self.constant(u64::MAX);
                needs.push((1, Fact(sum, Cmp::Le, most).into()));
            }
            let count = self.constant(j + 1);
            all[search.index] = self.term(Node::Add(held[search.index], count));
            all[k] = sum;
            let map = params.iter().copied().zip(all).chain(memory).collect();
            for (line, claim) in self.blocks[h].stated.clone() {
                if claim.bound.is_none() {
                    needs.push((line, self.replace_claim(&claim, &map)));
                }
            }
        }
        needs.extend(lanes_are);
        if !signed && !wraps {
            let most = self.constant(u64::MAX);
            needs.push((1, Fact(sum, Cmp::Le, most).into()));
        }
        needs.push((1, Fact(made, Cmp::Eq, sum).into()));
        let needs = needs
            .into_iter()
            .map(|(line, claim)| Item::Need(line, Reason::Assertion, claim));
        let items = &mut self.blocks[block].items;
        let whole = |i: &Item| matches!(i, Item::Need(_, Reason::Addition, c) if c.goal.0 == made);
        let late = items.iter().rposition(whole).filter(|_| !signed);
        let late = late.map(|i| items.remove(i));
        items.extend(needs);
        items.extend(late);
    }

    fn parts_down(
        &mut self,
        turn: &Turn,
        (held, rest): (Vec<Term>, Term),
        step: u64,
        placed: &mut Vec<usize>,
    ) {
        let search = turn.search;
        let from = turn.block;
        let mut gains = search.sums.iter().map(|(_, gain)| gain);
        let filters = gains.any(|x| !x.counts() && !matches!(**x, Value::Load(_)));
        let picks = !trial() && search.single && (search.stop.picks() || filters);
        if picks || step * search.size.bytes() < 4 || step < 2 {
            self.settle(from, search.header, held);
            return;
        }
        let count = self.constant(step);
        let at = held[search.index];
        let (yes, no) = self.halved(from, Fact(rest, Cmp::Ge, count), placed);
        self.parts_down(&turn.inside(no), (held.clone(), rest), step / 2, placed);
        let clear = search.stop.read_as(search.size, 0) == Some(false);
        let place = match step * search.size.bytes() {
            8 if clear => Place::Part(at, Size::Double),
            _ if clear => Place::Part(at, Size::Word),
            8 => Place::Halves(at, at),
            _ => Place::Quarters(at, at),
        };
        let here = Turn {
            place,
            block: yes,
            ..*turn
        };
        let mut next = held.clone();
        let mut from = yes;
        if search.stops() {
            let mask = self.stop_mask(&here);
            let bits = self.bits_of(yes, search.size, mask);
            let zero = self.constant(0);
            let (clean, slip) = self.halved(yes, Fact(bits, Cmp::Eq, zero), placed);
            self.settle(slip, search.header, held.clone());
            from = clean;
        }
        let here = here.inside(from);
        self.store_all(&here);
        for (k, x) in self.sums_of(&here, &held) {
            self.turn_by_turn(&here, &held, (k, x), step);
            next[k] = x;
        }
        let gone = self.term(Node::Add(at, count));
        next[search.index] = gone;
        if search.single {
            self.settle(from, search.header, next);
            return;
        }
        let rest = self.term(Node::Sub(search.high, gone));
        self.parts_down(&turn.inside(from), (next, rest), step / 2, placed);
    }

    fn up_to_stop(
        &mut self,
        turn: &Turn,
        (at, spot, count, most): (Term, Term, Term, u64),
        enter: &dyn Fn(Term) -> Vec<Term>,
        placed: &mut Vec<usize>,
    ) {
        let search = turn.search;
        let h = search.header;
        if search.leaps() {
            self.settle(turn.block, h, enter(spot));
            return;
        }
        let mut from = turn.block;
        let mut step = match search.sums.is_empty() {
            true => search.lanes() / 2,
            false => 0,
        };
        let mut place: fn(Term, Term) -> Place = Place::Halves;
        while step * search.size.bytes() >= 4 && step > 1 {
            if step < most {
                let own = self.constant(step);
                let (yes, no) = self.halved(from, Fact(count, Cmp::Ge, own), placed);
                let back = self.term(Node::Sub(spot, own));
                self.store_all(&Turn {
                    place: place(at, back),
                    block: yes,
                    ..*turn
                });
                self.settle(yes, h, enter(spot));
                from = no;
            }
            step /= 2;
            place = Place::Quarters;
        }
        self.settle(from, h, enter(at));
    }

    fn last_window(
        &mut self,
        turn: &Turn,
        at: Term,
        enter: &dyn Fn(Term) -> Vec<Term>,
        placed: &mut Vec<usize>,
    ) {
        let search = turn.search;
        let (h, high, size) = (search.header, search.high, search.size);
        let lanes = self.constant(search.lanes());
        let zero = self.constant(0);
        let back = self.term(Node::Sub(high, lanes));
        let window = Turn {
            place: Place::Whole(back),
            ..*turn
        };
        let mask = self.stop_mask(&window);
        let bits = self.bits_of(turn.block, size, mask);
        let (none, some) = self.halved(turn.block, Fact(bits, Cmp::Eq, zero), placed);
        self.settle(none, h, enter(high));
        let found = self.first_of(some, size, mask);
        let spot = self.term(Node::Add(back, found));
        let (after, before) = self.halved(some, Fact(spot, Cmp::Ge, at), placed);
        self.settle(after, h, enter(spot));
        self.settle(before, h, enter(at));
    }

    fn last_step(
        &mut self,
        turn: &Turn,
        (at, rest): (Term, Term),
        enter: &dyn Fn(Term) -> Vec<Term>,
        placed: &mut Vec<usize>,
    ) {
        let search = turn.search;
        let (h, high, size) = (search.header, search.high, search.size);
        let mut from = turn.block;
        let turn = |block: usize, place: Place| Turn {
            place,
            block,
            ..*turn
        };
        let mut step = search.lanes() / 2;
        let mut place: fn(Term, Term) -> Place = Place::Halves;
        while step * size.bytes() >= 4 && step > 1 {
            let count = self.constant(step);
            let (yes, no) = self.halved(from, Fact(rest, Cmp::Ge, count), placed);
            let back = self.term(Node::Sub(high, count));
            let here = turn(yes, place(at, back));
            let none = if search.stops() {
                let mask = self.stop_mask(&here);
                let found = self.first_of(yes, size, mask);
                if search.free {
                    self.store_all(&here);
                }
                let both = self.constant(2 * step);
                let (none, some) = self.halved(yes, Fact(found, Cmp::Ge, both), placed);
                let (near, far) = self.halved(some, Fact(found, Cmp::Lt, count), placed);
                let spot = self.term(Node::Add(at, found));
                self.up_to_stop(&here.inside(near), (at, spot, found, step), enter, placed);
                let over = self.term(Node::Sub(found, count));
                let spot = self.term(Node::Add(back, over));
                let past = self.term(Node::Sub(spot, at));
                self.up_to_stop(&here.inside(far), (at, spot, past, 2 * step), enter, placed);
                none
            } else {
                yes
            };
            if !search.free {
                self.store_all(&here.inside(none));
            }
            self.settle(none, h, enter(high));
            from = no;
            step /= 2;
            place = Place::Quarters;
        }
        self.settle(from, h, enter(at));
    }
}
