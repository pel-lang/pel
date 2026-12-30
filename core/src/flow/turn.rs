use super::{End, Fact, Flow, Item, Logic, Node, Term};
use crate::model::{Cmp, Region, Size};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

const MOST: usize = 96;
pub(super) const WAYS: u64 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Work {
    And,
    Or,
    Xor,
    Add,
    Sub,
    Mul,
    Right,
    Ratio(bool),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Value {
    Number(u64),
    Given(usize),
    Carried(usize),
    Steady(Term),
    Load(Term),
    Look(Term, u64, Rc<Value>),
    Signed(Rc<Value>),
    Round(Rc<Value>),
    Make(Work, Rc<Value>, Rc<Value>, Size),
    Pick(Rc<Test>, Rc<Value>, Rc<Value>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Test {
    Yes,
    No,
    Compare(Rc<Value>, Cmp, Rc<Value>),
    Both(Rc<Test>, Rc<Test>),
    Either(Rc<Test>, Rc<Test>),
}

pub(super) type Summary = Option<Rc<Value>>;

type Held = BTreeMap<usize, Rc<Value>>;

#[derive(Clone)]
pub(super) struct Write {
    pub region: Region,
    pub at: Term,
    pub size: Size,
    pub value: Rc<Value>,
}

#[derive(Clone, Default)]
pub(super) struct State {
    held: Held,
    args: Held,
    writes: Vec<Write>,
}

pub(super) enum Path {
    Fork(Rc<Test>, Box<Path>, Box<Path>),
    Next(Vec<Option<Rc<Value>>>, Vec<Write>),
    Leave,
    Give(Rc<Value>),
    Meet(Vec<Rc<Value>>),
}

pub(super) struct Walk<'a> {
    pub header: Option<usize>,
    pub own: Option<(Term, Term)>,
    pub opened: &'a [Summary],
    pub count: usize,
    pub why: Option<String>,
    pub within: Option<Size>,
    pub until: Option<usize>,
}

impl Walk<'_> {
    pub fn refuse<T>(&mut self, why: impl Into<String>) -> Option<T> {
        self.why.get_or_insert_with(|| why.into());
        None
    }
}

impl Test {
    pub fn compare(a: Rc<Value>, op: Cmp, b: Rc<Value>) -> Rc<Self> {
        match (&*a, &*b) {
            (Value::Number(x), Value::Number(y)) => match op.test(*x, *y) {
                true => Self::Yes.into(),
                false => Self::No.into(),
            },
            (Value::Pick(c, x, y), Value::Number(_)) if number(x) && number(y) => {
                let yes = Self::compare(x.clone(), op, b.clone());
                let no = Self::compare(y.clone(), op, b.clone());
                Self::choose(c, &yes, &no)
            }
            (Value::Number(_), Value::Pick(..)) => Self::compare(b, op.reverse(), a),
            _ => Self::Compare(a, op, b).into(),
        }
    }

    pub fn both(a: &Rc<Self>, b: &Rc<Self>) -> Rc<Self> {
        match (&**a, &**b) {
            (Self::No, _) | (_, Self::No) => Self::No.into(),
            (Self::Yes, _) => b.clone(),
            (_, Self::Yes) => a.clone(),
            _ if a == b => a.clone(),
            _ => Self::Both(a.clone(), b.clone()).into(),
        }
    }

    pub fn either(a: &Rc<Self>, b: &Rc<Self>) -> Rc<Self> {
        match (&**a, &**b) {
            (Self::Yes, _) | (_, Self::Yes) => Self::Yes.into(),
            (Self::No, _) => b.clone(),
            (_, Self::No) => a.clone(),
            _ if a == b => a.clone(),
            _ => Self::Either(a.clone(), b.clone()).into(),
        }
    }

    pub fn not(self: &Rc<Self>) -> Rc<Self> {
        match &**self {
            Self::Yes => Self::No.into(),
            Self::No => Self::Yes.into(),
            Self::Compare(a, op, b) => Self::Compare(a.clone(), op.invert(), b.clone()).into(),
            Self::Both(a, b) => Self::either(&a.not(), &b.not()),
            Self::Either(a, b) => Self::both(&a.not(), &b.not()),
        }
    }

    fn choose(c: &Rc<Self>, yes: &Rc<Self>, no: &Rc<Self>) -> Rc<Self> {
        if yes == no {
            return yes.clone();
        }
        match (&**yes, &**no) {
            (Self::Yes, _) => Self::either(c, no),
            (_, Self::No) => Self::both(c, yes),
            (Self::No, _) => Self::both(&c.not(), no),
            (_, Self::Yes) => Self::either(&c.not(), yes),
            _ => Self::either(&Self::both(c, yes), &Self::both(&c.not(), no)),
        }
    }

    fn place(self: &Rc<Self>, given: &[Rc<Value>]) -> Option<Rc<Self>> {
        Some(match &**self {
            Self::Yes | Self::No => self.clone(),
            Self::Compare(a, op, b) => Self::compare(a.place(given)?, *op, b.place(given)?),
            Self::Both(a, b) => Self::both(&a.place(given)?, &b.place(given)?),
            Self::Either(a, b) => Self::either(&a.place(given)?, &b.place(given)?),
        })
    }
}

fn number(x: &Value) -> bool {
    matches!(x, Value::Number(_))
}

impl Value {
    fn pick(c: &Rc<Test>, a: Rc<Self>, b: Rc<Self>) -> Rc<Self> {
        match &**c {
            Test::Yes => a,
            Test::No => b,
            _ if a == b => a,
            _ => {
                if let Self::Pick(d, x, y) = &*a {
                    if *y == b {
                        return Self::Pick(Test::both(c, d), x.clone(), b).into();
                    }
                }
                if let Self::Pick(d, x, y) = &*b {
                    if *x == a {
                        return Self::Pick(Test::either(c, d), a, y.clone()).into();
                    }
                }
                Self::Pick(c.clone(), a, b).into()
            }
        }
    }

    fn place(self: &Rc<Self>, given: &[Rc<Self>]) -> Option<Rc<Self>> {
        Some(match &**self {
            Self::Number(_) => self.clone(),
            Self::Given(j) => given.get(*j)?.clone(),
            Self::Steady(_) | Self::Load(_) | Self::Look(..) | Self::Carried(_) => return None,
            Self::Make(op, a, b, size) => {
                Self::Make(*op, a.place(given)?, b.place(given)?, *size).into()
            }
            Self::Pick(c, a, b) => Self::pick(&c.place(given)?, a.place(given)?, b.place(given)?),
            Self::Signed(x) => Self::Signed(x.place(given)?).into(),
            Self::Round(x) => Self::Round(x.place(given)?).into(),
        })
    }
}

impl Value {
    pub fn gains(self: &Rc<Self>, own: usize) -> Option<Vec<Rc<Self>>> {
        match &**self {
            Self::Carried(p) => (*p == own).then(Vec::new),
            Self::Round(x) => x.gains(own),
            Self::Make(Work::Add, a, b, _) => {
                let (a, b) = match a.carries() {
                    true => (a, b),
                    false => (b, a),
                };
                let mut all = a.gains(own).filter(|_| !b.carries())?;
                all.push(b.clone());
                Some(all)
            }
            Self::Pick(c, a, b) if !c.carries() => {
                let (a, b) = (a.gains(own)?, b.gains(own)?);
                let part = |all: &[Rc<Self>], i: usize| match all.get(i) {
                    Some(x) => x.clone(),
                    None => Self::Number(0).into(),
                };
                let all = 0..a.len().max(b.len());
                Some(
                    all.map(|i| Self::pick(c, part(&a, i), part(&b, i)))
                        .collect(),
                )
            }
            _ => None,
        }
    }

    pub fn read_as(&self, size: Size, read: u64) -> Option<u64> {
        let most = u64::try_from(size.limit() - 1).ok()?;
        let made = match self {
            Self::Number(n) => *n,
            Self::Load(_) => read,
            Self::Make(op, a, b, _) => {
                let (a, b) = (a.read_as(size, read)?, b.read_as(size, read)?);
                match op {
                    Work::And => a & b,
                    Work::Or => a | b,
                    Work::Xor => a ^ b,
                    Work::Add => a.wrapping_add(b),
                    Work::Sub => a.wrapping_sub(b),
                    Work::Mul => a.wrapping_mul(b),
                    Work::Right => a >> b,
                    Work::Ratio(true) => a.checked_rem(b)?,
                    Work::Ratio(false) => a.checked_div(b)?,
                }
            }
            Self::Pick(c, a, b) => match c.read_as(size, read)? {
                true => a.read_as(size, read)?,
                false => b.read_as(size, read)?,
            },
            _ => return None,
        };
        Some(made & most)
    }

    pub fn carries(&self) -> bool {
        match self {
            Self::Carried(_) => true,
            Self::Signed(x) | Self::Round(x) | Self::Look(_, _, x) => x.carries(),
            Self::Make(_, a, b, _) => a.carries() || b.carries(),
            Self::Pick(c, a, b) => c.carries() || a.carries() || b.carries(),
            _ => false,
        }
    }
}

impl Value {
    pub fn rounds(&self) -> bool {
        match self {
            Self::Round(_) => true,
            Self::Pick(_, a, b) => a.rounds() || b.rounds(),
            _ => false,
        }
    }

    pub fn has_sign(&self) -> bool {
        match self {
            Self::Signed(_) => true,
            Self::Round(x) | Self::Look(_, _, x) => x.has_sign(),
            Self::Make(_, a, b, _) => a.has_sign() || b.has_sign(),
            Self::Pick(c, a, b) => c.has_sign() || a.has_sign() || b.has_sign(),
            _ => false,
        }
    }

    pub fn all_signed(&self) -> bool {
        match self {
            Self::Signed(_) | Self::Number(0) => true,
            Self::Pick(c, a, b) => !c.has_sign() && a.all_signed() && b.all_signed(),
            _ => false,
        }
    }
}

impl Test {
    pub fn has_sign(&self) -> bool {
        match self {
            Self::Yes | Self::No => false,
            Self::Compare(a, _, b) => a.has_sign() || b.has_sign(),
            Self::Both(a, b) | Self::Either(a, b) => a.has_sign() || b.has_sign(),
        }
    }

    pub fn read_as(&self, size: Size, read: u64) -> Option<bool> {
        Some(match self {
            Self::Yes => true,
            Self::No => false,
            Self::Compare(a, op, b) => op.test(a.read_as(size, read)?, b.read_as(size, read)?),
            Self::Both(a, b) => a.read_as(size, read)? && b.read_as(size, read)?,
            Self::Either(a, b) => a.read_as(size, read)? || b.read_as(size, read)?,
        })
    }

    pub fn carries(&self) -> bool {
        match self {
            Self::Yes | Self::No => false,
            Self::Compare(a, _, b) => a.carries() || b.carries(),
            Self::Both(a, b) | Self::Either(a, b) => a.carries() || b.carries(),
        }
    }
}

impl Path {
    pub fn result(&self, k: usize, own: usize) -> Summary {
        match self {
            Self::Leave | Self::Give(_) | Self::Meet(_) => None,
            Self::Next(all, _) => {
                let same = || Value::Carried(own).into();
                Some(all[k].clone().unwrap_or_else(same))
            }
            Self::Fork(c, a, b) => match (a.result(k, own), b.result(k, own)) {
                (Some(a), Some(b)) => Some(Value::pick(c, a, b)),
                (a, b) => a.or(b),
            },
        }
    }

    pub fn stop(&self) -> Rc<Test> {
        match self {
            Self::Fork(c, a, b) => Test::choose(c, &a.stop(), &b.stop()),
            Self::Next(..) => Test::No.into(),
            Self::Leave | Self::Give(_) | Self::Meet(_) => Test::Yes.into(),
        }
    }

    fn met(&self) -> Option<Vec<Rc<Value>>> {
        match self {
            Self::Meet(all) => Some(all.clone()),
            Self::Fork(c, a, b) => {
                let (a, b) = (a.met()?, b.met()?);
                let both = a.into_iter().zip(b);
                Some(both.map(|(a, b)| Value::pick(c, a, b)).collect())
            }
            _ => None,
        }
    }

    fn given(&self) -> Summary {
        match self {
            Self::Fork(c, a, b) => Some(Value::pick(c, a.given()?, b.given()?)),
            Self::Give(x) => Some(x.clone()),
            _ => None,
        }
    }

    pub fn onward(&self, each: &mut dyn FnMut(&[Summary])) {
        match self {
            Self::Fork(_, a, b) => {
                a.onward(each);
                b.onward(each);
            }
            Self::Next(all, _) => each(all),
            _ => {}
        }
    }

    pub fn stored(&self) -> Option<Option<Vec<Write>>> {
        match self {
            Self::Leave | Self::Give(_) | Self::Meet(_) => Some(None),
            Self::Next(_, all) => Some(Some(all.clone())),
            Self::Fork(c, a, b) => {
                let (a, b) = match (a.stored()?, b.stored()?) {
                    (Some(a), Some(b)) => (a, b),
                    (a, b) => return Some(a.or(b)),
                };
                let same = |(a, b): (&Write, &Write)| (a.region, a.at) == (b.region, b.at);
                if a.len() != b.len() || !a.iter().zip(&b).all(same) {
                    return None;
                }
                let both = a.into_iter().zip(b).map(|(a, b)| Write {
                    value: Value::pick(c, a.value, b.value),
                    ..a
                });
                Some(Some(both.collect()))
            }
        }
    }
}

impl Flow {
    pub(super) fn sums_up(&self) -> bool {
        let quiet = |b: &super::Block| b.fresh.is_none() && b.loops.is_empty();
        self.blocks.len() <= 24 && self.blocks.iter().all(quiet)
    }

    pub(super) fn loops(&self) -> bool {
        self.blocks.iter().any(|b| !b.loops.is_empty())
    }

    pub(super) fn summary(&mut self, words: usize, opened: &[Summary]) -> Summary {
        let mut walk = Walk {
            header: None,
            own: None,
            opened,
            count: 0,
            why: None,
            within: None,
            until: None,
        };
        let first = self.order[0];
        let args = (0..words).map(|j| (j, Rc::new(Value::Given(j))));
        let state = State {
            args: args.collect(),
            ..State::default()
        };
        self.walk(&mut walk, first, &state)?.given()
    }

    fn roof(&self, x: Term) -> Option<u64> {
        match self.node(x) {
            Node::Num(n) => Some(n),
            Node::Load(_, region, _, size) => {
                let top = self.tabled.get(&region).and_then(|&k| self.top(k));
                top.or(u64::try_from(size.limit() - 1).ok())
            }
            Node::Wrap(a) => self.roof(a),
            Node::Bits(Logic::Or | Logic::Xor, a, b) => {
                let most = self.roof(a)?.max(self.roof(b)?);
                Some(most.checked_add(1)?.checked_next_power_of_two()? - 1)
            }
            Node::Add(a, b) => self.roof(a)?.checked_add(self.roof(b)?),
            Node::Mul(a, b) => self.roof(a)?.checked_mul(self.roof(b)?),
            Node::Sub(a, _) => self.roof(a),
            Node::Div(a, b) => self.roof(a)?.checked_div(self.number(b)?),
            Node::Mod(a, b) => Some(self.roof(a)?.min(self.number(b)?.checked_sub(1)?)),
            _ => None,
        }
    }

    fn lane_room(&self, block: usize, x: Term) -> Size {
        let mut known = self.globals.clone();
        known.extend(self.facts_after(block));
        let sizes = [Size::Byte, Size::Half, Size::Word];
        let roof = self.roof(x);
        let fits = |size: &Size| {
            let limit = u64::try_from(size.limit() - 1).expect("a small size");
            let most = self.interned(Node::Num(limit));
            let shown = |most| self.entails(&known, Fact(x, Cmp::Le, most));
            roof.is_some_and(|roof| roof <= limit) || most.is_some_and(shown)
        };
        sizes.into_iter().find(fits).unwrap_or(Size::Double)
    }

    fn low_part(&self, mask: Term) -> Option<Size> {
        let sizes = [Size::Byte, Size::Half, Size::Word];
        let most = u128::from(self.number(mask)?);
        sizes.into_iter().find(|size| most < size.limit())
    }

    fn seen_low(
        &mut self,
        walk: &mut Walk,
        block: usize,
        x: Term,
        mask: Term,
        state: &State,
    ) -> Option<Rc<Value>> {
        let within = walk.within;
        walk.within = self.low_part(mask).or(within);
        let x = self.seen_as(walk, block, x, state);
        walk.within = within;
        let mask = Value::Number(self.number(mask)?).into();
        Some(Value::Make(Work::And, x?, mask, Size::Byte).into())
    }

    fn scalar_ratio(&self, node: Node) -> Option<(Term, u64, bool)> {
        if !crate::switch::on("PEL_LANE_SCALE") || !super::facts::Licence::Range.open() {
            return None;
        }
        let (input, by, rest) = match node {
            Node::Div(a, b) => (a, b, false),
            Node::Sub(a, product) => {
                let Node::Mul(q, b) = self.node(product) else {
                    return None;
                };
                if self.node(q) != Node::Div(a, b) {
                    return None;
                }
                (a, b, true)
            }
            _ => return None,
        };
        let d = self.number(by)?;
        (d > 1 && !d.is_power_of_two()).then_some((input, d, rest))
    }

    fn seen_as(
        &mut self,
        walk: &mut Walk,
        block: usize,
        x: Term,
        state: &State,
    ) -> Option<Rc<Value>> {
        let held = &state.held;
        for most in [255, 65535, u64::from(u32::MAX)] {
            self.constant(most);
        }
        let moved = |f: &Self, x: Term| match walk.own {
            Some((own, _)) => {
                let inside = held.keys().any(|p| f.free[x.0].contains(p));
                let mut over = f.free[x.0].iter();
                inside || f.moves_with(x, own) || over.any(|&p| f.held_over(walk, p))
            }
            None => true,
        };
        if let Some(n) = self.number(x) {
            let most = walk
                .within
                .and_then(|size| u64::try_from(size.limit() - 1).ok());
            return Some(Value::Number(n & most.unwrap_or(u64::MAX)).into());
        }
        if !moved(self, x) {
            if self.lasting(walk.header?, x) {
                return Some(Value::Steady(x).into());
            }
            let text = self.spelled(x);
            return walk.refuse(format!("'{text}' changes from turn to turn"));
        }
        let node = self.node(x);
        if walk.header.is_some() {
            if let Some((a, d, remainder)) = self.scalar_ratio(node) {
                let size = self.lane_room(block, a);
                let within = walk.within.take();
                let value = self.seen_as(walk, block, a, state);
                walk.within = within;
                let by = Value::Number(d).into();
                return Some(Value::Make(Work::Ratio(remainder), value?, by, size).into());
            }
        }
        let (op, a, b) = match node {
            Node::Param(p) => match held.get(&p) {
                Some(x) => return Some(x.clone()),
                None if self.held_over(walk, p) => return Some(Value::Carried(p).into()),
                None => return walk.refuse("a turn uses the number of the turn as a value"),
            },
            Node::Arg(j) => return state.args.get(&j).cloned(),
            Node::Load(memory, region, at, size) => {
                let (own, _) = walk.own?;
                let still = !moved(self, memory) && self.lasting(walk.header?, memory);
                let still = still || state.writes.iter().all(|w| w.region != region);
                let here = held.keys().all(|p| !self.free[at.0].contains(p));
                let good = size != Size::Quad && self.moves_with(at, own) && !self.read_in(at);
                if still && here && good {
                    return Some(Value::Load(x).into());
                }
                if let Some(count) = self.looks_up(block, x).filter(|_| still) {
                    let index = self.seen_as(walk, block, at, state)?;
                    return Some(Value::Look(x, count, index).into());
                }
                let text = self.spelled(x);
                return walk.refuse(match still {
                    true => format!("the place of '{text}' depends on a value that was read"),
                    false => format!("'{text}' can be a value that an earlier turn wrote"),
                });
            }
            Node::Bits(Logic::Extend, a, b) => {
                let bits = self.number(b);
                let Node::Load(_, _, _, size) = self.node(a) else {
                    return walk.refuse("a signed value is not read from a slice");
                };
                if bits != Some(8 * size.bytes()) {
                    return walk.refuse("a signed value has another size than its element");
                }
                let a = self.seen_as(walk, block, a, state)?;
                return Some(Value::Signed(a).into());
            }
            Node::Wrap(a) if walk.within.is_some() || self.roof(a).is_some() => {
                return self.seen_as(walk, block, a, state)
            }
            Node::Wrap(a) => {
                let a = self.seen_as(walk, block, a, state)?;
                return match &*a {
                    Value::Make(Work::Add, ..) if a.carries() => Some(Value::Round(a).into()),
                    _ => walk.refuse("a value wraps around inside a turn"),
                };
            }
            Node::Bits(Logic::And, a, b) if self.low_part(b).is_some() => {
                return self.seen_low(walk, block, a, b, state);
            }
            Node::Bits(Logic::And, a, b) => (Work::And, a, b),
            Node::Bits(Logic::Or, a, b) => (Work::Or, a, b),
            Node::Bits(Logic::Xor, a, b) => (Work::Xor, a, b),
            Node::Add(a, b) => (Work::Add, a, b),
            Node::Sub(a, b) => (Work::Sub, a, b),
            Node::Mul(a, b) => (Work::Mul, a, b),
            Node::Div(a, b) => {
                let Some(k) = self.number(b).filter(|n| n.is_power_of_two()) else {
                    return walk.refuse("a division has no form for several values at once");
                };
                let within = walk.within.take();
                let a = self.seen_as(walk, block, a, state);
                walk.within = within;
                let a = a?;
                let k = Value::Number(k.trailing_zeros().into()).into();
                return Some(Value::Make(Work::Right, a, k, Size::Byte).into());
            }
            Node::Mod(a, b) => {
                let Some(k) = self.number(b).filter(|n| n.is_power_of_two()) else {
                    return walk.refuse("a division has no form for several values at once");
                };
                let k = self.constant(k - 1);
                return self.seen_low(walk, block, a, k, state);
            }
            _ => {
                let text = self.spelled(x);
                return walk.refuse(format!("'{text}' has no form for several values at once"));
            }
        };
        let size = match op {
            Work::Add | Work::Sub | Work::Mul => {
                let room = self.lane_room(block, x);
                let low = walk.within.filter(|low| low.bytes() < room.bytes());
                low.unwrap_or(room)
            }
            _ => Size::Byte,
        };
        let a = self.seen_as(walk, block, a, state)?;
        let b = self.seen_as(walk, block, b, state)?;
        Some(Value::Make(op, a, b, size).into())
    }

    fn looks_up(&mut self, block: usize, x: Term) -> Option<u64> {
        let Node::Load(_, region, at, Size::Byte) = self.node(x) else {
            return None;
        };
        let room = self.room_of(region);
        let mut known = self.globals.clone();
        known.extend(self.facts_after(block));
        [WAYS, 2 * WAYS, 4 * WAYS].into_iter().find(|&n| {
            let count = self.constant(n);
            self.entails(&known, Fact(count, Cmp::Le, room))
                && self.entails(&known, Fact(at, Cmp::Lt, count))
        })
    }

    fn held_over(&self, walk: &Walk, p: usize) -> bool {
        let own = walk.own.map(|own| self.node(own.0));
        let params = |h: usize| self.blocks[h].params.contains(&p);
        walk.header.is_some_and(params) && own != Some(Node::Param(p))
    }

    fn meeting(
        &mut self,
        walk: &mut Walk,
        block: usize,
        (test, yes, no): (&Rc<Test>, usize, usize),
        state: &State,
    ) -> Option<(usize, Vec<Rc<Value>>)> {
        let below = |&k: &usize| {
            let b = &self.blocks[k];
            b.above == Some(block) && b.entries.len() > 1 && Some(k) != walk.header
        };
        let to = (0..self.blocks.len()).find(below)?;
        let (count, why) = (walk.count, walk.why.clone());
        let before = walk.until.replace(to);
        let quiet = |f: &Self, k: usize| {
            let writes = |i: &Item| matches!(i, Item::Write(_));
            let above = |mut j: usize| loop {
                match f.blocks[j].above {
                    Some(up) if up == block => return true,
                    Some(up) => j = up,
                    None => return false,
                }
            };
            k == to || !above(k) || !f.blocks[k].items.iter().any(writes)
        };
        let still = self.blocks[to].fresh.is_none() && {
            let mut open = vec![yes, no];
            let mut seen = BTreeSet::from([to]);
            let mut good = true;
            while let Some(k) = open.pop() {
                if seen.insert(k) {
                    good &= quiet(self, k);
                    open.extend(self.blocks[k].targets());
                }
                if seen.len() > 16 {
                    good = false;
                    break;
                }
            }
            good
        };
        let found = still.then(|| {
            let yes = self.walk(walk, yes, state)?;
            let no = self.walk(walk, no, state)?;
            Path::Fork(test.clone(), yes.into(), no.into()).met()
        });
        walk.until = before;
        match found.flatten() {
            Some(all) => Some((to, all)),
            None => {
                walk.count = count;
                walk.why = why;
                None
            }
        }
    }

    pub(super) fn walk(&mut self, walk: &mut Walk, block: usize, state: &State) -> Option<Path> {
        walk.count += 1;
        if walk.count > MOST {
            return walk.refuse("a turn has too many ways through it");
        }
        let header = walk.header;
        let inside = |f: &Self, k: usize| match header {
            Some(h) => f.blocks[k].loops.contains(&h),
            None => true,
        };
        if !inside(self, block) {
            return Some(Path::Leave);
        }
        let mut state = state.clone();
        for item in self.blocks[block].items.clone() {
            let x = match item {
                Item::Write(x) => x,
                Item::Lane(_) => return walk.refuse("the loop already uses vectors"),
                _ => continue,
            };
            let (Node::Store(_, region, at, value, size), Some(_)) = (self.node(x), walk.header)
            else {
                return walk.refuse("a turn writes outside of the slices");
            };
            if size == Size::Quad || state.writes.iter().any(|w| w.region == region) {
                return walk.refuse("a turn writes twice to one slice");
            }
            let value = self.seen_as(walk, block, value, &state)?;
            state.writes.push(Write {
                region,
                at,
                size,
                value,
            });
        }
        let state = &state;
        match self.blocks[block].end.clone() {
            End::Open => None,
            End::Return(_, all) => match (walk.header, &all[..]) {
                (Some(_), _) => Some(Path::Leave),
                (None, &[x]) => self.seen_as(walk, block, x, state).map(Path::Give),
                _ => None,
            },
            End::Branch(fact, yes, no) => {
                let bound = |f: Fact| match walk.own {
                    Some((own, high)) => {
                        f == Fact(own, Cmp::Lt, high) || f == Fact(high, Cmp::Gt, own)
                    }
                    None => false,
                };
                if bound(fact) {
                    return self.walk(walk, yes, state);
                }
                if bound(fact.invert()) {
                    return self.walk(walk, no, state);
                }
                let a = self.seen_as(walk, block, fact.0, state)?;
                let b = self.seen_as(walk, block, fact.2, state)?;
                let test = Test::compare(a, fact.1, b);
                if let Some((to, all)) = self.meeting(walk, block, (&test, yes, no), state) {
                    let mut state = state.clone();
                    let params = self.blocks[to].params.clone();
                    state.held.extend(params.into_iter().zip(all));
                    return self.walk(walk, to, &state);
                }
                let yes = self.walk(walk, yes, state)?;
                let no = self.walk(walk, no, state)?;
                Some(Path::Fork(test, yes.into(), no.into()))
            }
            End::Jump(to, all) => {
                if walk.header == Some(to) {
                    let params = self.blocks[to].params.clone();
                    let mut next = Vec::new();
                    for (&p, &x) in params.iter().zip(&all) {
                        let same = self.term(Node::Param(p)) == x;
                        next.push(match same {
                            true => None,
                            false => Some(match self.seen_as(walk, block, x, state) {
                                Some(value) => value,
                                None => Value::Steady(x).into(),
                            }),
                        });
                    }
                    return Some(Path::Next(next, state.writes.clone()));
                }
                if !inside(self, to) {
                    return Some(Path::Leave);
                }
                if walk.until == Some(to) {
                    let all = all.into_iter().map(|x| self.seen_as(walk, block, x, state));
                    return Some(Path::Meet(all.collect::<Option<_>>()?));
                }
                let mut state = state.clone();
                for (p, x) in self.blocks[to].params.clone().into_iter().zip(all) {
                    let value = self.seen_as(walk, block, x, &state)?;
                    state.held.insert(p, value);
                }
                self.walk(walk, to, &state)
            }
            End::Call(index, words, to) => {
                let Some(open) = walk.opened.get(index).cloned().flatten() else {
                    return walk.refuse("a turn calls a function that is not only a formula");
                };
                let next = &self.blocks[to];
                let &[p] = &next.params[..] else {
                    return walk.refuse("a turn calls a function with several results");
                };
                if next.fresh.is_some() || !next.state.is_empty() {
                    return None;
                }
                let mut given = Vec::new();
                for x in words {
                    given.push(self.seen_as(walk, block, x, state)?);
                }
                let mut state = state.clone();
                state.held.insert(p, open.place(&given)?);
                self.walk(walk, to, &state)
            }
        }
    }
}
