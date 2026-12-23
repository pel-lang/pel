use super::build::{Builder, Cursor};
use super::spec::Tag;
use super::{Fact, Flow, Item, Node, Term};
use crate::arm::{Trio, Vector};
use crate::model::{Cmp, Reason, Size, Width};
use crate::parse::{Expr, Function, Lane, Op};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Act {
    Spread,
    Add,
    Sub,
    Mul,
    Min,
    Max,
    Equal,
    Above,
    Least,
    And,
    Or,
    Xor,
    Select,
    Left(u8),
    Right(u8),
    Take(u8),
    Sum,
    Largest,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Make {
    Read(u16),
    Three(Trio, Size),
    By(Trio, u8),
    Plain(Act, Size),
}

pub(super) struct Form {
    pub reads: Vec<Term>,
    pub make: Make,
}

impl Act {
    pub fn wide(self) -> bool {
        !matches!(self, Self::Take(_) | Self::Sum | Self::Largest)
    }

    fn arity(self) -> usize {
        match self {
            Self::Select => 3,
            Self::Spread | Self::Left(_) | Self::Right(_) => 1,
            Self::Take(_) | Self::Sum | Self::Largest => 1,
            _ => 2,
        }
    }

    pub fn most(self, size: Size) -> u128 {
        let lane = size.limit() - 1;
        match self {
            Self::Take(_) | Self::Largest => lane,
            Self::Sum => lane * u128::from(16 / size.bytes()),
            _ => u128::MAX,
        }
    }

    pub fn name(self) -> String {
        match self {
            Self::Left(k) => format!("lane_left {k}"),
            Self::Right(k) => format!("lane_right {k}"),
            Self::Take(k) => format!("lane_take {k}"),
            act => format!("lane_{act:?}").to_lowercase(),
        }
    }

    fn trio(self) -> Option<Trio> {
        Some(match self {
            Self::Add => Trio::Add,
            Self::Sub => Trio::Sub,
            Self::Mul => Trio::Mul,
            Self::Min => Trio::Min,
            Self::Max => Trio::Max,
            Self::Equal => Trio::Equal,
            Self::Above => Trio::Above,
            Self::Least => Trio::Least,
            Self::And => Trio::And,
            Self::Or => Trio::Or,
            Self::Xor => Trio::Xor,
            Self::Select => Trio::Pick,
            _ => return None,
        })
    }
}

impl Make {
    pub fn code(self, d: u16, reads: &[u16]) -> Vector {
        let last = reads.len() - 1;
        match self {
            Self::Read(off) => Vector::Read(d, reads[0], off),
            Self::Three(op, size) => Vector::Three(op, size, d, reads[last - 1], reads[last]),
            Self::By(op, i) => Vector::By(op, d, reads[last - 1], reads[last], i),
            Self::Plain(act, size) => match act {
                Act::Left(k) => Vector::Left(size, d, reads[0], k),
                Act::Right(k) => Vector::Right(size, d, reads[0], k),
                Act::Take(k) => Vector::Take(size, d, reads[0], k),
                Act::Sum => Vector::Sum(size, d, reads[0]),
                Act::Largest => Vector::Largest(size, d, reads[0]),
                _ => Vector::Spread(size, d, reads[0]),
            },
        }
    }

    pub fn tied(self) -> bool {
        matches!(self, Self::Three(op, _) | Self::By(op, _) if op.tied())
    }
}

pub(super) fn passes(f: &Function) -> Result<(), String> {
    let vector = |w: &Width| matches!(w, Width::Vector(_));
    let given = f.signature.scalars.iter().map(|s| s.width);
    if given.chain(f.results()).any(|w| vector(&w)) {
        return Err(format!(
            "'{}' takes or returns a vector, so it must be inline",
            f.name
        ));
    }
    Ok(())
}

impl Flow {
    pub(super) fn laned(&self) -> bool {
        !self.wide.is_empty() || self.nodes.iter().any(|n| matches!(n, Node::Lane(..)))
    }

    pub(super) fn form(&self, x: Term) -> Option<Form> {
        let form = |reads: Vec<Term>, make| Some(Form { reads, make });
        let (act, size, all) = match self.node(x) {
            Node::Lane(act, size, all) => (act, size, all),
            Node::Load(.., Size::Quad) => {
                let (at, off) = self.places[&x];
                return form(vec![at], Make::Read(off));
            }
            _ => return None,
        };
        let [a, b, _] = all;
        let product = |x: Term| match self.node(x) {
            Node::Lane(Act::Mul, own, [a, b, _]) if own == size => Some((a, b)),
            _ => None,
        };
        let single = |x: Term| match self.node(x) {
            Node::Lane(Act::Spread, Size::Word, [x, ..]) if size == Size::Word => {
                match self.node(x) {
                    Node::Lane(Act::Take(i), Size::Word, [from, ..]) => Some((from, i)),
                    _ => None,
                }
            }
            _ => None,
        };
        let times = |own: Option<Term>, op: Trio, a: Term, b: Term| {
            let first = own.into_iter();
            match (single(a), single(b)) {
                (_, Some((from, i))) => form(first.chain([a, from]).collect(), Make::By(op, i)),
                (Some((from, i)), _) => form(first.chain([b, from]).collect(), Make::By(op, i)),
                _ => form(first.chain([a, b]).collect(), Make::Three(op, size)),
            }
        };
        match (act, product(a), product(b)) {
            (Act::Mul, ..) => return times(None, Trio::Mul, a, b),
            (Act::Add, _, Some((c, d))) => return times(Some(a), Trio::AddMul, c, d),
            (Act::Add, Some((c, d)), _) => return times(Some(b), Trio::AddMul, c, d),
            (Act::Sub, _, Some((c, d))) => return times(Some(a), Trio::SubMul, c, d),
            _ => {}
        }
        let make = match act.trio() {
            Some(op) => Make::Three(op, size),
            None => Make::Plain(act, size),
        };
        form(all[..act.arity()].to_vec(), make)
    }

    fn apart(&mut self, x: Term) -> (Option<Term>, u64) {
        match self.node(x) {
            Node::Num(n) => (None, n),
            Node::Add(a, b) => {
                let ((a, m), (b, n)) = (self.apart(a), self.apart(b));
                let sum = match (a, b) {
                    (Some(a), Some(b)) => Some(self.term(Node::Add(a, b))),
                    (a, b) => a.or(b),
                };
                (sum, m.saturating_add(n))
            }
            Node::Mul(a, b) => {
                let Some(by) = self.number(b) else {
                    return (Some(x), 0);
                };
                let (a, m) = self.apart(a);
                let whole = a.map(|a| match self.node(a) {
                    Node::Mul(c, d)
                        if self.number(d).is_some_and(|d| d.checked_mul(by).is_some()) =>
                    {
                        let d = self.constant(self.number(d).unwrap_or(1) * by);
                        self.term(Node::Mul(c, d))
                    }
                    _ => self.term(Node::Mul(a, b)),
                });
                (whole, m.saturating_mul(by))
            }
            _ => (Some(x), 0),
        }
    }

    pub(super) fn settle_places(&mut self) {
        for k in 0..self.nodes.len() {
            let (region, index) = match self.nodes[k] {
                Node::Load(_, region, index, Size::Quad) => (region, index),
                Node::Store(_, region, index, _, Size::Quad) => (region, index),
                _ => continue,
            };
            let (index, off) = match self.apart(index) {
                (rest, off) if off % 16 == 0 && off < 65536 => (rest, off as u16),
                _ => (Some(index), 0),
            };
            let base = self.term(Node::Arg(region.0));
            let at = match index {
                None => base,
                Some(index) => {
                    let (step, by) = match self.node(index) {
                        Node::Mul(a, n) => match self.number(n).and_then(super::exponent) {
                            Some(by) => (a, by),
                            None => (index, 0),
                        },
                        _ => (index, 0),
                    };
                    let at = self.term(Node::Add(base, index));
                    self.spots.insert(at, (base, step, by));
                    at
                }
            };
            self.places.insert(Term(k), (at, off));
        }
    }
}

impl Builder<'_> {
    pub(super) fn vector(&self, s: &Cursor, name: &str) -> Option<Size> {
        match s.names.get(name)?.tag {
            Some(Width::Vector(size)) => Some(size),
            _ => None,
        }
    }

    pub(super) fn made(&mut self, block: usize, x: Term) {
        let items = &mut self.flow.blocks[block].items;
        if !items.iter().any(|i| matches!(i, Item::Lane(y) if *y == x)) {
            items.push(Item::Lane(x));
        }
    }

    fn act(&mut self, s: &Cursor, act: Act, size: Size, given: &[Term]) -> (Term, Tag) {
        let zero = self.flow.constant(0);
        let at = |k: usize| given.get(k).copied().unwrap_or(zero);
        let x = self.flow.term(Node::Lane(act, size, [at(0), at(1), at(2)]));
        self.made(s.block, x);
        if act.wide() {
            self.flow.wide.insert(x);
            return (x, Some(Width::Vector(size)));
        }
        if let Ok(most) = u64::try_from(act.most(size)) {
            let most = self.flow.constant(most);
            let items = &mut self.flow.blocks[s.block].items;
            items.push(Item::Typed(x, Fact(x, Cmp::Le, most)));
        }
        (x, None)
    }

    fn spread(&mut self, s: &Cursor, size: Size, x: Term) -> Term {
        let most = u64::try_from(size.limit() - 1).unwrap_or(u64::MAX);
        let most = self.flow.constant(most);
        self.need(s.block, Reason::Narrowing, Fact(x, Cmp::Le, most));
        self.act(s, Act::Spread, size, &[x]).0
    }

    pub(super) fn part(
        &mut self,
        s: &Cursor,
        name: &str,
        index: &Expr,
    ) -> Result<(Term, Tag), String> {
        let size = self.vector(s, name).ok_or("expected a vector")?;
        let index = self.scalar(s, index)?;
        let index = self.flow.number(index).filter(|&i| i < 16 / size.bytes());
        let index = index.ok_or("a lane needs a constant index below the number of lanes")?;
        let x = s.names[name].term;
        Ok(self.act(s, Act::Take(index as u8), size, &[x]))
    }

    fn both(
        &mut self,
        s: &Cursor,
        a: (Term, Tag),
        b: (Term, Tag),
    ) -> Result<(Size, Term, Term), String> {
        match (a, b) {
            ((a, Some(Width::Vector(size))), (b, Some(Width::Vector(own)))) if size == own => {
                Ok((size, a, b))
            }
            ((a, Some(Width::Vector(size))), (b, None)) => Ok((size, a, self.spread(s, size, b))),
            ((a, None), (b, Some(Width::Vector(size)))) => Ok((size, self.spread(s, size, a), b)),
            ((_, Some(Width::Vector(_))), (_, Some(Width::Vector(_)))) => {
                Err("both vectors need the same type".into())
            }
            _ => Err("expected a number".into()),
        }
    }

    pub(super) fn wide(
        &mut self,
        s: &Cursor,
        op: Op,
        a: (Term, Tag),
        b: (Term, Tag),
    ) -> Result<(Term, Tag), String> {
        if let (Op::Shl | Op::Shr, (x, Some(Width::Vector(size))), (k, None)) = (op, a, b) {
            let bits = 8 * size.bytes();
            let k = self.flow.number(k).filter(|&k| k < bits);
            let k = k.ok_or("a shift of lanes needs a constant below their size")? as u8;
            return Ok(match op {
                _ if k == 0 => (x, a.1),
                Op::Shl => self.act(s, Act::Left(k), size, &[x]),
                _ => self.act(s, Act::Right(k), size, &[x]),
            });
        }
        let act = match op {
            Op::Add => Act::Add,
            Op::Mul => Act::Mul,
            Op::And => Act::And,
            Op::Or => Act::Or,
            Op::Xor => Act::Xor,
            _ => return Err("this operator does not work on vectors".into()),
        };
        let (size, a, b) = self.both(s, a, b)?;
        if act == Act::Mul && size == Size::Double {
            return Err("the processor has no multiplication for lanes of 64 bits".into());
        }
        Ok(self.act(s, act, size, &[a, b]))
    }

    pub(super) fn laned(
        &mut self,
        s: &Cursor,
        op: Lane,
        all: &[Expr],
    ) -> Result<(Term, Tag), String> {
        let mut given = Vec::new();
        for e in all {
            given.push(self.expr(s, e)?);
        }
        if let Lane::Spread(size) = op {
            let (x, None) = given[0] else {
                return Err("expected a number".into());
            };
            let x = self.spread(s, size, x);
            return Ok((x, Some(Width::Vector(size))));
        }
        let small = |size: Size| match size {
            Size::Double => {
                Err("the processor has no such operation for lanes of 64 bits".to_string())
            }
            _ => Ok(()),
        };
        let own = match given.iter().find_map(|g| g.1) {
            Some(Width::Vector(size)) => size,
            _ => return Err("this method needs a vector".into()),
        };
        let (act, swap) = match op {
            Lane::Sum | Lane::Largest => {
                small(own)?;
                let act = if op == Lane::Sum {
                    Act::Sum
                } else {
                    Act::Largest
                };
                return Ok(self.act(s, act, own, &[given[0].0]));
            }
            Lane::Select => {
                let (size, a, b) = self.both(s, given[1], given[2])?;
                if given[0].1 != Some(Width::Vector(size)) {
                    return Err("the mask needs the type of the vectors it selects".into());
                }
                return Ok(self.act(s, Act::Select, size, &[given[0].0, a, b]));
            }
            Lane::Sub => (Act::Sub, false),
            Lane::Min | Lane::Max => {
                small(own)?;
                (if op == Lane::Min { Act::Min } else { Act::Max }, false)
            }
            Lane::Equal => (Act::Equal, false),
            Lane::Above => (Act::Above, false),
            Lane::Least => (Act::Least, false),
            Lane::Less => (Act::Above, true),
            _ => (Act::Least, true),
        };
        let (size, a, b) = self.both(s, given[0], given[1])?;
        let pair = if swap { [b, a] } else { [a, b] };
        Ok(self.act(s, act, size, &pair))
    }
}
