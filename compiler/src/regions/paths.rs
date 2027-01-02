use super::{Access, Graph, Live, Op, Slot, Use, Value};
use crate::ir::Actual;
use crate::tree::Type;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Point {
    Constant(u64),
    Local(Slot),
    Register(Value),
}

impl Point {
    fn project(self, by: Self, stride: usize) -> Option<Self> {
        let point = if stride == 1 {
            self
        } else {
            let Self::Constant(n) = self else { return None };
            Self::Constant(n.checked_mul(stride as u64)?)
        };
        match (point, by) {
            (Self::Constant(0), x) | (x, Self::Constant(0)) => Some(x),
            (Self::Constant(a), Self::Constant(b)) => a.checked_add(b).map(Self::Constant),
            _ => None,
        }
    }
    fn before(self, extent: usize, end: Self) -> bool {
        match (self, end) {
            (Self::Constant(a), Self::Constant(b)) => {
                a.checked_add(extent as u64).is_some_and(|after| after <= b)
            }
            _ => false,
        }
    }
    fn le(self, other: Self) -> bool {
        match (self, other) {
            (Self::Constant(a), Self::Constant(b)) => a <= b,
            (Self::Constant(0), _) => true,
            _ => self == other,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Span {
    Range(Point, Point),
    Cell(Point, usize),
}

impl Span {
    fn project(self, by: Point, stride: usize) -> Option<Self> {
        Some(match self {
            Self::Range(a, b) => Self::Range(a.project(by, stride)?, b.project(by, stride)?),
            Self::Cell(i, n) => Self::Cell(i.project(by, stride)?, n.checked_mul(stride)?),
        })
    }
    fn apart(self, other: Self) -> bool {
        use Span::*;
        match (self, other) {
            (Range(a, b), Range(c, d)) => b.le(c) || d.le(a) || a == b || c == d,
            (Range(a, b), Cell(i, n)) | (Cell(i, n), Range(a, b)) => {
                a == b || b.le(i) || i.before(n, a)
            }
            (Cell(i, m), Cell(j, n)) => i.before(m, j) || j.before(n, i),
        }
    }
}

#[derive(Clone, Copy)]
enum Projection {
    Index(Live, Span),
    Field(Live, usize),
    Result(usize, Slot, bool),
}

impl Projection {
    fn separates(&self, other: &Self) -> bool {
        use Projection::*;
        match (*self, *other) {
            (Field(a, i), Field(b, j)) => a == b && i != j,
            (Index(x, l), Index(y, r)) => x == y && l.apart(r),
            (Result(left, a, m), Result(right, b, n)) => left == right && a != b && (m || n),
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
enum Source {
    Assign(Value),
    Returned(usize),
}

pub(super) struct Paths<'g> {
    graph: &'g Graph,
    stable: Vec<bool>,
    definitions: Vec<Option<&'g Op>>,
    places: Vec<Option<Source>>,
}
impl<'g> Paths<'g> {
    pub(super) fn new(g: &'g Graph) -> Self {
        let mut slots = vec![None; g.places.len()];
        let mut definitions = vec![None; g.regs.len()];
        let mut written = vec![0u8; g.places.len()];
        for (serial, step) in g.blocks.iter().flat_map(|b| &b.steps).enumerate() {
            if let Some(v) = step.value {
                definitions[v] = Some(&step.op);
            }
            match &step.op {
                Op::Bind(p, v) => {
                    written[*p] = written[*p].saturating_add(1);
                    if matches!(g.places[*p].ty, Type::View(..)) {
                        slots[*p] = Some(Source::Assign(*v));
                    }
                }
                Op::Call(_, args) => {
                    for &arg in args {
                        if let Actual::Out(p) = arg {
                            written[p] = written[p].saturating_add(1);
                            if matches!(g.places[p].ty, Type::View(..)) {
                                slots[p] = Some(Source::Returned(serial));
                            }
                        }
                        if let Actual::Edit(p) = arg {
                            written[p] = 2;
                        }
                    }
                }
                _ => {}
            }
        }
        for (p, source) in slots.iter_mut().enumerate() {
            if written[p] != 1 {
                *source = None;
            }
        }
        let mut stable: Vec<_> = g
            .places
            .iter()
            .enumerate()
            .map(|(p, x)| {
                x.ty.number()
                    && x.address.is_none()
                    && x.home.is_none()
                    && !x.mutable
                    && written[p] == u8::from(p >= g.sig.inputs.len())
            })
            .collect();
        for iteration in &g.iterations {
            let p = iteration.cursor;
            stable[p] = !g.places[p].mutable && written[p] == 2;
        }
        Self {
            graph: g,
            places: slots,
            definitions,
            stable,
        }
    }

    fn point(&self, v: Value) -> Point {
        match self.definitions[v] {
            Some(Op::Constant(n)) => Point::Constant(*n),
            Some(Op::Load(p)) if self.stable[*p] => Point::Local(*p),
            _ => Point::Register(v),
        }
    }

    fn base(&self, v: Value) -> Live {
        if let Some(Op::Load(p)) = self.definitions[v] {
            Live::Name(*p)
        } else {
            Live::Temp(v)
        }
    }
    fn enclosing(&self, base: Live) -> Option<(Live, Point, usize)> {
        match base {
            Live::Temp(v) => match self.definitions[v]? {
                Op::Part(source, lo, _) => Some((self.base(*source), self.point(*lo), 1)),
                Op::LeView(source) => {
                    let Type::View(unit, _) = self.graph.regs[v].ty else {
                        return None;
                    };
                    Some((self.base(*source), Point::Constant(0), unit.width()))
                }
                _ => None,
            },
            Live::Name(p) if self.graph.places[p].address.is_none() => match self.places[p]? {
                Source::Assign(v) => Some((self.base(v), Point::Constant(0), 1)),
                Source::Returned(_) => None,
            },
            _ => None,
        }
    }

    fn field(&self, cell: Value, offset: usize) -> Projection {
        if let (Type::Cell(unit, _), Some(Op::Locate(view, _, _))) =
            (self.graph.regs[cell].ty, self.definitions[cell])
        {
            if unit.layers == 0 && unit.base_record().is_some() {
                let mut base = self.base(*view);
                while let Some((parent, _, 1)) = self.enclosing(base) {
                    base = parent;
                }
                return Projection::Field(base, offset);
            }
        }
        Projection::Field(Live::Temp(cell), offset)
    }

    fn projections(&self, from: Live) -> impl Iterator<Item = Projection> + '_ {
        self.path(from).flat_map(|item| {
            let extra = if let Projection::Index(mut base, mut span) = item {
                let start = base;
                while let Some((parent, by, stride)) = self.enclosing(base) {
                    let Some(shifted) = span.project(by, stride) else {
                        break;
                    };
                    base = parent;
                    span = shifted;
                }
                (base != start).then_some(Projection::Index(base, span))
            } else {
                None
            };
            std::iter::once(item).chain(extra)
        })
    }

    fn path(&self, from: Live) -> impl Iterator<Item = Projection> + '_ {
        let mut next = Some(from);
        std::iter::from_fn(move || loop {
            match next.take()? {
                Live::Saved(i) => next = Some(Live::Name(self.graph.captures.slot(i))),
                Live::Name(p) => {
                    let place = &self.graph.places[p];
                    if let Some((cell, offset)) = place.address {
                        next = Some(Live::Temp(cell));
                        return Some(self.field(cell, offset));
                    }
                    next = place.parent.map(Live::Name);
                    match self.places[p] {
                        Some(Source::Assign(v)) => next = Some(Live::Temp(v)),
                        Some(Source::Returned(call)) => {
                            if let Some(v) = place.reborrow {
                                next = Some(Live::Temp(v));
                            }
                            return Some(Projection::Result(
                                call,
                                p,
                                matches!(place.ty, Type::View(_, true)),
                            ));
                        }
                        None => {}
                    }
                }
                Live::Temp(v) => match self.definitions[v] {
                    Some(Op::LeView(base)) => next = Some(Live::Temp(*base)),
                    Some(Op::Part(base, lo, hi)) => {
                        let base = self.base(*base);
                        next = Some(base);
                        return Some(Projection::Index(
                            base,
                            Span::Range(self.point(*lo), self.point(*hi)),
                        ));
                    }
                    Some(Op::Locate(base, i, access)) => {
                        let base = self.base(*base);
                        next = Some(base);
                        return Some(Projection::Index(
                            base,
                            Span::Cell(self.point(*i), access.extent),
                        ));
                    }
                    _ => next = self.graph.regs[v].from.map(Live::Name),
                },
            }
        })
    }

    fn temporary_view(&self, loan: Live) -> bool {
        let Live::Temp(v) = loan else {
            return false;
        };
        let reg = &self.graph.regs[v];
        matches!(reg.ty, Type::View(..))
            && !(reg.assignment_base && matches!(self.definitions[v], Some(Op::Load(_))))
    }

    fn overlap(&self, a: Live, b: Live) -> bool {
        if self.graph.root(a.slot(self.graph)) != self.graph.root(b.slot(self.graph)) {
            return false;
        }
        !self
            .projections(a)
            .any(|x| self.projections(b).any(|y| x.separates(&y)))
    }

    fn ancestor(&self, a: Slot, mut b: Slot) -> bool {
        while a != b {
            let Some(p) = self.graph.places[b].parent else {
                return false;
            };
            b = p;
        }
        true
    }

    pub(super) fn conflicts(
        &self,
        Use(at, access): Use,
        Use(loan, mode): Use,
        parent: Option<Slot>,
    ) -> bool {
        if access == Access::Read && mode == Access::Read {
            return false;
        }
        at.origins(self.graph).any(|source| {
            let p = source.slot(self.graph);
            let through = parent.is_some_and(|q| {
                (access == Access::Read || at == loan || !self.temporary_view(loan))
                    && self.ancestor(q, p)
                    && (access != Access::Relocate
                        || self.graph.places[p].address.is_some() && (q != p || at == loan))
            });
            !through
                && loan
                    .origins(self.graph)
                    .any(|other| self.overlap(source, other))
        })
    }
}
