use super::checked_success;
use crate::ir::*;
use crate::tree::{Binary, Endian, Type, Unit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Scalar {
    Slot(Slot),
    Literal(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Span {
    pub storage: Slot,
    pub offset: Option<Scalar>,
    pub unit: Unit,
    pub order: Option<Endian>,
}

impl Span {
    fn index_ops(self) -> usize {
        usize::from(self.offset.is_some()) + usize::from(self.order.is_some())
    }

    fn order(self) -> Endian {
        self.order.unwrap_or(Endian::Little)
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Source {
    Copy(Span),
    Fill(Scalar),
    Map(Span, Binary, Scalar),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Transfer {
    pub iteration: Iteration,
    pub output: Span,
    pub source: Source,
    pub bounded: bool,
}

#[derive(Clone, Copy)]
enum Term {
    Scalar(Scalar),
    Index(usize, Option<Scalar>),
    Slice(Slot, Unit),
    Cell(Span, Footprint),
    Read(Span),
    Map(Span, Binary, Scalar),
}

impl Term {
    fn access(self, lane: Lane, write: bool) -> Option<Span> {
        let Self::Cell(span, region) = self else {
            return None;
        };
        if region.write != write || lane.offset != 0 {
            return None;
        }
        if region.extent == 1 {
            return (lane.order.is_none() && lane.unit == span.unit).then_some(span);
        }
        if span.unit != Unit::BYTE || !lane.unit.unsigned() || lane.unit.width() != region.extent {
            return None;
        }
        Some(Span {
            unit: lane.unit,
            order: Some(lane.order?),
            ..span
        })
    }
}

pub(super) fn analyze(
    g: &Graph,
    iteration: Iteration,
    removed: &BTreeSet<Value>,
) -> Option<Transfer> {
    let mut bounded = true;
    let mut terms = BTreeMap::new();
    let mut at = iteration.first;
    let mut visited = BTreeSet::new();
    let mut result = None;
    let (mut index_ops, mut cells, mut reads) = (0, 0, 0);
    while at != iteration.next {
        if !visited.insert(at) {
            return None;
        }
        let b = &g.blocks[at];
        let (next, steps) = match b.end {
            End::Jump(to) => (to, b.steps.as_slice()),
            End::Branch(test, to, _) if checked_success(b, test).is_some() => {
                (to, &b.steps[..b.steps.len() - 2])
            }
            _ => return None,
        };
        for s in steps {
            if result.is_some() {
                return None;
            }
            if matches!(
                s.op,
                Op::Locate(..) | Op::Binary(Binary::Add | Binary::Mul | Binary::Shl, ..)
            ) {
                bounded &= s.error.is_some_and(|status| removed.contains(&status));
            }
            let term = match s.op {
                Op::Load(p) if p == iteration.cursor => Term::Index(1, None),
                Op::Load(p) if g.places[p].address.is_none() => match g.view(p) {
                    Type::Number(_) => Term::Scalar(Scalar::Slot(p)),
                    Type::View(u, _) if u.value_type().number() => Term::Slice(p, u),
                    _ => return None,
                },
                Op::Constant(n) => Term::Scalar(Scalar::Literal(n)),
                Op::Fits(v) => {
                    let ty = g.regs[s.value?].ty;
                    let value = *terms.get(&v)?;
                    match value {
                        Term::Scalar(Scalar::Literal(n)) if n <= ty.maximum() => value,
                        Term::Map(a, ..) if ty == a.unit.value_type() => value,
                        _ => return None,
                    }
                }
                Op::Binary(op @ (Binary::Band | Binary::Bor | Binary::Xor), x, y)
                    if s.error.is_none() && g.regs[s.value?].ty == WORD =>
                {
                    let (a, mask) = match (*terms.get(&x)?, *terms.get(&y)?) {
                        (Term::Read(a), Term::Scalar(mask))
                        | (Term::Scalar(mask), Term::Read(a)) => (a, mask),
                        _ => return None,
                    };
                    if a.order.is_some() || !matches!(a.unit, Unit::BYTE | Unit::HALF | Unit::INT) {
                        return None;
                    }
                    if op != Binary::Band
                        && matches!(mask, Scalar::Literal(n) if n > a.unit.value_type().maximum())
                    {
                        return None;
                    }
                    Term::Map(a, op, mask)
                }
                Op::Binary(op @ (Binary::Add | Binary::Mul | Binary::Shl), x, y)
                    if g.regs[s.value?].ty == WORD =>
                {
                    let (scale, arg) = match (*terms.get(&x)?, *terms.get(&y)?) {
                        (Term::Index(k, None), Term::Scalar(z)) => (k, z),
                        (Term::Scalar(z), Term::Index(k, None)) if op != Binary::Shl => (k, z),
                        _ => return None,
                    };
                    index_ops += 1;
                    match (op, scale, arg) {
                        (Binary::Add, _, _) => Term::Index(scale, Some(arg)),
                        (Binary::Mul, 1, Scalar::Literal(n @ (2 | 4 | 8))) => {
                            Term::Index(n as usize, None)
                        }
                        (Binary::Shl, 1, Scalar::Literal(n @ 1..=3)) => Term::Index(1 << n, None),
                        _ => return None,
                    }
                }
                Op::Locate(v, i, region) => {
                    let Term::Slice(storage, unit) = *terms.get(&v)? else {
                        return None;
                    };
                    let Term::Index(scale, offset) = *terms.get(&i)? else {
                        return None;
                    };
                    if scale != region.extent {
                        return None;
                    }
                    cells += 1;
                    Term::Cell(
                        Span {
                            storage,
                            unit,
                            offset,
                            order: None,
                        },
                        region,
                    )
                }
                Op::Read(place, lane) => {
                    reads += 1;
                    Term::Read(terms.get(&place)?.access(lane, false)?)
                }
                Op::Write(place, lane, v) => {
                    let output = terms.get(&place)?.access(lane, true)?;
                    let source = match *terms.get(&v)? {
                        Term::Read(a) if a.unit == output.unit && a.order() == output.order() => {
                            Source::Copy(a)
                        }
                        Term::Scalar(s) if output.order() == Endian::Little => Source::Fill(s),
                        Term::Map(a, op, mask)
                            if a.unit == output.unit && output.order.is_none() =>
                        {
                            Source::Map(a, op, mask)
                        }
                        _ => return None,
                    };
                    result = Some(Transfer {
                        iteration,
                        source,
                        output,
                        bounded,
                    });
                    continue;
                }
                _ => return None,
            };
            terms.insert(s.value?, term);
        }
        at = next;
    }
    let transfer = result?;
    let mut expected = transfer.output.index_ops();
    let copy = if let Source::Copy(span) | Source::Map(span, ..) = transfer.source {
        expected += span.index_ops();
        1
    } else {
        0
    };
    (index_ops == expected && cells == 1 + copy && reads == copy).then_some(transfer)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batching_skips_only_bounds_already_discharged_for_the_scalar_loop() {
        for (pre, expected) in [
            ("", false),
            ("requires start <= a.len()", false),
            ("requires n <= a.len()", false),
            ("requires start <= a.len(), n <= a.len()-start", true),
        ] {
            let m=crate::build(&format!("pub fn f(a:&mut [u8],start:usize,n:usize)->usize {pre} {{ for i in 0..n {{ a[i]=a[start+i]; }} return n; }}")).unwrap();
            let g = &m.graphs[0];
            let plan = super::super::plan(g);
            let it = g.iterations[0];
            let t = plan.transfers.get(&it.enter).unwrap();
            assert_eq!(t.bounded, expected, "{pre}");
            let mut removed = plan.removable();
            for step in g.blocks.iter().flat_map(|b| &b.steps) {
                if !matches!(step.op, Op::Locate(..) | Op::Binary(Binary::Add, ..)) {
                    continue;
                }
                if let Some(status) = step.error {
                    if removed.remove(&status) {
                        assert!(!analyze(g, it, &removed).unwrap().bounded);
                        removed.insert(status);
                    }
                }
            }
        }
    }

    #[test]
    fn only_uniform_element_transfers_are_candidates() {
        for (action, yes) in [
            ("a[i] = x[i];", true),
            ("a[i] = 3;", true),
            ("a[i] = n;", false),
            ("a[i] = x[i+7];", true),
            ("a[i] = x[i]+1;", false),
            ("a[i] = x[i]; a[0]=2;", false),
            ("a[i] = x[0];", false),
            ("if i>1 {break;} a[i]=x[i];", false),
            ("a[i] = x[n-i];", false),
        ] {
            let m=crate::build(&format!("pub fn f(a:&mut [u8],x:&[u8],n:usize)->error {{ for i in 0..n {{ {action} }} return 0; }}")).unwrap();
            let g = &m.graphs[0];
            assert_eq!(
                analyze(g, g.iterations[0], &BTreeSet::new()).is_some(),
                yes,
                "{action}"
            );
        }
    }
}
