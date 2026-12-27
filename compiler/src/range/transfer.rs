use super::checked_success;
use crate::ir::*;
use crate::tree::{Binary, Type, Unit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub(crate) enum Scalar {
    Slot(Slot),
    Literal(u64),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Span {
    pub storage: Slot,
    pub offset: Option<Scalar>,
    pub unit: Unit,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Source {
    Copy(Span),
    Fill(Scalar),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Transfer {
    pub iteration: Iteration,
    pub output: Span,
    pub source: Source,
}

#[derive(Clone, Copy)]
enum Term {
    Scalar(Scalar),
    Index(Option<Scalar>),
    Slice(Slot, Unit),
    Cell(Span, bool),
    Read(Span),
}

fn direct(lane: Lane, span: Span) -> bool {
    lane.unit == span.unit && lane.offset == 0 && lane.order.is_none()
}

pub(super) fn analyze(g: &Graph, iteration: Iteration) -> Option<Transfer> {
    let mut terms = BTreeMap::new();
    let mut at = iteration.first;
    let mut visited = BTreeSet::new();
    let mut result = None;
    let (mut adds, mut cells, mut reads) = (0, 0, 0);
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
            let term = match s.op {
                Op::Load(p) if p == iteration.cursor => Term::Index(None),
                Op::Load(p) if g.places[p].address.is_none() => match g.view(p) {
                    Type::Number(_) => Term::Scalar(Scalar::Slot(p)),
                    Type::View(u, _) if u.value_type().number() => Term::Slice(p, u),
                    _ => return None,
                },
                Op::Constant(n) => Term::Scalar(Scalar::Literal(n)),
                Op::Fits(v) => {
                    let Term::Scalar(Scalar::Literal(n)) = *terms.get(&v)? else {
                        return None;
                    };
                    if n > g.regs[s.value?].ty.maximum() {
                        return None;
                    }
                    Term::Scalar(Scalar::Literal(n))
                }
                Op::Binary(Binary::Add, x, y) => {
                    let shift = match (*terms.get(&x)?, *terms.get(&y)?) {
                        (Term::Index(None), Term::Scalar(z))
                        | (Term::Scalar(z), Term::Index(None)) => z,
                        _ => return None,
                    };
                    adds += 1;
                    Term::Index(Some(shift))
                }
                Op::Locate(v, i, region) if region.extent == 1 => {
                    let Term::Slice(storage, unit) = *terms.get(&v)? else {
                        return None;
                    };
                    let Term::Index(offset) = *terms.get(&i)? else {
                        return None;
                    };
                    cells += 1;
                    Term::Cell(
                        Span {
                            storage,
                            unit,
                            offset,
                        },
                        region.write,
                    )
                }
                Op::Read(place, lane) => {
                    let Term::Cell(span, false) = *terms.get(&place)? else {
                        return None;
                    };
                    if !direct(lane, span) {
                        return None;
                    }
                    reads += 1;
                    Term::Read(span)
                }
                Op::Write(place, lane, v) => {
                    let Term::Cell(output, true) = *terms.get(&place)? else {
                        return None;
                    };
                    if !direct(lane, output) {
                        return None;
                    }
                    let source = match *terms.get(&v)? {
                        Term::Read(a) if a.unit == output.unit => Source::Copy(a),
                        Term::Scalar(s) => Source::Fill(s),
                        _ => return None,
                    };
                    result = Some(Transfer {
                        iteration,
                        source,
                        output,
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
    let mut shifted = usize::from(transfer.output.offset.is_some());
    let copy = if let Source::Copy(span) = transfer.source {
        shifted += usize::from(span.offset.is_some());
        1
    } else {
        0
    };
    (adds == shifted && cells == 1 + copy && reads == copy).then_some(transfer)
}

#[cfg(test)]
mod tests {
    use super::*;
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
            assert_eq!(analyze(g, g.iterations[0]).is_some(), yes, "{action}");
        }
    }
}
