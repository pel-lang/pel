mod events;
use super::super::machine::*;
use super::{ordered, single, Writer};
use crate::ir::{Graph, Iteration};
use crate::range::scan::{Class, Index as Position, Other, Read, Scan};
use crate::range::transfer::Span;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(super) enum Search {
    Ordered(Iteration, ordered::Lookup),
    First(Scan),
    Count(Class),
}

fn bytes(scan: &Scan) -> usize {
    if scan.masked() {
        Probe::MASK_BYTES
    } else {
        Probe::BYTES
    }
}

pub(super) fn collect(g: &Graph) -> BTreeMap<Label, Search> {
    let scans = crate::range::scan::collect(g);
    let lookups = crate::range::sequence::lookups(g, &scans);
    let classes = crate::range::scan::classes(g, &scans);
    scans
        .into_iter()
        .filter_map(|(label, scan)| {
            let plan = if let Some(&op) = lookups.get(&label) {
                Search::Ordered(scan.iteration, op)
            } else if scan.fits(bytes(&scan)) {
                Search::First(scan)
            } else {
                return None;
            };
            Some((label, plan))
        })
        .chain(
            classes
                .into_iter()
                .map(|c| (c.iteration.enter, Search::Count(c))),
        )
        .collect()
}

#[derive(Clone, Copy)]
struct Stream {
    base: Arg,
    lag: Option<Arg>,
}

impl Stream {
    fn at(self, b: &mut Body, i: Arg, width: usize) -> Arg {
        let p = match self.lag {
            None => i,
            Some(lag) => b.math(Alu::Sub, i, lag),
        };
        b.index(self.base, p, width)
    }
}

impl Writer<'_, '_> {
    fn stream(&mut self, input: Read, low: Arg, high: Arg, fallback: Label) -> Stream {
        let storage = input.at.storage;
        let unit = input.at.unit;
        if let Position::Behind(x) = input.at.index {
            let [base, len] = self.read(storage);
            let lag = self.scalar(x);
            if !input.in_bounds {
                self.guard(Test(Cc::Hs, low, lag), fallback);
                let stop = self.b.math(Alu::Sub, high, lag);
                self.guard(Test(Cc::Ls, stop, len), fallback);
            }
            return Stream {
                base,
                lag: Some(lag),
            };
        }
        let offset = if let Position::Ahead(x) = input.at.index {
            Some(x)
        } else {
            None
        };
        let base = if input.in_bounds {
            let base = self.read(storage)[0];
            if let Some(value) = offset {
                let off = self.scalar(value);
                self.b.index(base, off, unit.width())
            } else {
                base
            }
        } else {
            self.span(
                Span {
                    storage,
                    unit,
                    offset,
                    order: None,
                },
                high,
                fallback,
            )
        };
        Stream { base, lag: None }
    }

    pub(super) fn scan(&mut self, scan: Scan, fallback: Label) {
        if self.events(scan, fallback) {
            return;
        }
        let it = scan.iteration;
        let width = scan.left.at.unit.width();
        let masked = scan.masked();
        let step = Num((bytes(&scan) / width) as u64);
        let (lo, hi) = (self.v(it.low), self.v(it.high));
        self.guard(Test(Cc::Lo, lo, hi), fallback);
        let count = self.b.math(Alu::Sub, hi, lo);
        self.guard(Test(Cc::Hs, count, step), fallback);
        let left = self.stream(scan.left, lo, hi, fallback);
        let (right, scalar) = match scan.right {
            Other::Stream(input) => (self.stream(input, lo, hi, fallback), false),
            Other::Scalar(value) => {
                let arg = self.scalar(value);
                if !matches!(arg, Num(_)) && width < 8 {
                    let limit = scan.left.at.unit.value_type().maximum();
                    self.guard(Test(Cc::Ls, arg, Num(limit)), fallback);
                }
                (
                    Stream {
                        base: arg,
                        lag: None,
                    },
                    true,
                )
            }
        };
        let cc = scan.active;
        let last = self.b.math(Alu::Sub, hi, step);
        let head = self.b.block();
        self.b.end(Exit::Jump(head));
        self.b.at = head;
        let i = self.read(it.cursor)[0];
        let a = left.at(&mut self.b, i, width);
        let b = if scalar {
            right.base
        } else {
            right.at(&mut self.b, i, width)
        };
        let any = self.b.value(Expr::Probe(Probe {
            masked,
            cc,
            a,
            b,
            scalar,
            width,
        }));
        let advance = self.b.block();
        if masked {
            let found = self.b.block();
            self.b
                .end(Exit::If(Test(Cc::Eq, any, Num(0)), advance, found));
            self.b.at = found;
            let first = self.b.value(Expr::Trailing(any));
            let skipped = self
                .b
                .math(Alu::Lsr, first, Num(2 + width.trailing_zeros() as u64));
            let start = self.b.math(Alu::Add, i, skipped);
            self.store(it.cursor, single(start));
            self.b.end(Exit::Jump(fallback));
        } else {
            self.b
                .end(Exit::If(Test(Cc::Eq, any, Num(0)), advance, fallback));
        }
        self.b.at = advance;
        let next = self.b.math(Alu::Add, i, step);
        self.store(it.cursor, single(next));
        self.b
            .end(Exit::If(Test(Cc::Ls, next, last), head, fallback));
    }
}
