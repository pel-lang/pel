use super::super::machine::*;
use super::{Location, Writer};
use crate::range::batch::Queries;
use crate::range::sequence::Lookup;

mod directory;

const LANES: usize = 16;
const STRIDE: usize = 2;
const NARROW: usize = 4;
const LARGE: u64 = 2048;

fn narrow(
    b: &mut Body,
    op: Lookup,
    [base, size]: [Arg; 2],
    (keys, query_width): (Arg, usize),
    buf: Arg,
    dest: Reg,
) {
    let width = op.unit.width();
    let needles: [_; NARROW] = std::array::from_fn(|i| b.load(keys, i * query_width, query_width));
    let origin = b.math(Alu::Sub, base, Num(width as u64));
    let span = b.reg();
    b.set(span, Expr::Copy(size));
    let positions: [_; NARROW] = std::array::from_fn(|_| {
        let r = b.reg();
        b.set(r, Expr::Copy(Num(0)));
        r
    });
    let head = b.block();
    let finish = b.block();
    b.end(Exit::Jump(head));
    b.at = head;
    let step = b.math(Alu::Lsr, Var(span), Num(1));
    b.set(span, Expr::Math(Alu::Sub, Var(span), step));
    for (p, k) in positions.into_iter().zip(needles) {
        let pivot = b.math(Alu::Add, Var(p), step);
        let addr = b.index(origin, pivot, width);
        let left = b.load(addr, 0, width);
        b.set(
            p,
            Expr::Select(Test(op.skip, left, k), pivot, Var(p), Alternative::Same),
        );
    }
    b.end(Exit::If(Test(Cc::Hi, Var(span), Num(1)), head, finish));
    b.at = finish;
    for (i, (p, k)) in positions.into_iter().zip(needles).enumerate() {
        let rank = if op.exact {
            let addr = b.index(base, Var(p), width);
            let value = b.load(addr, 0, width);
            b.value(Expr::Select(
                Test(Cc::Eq, value, k),
                Var(p),
                size,
                Alternative::Same,
            ))
        } else {
            Var(p)
        };
        b.store(buf, 8 * i, 8, rank);
        if i == 0 {
            b.set(dest, Expr::Copy(rank));
        }
    }
}

fn lanes(b: &mut Body, action: impl FnOnce(&mut Body, Arg)) {
    let i = b.reg();
    let loop_body = b.block();
    let done = b.block();
    b.set(i, Expr::Copy(Num(0)));
    b.end(Exit::Jump(loop_body));
    b.at = loop_body;
    action(b, Var(i));
    b.set(i, Expr::Math(Alu::Add, Var(i), Num(STRIDE as u64)));
    b.end(Exit::If(
        Test(Cc::Lo, Var(i), Num(LANES as u64)),
        loop_body,
        done,
    ));
    b.at = done;
}

fn read(b: &mut Body, base: Arg, index: Arg, width: usize) -> [Arg; STRIDE] {
    let addr = b.index(base, index, width);
    std::array::from_fn(|i| b.load(addr, i * width, width))
}

fn write(b: &mut Body, base: Arg, index: Arg, data: [Arg; STRIDE]) {
    let address = b.index(base, index, 8);
    for (i, p) in data.into_iter().enumerate() {
        b.store(address, 8 * i, 8, p);
    }
}

fn reset(b: &mut Body, size: Arg, span: Reg, buf: Arg) {
    b.set(span, Expr::Copy(size));
    for i in 0..LANES {
        b.store(buf, 8 * i, 8, Num(0));
    }
}

fn refine(
    b: &mut Body,
    op: Lookup,
    base: Arg,
    (keys, query_width): (Arg, usize),
    span: Reg,
    buf: Arg,
) {
    let width = op.unit.width();
    let origin = b.math(Alu::Sub, base, Num(width as u64));
    let head = b.block();
    let finish = b.block();
    let last = b.block();
    let check = b.block();
    b.end(Exit::If(Test(Cc::Hi, Var(span), Num(2)), head, check));
    b.at = head;
    let step = b.math(Alu::Lsr, Var(span), Num(1));
    let rest = b.math(Alu::Sub, Var(span), step);
    let second = b.math(Alu::Lsr, rest, Num(1));
    let probes = [step, second].map(|by| (b.index(origin, by, width), by));
    for i in (0..LANES).step_by(STRIDE) {
        let mut positions: [_; STRIDE] = std::array::from_fn(|j| b.load(buf, 8 * (i + j), 8));
        let needles: [_; STRIDE] =
            std::array::from_fn(|j| b.load(keys, query_width * (i + j), query_width));
        for (middle, by) in probes {
            positions = std::array::from_fn(|j| {
                let addr = b.index(middle, positions[j], width);
                let left = b.load(addr, 0, width);
                let pivot = b.math(Alu::Add, positions[j], by);
                b.value(Expr::Select(
                    Test(op.skip, left, needles[j]),
                    pivot,
                    positions[j],
                    Alternative::Same,
                ))
            });
        }
        for (j, p) in positions.into_iter().enumerate() {
            b.store(buf, 8 * (i + j), 8, p);
        }
    }
    b.set(span, Expr::Math(Alu::Sub, rest, second));
    b.end(Exit::If(Test(Cc::Hi, Var(span), Num(2)), head, check));
    b.at = check;
    b.end(Exit::If(Test(Cc::Eq, Var(span), Num(2)), last, finish));
    b.at = last;
    lanes(b, |b, i| {
        let positions = read(b, buf, i, 8);
        let needles = read(b, keys, i, query_width);
        let part = std::array::from_fn(|j| {
            let addr = b.index(base, positions[j], width);
            let left = b.load(addr, 0, width);
            b.value(Expr::Select(
                Test(op.skip.invert(), left, needles[j]),
                positions[j],
                positions[j],
                Alternative::Increment,
            ))
        });
        write(b, buf, i, part);
    });
    b.end(Exit::Jump(finish));
    b.at = finish;
}

impl Writer<'_, '_> {
    pub(super) fn batch(&mut self, op: Lookup, q: Queries, dest: Reg, done: Label) -> bool {
        let Location::Local([base, size]) = self.locations[op.table] else {
            return false;
        };
        let Location::Local([input, len]) = self.locations[q.storage] else {
            return false;
        };
        let index = self.v(q.ordinal);
        let b = &mut self.b;
        let buf = b.space(8 * LANES);
        let first_slot = b.reg();
        let filled = b.reg();
        for reg in [first_slot, filled] {
            b.blocks[0].ops.push(Inst::Set(reg, Expr::Copy(Num(0))));
        }
        let tail = b.block();
        let miss = b.block();
        let hit = b.block();
        let slot = b.math(Alu::Sub, index, Var(first_slot));
        b.end(Exit::If(Test(Cc::Lo, slot, Var(filled)), hit, miss));
        b.at = hit;
        let addr = b.index(buf, slot, 8);
        b.set(dest, Expr::Load(Offset(addr, 0), 8));
        b.end(Exit::Jump(done));
        b.at = miss;
        let test = b.block();
        let start = b.block();
        b.end(Exit::If(
            Test(Cc::Hi, size, Num(super::ordered::LINEAR_LIMIT)),
            test,
            tail,
        ));
        b.at = test;
        let large = Test(Cc::Hs, size, Num(LARGE));
        let count = b.value(Expr::Select(
            large,
            Num(LANES as u64),
            Num(NARROW as u64),
            Alternative::Same,
        ));
        let next = b.math(Alu::Add, index, count);
        let capacity = b.math(Alu::Lsr, len, Num(u64::from(q.shift)));
        b.end(Exit::If(Test(Cc::Ls, next, capacity), start, tail));
        b.at = start;
        let width = op.unit.width();
        let keys = b.index(input, index, q.width);
        let first = b.load(base, 0, width);
        let current = b.load(keys, 0, q.width);
        let plan = b.block();
        let immediate = b.block();
        let small = b.block();
        let wide = b.block();
        let record = b.block();
        b.end(Exit::If(Test(op.skip, first, current), plan, immediate));
        b.at = immediate;
        let rank = if op.exact {
            Expr::Select(
                Test(Cc::Eq, first, current),
                Num(0),
                size,
                Alternative::Same,
            )
        } else {
            Expr::Copy(Num(0))
        };
        b.set(dest, rank);
        b.end(Exit::Jump(done));
        b.at = plan;
        let domain = if op.exact {
            size
        } else {
            b.math(Alu::Add, size, Num(1))
        };
        b.end(Exit::If(large, wide, small));
        b.at = small;
        narrow(b, op, [base, domain], (keys, q.width), buf, dest);
        b.end(Exit::Jump(record));
        b.at = wide;
        let span = b.reg();
        if b.frame < 1024 {
            let count = b.math(Alu::Sub, capacity, index);
            directory::begin(
                b,
                op,
                [base, size, domain],
                count,
                (keys, q.width),
                span,
                buf,
            );
        } else {
            reset(b, domain, span, buf);
        }
        refine(b, op, base, (keys, q.width), span, buf);
        if op.exact {
            lanes(b, |b, i| {
                let positions = read(b, buf, i, 8);
                let needles = read(b, keys, i, q.width);
                let part = std::array::from_fn(|j| {
                    let addr = b.index(base, positions[j], width);
                    let v = b.load(addr, 0, width);
                    b.value(Expr::Select(
                        Test(Cc::Eq, v, needles[j]),
                        positions[j],
                        size,
                        Alternative::Same,
                    ))
                });
                write(b, buf, i, part);
            });
        }
        b.set(dest, Expr::Load(Offset(buf, 0), 8));
        b.end(Exit::Jump(record));
        b.at = record;
        b.set(first_slot, Expr::Copy(index));
        b.set(filled, Expr::Copy(count));
        b.end(Exit::Jump(done));
        b.at = tail;
        true
    }
}
