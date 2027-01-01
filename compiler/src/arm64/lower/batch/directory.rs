use super::*;

const BINS: usize = 1024;
const SAMPLES: u64 = 4 * BINS as u64;
const _: () = assert!(SAMPLES <= 1 << 16);

#[derive(Clone, Copy)]
struct Index {
    table: Arg,
    len: Arg,
    domain: Arg,
    width: usize,
    earlier: Cc,
}

impl Index {
    fn distance(self, b: &mut Body, start: Arg, x: Arg) -> Arg {
        let (hi, lo) = if self.earlier == Cc::Lo {
            (x, start)
        } else {
            (start, x)
        };
        b.math(Alu::Sub, hi, lo)
    }

    fn advance(self, b: &mut Body, target: Arg, rank: Reg, limit: Reg, drop: Reg) {
        let scan = b.block();
        let probe = b.block();
        let advance = b.block();
        let emit = b.block();
        b.end(Exit::Jump(scan));
        b.at = scan;
        b.end(Exit::If(Test(Cc::Lo, Var(rank), Var(limit)), probe, emit));
        b.at = probe;
        let next = b.math(Alu::Add, Var(rank), Num(1));
        let end = b.math(Alu::Lsl, next, Var(drop));
        let pos = b.math(Alu::Sub, end, Num(1));
        let addr = b.index(self.table, pos, self.width);
        let value = b.load(addr, 0, self.width);
        b.end(Exit::If(Test(self.earlier, value, target), advance, emit));
        b.at = advance;
        b.set(rank, Expr::Copy(next));
        b.end(Exit::Jump(scan));
        b.at = emit;
    }
}

fn choose(b: &mut Body, cc: Cc, x: Arg, y: Arg) -> Arg {
    b.value(Expr::Select(Test(cc, x, y), x, y, Alternative::Same))
}

fn fit(b: &mut Body, range: Arg, capacity: u64) -> (Reg, Reg) {
    let top = b.reg();
    let shift = b.reg();
    b.set(top, Expr::Copy(range));
    b.set(shift, Expr::Copy(Num(0)));
    let test = b.block();
    let shrink = b.block();
    let init = b.block();
    b.end(Exit::Jump(test));
    b.at = test;
    b.end(Exit::If(
        Test(Cc::Hs, Var(top), Num(capacity)),
        shrink,
        init,
    ));
    b.at = shrink;
    b.set(top, Expr::Math(Alu::Lsr, Var(top), Num(1)));
    b.set(shift, Expr::Math(Alu::Add, Var(shift), Num(1)));
    b.end(Exit::Jump(test));

    b.at = init;
    (top, shift)
}

fn build(b: &mut Body, idx: Index, cache: Arg) -> Arg {
    let first = b.load(idx.table, 0, idx.width);
    let last = b.math(Alu::Sub, idx.len, Num(1));
    let addr = b.index(idx.table, last, idx.width);
    let final_value = b.load(addr, 0, idx.width);
    let range = idx.distance(b, first, final_value);
    let (top, shift) = fit(b, range, BINS as u64);
    let (limit, drop) = fit(b, last, SAMPLES);
    b.store(cache, 32, 8, Var(drop));
    b.store(cache, 8, 8, first);
    b.store(cache, 16, 8, Var(shift));
    b.store(cache, 24, 8, Var(top));
    let buckets = b.offset(cache, 40);
    b.store(buckets, 0, 2, Num(0));
    let bucket = b.reg();
    let worst = b.reg();
    let prev = b.reg();
    let rank = b.reg();
    b.set(bucket, Expr::Copy(Num(1)));
    b.set(worst, Expr::Copy(Num(0)));
    b.set(prev, Expr::Copy(Num(0)));
    b.set(rank, Expr::Copy(Num(0)));
    let loop_test = b.block();
    let add = b.block();
    let done = b.block();
    b.end(Exit::Jump(loop_test));
    b.at = loop_test;
    b.end(Exit::If(Test(Cc::Ls, Var(bucket), Var(top)), add, done));
    b.at = add;
    let offset = b.math(Alu::Lsl, Var(bucket), Var(shift));
    let op = if idx.earlier == Cc::Lo {
        Alu::Add
    } else {
        Alu::Sub
    };
    let target = b.math(op, first, offset);
    idx.advance(b, target, rank, limit, drop);
    let entry = b.index(buckets, Var(bucket), 2);
    b.store(entry, 0, 2, Var(rank));
    let width = b.math(Alu::Sub, Var(rank), Var(prev));
    let next = choose(b, Cc::Hi, width, Var(worst));
    b.set(prev, Expr::Copy(Var(rank)));
    b.set(worst, Expr::Copy(next));
    b.set(bucket, Expr::Math(Alu::Add, Var(bucket), Num(1)));
    b.end(Exit::Jump(loop_test));
    b.at = done;
    let start = b.math(Alu::Lsl, Var(rank), Var(drop));
    let tail = b.math(Alu::Sub, idx.domain, start);
    let groups = b.math(Alu::Add, Var(worst), Num(1));
    let extent = b.math(Alu::Lsl, groups, Var(drop));
    let max = choose(b, Cc::Hi, tail, extent);
    let value = choose(b, Cc::Lo, max, idx.domain);
    b.store(cache, 0, 8, value);
    value
}

pub(super) fn begin(
    b: &mut Body,
    op: Lookup,
    [table, len, domain]: [Arg; 3],
    count: Arg,
    (keys, width): (Arg, usize),
    span: Reg,
    buf: Arg,
) {
    let check = b.block();
    let setup = b.block();
    let apply = b.block();
    let skip = b.block();
    let ready = b.block();
    let cache = b.space(40 + BINS * 2);
    b.blocks[0]
        .ops
        .push(Inst::Store(Offset(cache, 0), 8, Num(0)));
    let idx = Index {
        table,
        len,
        domain,
        width: op.unit.width(),
        earlier: match op.skip {
            Cc::Lo | Cc::Ls => Cc::Lo,
            _ => Cc::Hi,
        },
    };
    let cached = b.load(cache, 0, 8);
    b.set(span, Expr::Copy(cached));
    b.end(Exit::If(Test(Cc::Ne, cached, Num(0)), apply, check));
    b.at = check;
    b.end(Exit::If(Test(Cc::Hs, count, Num(4096)), setup, skip));
    b.at = setup;
    let extent = build(b, idx, cache);
    b.set(span, Expr::Copy(extent));
    b.end(Exit::Jump(apply));
    b.at = apply;
    let first = b.load(cache, 8, 8);
    let shift = b.load(cache, 16, 8);
    let top = b.load(cache, 24, 8);
    let drop = b.load(cache, 32, 8);
    let buckets = b.offset(cache, 40);
    let last = b.math(Alu::Sub, domain, Var(span));
    lanes(b, |b, i| {
        let q = read(b, keys, i, width);
        let positions = std::array::from_fn(|j| {
            let k = q[j];
            let delta = idx.distance(b, first, k);
            let raw = b.math(Alu::Lsr, delta, shift);
            let slot = choose(b, Cc::Lo, raw, top);
            let number = b.value(Expr::Select(
                Test(idx.earlier, k, first),
                Num(0),
                slot,
                Alternative::Same,
            ));
            let addr = b.index(buckets, number, 2);
            let packed = b.load(addr, 0, 2);
            let lo = b.math(Alu::Lsl, packed, drop);
            choose(b, Cc::Lo, lo, last)
        });
        write(b, buf, i, positions);
    });
    b.end(Exit::Jump(ready));
    b.at = skip;
    reset(b, domain, span, buf);
    b.end(Exit::Jump(ready));
    b.at = ready;
}
