use super::*;

const BINS: usize = 1024;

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

    fn boundary(self, b: &mut Body, target: Arg) -> Arg {
        let origin = b.math(Alu::Sub, self.table, Num(self.width as u64));
        let lo = b.reg();
        let span = b.reg();
        b.set(lo, Expr::Copy(Num(0)));
        b.set(span, Expr::Copy(self.len));
        let head = b.block();
        let done = b.block();
        b.end(Exit::Jump(head));
        b.at = head;
        let step = b.math(Alu::Lsr, Var(span), Num(1));
        let pivot = b.math(Alu::Add, Var(lo), step);
        let addr = b.index(origin, pivot, self.width);
        let v = b.load(addr, 0, self.width);
        b.set(
            lo,
            Expr::Select(
                Test(self.earlier, v, target),
                pivot,
                Var(lo),
                Alternative::Same,
            ),
        );
        b.set(span, Expr::Math(Alu::Sub, Var(span), step));
        b.end(Exit::If(Test(Cc::Hi, Var(span), Num(1)), head, done));
        b.at = done;
        Var(lo)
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
    let (_, drop) = fit(b, last, 1 << 16);
    b.store(cache, 32, 8, Var(drop));
    b.store(cache, 8, 8, first);
    b.store(cache, 16, 8, Var(shift));
    b.store(cache, 24, 8, Var(top));
    let buckets = b.offset(cache, 40);
    b.store(buckets, 0, 2, Num(0));
    let bucket = b.reg();
    let worst = b.reg();
    let prev = b.reg();
    b.set(bucket, Expr::Copy(Num(1)));
    b.set(worst, Expr::Copy(Num(0)));
    b.set(prev, Expr::Copy(Num(0)));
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
    let rank = idx.boundary(b, target);
    let entry = b.index(buckets, Var(bucket), 2);
    let packed = b.math(Alu::Lsr, rank, Var(drop));
    b.store(entry, 0, 2, packed);
    let width = b.math(Alu::Sub, rank, Var(prev));
    let next = choose(b, Cc::Hi, width, Var(worst));
    b.set(prev, Expr::Math(Alu::Lsl, packed, Var(drop)));
    b.set(worst, Expr::Copy(next));
    b.set(bucket, Expr::Math(Alu::Add, Var(bucket), Num(1)));
    b.end(Exit::Jump(loop_test));
    b.at = done;
    let tail = b.math(Alu::Sub, idx.len, Var(prev));
    let max = choose(b, Cc::Hi, tail, Var(worst));
    let extent = b.math(Alu::Add, max, Num(1));
    let value = choose(b, Cc::Lo, extent, idx.domain);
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
