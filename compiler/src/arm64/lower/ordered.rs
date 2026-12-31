pub(super) use crate::range::sequence::Lookup;
#[cfg(test)]
mod tests;

use super::super::machine::*;
use super::{single, Location, Writer};
use crate::ir::Iteration;
use crate::range::transfer::Scalar;

pub(super) const LINEAR_LIMIT: u64 = 20;

impl Writer<'_, '_> {
    pub(super) fn ordered_lookup(&mut self, it: Iteration, op: Lookup, fallback: Label) -> bool {
        let Location::Local([base, length]) = self.locations[op.table] else {
            return false;
        };
        let key = match op.needle {
            Scalar::Slot(p) => {
                let Location::Local([value, _]) = self.locations[p] else {
                    return false;
                };
                value
            }
            Scalar::Literal(n) => Num(n),
        };
        if op.returns_index && !op.exact {
            let first = self.b.block();
            let found = self.b.block();
            let search = self.b.block();
            self.b
                .end(Exit::If(Test(Cc::Eq, length, Num(0)), found, first));
            self.b.at = first;
            let value = self.b.load(base, 0, op.unit.width());
            self.b
                .end(Exit::If(Test(op.skip, value, key), search, found));
            self.b.at = found;
            self.complete(single(Num(0)));
            self.b.at = search;
            let rank = self.partition(op, base, key, Num(0), length);
            self.complete(single(rank));
            return true;
        }
        if let Location::Local([Var(dest), _]) = self.locations[it.cursor] {
            if let Some(q) = crate::range::batch::nested(self.g, op) {
                self.batch(op, q, dest, fallback);
            }
        }
        let (start, end) = (self.v(it.low), self.v(it.high));
        let require = |b: &mut Body, test| {
            let valid = b.block();
            b.end(Exit::If(test, valid, fallback));
            b.at = valid;
        };
        if !op.full {
            require(&mut self.b, Test(Cc::Ls, end, length));
        }
        if let Some(n) = op.start {
            require(
                &mut self.b,
                Test(Cc::Hi, end, Num(n.saturating_add(LINEAR_LIMIT))),
            );
        } else {
            require(&mut self.b, Test(Cc::Lo, start, end));
            let count = self.b.math(Alu::Sub, end, start);
            require(&mut self.b, Test(Cc::Hi, count, Num(LINEAR_LIMIT)));
        }
        let width = op.unit.width();
        let addr = self.b.index(base, start, width);
        let first = self.b.load(addr, 0, width);
        let miss = if op.exact { Cc::Ne } else { op.skip };
        require(&mut self.b, Test(miss, first, key));
        let low = self.b.math(Alu::Add, start, Num(1));
        let rank = self.partition(op, base, key, low, end);
        self.store(it.cursor, single(rank));
        self.b.end(Exit::Jump(fallback));
        true
    }

    pub(super) fn partition(
        &mut self,
        op: Lookup,
        base: Arg,
        key: Arg,
        start: Arg,
        end: Arg,
    ) -> Arg {
        let width = op.unit.width();
        let (lo, hi) = (self.b.reg(), self.b.reg());
        self.b.set(lo, Expr::Copy(start));
        self.b.set(hi, Expr::Copy(end));
        let best = op.exact.then(|| {
            let reg = self.b.reg();
            self.b.set(reg, Expr::Copy(end));
            reg
        });
        let (head, body, done) = (self.b.block(), self.b.block(), self.b.block());
        self.b.end(Exit::Jump(head));
        self.b.at = head;
        self.b
            .end(Exit::If(Test(Cc::Lo, Var(lo), Var(hi)), body, done));
        self.b.at = body;
        let span = self.b.math(Alu::Sub, Var(hi), Var(lo));
        let half = self.b.math(Alu::Lsr, span, Num(1));
        let mid = self.b.math(Alu::Add, Var(lo), half);
        let addr = self.b.index(base, mid, width);
        let value = self.b.load(addr, 0, width);
        if let Some(reg) = best {
            self.b.set(
                reg,
                Expr::Select(Test(Cc::Eq, value, key), mid, Var(reg), Alternative::Same),
            );
        }
        self.b.set(
            hi,
            Expr::Select(Test(op.skip, value, key), Var(hi), mid, Alternative::Same),
        );
        self.b.set(
            lo,
            Expr::Select(
                Test(op.skip.invert(), value, key),
                Var(lo),
                mid,
                Alternative::Increment,
            ),
        );
        self.b.end(Exit::Jump(head));
        self.b.at = done;
        Var(best.unwrap_or(lo))
    }
}
