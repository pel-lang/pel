use super::*;
use crate::range::{Origin, Quotient, Residue};

impl Writer<'_, '_> {
    pub(super) fn divide(&mut self, op: Binary, n: Arg, d: Arg, out: Reg, q: Quotient) {
        let first = match q.origin {
            Origin::Constant(k) => Num(k),
            Origin::Product { factor, .. } => self.v(factor),
        };
        if op == Binary::Div && !q.adjacent {
            self.b.set(out, Expr::Copy(first));
            return;
        }
        let offset = match q.origin {
            Origin::Constant(0) => n,
            Origin::Constant(1) => self.b.math(Alu::Sub, n, d),
            Origin::Constant(k) => self.b.value(Expr::SubProduct(n, Num(k), d)),
            Origin::Product { term, residue, .. } => match residue {
                Residue::Constant(k) => Num(k),
                Residue::Value(v) => self.v(v),
                Residue::Sum(a, b) => self.b.math(Alu::Add, self.v(a), self.v(b)),
                Residue::Difference => self.b.math(Alu::Sub, n, self.v(term)),
            },
        };
        let body = &mut self.b;
        let result = if op == Binary::Div {
            if first == Num(0) {
                Expr::Flag(Test(Cc::Hs, offset, d), 1)
            } else {
                Expr::Select(
                    Test(Cc::Lo, offset, d),
                    first,
                    first,
                    Alternative::Increment,
                )
            }
        } else if q.adjacent {
            let reduced = body.math(Alu::Sub, offset, d);
            Expr::Select(Test(Cc::Lo, offset, d), offset, reduced, Alternative::Same)
        } else {
            Expr::Copy(offset)
        };
        body.set(out, result);
    }
}
