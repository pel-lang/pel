use super::super::machine::*;
use super::{width, Writer};
use crate::tree::{Binary, Type};

const SIGN: Arg = Num(1 << 63);

impl Writer<'_, '_> {
    pub(super) fn extend(&mut self, value: Arg, bytes: usize) -> Arg {
        if bytes == 8 {
            return value;
        }
        self.b.value(Expr::Extend(value, bytes))
    }

    pub(super) fn convert(&mut self, value: Arg, from: Type, to: Type, d: Reg, error: Option<Reg>) {
        if let Some(e) = error {
            let test = if to.signed() {
                if from.signed() {
                    Test(Cc::Ne, self.extend(value, width(to)), value)
                } else {
                    Test(Cc::Hs, value, Num(1 << (width(to) * 8 - 1)))
                }
            } else {
                Test(Cc::Hi, value, Num(to.maximum().min(i64::MAX as u64)))
            };
            self.b.set(e, Expr::Flag(test, 34));
            self.b.set(d, Expr::Copy(value));
        } else {
            let bits = if to.signed() {
                self.extend(value, width(to))
            } else {
                self.b.math(Alu::And, value, Num(to.maximum()))
            };
            self.b.set(d, Expr::Copy(bits));
        }
    }

    pub(super) fn signed(&mut self, op: Binary, a: Arg, b: Arg, d: Reg, error: Option<Reg>) {
        use Binary::*;
        match op {
            Lt | Gt | Le | Ge => {
                let cond = match op {
                    Lt => Cc::Lt,
                    Gt => Cc::Gt,
                    Le => Cc::Le,
                    Ge => Cc::Ge,
                    _ => unreachable!(),
                };
                self.b.set(d, Expr::Flag(Test(cond, a, b), 1));
            }
            Add | Sub | Mul => {
                self.binary(op, a, b, d, None);
                let Some(e) = error else { return };
                let failed = if op == Mul {
                    let high = self.b.math(Alu::SHigh, a, b);
                    let sign = self.b.math(Alu::Asr, Var(d), Num(63));
                    Test(Cc::Ne, high, sign)
                } else {
                    let x = self.b.math(Alu::Xor, a, Var(d));
                    let y = self.b.math(Alu::Xor, b, if op == Add { Var(d) } else { a });
                    let changed = self.b.math(Alu::And, x, y);
                    Test(Cc::Hs, changed, SIGN)
                };
                self.b.set(e, Expr::Flag(failed, 75));
            }
            Div | Mod => {
                let q = self.b.math(Alu::SDiv, a, b);
                self.b.set(
                    d,
                    if op == Div {
                        Expr::Copy(q)
                    } else {
                        Expr::SubProduct(a, q, b)
                    },
                );
                let Some(e) = error else { return };
                let min = self.b.value(Expr::Flag(Test(Cc::Eq, a, SIGN), 75));
                let neg = self.b.value(Expr::Flag(Test(Cc::Eq, b, Num(u64::MAX)), 75));
                let overflow = self.b.math(Alu::And, min, neg);
                let zero = self.b.value(Expr::Flag(Test(Cc::Eq, b, Num(0)), 33));
                self.b.set(e, Expr::Math(Alu::Or, zero, overflow));
            }
            Shl | Shr => {
                let shift = if op == Shl { Alu::Lsl } else { Alu::Asr };
                self.b.set(d, Expr::Math(shift, a, b));
                if let Some(e) = error {
                    self.b.set(e, Expr::Flag(Test(Cc::Hs, b, Num(64)), 75));
                }
            }
            _ => self.binary(op, a, b, d, error),
        }
    }
}
