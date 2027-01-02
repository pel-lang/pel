use super::machine::*;

fn literal(op: Alu, a: u64, b: u64) -> u64 {
    match op {
        Alu::Add => a.wrapping_add(b),
        Alu::Sub => a.wrapping_sub(b),
        Alu::Mul => a.wrapping_mul(b),
        Alu::Carry => u64::from(a.overflowing_add(b).1),
        Alu::High => ((u128::from(a) * u128::from(b)) >> 64) as u64,
        Alu::SHigh => ((i128::from(a as i64) * i128::from(b as i64)) >> 64) as u64,
        Alu::Div => a.checked_div(b).unwrap_or(0),
        Alu::SDiv if b == 0 => 0,
        Alu::SDiv => (a as i64).wrapping_div(b as i64) as u64,
        Alu::And => a & b,
        Alu::Or => a | b,
        Alu::Xor => a ^ b,
        Alu::Lsl => a.wrapping_shl(b as u32),
        Alu::Lsr => a.wrapping_shr(b as u32),
        Alu::Asr => (a as i64).wrapping_shr(b as u32) as u64,
    }
}

struct Defs {
    values: Vec<Option<Expr>>,
    stable: Vec<bool>,
}

impl Defs {
    fn new(body: &Body, order: &[Label]) -> Self {
        let mut counts = vec![0; body.registers];
        let mut values = vec![None; body.registers];
        for &r in body.params.iter().flatten() {
            counts[r] += 1;
        }
        for &i in order {
            for op in &body.blocks[i].ops {
                op.defs(|r| counts[r] += 1);
                if let Inst::Set(r, expr) = op {
                    values[*r] = Some(*expr);
                }
            }
        }
        let stable = counts.iter().map(|&n| n == 1).collect::<Vec<_>>();
        for (d, expr) in values.iter_mut().enumerate() {
            let Some(op) = expr else { continue };
            let mut alias = stable[d];
            op.visit(&mut |arg| {
                if let Var(r) = *arg {
                    alias &= stable[r]
                }
            });
            if !alias {
                *expr = None;
            }
        }
        Self { values, stable }
    }

    fn value(&self, arg: Arg) -> Option<Expr> {
        if let Var(r) = arg {
            self.values[r]
        } else {
            None
        }
    }

    fn copy(&self, arg: &mut Arg) {
        for _ in 0..32 {
            if let Some(Expr::Copy(other)) = self.value(*arg) {
                *arg = other;
            } else {
                return;
            }
        }
    }

    fn test(&self, t: &mut Test) -> Option<bool> {
        for _ in 0..16 {
            let Test(cond, a, b) = *t;
            if let (Num(x), Num(y)) = (a, b) {
                return Some(cond.test(x, y));
            }
            if a == b {
                return Some(cond.test(0, 0));
            }
            if matches!(a, Num(_)) {
                *t = Test(cond.swap(), b, a);
                continue;
            }
            if let Num(z) = b {
                if (z == 0 && matches!(cond, Cc::Lo | Cc::Hs))
                    || (z == u64::MAX && matches!(cond, Cc::Hi | Cc::Ls))
                {
                    return Some(cond.test(z, z));
                }
                if let Some(Expr::Flag(mut inner, n)) = self.value(a) {
                    let (zero, one) = (cond.test(0, z), cond.test(n, z));
                    if zero == one {
                        return Some(zero);
                    }
                    if zero {
                        inner.0 = inner.0.invert();
                    }
                    *t = inner;
                    continue;
                }
            }
            break;
        }
        None
    }

    fn address(&self, addr: &mut Address, width: usize) {
        let Offset(ptr, off) = *addr else { return };
        match self.value(ptr) {
            Some(Expr::Pointer(Index(a, n, shift)))
                if off == 0 && (shift == 0 || (1usize << shift) == width) =>
            {
                *addr = Index(a, n, shift)
            }
            Some(Expr::Pointer(Offset(a, step))) if step.checked_add(off).is_some() => {
                *addr = Offset(a, step + off)
            }
            _ => {}
        }
    }

    fn unit_interval(&self, end: Arg, order: Arg) -> Option<Expr> {
        let Expr::Flag(Test(Cc::Hi, hi, len), status) = self.value(end)? else {
            return None;
        };
        let Expr::Flag(Test(Cc::Hi, lo, last), other) = self.value(order)? else {
            return None;
        };
        if hi != last || status != other || self.value(hi)? != Expr::Math(Alu::Add, lo, Num(1)) {
            return None;
        }
        Some(Expr::Flag(Test(Cc::Hs, lo, len), status))
    }

    fn fold(&self, op: Expr, search: bool) -> Expr {
        use Alu::*;
        use Expr::*;
        match op {
            Math(kind, Num(a), Num(b)) => Copy(Num(literal(kind, a, b))),
            Math(Add | Sub | Or | Xor | Lsl | Lsr, a, Num(0))
            | Math(Mul | Div | SDiv, a, Num(1)) => Copy(a),
            Math(Asr, a, Num(n)) if n & 63 == 0 => Copy(a),
            Math(And | Mul | High | SHigh | Carry | SDiv, _, Num(0)) => Copy(Num(0)),
            Math(kind @ (Add | Mul | High | SHigh | Carry | And | Or | Xor), Num(a), b) => {
                Math(kind, b, Num(a))
            }
            Math(Mul, a, Num(n)) if n.is_power_of_two() => {
                Math(Lsl, a, Num(n.trailing_zeros() as u64))
            }
            Math(High, _, Num(1)) => Copy(Num(0)),
            Math(High, a, Num(n)) if n.is_power_of_two() => {
                Math(Lsr, a, Num(64 - n.trailing_zeros() as u64))
            }
            Math(Div, a, Num(n)) if n.is_power_of_two() => {
                Math(Lsr, a, Num(n.trailing_zeros() as u64))
            }
            Math(Xor, a, Num(1)) if matches!(self.value(a), Some(Flag(_, 1))) => {
                Flag(Test(Cc::Eq, a, Num(0)), 1)
            }
            Math(Or, end, order) if search => self.unit_interval(end, order).unwrap_or(op),
            Math(Sub | Xor, a, b) if a == b => Copy(Num(0)),
            Math(Sub, sum, x) => match self.value(sum) {
                Some(Math(Add, a, b)) if a == x => Copy(b),
                Some(Math(Add, a, b)) if b == x => Copy(a),
                _ => op,
            },
            Pointer(Offset(a, 0)) | Pointer(Index(a, Num(0), _)) => Copy(a),
            Pointer(Offset(Stack(i), n)) if i.checked_add(n).is_some() => Copy(Stack(i + n)),
            Pointer(Index(a, Num(n), shift)) if n <= (usize::MAX >> shift) as u64 => {
                Pointer(Offset(a, (n as usize) << shift))
            }
            Flag(mut test, n) => match self.test(&mut test) {
                Some(b) => Copy(Num(if b { n } else { 0 })),
                None => Flag(test, n),
            },
            Load(mut a, w) => {
                self.address(&mut a, w);
                Load(a, w)
            }
            _ => op,
        }
    }
}

pub fn run(body: &mut Body) {
    optimize(body, false);
}

pub(super) fn optimize(body: &mut Body, search: bool) {
    for _ in 0..12 {
        let order = body.order();
        let mut defs = Defs::new(body, &order);
        let mut changed = false;
        for &i in &order {
            let block = &mut body.blocks[i];
            for op in &mut block.ops {
                op.visit(&mut |a| {
                    let before = *a;
                    defs.copy(a);
                    changed |= before != *a;
                });
                match op {
                    Inst::Set(r, expr) => {
                        let new = defs.fold(*expr, search);
                        changed |= new != *expr;
                        *expr = new;
                        if defs.values[*r].is_some() && defs.stable[*r] {
                            defs.values[*r] = Some(new);
                        }
                    }
                    Inst::Store(addr, width, _) => defs.address(addr, *width),
                    _ => {}
                }
            }
            block.end.visit(&mut |a| defs.copy(a));
            if let Exit::If(test, y, n) = &mut block.end {
                if let Some(choice) = defs.test(test) {
                    block.end = Exit::Jump(if choice { *y } else { *n });
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
}

#[test]
fn combining_bounds_needs_matching_endpoints_and_status() {
    let mut body = Body::new("bounds", false);
    let lo = body.argument();
    let len = body.argument();
    let other = body.argument();
    let hi = body.math(Alu::Add, lo, Num(1));
    let end = body.value(Expr::Flag(Test(Cc::Hi, hi, len), 34));
    let order = body.value(Expr::Flag(Test(Cc::Hi, lo, hi), 34));
    let wrong_low = body.value(Expr::Flag(Test(Cc::Hi, other, hi), 34));
    let wrong_high = body.value(Expr::Flag(Test(Cc::Hi, lo, other), 34));
    let wrong_status = body.value(Expr::Flag(Test(Cc::Hi, lo, hi), 75));
    let defs = Defs::new(&body, &[0]);
    assert_eq!(
        defs.unit_interval(end, order),
        Some(Expr::Flag(Test(Cc::Hs, lo, len), 34))
    );
    for flag in [wrong_low, wrong_high, wrong_status] {
        assert_eq!(defs.unit_interval(end, flag), None);
    }
}

#[test]
fn signed_constant_folds_preserve_twos_complement_edges() {
    let defs = Defs::new(&Body::new("signed", false), &[]);
    let sign = 1u64 << 63;
    let cases = [0, 1, 2, 3, 63, 64, 65, sign - 1, sign, sign + 1, !2, !1, !0];
    for a in cases {
        for b in cases {
            let shift = b % 64;
            let shifted = if a < sign { a >> shift } else { !(!a >> shift) };
            let quotient = i128::from(a as i64)
                .checked_div(i128::from(b as i64))
                .unwrap_or(0);
            let high = (((u128::from(a) * u128::from(b)) >> 64) as u64)
                .wrapping_sub(if a >= sign { b } else { 0 })
                .wrapping_sub(if b >= sign { a } else { 0 });
            for (op, expected) in [
                (Alu::Asr, shifted),
                (Alu::SDiv, quotient as u64),
                (Alu::SHigh, high),
            ] {
                assert_eq!(
                    defs.fold(Expr::Math(op, Num(a), Num(b)), false),
                    Expr::Copy(Num(expected)),
                    "{op:?} {a} {b}"
                );
            }
        }
    }
}
