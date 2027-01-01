use super::{compact, cost, expand, prepare, public_shape, repeated};
use crate::arm64::{machine::*, simplify, ssa};
use std::collections::{BTreeMap, BTreeSet};

const MAX_TRIALS: usize = 4;

struct Loop {
    body: Body,
    inputs: [bool; 8],
}

impl Loop {
    fn find(body: &Body) -> Option<Self> {
        if !public_shape(body)
            || body.local_arrays
            || !body
                .blocks
                .iter()
                .flat_map(|b| &b.ops)
                .any(|op| matches!(op, Inst::Set(_, Expr::Math(Alu::Mul | Alu::Div, ..))))
            || body.blocks.iter().any(|b| {
                b.end.targets().any(|i| i == 0)
                    || b.ops.iter().any(|op| matches!(op, Inst::Call(..)))
            })
        {
            return None;
        }
        let mut body = body.clone();
        body.public = false;
        prepare(&mut body);
        compact(&mut body);
        cost(&body)?;
        let mut inputs = [false; 8];
        for (i, block) in body.blocks.iter().enumerate() {
            let mut cyclic = None;
            for op in &block.ops {
                let Inst::Set(_, Expr::Math(kind @ (Alu::Mul | Alu::Div), x, y)) = *op else {
                    continue;
                };
                for (slot, p) in body.params.iter().enumerate() {
                    if p.is_some_and(|r| y == Var(r) || kind == Alu::Mul && x == Var(r))
                        && *cyclic.get_or_insert_with(|| repeated(&body, i))
                    {
                        inputs[slot] = true;
                    }
                }
            }
        }
        inputs.contains(&true).then_some(Self { body, inputs })
    }

    fn accepts(&self, args: &[Arg]) -> bool {
        self.body.params.len() == args.len()
            && self
                .inputs
                .iter()
                .zip(args)
                .any(|(&active, a)| active && matches!(a, Num(_)))
    }

    fn bind(&self, args: &[Arg]) -> Body {
        let mut local = self.body.clone();
        for (formal, arg) in local.params.iter_mut().zip(args) {
            if let Some(r) = formal.take_if(|_| matches!(arg, Num(_))) {
                local.blocks[0]
                    .ops
                    .insert(0, Inst::Set(r, Expr::Copy(*arg)));
            }
        }
        prepare(&mut local);
        compact(&mut local);
        ssa::run(&mut local, true);
        reduce(&mut local, args);
        prepare(&mut local);
        compact(&mut local);
        local
    }
}

fn reciprocal(d: u64) -> Option<(u64, u64)> {
    if d == 0 || d.is_power_of_two() {
        return None;
    }
    let shift = d.ilog2();
    let scale = 1u128 << (64 + shift);
    let d = u128::from(d);
    let m = scale.div_ceil(d);
    (m * d - scale <= 1 << shift).then_some((m as u64, shift.into()))
}

#[derive(Clone, Copy, Default)]
struct Facts {
    quotient: Option<(Arg, u64, Reg)>,
    remainder: Option<(Reg, u64)>,
}

impl Facts {
    fn forget(&mut self, r: Reg) {
        self.quotient = self.quotient.filter(|&(x, _, q)| x != Var(r) && q != r);
        self.remainder = self.remainder.filter(|&(x, _)| x != r);
    }

    fn simplify(&self, end: &mut Exit) {
        if let Exit::If(Test(cc, Var(r), Num(n)), yes, no) = *end {
            if self.remainder.is_some_and(|(x, d)| x == r && d <= n) {
                *end = Exit::Jump(if cc.test(0, n) { yes } else { no });
            }
        }
    }
}

fn reduce(body: &mut Body, args: &[Arg]) {
    let mut predecessors = vec![Vec::new(); body.blocks.len()];
    let mut known = vec![Facts::default(); body.blocks.len()];
    let mut literals = BTreeMap::new();
    for (i, block) in body.blocks.iter().enumerate() {
        for j in block.end.targets() {
            predecessors[j].push(i);
        }
    }
    for i in body.order() {
        let mut facts = match predecessors[i][..] {
            [from] => known[from],
            _ => Facts::default(),
        };
        for mut op in std::mem::take(&mut body.blocks[i].ops) {
            let mut next = facts;
            op.defs(|r| next.forget(r));
            match op {
                Inst::Set(dest, Expr::Math(Alu::Div, x, Num(d)))
                    if d != 0 && args.contains(&Num(d)) =>
                {
                    if let Some((_, _, q)) = facts.quotient.filter(|&(a, b, _)| x == a && d == b) {
                        op = Inst::Set(dest, Expr::Copy(Var(q)));
                    } else if let Some((m, shift)) = reciprocal(d) {
                        let r = *literals.entry(m).or_insert_with(|| body.reg());
                        let hi = body.reg();
                        body.blocks[i]
                            .ops
                            .push(Inst::Set(hi, Expr::Math(Alu::High, x, Var(r))));
                        op = Inst::Set(dest, Expr::Math(Alu::Lsr, Var(hi), Num(shift)));
                    }
                    if x != Var(dest) {
                        next.quotient = Some((x, d, dest));
                    }
                }
                Inst::Set(r, Expr::SubProduct(x, Var(q), Num(d)))
                    if facts.quotient == Some((x, d, q)) =>
                {
                    next.remainder = Some((r, d));
                    let v = *literals.entry(d).or_insert_with(|| body.reg());
                    op = Inst::Set(r, Expr::SubProduct(x, Var(q), Var(v)));
                }
                Inst::Set(r, Expr::Math(kind @ (Alu::High | Alu::Mul), x, Num(n)))
                    if args.contains(&Num(n)) =>
                {
                    let v = *literals.entry(n).or_insert_with(|| body.reg());
                    op = Inst::Set(r, Expr::Math(kind, x, Var(v)));
                }
                _ => {}
            }
            facts = next;
            body.blocks[i].ops.push(op);
        }
        facts.simplify(&mut body.blocks[i].end);
        known[i] = facts;
    }
    for (n, r) in literals {
        body.blocks[0]
            .ops
            .insert(0, Inst::Set(r, Expr::Materialize(n)));
    }
}

pub(super) fn run(
    bodies: &mut [Body],
    ids: &BTreeMap<String, usize>,
    budgets: &mut [usize],
    expanded: &mut BTreeSet<String>,
) {
    let leaves = ids
        .iter()
        .filter_map(|(name, &i)| Some((name, Loop::find(&bodies[i])?)))
        .collect::<BTreeMap<_, _>>();
    if leaves.is_empty() {
        return;
    }
    for (body, budget) in bodies.iter_mut().zip(budgets) {
        if body.public
            || body.registers > 2048
            || body.blocks.len() > 384
            || !body
                .blocks
                .iter()
                .flat_map(|b| &b.ops)
                .any(|op| matches!(op, Inst::Call(name, .., Some(_)) if leaves.contains_key(name)))
        {
            continue;
        }
        let mut candidate = body.clone();
        simplify::run(&mut candidate);
        let initial = *budget;
        let mut trials = 0;
        'sites: for block in candidate.order() {
            for at in (0..candidate.blocks[block].ops.len()).rev() {
                let Inst::Call(name, args, _, _, Some(_)) = &candidate.blocks[block].ops[at] else {
                    continue;
                };
                let Some(leaf) = leaves.get(name).filter(|leaf| leaf.accepts(args)) else {
                    continue;
                };
                if trials == MAX_TRIALS {
                    break 'sites;
                }
                trials += 1;
                let local = leaf.bind(args);
                let Some(size) = cost(&local).filter(|size| *size <= *budget) else {
                    continue;
                };
                expanded.insert(local.name.clone());
                expand(&mut candidate, block, at, &local, true);
                *budget -= size;
            }
        }
        if *budget != initial {
            *body = candidate;
        }
    }
}

#[test]
fn rounded_reciprocals_are_exact_near_division_boundaries() {
    let mut divisors = (0..4096).collect::<Vec<u64>>();
    for k in 1..64 {
        let center = 1u64 << k;
        divisors.extend([center - 1, center, center + 1, u64::MAX - center]);
    }
    divisors.push(u64::MAX);
    assert!(reciprocal(0).is_none());
    assert!(reciprocal(7).is_none());
    assert!(reciprocal(10).is_some());
    let mut sample = 317;
    for d in divisors {
        let Some((m, shift)) = reciprocal(d) else {
            continue;
        };
        let quotient = |x: u64| (u128::from(x) * u128::from(m) >> (64 + shift)) as u64;
        for _ in 0..16 {
            sample = u64::wrapping_mul(sample, 6364136223846793005).wrapping_add(1);
            let limit = u64::MAX - u64::MAX % d;
            let multiple = sample - sample % d;
            for x in [
                0,
                d - 1,
                d,
                d.saturating_add(1),
                sample,
                multiple.saturating_sub(1),
                multiple,
                multiple.saturating_add(1),
                limit - 1,
                limit,
                u64::MAX,
            ] {
                assert_eq!(quotient(x), x / d, "{x} / {d}");
            }
        }
    }
}

#[test]
fn unsigned_quotients_and_remainders_do_not_replace_signed_operations() {
    let mut b = Body::new("mixed", false);
    let x = b.argument();
    let ten = Num(10);
    let uq = b.math(Alu::Div, x, ten);
    let sq = b.math(Alu::SDiv, x, ten);
    let r = b.value(Expr::SubProduct(x, sq, ten));
    let high = b.math(Alu::SHigh, x, Num(1));
    let half = b.math(Alu::SDiv, x, Num(2));
    let yes = b.block();
    let no = b.block();
    let end = Exit::If(Test(Cc::Lo, r, ten), yes, no);
    b.end(end.clone());
    b.blocks[yes].end = Exit::Return(vec![uq, sq]);
    b.blocks[no].end = Exit::Return(vec![high, half]);
    simplify::run(&mut b);
    reduce(&mut b, &[ten, Num(1), Num(2)]);
    let block = &b.blocks[0];
    assert_eq!(block.end, end);
    let has = |value, op| {
        block
            .ops
            .iter()
            .any(|i| matches!(i, Inst::Set(d, expr) if Var(*d) == value && *expr == op))
    };
    assert!(!has(uq, Expr::Math(Alu::Div, x, ten)));
    assert!(has(sq, Expr::Math(Alu::SDiv, x, ten)));
    assert!(has(r, Expr::SubProduct(x, sq, ten)));
    assert!(has(high, Expr::Math(Alu::SHigh, x, Num(1))));
    assert!(has(half, Expr::Math(Alu::SDiv, x, Num(2))));
}
