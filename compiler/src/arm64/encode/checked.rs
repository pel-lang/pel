use super::super::{allocate, machine::*};
use super::{arithmetic_immediate, bits, Effect, Emit, Home};
use std::collections::{BTreeMap, BTreeSet};

fn condition(Test(cc, x, y): Test, a: Arg, b: Arg) -> Option<Cc> {
    if (a, b) == (x, y) {
        Some(cc)
    } else if (a, b) == (y, x) {
        Some(cc.swap())
    } else {
        None
    }
}

struct Check {
    reg: Reg,
    value: u64,
    failure: Label,
    success: Label,
    pair: Option<Pair>,
}

struct Pair {
    at: usize,
    flags: [Reg; 2],
    first: Test,
    second: Test,
}

fn status(block: &Block) -> Option<Check> {
    let Inst::Set(reg, Expr::Flag(Test(cc, a, b), value)) = *block.ops.last()? else {
        return None;
    };
    let Exit::If(test, yes, no) = block.end else {
        return None;
    };
    if value <= 1 || yes == no || a == Var(reg) || b == Var(reg) {
        return None;
    }
    let branch = condition(test, a, b)?;
    let (failure, success) = if cc == branch {
        (yes, no)
    } else if cc == branch.invert() {
        (no, yes)
    } else {
        return None;
    };
    Some(Check {
        reg,
        value,
        failure,
        success,
        pair: None,
    })
}

fn paired(block: &Block) -> Option<Check> {
    let Exit::If(Test(cc @ (Cc::Eq | Cc::Ne), Var(d), Num(0)), yes, no) = block.end else {
        return None;
    };
    let end = block
        .ops
        .iter()
        .rposition(|op| matches!(op, Inst::Set(r, _) if *r == d))?;
    let at = end.checked_sub(2)?;
    let [Inst::Set(p, Expr::Flag(first, n)), Inst::Set(q, Expr::Flag(second, m)), Inst::Set(_, Expr::Math(Alu::Or, Var(a), Var(b)))] =
        block.ops[at..=end]
    else {
        return None;
    };
    if n != m || n <= 1 || p == q || (p, q) != (a, b) || yes == no {
        return None;
    }
    let flags = [p, q];
    let args = [first.1, first.2, second.1, second.2];
    if flags.contains(&d) || args.contains(&Var(p)) || args.contains(&Var(q)) {
        return None;
    }
    for op in &block.ops[end + 1..] {
        let Inst::Set(dst, mut expr @ (Expr::Pointer(_) | Expr::Math(..))) = *op else {
            return None;
        };
        let mut safe = !flags.contains(&dst);
        expr.visit(&mut |arg| safe &= ![Var(p), Var(q), Var(d)].contains(arg));
        if !safe {
            return None;
        }
    }
    let (failure, success) = if cc == Cc::Eq { (no, yes) } else { (yes, no) };
    Some(Check {
        reg: d,
        value: n,
        failure,
        success,
        pair: Some(Pair {
            at,
            flags,
            first,
            second,
        }),
    })
}

fn passing(Test(cc, a, b): Test) -> Test {
    Test(cc.invert(), a, b)
}

fn materialize(block: &mut Block, check: &Check, exits: &mut BTreeMap<Vec<u64>, Label>) -> Label {
    let Check {
        reg,
        value,
        failure,
        ..
    } = *check;
    if let ([], Exit::Return(args)) = (&block.ops[..], &mut block.end) {
        for arg in args.iter_mut() {
            if *arg == Var(reg) {
                *arg = Num(value);
            }
        }
        let values = args.iter().map(|arg| match *arg {
            Num(n) => Some(n),
            _ => None,
        });
        if let Some(key) = values.collect::<Option<Vec<_>>>() {
            return *exits.entry(key).or_insert(failure);
        }
    } else {
        block.ops.insert(0, Inst::Set(reg, Expr::Copy(Num(value))));
    }
    failure
}

impl Pair {
    fn threshold(&self, ops: &[Inst]) -> Option<Test> {
        let Inst::Set(dst, Expr::Math(Alu::Sub, arg, Num(offset))) = *ops.last()? else {
            return None;
        };
        let Test(Cc::Lo, Var(left), Num(width)) = self.second else {
            return None;
        };
        if left != dst || arg == Var(dst) || condition(self.first, arg, Num(offset)) != Some(Cc::Lo)
        {
            return None;
        }
        let end = Num(offset.checked_add(width)?);
        arithmetic_immediate(end).map(|_| Test(Cc::Hs, arg, end))
    }
}

pub(super) type Branches = BTreeSet<Label>;

pub(super) fn sink(body: &mut Body) -> Branches {
    lower(body, status)
}

pub(super) fn pairs(body: &mut Body) -> Branches {
    lower(body, paired)
}

fn lower(body: &mut Body, find: fn(&Block) -> Option<Check>) -> Branches {
    let mut changed = BTreeSet::new();
    if !body.blocks.iter().any(|block| find(block).is_some()) {
        return changed;
    }
    let live = allocate::discard_unused(body);
    let order = body.order();
    let mut incoming = vec![0; body.blocks.len()];
    incoming[0] = 1;
    for &i in &order {
        for to in body.blocks[i].end.targets() {
            incoming[to] += 1;
        }
    }
    let mut exits = BTreeMap::new();
    for i in order {
        let Some(check) = find(&body.blocks[i]) else {
            continue;
        };
        let Check {
            reg,
            value,
            failure,
            success,
            ..
        } = check;
        if incoming[failure] != 1 || live[success].contains(&reg) || !live[failure].contains(&reg) {
            continue;
        }
        if let Some(pair) = &check.pair {
            if pair
                .flags
                .iter()
                .any(|r| live[failure].contains(r) || live[success].contains(r))
            {
                continue;
            }
            let start = pair.at + 3;
            let setup = &body.blocks[i].ops[start..];
            if !setup.is_empty() {
                if incoming[success] != 1
                    || setup
                        .iter()
                        .any(|op| matches!(op, Inst::Set(dst, _) if live[failure].contains(dst)))
                {
                    continue;
                }
                let setup = body.blocks[i].ops.split_off(start);
                body.blocks[success].ops.splice(0..0, setup);
            }
            let failure = materialize(&mut body.blocks[failure], &check, &mut exits);
            body.blocks[i].ops.truncate(pair.at);
            if let Some(test) = pair.threshold(&body.blocks[i].ops) {
                body.blocks[i].end = Exit::If(test, success, failure);
                continue;
            }
            let rest = body.block();
            body.blocks[i].end = Exit::If(passing(pair.first), rest, failure);
            body.blocks[rest].end = Exit::If(passing(pair.second), success, failure);
        } else {
            body.blocks[i].ops.pop();
            body.blocks[failure]
                .ops
                .insert(0, Inst::Set(reg, Expr::Copy(Num(value))));
        }
        changed.insert(i);
    }
    changed
}

impl Emit<'_> {
    fn checked_flags(&mut self, ops: &[Inst], test: Test) -> Option<Cc> {
        let (last, prefix) = ops.split_last()?;
        let Inst::Set(r, Expr::Math(op, a, b)) = *last else {
            return None;
        };
        if Var(r) == a || Var(r) == b {
            return None;
        }
        let cc = match op {
            Alu::Sub => condition(test, a, b)?,
            Alu::Add => match condition(test, Var(r), a).or_else(|| condition(test, Var(r), b))? {
                Cc::Lo => Cc::Hs,
                Cc::Hs => Cc::Lo,
                _ => return None,
            },
            _ => return None,
        };
        let Home::Cpu(d) = self.home(r) else {
            return None;
        };
        self.sequence(prefix);
        if op == Alu::Sub {
            self.subtract_flags(d, Test(cc, a, b));
        } else {
            let x = self.read(a, 12);
            let word = if let Some(field) = arithmetic_immediate(b) {
                0xb1000000 | field
            } else {
                0xab000000 | self.read(b, 13) << 16
            };
            self.put(word | x << 5 | d, Effect::Flags);
        }
        Some(cc)
    }

    fn compare_if(&mut self, cond: Cc, Test(cc, a, b): Test) -> Cc {
        let when_false = match cc {
            Cc::Eq | Cc::Hs | Cc::Hi | Cc::Lt | Cc::Le => 0,
            Cc::Ge => 8,
            Cc::Gt => 4,
            Cc::Lo | Cc::Ls => 2,
            Cc::Ne => 6,
        };
        let x = self.read(a, 12);
        let rhs = match b {
            Num(n @ 0..32) => (n as u32) << 16 | 1 << 11,
            _ => self.read(b, 13) << 16,
        };
        self.put(
            0xfa400000 | rhs | bits(cond) << 12 | x << 5 | when_false,
            Effect::Flags,
        );
        cc
    }

    pub(super) fn checked_branch(
        &mut self,
        block: &Block,
        next: Option<Label>,
        following: Option<&Block>,
        pending: &mut Option<Cc>,
    ) -> Option<bool> {
        let Exit::If(test, yes, no) = block.end else {
            return None;
        };
        let chain = Some(yes) == next
            && following.is_some_and(|b| {
                b.ops.is_empty() && matches!(b.end, Exit::If(_, _, failure) if failure == no)
            });
        let cc = if let Some(cond) = pending.take() {
            self.compare_if(cond, test)
        } else if let Some(cc) = self.checked_flags(&block.ops, test) {
            cc
        } else if chain {
            self.sequence(&block.ops);
            self.subtract_flags(super::ZERO, test)
        } else {
            return None;
        };
        if chain {
            *pending = Some(cc);
            return Some(true);
        }
        let (cc, branch, other) = if Some(yes) == next {
            (cc.invert(), no, yes)
        } else {
            (cc, yes, no)
        };
        self.jump(branch, 0x54000000 | bits(cc), true);
        Some(self.exit(&Exit::Jump(other), next))
    }
}

#[test]
fn only_a_single_consuming_edge_can_materialize_the_status() {
    let mut body = Body::new("check", false);
    let a = body.argument();
    let b = body.argument();
    let r = body.reg();
    body.set(r, Expr::Flag(Test(Cc::Lo, a, b), 75));
    let ok = body.block();
    let fail = body.block();
    body.end(Exit::If(Test(Cc::Ls, b, a), ok, fail));
    body.blocks[ok].end = Exit::Return(vec![Num(0)]);
    body.blocks[fail].end = Exit::Return(vec![Var(r)]);

    let mut both = body.clone();
    both.blocks[ok].end = Exit::Return(vec![Var(r)]);
    assert!(sink(&mut both).is_empty());

    let mut shared = body.clone();
    shared.blocks[ok]
        .ops
        .push(Inst::Set(r, Expr::Copy(Num(33))));
    shared.blocks[ok].end = Exit::Jump(fail);
    assert!(sink(&mut shared).is_empty());

    let mut different = body.clone();
    different.end(Exit::If(Test(Cc::Lo, b, a), ok, fail));
    assert!(sink(&mut different).is_empty());

    assert_eq!(sink(&mut body), BTreeSet::from([0]));
    assert!(body.blocks[0].ops.is_empty());
    assert_eq!(body.blocks[fail].ops, [Inst::Set(r, Expr::Copy(Num(75)))]);
}

#[test]
fn paired_checks_keep_live_flags_and_ordered_effects() {
    let mut body = Body::new("bounds", false);
    let lo = body.argument();
    let hi = body.argument();
    let n = body.argument();
    let p = body.value(Expr::Flag(Test(Cc::Hi, hi, n), 34));
    let q = body.value(Expr::Flag(Test(Cc::Hi, lo, hi), 34));
    let status = body.math(Alu::Or, p, q);
    let ok = body.block();
    let fail = body.block();
    body.end(Exit::If(Test(Cc::Ne, status, Num(0)), fail, ok));
    body.blocks[ok].end = Exit::Return(vec![Num(0)]);
    body.blocks[fail].end = Exit::Return(vec![status]);

    let mut live = body.clone();
    live.blocks[ok].end = Exit::Return(vec![p]);
    assert!(pairs(&mut live).is_empty());

    let mut effect = body.clone();
    effect.blocks[0].ops.push(Inst::Store(Offset(n, 0), 8, hi));
    assert!(pairs(&mut effect).is_empty());

    let mut other = body.clone();
    let Inst::Set(_, Expr::Flag(_, value)) = &mut other.blocks[0].ops[1] else {
        unreachable!()
    };
    *value = 75;
    assert!(pairs(&mut other).is_empty());

    let mut moved = body.clone();
    let len = moved.math(Alu::Sub, hi, lo);
    moved.blocks[fail].end = Exit::Return(vec![len, status]);
    assert!(pairs(&mut moved).is_empty());

    assert_eq!(pairs(&mut body), BTreeSet::from([0]));
    assert_eq!(body.blocks[fail].end, Exit::Return(vec![Num(34)]));
}

#[test]
fn a_constant_threshold_never_wraps() {
    let combine = |offset| {
        let pair = Pair {
            at: 1,
            flags: [2, 3],
            first: Test(Cc::Hi, Num(offset), Var(0)),
            second: Test(Cc::Lo, Var(1), Num(8)),
        };
        pair.threshold(&[Inst::Set(1, Expr::Math(Alu::Sub, Var(0), Num(offset)))])
    };
    assert_eq!(combine(24), Some(Test(Cc::Hs, Var(0), Num(32))));
    assert_eq!(combine(u64::MAX - 6), None);
}
