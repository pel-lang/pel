use super::*;

fn contains(range: Range, word: u64) -> bool {
    (range.unsigned.lo..=range.unsigned.hi).contains(&word)
        && (range.signed.lo..=range.signed.hi).contains(&(word ^ SIGN))
}

const WORDS: [u64; 17] = [
    0,
    1,
    63,
    64,
    127,
    128,
    255,
    256,
    32_767,
    32_768,
    65_535,
    1 << 32,
    SIGN - 1,
    SIGN,
    SIGN + 1,
    u64::MAX - 1,
    u64::MAX,
];

#[test]
fn every_taken_edge_keeps_its_concrete_input() {
    use Cc::*;
    let ranges = [
        Range::FULL,
        Range::unsigned(0, 255),
        Range::unsigned(1, SIGN),
        Range::unsigned(SIGN - 1, u64::MAX),
        Range::signed(1),
        Range::signed(2),
    ];
    for left in ranges {
        for right in ranges {
            let mut start = Facts::default();
            start.set(0, left);
            start.set(1, right);
            for cc in [Eq, Ne, Lo, Hs, Hi, Ls, Lt, Ge, Gt, Le] {
                let test = Test(cc, Var(0), Var(1));
                let proven = start.test(test);
                let mut passed = start.clone();
                let allowed = passed.assume(test).is_some();
                for a in WORDS.into_iter().filter(|&a| contains(left, a)) {
                    for b in WORDS.into_iter().filter(|&b| contains(right, b)) {
                        let taken = cc.test(a, b);
                        assert_eq!(proven.unwrap_or(taken), taken);
                        if taken {
                            assert!(allowed);
                            assert!(contains(passed.get(Var(0)), a));
                            assert!(contains(passed.get(Var(1)), b));
                        }
                    }
                }
            }
        }
    }
    let mut facts = Facts::default();
    facts.assume(Test(Lo, Var(0), Var(1))).unwrap();
    assert_eq!(facts.test(Test(Lt, Var(0), Var(1))), None);
    assert_eq!(facts.test(Test(Hs, Var(1), Var(0))), Some(true));
    facts.step(&Inst::Call("read".into(), vec![], vec![Some(0)], 1, None));
    assert_eq!(facts.test(Test(Lo, Var(0), Var(1))), None);
}

#[test]
fn overflow_and_large_shifts_do_not_imply_small_results() {
    for a in WORDS {
        for b in WORDS {
            let x = Range::unsigned(a, a);
            let y = Range::unsigned(b, b);
            for (alu, word) in [
                (Alu::Add, a.wrapping_add(b)),
                (Alu::Sub, a.wrapping_sub(b)),
                (Alu::Mul, a.wrapping_mul(b)),
                (Alu::High, ((u128::from(a) * u128::from(b)) >> 64) as u64),
                (Alu::Lsl, a.wrapping_shl(b as u32)),
                (Alu::Lsr, a.wrapping_shr(b as u32)),
                (Alu::And, a & b),
            ] {
                assert!(contains(x.math(alu, y), word), "{alu:?} {a} {b}");
            }
        }
    }
}

#[test]
fn both_arms_must_establish_a_dynamic_limit() {
    let mut b = Body::new("choose", false);
    let a = b.argument();
    let x = b.argument();
    let n = b.argument();
    let choice = b.argument();
    let selected = b.reg();
    let first = b.block();
    let second = b.block();
    let join = b.block();
    let ok = b.block();
    let reject = b.block();
    b.end(Exit::If(Test(Cc::Eq, choice, Num(0)), first, second));
    for (i, index) in [(first, a), (second, x)] {
        b.at = i;
        b.set(selected, Expr::Copy(index));
        b.end(Exit::If(Test(Cc::Lo, Var(selected), n), join, reject));
    }
    b.at = join;
    b.end(Exit::If(Test(Cc::Lo, Var(selected), n), ok, reject));
    b.at = ok;
    b.end(Exit::Return(vec![Var(selected)]));
    let proposed = rewrite(&b).unwrap();
    assert_eq!(proposed.blocks[join].end, Exit::Jump(ok));
    b.blocks[second].end = Exit::Jump(join);
    assert!(rewrite(&b).is_none());
}

#[test]
fn backedges_can_disprove_a_first_visit_fact() {
    let mut b = Body::new("next", false);
    let i = b.reg();
    let header = b.block();
    let step = b.block();
    let stop = b.block();
    b.set(i, Expr::Copy(Num(0)));
    b.end(Exit::Jump(header));
    b.at = header;
    b.end(Exit::If(Test(Cc::Ls, Var(i), Num(255)), step, stop));
    b.at = step;
    b.set(i, Expr::Math(Alu::Add, Var(i), Num(1)));
    b.end(Exit::Jump(header));
    assert!(rewrite(&b).is_none());
}
