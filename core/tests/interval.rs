use pel_core::{
    arm::{self, Insn, Insn::*},
    evidence::evidence,
    model::Model,
    reference, route, Goal, Route,
};

fn selected(source: &str) -> (Box<Model>, Vec<Insn>) {
    let Route::Tree(m) = route(source, Goal::Image).unwrap() else {
        panic!("expected an ordinary scalar function");
    };
    let code = arm::compile(&m).unwrap();
    assert!(matches!(
        code.as_slice(),
        [.., Select(0, _, _, 3, false), Ret]
    ));
    assert!(code.len() < arm::scalar(&m).unwrap().len());
    let image = arm::bytes(&code);
    let decoded = arm::inspect(&image).unwrap();
    assert_eq!(decoded, code);
    evidence(&decoded, &m.signature).unwrap();
    (m, decoded)
}

fn compare(m: &Model, code: &[Insn], args: &[u64]) {
    let mut r = [0u64; 32];
    r[..args.len()].copy_from_slice(args);
    let mut lower = false;
    for &op in code {
        let reg = |i: arm::Reg| r[i as usize];
        let (d, v) = match op {
            Movz(d, c) => (d, u64::from(c)),
            Add(d, n, m) => (d, reg(n).wrapping_add(reg(m))),
            Along(d, n, m, k) => (d, reg(n).wrapping_add(reg(m) << k)),
            Addi(d, n, c) => (d, reg(n).wrapping_add(u64::from(c))),
            Sub(d, n, m) => (d, reg(n).wrapping_sub(reg(m))),
            Subi(d, n, c) => (d, reg(n).wrapping_sub(u64::from(c))),
            Mul(d, n, m) => (d, reg(n).wrapping_mul(reg(m))),
            Cmp(a, b) => {
                lower = reg(a) < reg(b);
                continue;
            }
            Cmpi(a, n) => {
                lower = reg(a) < u64::from(n);
                continue;
            }
            Select(0, n, m, 3, false) => (0, reg(if lower { n } else { m })),
            Ret => return assert_eq!(r[0], m.evaluate(&mut [], args).unwrap(), "{args:?}"),
            _ => panic!("{op:?}"),
        };
        r[d as usize] = v;
    }
    panic!("missing return");
}

#[test]
fn an_unsigned_window_reuses_its_distance_and_wraps_only_dead_results() {
    let source = "fn seat(default: usize, x: usize) -> usize {
        if 91 <= x || x < 28 { return default; }
        return (x - 28) * 5 + 9;
    }";
    let (m, code) = selected(source);
    assert!(matches!(
        &code[..],
        [
            Subi(_, 1, 28),
            Cmpi(_, 63),
            Along(..),
            Addi(..),
            Select(..),
            Ret
        ]
    ));
    for x in (0..120).chain([u64::MAX / 5, u64::MAX - 1, u64::MAX]) {
        for other in [0, 77, u64::MAX] {
            compare(&m, &code, &[other, x]);
        }
    }
    let mut damaged = arm::bytes(&code);
    let condition = damaged.len() - 7;
    damaged[condition] ^= 0x10;
    assert!(arm::inspect(&damaged).is_err());
}

#[test]
fn both_sides_keep_their_own_order_and_arithmetic_facts() {
    for body in [
        "if x < y { return y - x; } return x - y;",
        "if y >= x { return 0; } return x - y;",
        "if x > y { return x; } return y;",
        "if x <= y { return x; } return y;",
        "if x == 0 { return 640; } return x - 1;",
        "if x < 89 { return x * 7; } return x - 89;",
        "if x == 0 || x > 522 { return 0; } return 11 + 13 * x;",
    ] {
        let (m, code) = selected(&format!(
            "fn choose(x: usize, y: usize) -> usize {{ {body} }}"
        ));
        let values = [0, 1, 2, 88, 89, 90, 521, 522, 523, u64::MAX - 1, u64::MAX];
        for x in values {
            for y in values {
                compare(&m, &code, &[x, y]);
            }
        }
    }
}

#[test]
fn factors_use_short_addition_chains_without_clobbering_shared_literals() {
    for k in [2, 3, 4, 5, 7, 9, 11, 13, 15, 25, 49, 257, 32769, 65535] {
        let src = format!(
            "fn scale(x: usize) -> usize {{
            if x < 15 || x > 305 {{ return 0; }}
            return x * {k};
        }}"
        );
        let (m, code) = selected(&src);
        if k <= 49 || k == 257 || k == 32769 {
            assert!(!code.iter().any(|op| matches!(op, Mul(..))), "{k}");
        }
        for x in (0..310).chain([1 << 63, u64::MAX]) {
            compare(&m, &code, &[x]);
        }
    }
    let (m, code) = selected(
        "fn share(x: usize) -> usize {
        if x <= 29 { return 7 * x; }
        return 7;
    }",
    );
    for x in [0, 1, 29, 30, u64::MAX] {
        compare(&m, &code, &[x]);
    }
}

#[test]
fn entry_bounds_and_path_bounds_are_both_needed() {
    let source = "fn price(x: usize, base: usize) -> usize
        requires base < 2500
    {
        if x > 45 { return base; }
        return base + x * 13;
    }";
    let (m, code) = selected(source);
    for x in [0, 45, 46, u64::MAX] {
        compare(&m, &code, &[x, 2499]);
    }
    let weaker = reference(&source.replace("requires base < 2500", "")).unwrap();
    assert!(weaker.evaluate(&mut [], &[1, u64::MAX]).is_err());
    assert_eq!(
        arm::compile(&weaker).unwrap(),
        arm::scalar(&weaker).unwrap()
    );
}

#[test]
fn unsafe_expensive_or_effectful_paths_stay_branched() {
    for src in [
        "fn bad(x: usize, y: usize) -> usize { if x < y { return x - y; } return 0; }",
        "fn bad(x: usize) -> usize { if x > 0 { return x * 3; } return 0; }",
        "fn bad(x: usize) -> usize { if x < 5 { return x - 1; } return 0; }",
        "fn bad(x: usize) -> u8 { if x < 250 { return x + 12; } return 0; }",
        "fn costly(x: usize) -> usize {
            if x >= 32 { return 0; }
            return (((x * 19 + 3) * 19 + 4) * 19 + 5) * 19;
        }",
        "fn read(data: &[u8], x: usize) -> usize {
            if x < 10 { return data[x]; } return 0;
        }",
        "fn store(data: &mut [u8], x: usize) -> usize requires data.len() > 0 {
            if x < 7 { data[0] = 81; return 3; } return 5;
        }",
    ] {
        let m = reference(src).unwrap();
        let code = arm::compile(&m).unwrap();
        assert!(
            code.iter()
                .any(|op| matches!(op, Blo(_) | Bhs(_) | Beq(_) | Bne(_))),
            "{src} {code:?}"
        );
        assert!(!code.iter().any(|op| matches!(op, Select(..))));
    }
}

#[test]
fn a_wrapping_window_is_exact_through_the_last_word_only() {
    let source = "fn near(x: usize) -> usize
        ensures result >= 18446744073709551614
    {
        if x.wrapping_sub(18446744073709551614) < 2 { return x; }
        return 18446744073709551614;
    }";
    let closed = |s: &str| pel_core::flow::compile(s, Goal::Proof).is_ok_and(|unit| unit.whole());
    assert!(closed(source));
    assert!(!closed(&source.replace("< 2", "< 3")));
}
