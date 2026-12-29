use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::Thm;
use pel_prover::arith::{dest_numeral, eval, mk_numeral};
use pel_prover::compute::{numbers, without};
use pel_prover::derive::{eqt_intro, rhs, spec};
use pel_prover::script::Script;

fn base() -> Script {
    let mut s = Script::new().unwrap();
    for text in [
        include_str!("../theories/bool.thy"),
        include_str!("../theories/num.thy"),
        include_str!("../theories/tree.thy"),
        include_str!("../theories/arith.thy"),
    ] {
        s.load(text).unwrap();
    }
    s
}

#[test]
fn reduce_numeric_calls_under_a_binder() {
    let mut script = base();
    script.load(r#"
define bundled p q = (p + 1) * q;
theorem match_constant: !v. v < 5 ==> v + bundled 2 3 < 14
proof reduce [bundled_def] >> { intro; arith } qed
theorem match_context: !k. bundled k 8 = bundled k (bundled 3 2)
proof reduce [bundled_def] >> simp qed
"#).unwrap();
    assert!(script.load(r#"
theorem stale_constant: !v. v < 5 ==> v + bundled 2 3 < 13
proof reduce [bundled_def] >> { intro; arith } qed
"#).is_err());
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn value(&mut self) -> u128 {
        match self.below(5) {
            0 => self.below(4) as u128,
            1 => self.below(300) as u128,
            2 => self.below(1 << 32) as u128,
            3 => (self.next() >> 1) as u128,
            _ => 1u128 << self.below(64),
        }
    }
}

fn num() -> Type {
    Type::App("num".into(), [].into())
}

fn op(name: &str, args: &[&Term]) -> Term {
    let ret = match name {
        "<" | "<=" | "=" => Type::bool(),
        _ => num(),
    };
    let ty = args.iter().rev().fold(ret, |r, a| Type::fun(a.ty().clone(), r));
    args.iter().fold(Term::constant(name, ty).unwrap(), |f, a| Term::app(&f, a).unwrap())
}

fn agree(t: &Term) -> bool {
    let fast = numbers(t);
    let slow = without(|| eval(t)).unwrap();
    match (fast, slow) {
        (Some(f), Some(s)) => {
            assert_eq!(f.concl(), s.concl());
            assert!(f.hyps().is_empty());
            true
        }
        (None, None) => false,
        (f, s) => panic!("only one path computed {t:?}: fast {} slow {}", f.is_some(), s.is_some()),
    }
}

#[test]
fn every_builtin_agrees_with_inference_on_random_numbers() {
    let _s = base();
    let mut rng = Rng(0x9e3779b97f4a7c15);
    for name in ["+", "*", "<", "<=", "=", "DIV", "MOD", "DIFF", "SUC"] {
        let mut done = 0;
        for _ in 0..2000 {
            let (x, y) = (rng.value(), rng.value());
            let (x, y) = match name {
                "DIFF" if x < y => (y, x),
                "DIV" | "MOD" if y == 0 => (x, 1),
                "=" if rng.below(4) == 0 => (x, x),
                _ => (x, y),
            };
            let (a, b) = (mk_numeral(x).unwrap(), mk_numeral(y).unwrap());
            let t = match name {
                "SUC" => op(name, &[&a]),
                _ => op(name, &[&a, &b]),
            };
            if name == "=" && x == y {
                let th = numbers(&t).unwrap();
                assert_eq!(th.concl(), eqt_intro(&Thm::refl(&a).unwrap()).unwrap().concl());
                done += 1;
                continue;
            }
            done += agree(&t) as usize;
        }
        assert_eq!(done, 2000, "{name}");
    }
}

#[test]
fn subtraction_requires_an_additive_witness() {
    let _s = base();
    let x = Term::var("x", num()).unwrap();
    let y = Term::var("y", num()).unwrap();
    let z = Term::var("z", num()).unwrap();
    let sum = op("+", &[&x, &y]);
    let proof = |l: &Term, r: &Term, facts: &[Thm]| {
        let goal = Term::eq(l, r).unwrap();
        let th = pel_prover::arith::decide(&goal, facts).unwrap();
        assert_eq!(th.concl(), &goal);
        th
    };
    for (a, b) in [(&x, &y), (&y, &x)] {
        let d = op("DIFF", &[&sum, b]);
        assert!(proof(&d, a, &[]).hyps().is_empty());
        assert!(proof(a, &d, &[]).hyps().is_empty());
    }
    let d = op("DIFF", &[&z, &y]);
    let fact = Term::eq(&z, &sum).unwrap();
    let given = Thm::assume(&fact).unwrap();
    assert!(proof(&d, &x, &[given]).hyps().contains(&fact));
    let goal = Term::eq(&d, &x).unwrap();
    for facts in [vec![], vec![Thm::assume(&Term::eq(&z, &x).unwrap()).unwrap()]] {
        assert!(pel_prover::arith::decide(&goal, &facts).is_err());
    }
    let zero = mk_numeral(0).unwrap();
    let one = mk_numeral(1).unwrap();
    let undefined = op("DIFF", &[&zero, &one]);
    assert!(pel_prover::arith::decide(&Term::eq(&undefined, &zero).unwrap(), &[]).is_err());
}

#[test]
fn undefined_cases_are_refused_by_both() {
    let _s = base();
    let (two, five) = (mk_numeral(2).unwrap(), mk_numeral(5).unwrap());
    let zero = mk_numeral(0).unwrap();
    for t in [op("DIFF", &[&two, &five]), op("DIV", &[&five, &zero]), op("MOD", &[&five, &zero])] {
        assert!(numbers(&t).is_none());
        assert!(without(|| eval(&t)).unwrap().is_none());
    }
    let big = mk_numeral(1u128 << 127).unwrap();
    assert!(numbers(&op("*", &[&big, &two])).is_none());
}

fn truth(b: bool) -> Term {
    Term::constant(if b { "T" } else { "F" }, Type::bool()).unwrap()
}

enum V {
    N(u128),
    B(bool),
}

fn tree(rng: &mut Rng, boolean: bool, depth: u32) -> (Term, V) {
    loop {
        if let Some(found) = attempt(rng, boolean, depth) {
            return found;
        }
    }
}

fn attempt(rng: &mut Rng, boolean: bool, depth: u32) -> Option<(Term, V)> {
    let leaf = depth == 0 || rng.below(4) == 0;
    if boolean {
        let pick = if leaf { 0 } else { 1 + rng.below(6) };
        return Some(match pick {
            0 => {
                let b = rng.below(2) == 0;
                (truth(b), V::B(b))
            }
            1 | 2 => {
                let name = ["<", "<=", "="][rng.below(3) as usize];
                let (a, x) = tree(rng, false, depth - 1);
                let (b, y) = tree(rng, false, depth - 1);
                let (V::N(x), V::N(y)) = (x, y) else { unreachable!() };
                let v = match name {
                    "<" => x < y,
                    "<=" => x <= y,
                    _ => x == y,
                };
                (op(name, &[&a, &b]), V::B(v))
            }
            3 | 4 => {
                let name = ["/\\", "\\/"][rng.below(2) as usize];
                let (a, x) = tree(rng, true, depth - 1);
                let (b, y) = tree(rng, true, depth - 1);
                let (V::B(x), V::B(y)) = (x, y) else { unreachable!() };
                let ty = Type::fun(Type::bool(), Type::fun(Type::bool(), Type::bool()));
                let f = Term::constant(name, ty).unwrap();
                let t = Term::app(&Term::app(&f, &a).unwrap(), &b).unwrap();
                (t, V::B(if name == "/\\" { x && y } else { x || y }))
            }
            5 => {
                let (a, x) = tree(rng, true, depth - 1);
                let V::B(x) = x else { unreachable!() };
                let f = Term::constant("~", Type::fun(Type::bool(), Type::bool())).unwrap();
                (Term::app(&f, &a).unwrap(), V::B(!x))
            }
            _ => cond(rng, true, depth)?,
        });
    }
    let pick = if leaf { 0 } else { 1 + rng.below(9) };
    let (t, v) = match pick {
        0 => {
            let v = rng.value() >> 64;
            (mk_numeral(v).unwrap(), Some(v))
        }
        9 => {
            let (t, v) = cond(rng, false, depth)?;
            let V::N(v) = v else { unreachable!() };
            (t, Some(v))
        }
        _ => {
            let name = ["+", "*", "DIV", "MOD", "DIFF", "SUC", "+", "*"][pick as usize - 1];
            let (a, x) = tree(rng, false, depth - 1);
            let (b, y) = tree(rng, false, depth - 1);
            let (V::N(x), V::N(y)) = (x, y) else { unreachable!() };
            match name {
                "SUC" => (op(name, &[&a]), x.checked_add(1)),
                "+" => (op(name, &[&a, &b]), x.checked_add(y)),
                "*" => (op(name, &[&a, &b]), x.checked_mul(y)),
                "DIV" | "MOD" => {
                    let d = op("SUC", &[&b]);
                    let y = y.checked_add(1)?;
                    (op(name, &[&a, &d]), Some(if name == "DIV" { x / y } else { x % y }))
                }
                _ => {
                    let s = op("+", &[&a, &b]);
                    (op(name, &[&s, &b]), x.checked_add(y).map(|_| x))
                }
            }
        }
    };
    Some((t, V::N(v.filter(|v| *v < 1 << 100)?)))
}

fn cond(rng: &mut Rng, boolean: bool, depth: u32) -> Option<(Term, V)> {
    let (c, x) = tree(rng, true, depth - 1);
    let (a, va) = tree(rng, boolean, depth - 1);
    let (b, vb) = tree(rng, boolean, depth - 1);
    let V::B(x) = x else { unreachable!() };
    let ty = a.ty().clone();
    let f = Term::constant("COND", Type::fun(Type::bool(), Type::fun(ty.clone(), Type::fun(ty.clone(), ty)))).unwrap();
    let t = [&c, &a, &b].iter().fold(f, |f, x| Term::app(&f, x).unwrap());
    Some((t, if x { va } else { vb }))
}

fn by_inference(s: &Script, t: &Term) -> Thm {
    if dest_numeral(t).is_some() || matches!(t.kind(), Kind::Const(n) if &**n == "T" || &**n == "F") {
        return Thm::refl(t).unwrap();
    }
    let (head, args) = pel_prover::syntax::strip_app(t);
    let Kind::Const(name) = head.kind() else { panic!("unexpected term") };
    let lazy = ["COND", "/\\", "\\/"].contains(&&**name);
    let mut th = Thm::refl(&head).unwrap();
    for (i, a) in args.iter().enumerate() {
        let inner = if lazy && i > 0 { Thm::refl(a).unwrap() } else { by_inference(s, a) };
        th = Thm::comb(&th, &inner).unwrap();
    }
    let now = rhs(&th).unwrap();
    let (_, vals) = pel_prover::syntax::strip_app(&now);
    let rule = |n: &str| s.ctx.thms.get(n).unwrap().clone();
    let is_true = |x: &Term| matches!(x.kind(), Kind::Const(n) if &**n == "T");
    let step = match &**name {
        "COND" => {
            let general = rule(if is_true(&vals[0]) { "cond_true" } else { "cond_false" });
            let typed = Thm::inst_type(&[("'a".into(), vals[1].ty().clone())], &general).unwrap();
            let step = spec(&vals[2], &spec(&vals[1], &typed).unwrap()).unwrap();
            let rest = by_inference(s, &rhs(&step).unwrap());
            Thm::trans(&step, &rest).unwrap()
        }
        "/\\" | "\\/" => {
            let key = match (&**name, is_true(&vals[0])) {
                ("/\\", true) => "compute_and_t",
                ("/\\", false) => "compute_and_f",
                (_, true) => "compute_or_t",
                _ => "compute_or_f",
            };
            let step = spec(&vals[1], &rule(key)).unwrap();
            let rest = by_inference(s, &rhs(&step).unwrap());
            Thm::trans(&step, &rest).unwrap()
        }
        "~" => rule(if is_true(&vals[0]) { "compute_not_t" } else { "compute_not_f" }),
        "=" if vals[0] == vals[1] => eqt_intro(&Thm::refl(&vals[0]).unwrap()).unwrap(),
        _ => without(|| eval(&now)).unwrap().expect("the slow path failed"),
    };
    Thm::trans(&th, &step).unwrap()
}

#[test]
fn random_terms_agree_with_inference() {
    let s = base();
    let mut rng = Rng(0x2545f4914f6cdd1d);
    for i in 0..3000 {
        let boolean = i % 2 == 0;
        let (t, v) = tree(&mut rng, boolean, 1 + (i % 5) as u32);
        let fast = numbers(&t).unwrap_or_else(|| panic!("compute failed on {}", pel_prover::syntax::show(&t)));
        let slow = by_inference(&s, &t);
        assert_eq!(fast.concl(), slow.concl(), "{}", pel_prover::syntax::show(&t));
        let want = match v {
            V::N(n) => mk_numeral(n).unwrap(),
            V::B(b) => truth(b),
        };
        assert_eq!(&rhs(&fast).unwrap(), &want);
    }
}

#[test]
fn repeated_arithmetic_needs_the_same_term_and_current_basis() {
    use pel_prover::compute::{calls, closed, register};
    let _s = base();
    pel_prover::memo::empty();
    let sum = |x| op("+", &[&mk_numeral(97).unwrap(), &mk_numeral(x).unwrap()]);
    let before = calls();
    let first = closed(&sum(14)).unwrap();
    assert_eq!(dest_numeral(&rhs(&first).unwrap()), Some(111));
    assert_eq!(closed(&sum(14)).unwrap().concl(), first.concl());
    assert_eq!(calls(), before + 1);
    assert!(without(|| closed(&sum(14))).is_none());
    assert_eq!(dest_numeral(&rhs(&closed(&sum(15)).unwrap()).unwrap()), Some(112));
    assert_eq!(calls(), before + 2);
    pel_prover::memo::empty();
    assert_eq!(closed(&sum(14)).unwrap().concl(), first.concl());
    assert_eq!(calls(), before + 3);
    register("arith_suc_0", &Thm::refl(&mk_numeral(87).unwrap()).unwrap());
    assert!(closed(&sum(14)).is_none());
}

#[test]
fn the_switch_turns_it_off() {
    let _s = base();
    let t = op("+", &[&mk_numeral(2).unwrap(), &mk_numeral(3).unwrap()]);
    assert!(numbers(&t).is_some());
    assert!(without(|| numbers(&t)).is_none());
    let th = without(|| eval(&t)).unwrap().unwrap();
    assert!(!matches!(th.step(), pel_hol::thm::Step::Compute(..)));
}

#[test]
fn linear_case_splits_agree_with_bounded_naturals_across_edits() {
    let _s = base();
    let x = Term::var("x", num()).unwrap();
    let numbers: Vec<Term> = (0..4).map(|n| mk_numeral(n).unwrap()).collect();
    let eq: Vec<Term> = numbers.iter().map(|n| Term::eq(&x, n).unwrap()).collect();
    let upper = Thm::assume(&op("<=", &[&x, &numbers[3]])).unwrap();
    for mask in (0u8..16).chain((0u8..16).rev()) {
        let mut facts = vec![upper.clone()];
        for (i, claim) in eq.iter().enumerate() {
            if mask & (1 << i) != 0 {
                facts.push(Thm::assume(&pel_prover::derive::unary("~", claim).unwrap()).unwrap());
            }
        }
        if mask % 2 == 0 {
            facts.reverse();
        }
        for (i, goal) in eq.iter().enumerate() {
            let got = pel_prover::arith::prove(goal, &facts);
            let expected = (0..4).all(|j| i == j || mask & (1 << j) != 0);
            assert_eq!(got.is_ok(), expected, "mask {mask} target {i}");
            if let Ok(th) = got {
                assert_eq!(th.concl(), goal);
                assert!(th.hyps().iter().all(|h| facts.iter().any(|f| f.concl() == h)));
            }
        }
    }
}

#[test]
fn compiled_equations_cannot_be_replaced_by_name() {
    use pel_prover::compute::{code, eval};
    use std::rc::Rc;
    let _s = base();
    let value = mk_numeral(31).unwrap();
    let first = pel_hol::thm::define("saved_a", &value).unwrap();
    let second = pel_hol::thm::define("saved_b", &value).unwrap();
    let a = Term::constant("saved_a", num()).unwrap();
    let b = Term::constant("saved_b", num()).unwrap();
    let names = ["same".to_owned()];
    let build = |goal: &Term, equation: &Thm| code(goal, &names, std::slice::from_ref(equation));
    let start = build(&a, &first).unwrap();
    assert!(Rc::ptr_eq(&start, &build(&a, &first).unwrap()));
    assert_eq!(rhs(&eval(&start, &a).unwrap()).unwrap(), value);
    assert!(build(&a, &second).is_err());
    assert!(build(&a, &Thm::assume(first.concl()).unwrap()).is_err());
    let changed = build(&b, &second).unwrap();
    assert!(!Rc::ptr_eq(&start, &changed));
    assert_eq!(rhs(&eval(&changed, &b).unwrap()).unwrap(), value);
    assert!(build(&b, &first).is_err());
    assert_eq!(rhs(&eval(&build(&a, &first).unwrap(), &a).unwrap()).unwrap(), value);
}
