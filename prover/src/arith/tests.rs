use super::*;
use crate::syntax::term;
use pel_hol::thm::{define, define_type};

fn model() -> Res<()> {
    let t = term("T")?;
    define_type("num", "test_abs", "test_rep", &Thm::refl(&t)?)?;
    let x = Term::var("x", num())?;
    define("<=", &Term::abs(&x, &Term::abs(&x, &t)?)?)?;
    Ok(())
}

#[test]
fn division_index_preserves_duplicates_across_queries_and_expires() -> Res<()> {
    model()?;
    let x = Term::var("x", num())?;
    let y = Term::var("y", num())?;
    let abs = Term::constant("test_abs", Type::fun(Type::bool(), num()))?;
    define("0", &Term::app(&abs, &term("T")?)?)?;
    define("BIT1", &Term::abs(&x, &x)?)?;
    let choose = Term::abs(&x, &Term::abs(&y, &x)?)?;
    for op in ["DIV", "MOD", "+"] {
        define(op, &choose)?;
    }
    let app = |op: &str, a: &Term, b: &Term| -> Res<Term> {
        Term::app(&Term::app(&Term::constant(op, choose.ty().clone())?, a)?, b)
    };
    let one = mk_numeral(1)?;
    let zero = mk_numeral(0)?;
    let quot = app("DIV", &x, &one)?;
    let rem = app("MOD", &x, &one)?;
    let other = app("DIV", &y, &one)?;
    let both = app("+", &quot, &other)?;
    let mut found = vec![];
    for t in [&app("DIV", &x, &zero)?, &app("MOD", &y, &x)?, &Term::abs(&y, &other)?] {
        divisions(t, &mut found);
        assert!(found.is_empty());
        if cap(4096) > 0 {
            assert!(UNDIVIDED.with_borrow(|m| m.contains_key(&std::ptr::from_ref(t.kind()))));
        }
    }
    for _ in 0..2 {
        found.clear();
        for t in [&quot, &rem, &both, &both] {
            divisions(t, &mut found);
        }
        assert_eq!(found, [(x.clone(), one.clone()), (y.clone(), one.clone())]);
        for t in [&quot, &rem, &both] {
            assert!(!UNDIVIDED.with_borrow(|m| m.contains_key(&std::ptr::from_ref(t.kind()))));
        }
    }
    let mut names = vec![];
    parts(&binary("<=", &both, &rem)?, &mut names);
    assert_eq!(names, [x.clone(), quot, y, other, x, rem]);
    forget();
    assert!(UNDIVIDED.with_borrow(|m| m.is_empty()));
    Ok(())
}

#[test]
fn bit_strings_are_bounded_and_canonical() -> Res<()> {
    model()?;
    let x = Term::var("x", num())?;
    let id = Term::abs(&x, &x)?;
    let abs = Term::constant("test_abs", Type::fun(Type::bool(), num()))?;
    define("0", &Term::app(&abs, &term("T")?)?)?;
    define("BIT0", &id)?;
    define("BIT1", &id)?;
    for n in (0u128..5000).chain([1 << 63, 1 << 64, 1 << 127, u128::MAX]) {
        let t = mk_numeral(n)?;
        assert_eq!(dest_numeral(&t), Some(n));
        assert_eq!(dest_numeral(&t), dest_numeral_slow(&t));
        assert!(NUMERALS.with_borrow(|m| m.len() <= 4096));
    }
    let invalid = call("BIT0", &mk_numeral(0)?)?;
    for t in [invalid.clone(), call("BIT1", &invalid)?, x, call("BIT0", &mk_numeral(1 << 127)?)?,
              call("BIT1", &mk_numeral(u128::MAX)?)?] {
        assert_eq!(dest_numeral(&t), None);
        assert_eq!(dest_numeral(&t), dest_numeral_slow(&t));
    }
    forget();
    assert!(NUMERALS.with_borrow(|m| m.is_empty()));
    Ok(())
}

fn row(i: usize) -> Res<Thm> {
    let x = Term::var(&format!("x{i}"), num())?;
    let y = Term::var("y", num())?;
    let bound = binary("<=", &x, &y)?;
    let different = unary("~", &Term::eq(&x, &y)?)?;
    let clause = match i % 3 {
        0 => bound,
        1 => different,
        _ => binary("/\\", &bound, &different)?,
    };
    Thm::assume(&clause)
}

fn compare(cached: &Known, fresh: &Known) {
    assert!(Key::of(&fresh.all).is(&cached.all));
    assert!(Key::of(&fresh.eqs).is(&cached.eqs));
    assert_eq!(fresh.nes.len(), cached.nes.len());
    for ((x, i, th), (y, j, other)) in fresh.nes.iter().zip(&cached.nes) {
        assert!(x == y && i == j && th.concl() == other.concl() && th.hyps() == other.hyps());
    }
}

#[test]
fn grow_shorten_and_replace_suffixes() -> Res<()> {
    model()?;
    let mut input = (0..64).map(row).collect::<Res<Vec<_>>>()?;
    for n in 0..96 {
        let len = 16 + n * 13 % 49;
        input[n * 11 % len] = row(n + 99)?;
        let active = &input[..len];
        let mut fresh = Collected::default();
        fresh.extend(active)?;
        compare(&known(active, 1, true)?, &fresh.known);
        compare(&known(active, 2, true)?, &fresh.known);
    }
    forget();
    FACTS.with(|cache| assert!(cache.borrow().rows.is_empty()));
    Ok(())
}

#[test]
fn hypotheses_belong_to_the_key() -> Res<()> {
    model()?;
    let mut input = (0..24).map(row).collect::<Res<Vec<_>>>()?;
    let original = known(&input, 1, true)?;
    let prior = Key::of(&input);
    let extra = Thm::assume(&Term::var("hidden", Type::bool())?)?;
    input[6] = conjunct1(&conj(&input[6], &extra)?)?;
    assert!(!prior.is(&input));
    let other = known(&input, 1, true)?;
    assert!(!Key::of(&original.all).is(&other.all));
    assert!(other.all.iter().any(|th| th.hyps().contains(extra.concl())));
    let mut fresh = Collected::default();
    fresh.extend(&input)?;
    compare(&other, &fresh.known);
    assert!(known(&input, 0, false)?.nes.is_empty());
    Ok(())
}

#[test]
fn memo_rechecks_inputs_after_a_hash_collision() -> Res<()> {
    model()?;
    let a = row(0)?;
    let b = row(1)?;
    let mut memo = Memo::default();
    memo.put(33, std::slice::from_ref(&a), (), 1, 16);
    assert_eq!(memo.get(33, std::slice::from_ref(&b), &()), None);
    memo.put(33, std::slice::from_ref(&b), (), 2, 16);
    assert_eq!(memo.get(33, &[a], &()), Some(1));
    assert_eq!(memo.get(33, &[b], &()), Some(2));
    Ok(())
}

#[test]
fn refutation_does_not_discard_a_requested_model() -> Res<()> {
    for second in [false, true] {
        forget();
        for model in [!second, second, !second] {
            match query(&[], model)? {
                Ok(_) => panic!("empty assumptions must remain consistent"),
                Err(Model::Point(point)) => assert!(model && point.is_empty()),
                Err(Model::Natural) => assert!(!model),
                Err(Model::Other) => panic!(),
            }
        }
        assert!(rational(&[])?.is_err_and(|p| p.is_empty()));
        assert!(refute(&[]).is_err());
    }
    Ok(())
}

#[test]
fn equivalent_derivations_match_and_order_matters() -> Res<()> {
    model()?;
    let a = row(0)?;
    let b = row(1)?;
    let facts = [a.clone(), b.clone(), a.clone()];
    let key = Key::of(&facts);
    assert!(key.is(&facts));
    let also = conjunct1(&conj(&a, &a)?)?;
    assert!(key.is(&[also, row(1)?, row(0)?]));
    assert!(!key.is(&facts[..2]));
    assert!(!key.is(&[b.clone(), a.clone(), a.clone()]));
    let x = conjunct1(&conj(&a, &b)?)?;
    assert!(!key.is(&[x, b, a]));
    Ok(())
}

#[test]
fn memo_key_releases_the_derivation() -> Res<()> {
    model()?;
    let start = row(0)?;
    let equality = Thm::deduct(&start, &start)?;
    let expected = pel_hol::node_bytes();
    let key = {
        let mut proof = start.clone();
        for _ in 0..512 {
            proof = Thm::eq_mp(&equality, &proof)?;
        }
        assert!(pel_hol::node_bytes() > expected);
        Key::of(&[proof])
    };
    assert_eq!(pel_hol::node_bytes(), expected);
    assert!(key.is(&[start]));
    Ok(())
}

#[test]
fn reuse_requires_every_open_hypothesis_and_the_same_procedure() -> Res<()> {
    model()?;
    let a = row(0)?;
    let b = row(1)?;
    let c = row(2)?;
    let both = conj(&a, &b)?;
    let facts = [a.clone(), b.clone()];
    let mut entries = Supported::default();
    entries.keep(&both, 2, &facts);
    let more = [c.clone(), b.clone(), a.clone()];
    assert!(entries.find(both.concl(), 2, &more).is_some());
    assert!(entries.find(both.concl(), 1, &more).is_none());
    assert!(entries.find(both.concl(), 2, &more[..2]).is_none());
    assert!(entries.find(c.concl(), 2, &facts).is_none());
    let indirect = conjunct1(&conj(&a, &c)?)?;
    let different = [indirect, b];
    assert!(entries.find(both.concl(), 2, &different).is_none());
    entries.keep(&both, 1, &different);
    assert!(entries.find(both.concl(), 1, &facts).is_none());
    SUPPORTED.with(|bank| bank.replace(entries));
    register("arith_test", &a);
    assert!(SUPPORTED.with_borrow(|bank| bank.proofs.is_empty()));
    SUPPORTED.with_borrow_mut(|bank| bank.keep(&both, 2, &facts));
    forget();
    assert!(SUPPORTED.with_borrow(|bank| bank.proofs.is_empty()));
    Ok(())
}

#[test]
fn rational_separation_requires_a_full_unit() -> Res<()> {
    use crate::simplex::Rat;
    model()?;
    let x = Term::var("x", num())?;
    let lhs = (vec![(x.clone(), 1)], 0);
    let rhs = (vec![], 1);
    for (n, expected) in [(0, true), (1, false), (2, false), (3, false), (4, true)] {
        let point = vec![(x.clone(), Rat::new(n, 2).unwrap())];
        assert_eq!(separated((&lhs, &rhs), &point), Some(expected));
        assert_eq!(separated((&rhs, &lhs), &point), Some(expected));
    }
    let big = (vec![(x.clone(), i128::MAX)], 0);
    assert_eq!(separated((&big, &rhs), &vec![(x, Rat::int(2))]), None);
    Ok(())
}

#[test]
fn examples_follow_all_hypotheses_and_expire() -> Res<()> {
    model()?;
    let a = row(1)?;
    let b = row(2)?;
    let both = conjunct1(&conj(&a, &b)?)?;
    let first = std::slice::from_ref(&a);
    if cap(8) > 0 {
        for _ in 0..32 {
            remember(first, Vec::new());
        }
        EXAMPLES.with_borrow(|bank| {
            assert!(bank.len() <= 16);
            assert!(bank[0].0.is(first));
            assert!(!bank[0].0.is(&[both]));
            assert!(!bank[0].0.is(&[b]));
        });
    }
    forget();
    assert!(EXAMPLES.with_borrow(Vec::is_empty));
    Ok(())
}

#[test]
fn arithmetic_hints_separate_the_goal_and_current_ordered_constraints() -> Res<()> {
    model()?;
    let facts: Vec<_> = (0..96).map(row).collect::<Res<_>>()?;
    let goal = facts[0].concl().clone();
    let mut cache = crate::fragments::Fragments::default();
    assert!(arithmetic_key(&goal, &facts).is_none());
    crate::request::begin(std::collections::HashMap::from([("PEL_LABEL_CERT".into(), Some("unused".into()))]));
    assert!(cache.scoped(|| {
        crate::cert::enter(None);
        crate::cert::driver(true);
        crate::cert::enter(None);
        let k = arithmetic_key(&goal, &facts).unwrap();
        assert_ne!(arithmetic_key(facts[3].concl(), &facts), Some(k));
        let mut other = facts.clone();
        other.swap(21, 22);
        assert_ne!(arithmetic_key(&goal, &other), Some(k));
        for i in 0..3 {
            let mut other = facts.clone();
            other[54 + i] = row(i + 99).unwrap();
            assert_ne!(arithmetic_key(&goal, &other), Some(k));
        }
        other[54] = Thm::refl(&goal).unwrap();
        assert!(arithmetic_key(&goal, &other).is_none());
        assert_ne!(arithmetic_key(&goal, &facts[..95]), Some(k));
        assert_eq!(arithmetic_key(&goal, &facts), Some(k));
        crate::cert::leave();
        crate::cert::driver(false);
        crate::cert::leave();
        true
    }));
    crate::request::finish();
    Ok(())
}

fn assignment(x: &Term, y: &Term, a: i128, b: i128, scale: i128) -> Lp {
    let mut lp = Lp::default();
    let i = lp.lin.index(x);
    let j = lp.lin.index(y);
    assert!(matches!(lp.lp.extend(vec![(vec![(i, scale)], -a), (vec![(j, 1)], -b)]), Answer::Open));
    lp
}

#[test]
fn natural_points_match_all_bounds_and_disequalities() -> Res<()> {
    model()?;
    let x = Term::var("x", num())?;
    let y = Term::var("y", num())?;
    let lower = Thm::assume(&binary("<=", &x, &y)?)?;
    let ne = Thm::assume(&unary("~", &Term::eq(&x, &y)?)?)?;
    let k = known(&[lower, ne], 1, true)?;
    for a in 0..8 {
        for b in 0..8 {
            let point = assignment(&x, &y, a, b, 1);
            assert_eq!(natural_assignment(&k.all, &point).and_then(|p| consistent(&k, p)).is_some(), a < b);
        }
    }
    assert!(natural_assignment(&k.all, &assignment(&x, &y, 1, 2, 2)).is_none());
    Ok(())
}

#[test]
fn integer_evaluation_stops_on_depth_and_overflow() -> Res<()> {
    model()?;
    let x = Term::var("x", num())?;
    let y = Term::var("y", num())?;
    let arg = Term::abs(&x, &Term::abs(&y, &x)?)?;
    define("+", &arg)?;
    define("*", &arg)?;
    define("SUC", &Term::abs(&x, &x)?)?;
    let sum = op("+", &x, &y)?;
    let product = op("*", &sum, &y)?;
    let next = Term::app(&Term::constant("SUC", Type::fun(num(), num()))?, &x)?;
    let mut small = FxMap::default();
    small.insert(x.clone(), 8);
    small.insert(y.clone(), 3);
    assert_eq!(index_value(&mut small, &product, 1), None);
    assert_eq!(index_value(&mut small, &sum, 2), Some(11));
    assert_eq!(index_value(&mut small, &product, 3), Some(33));
    assert_eq!(index_value(&mut small, &next, 2), Some(9));
    let mut big = FxMap::default();
    big.insert(x.clone(), i128::MAX);
    big.insert(y.clone(), 2);
    assert_eq!(index_value(&mut big, &sum, 128), None);
    assert_eq!(index_value(&mut big, &op("*", &x, &y)?, 128), None);
    assert_eq!(index_value(&mut big, &next, 128), None);
    define("0", &Term::app(&Term::constant("test_abs", Type::fun(Type::bool(), num()))?, &term("T")?)?)?;
    for digit in ["BIT0", "BIT1"] {
        define(digit, &Term::abs(&x, &x)?)?;
    }
    let invalid = call("BIT0", &mk_numeral(0)?)?;
    assert_eq!(index_value(&mut small, &invalid, 128), None);
    let huge = mk_numeral(u128::MAX)?;
    assert_eq!(index_value(&mut small, &huge, 128), None);
    assert_eq!(index_value(&mut small, &call("BIT1", &huge)?, 128), None);
    Ok(())
}

#[test]
fn witnesses_follow_the_active_hypotheses() -> Res<()> {
    model()?;
    let x = Term::var("x", num())?;
    let y = Term::var("y", num())?;
    let lower = Thm::assume(&binary("<=", &x, &y)?)?;
    let mut lp = assignment(&x, &y, 1, 2, 1);
    lp.inputs.push(lower.clone());
    let f = Term::var("f", Type::fun(num(), num()))?;
    let reads: Vec<_> = (0..8).map(|i| (f.clone(), if i % 2 == 0 { x.clone() } else { y.clone() })).collect();
    prefix_put(7, lp);
    let facts = std::slice::from_ref(&lower);
    assert_eq!(separate(facts, &reads), vec![vec![1, 2, 1, 2, 1, 2, 1, 2]]);
    let guard = Thm::assume(&Term::var("hidden", Type::bool())?)?;
    let with_guard = conjunct1(&conj(&lower, &guard)?)?;
    assert!(separate(&[with_guard], &reads).is_empty());
    assert!(separate(&[Thm::assume(&binary("<=", &y, &x)?)?], &reads).is_empty());
    forget();
    assert!(separate(facts, &reads).is_empty());
    Ok(())
}

#[test]
fn prefix_assignments_recheck_the_bound_count_and_each_new_disequality() -> Res<()> {
    model()?;
    let x = Term::var("x", num())?;
    let y = Term::var("y", num())?;
    let lower = Thm::assume(&binary("<=", &x, &y)?)?;
    let upper = Thm::assume(&binary("<=", &y, &x)?)?;
    let mut lp = assignment(&x, &y, 1, 2, 1);
    lp.inputs.extend([lower.clone(), upper]);
    let prefix = Prefix::new(lp);
    let value = prefix.evaluate(1).unwrap();
    assert_eq!(prefix.evaluate(1), Some(value.clone()));
    assert!(prefix.evaluate(2).is_none());
    assert!(prefix.evaluate(2).is_none());
    assert_eq!(prefix.evaluate(1), Some(value));
    assert!(prefix.evaluate(3).is_none());
    let mut same = assignment(&x, &y, 2, 2, 1);
    same.inputs.push(lower.clone());
    prefix_put(3, same);
    let ne = Thm::assume(&unary("~", &Term::eq(&x, &y)?)?)?;
    let possible = known(std::slice::from_ref(&lower), 1, true)?;
    let impossible = known(&[lower, ne], 1, true)?;
    assert_eq!(local_points(&possible).count(), 1);
    assert_eq!(local_points(&impossible).count(), 0);
    assert_eq!(local_points(&possible).count(), 1);
    forget();
    Ok(())
}
