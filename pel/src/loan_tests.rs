use super::*;
use crate::syntax::{parse, reset_shared};

fn check(items: &[Item]) -> Res<()> {
    crate::elab::check("borrow", &crate::spectype::normalize(&[], items)?)
}

#[test]
fn declared_source_controls_binding_and_edits() -> Res<()> {
    reset_shared();
    let source = "fn pick(a: &'a [u8], b: &'b [u8]) -> (r: &'a [u8]) ensures r.len() == a.len(), r.offset() == 0 { return &a[0..a.len()]; }";
    let use_it =
        "pub fn main(a: &[u8], b: &[u8]) -> (n: usize) { let r = pick(a, b); return r.len(); }";
    let changed = source
        .replace("r: &'a", "r: &'b")
        .replace("a.len()", "b.len()")
        .replace("return &a", "return &b");
    let first = parse(source)?;
    note(&first)?;
    let caller = parse(use_it)?;
    check(&[first, caller.clone()].concat())?;
    let second = parse(&changed)?;
    assert!(note(&second).is_err());
    reset_shared();
    note(&second)?;
    let stale = [second.clone(), caller].concat();
    assert!(check(&stale)
        .unwrap_err()
        .contains("declared input and permission"));
    check(&[second, parse(use_it)?].concat())?;
    reset_shared();
    Ok(())
}

#[test]
fn generic_origin_survives_specialization() -> Res<()> {
    reset_shared();
    let text = include_str!("../../examples/slicefns/fit.pel");
    templates(text)?;
    for ty in ["fit__pel_u8_u64", "fit__pel_u64_u8"] {
        let expected = declared(ty).unwrap();
        assert_eq!(expected.index, 1);
        assert!(!expected.write);
        let Item::Fn(f) = crate::syntax::parse_as(text, ty)?.remove(0) else {
            panic!()
        };
        assert!(origin(&f) == Some(expected));
    }
    reset_shared();
    assert!(declared("fit__pel_u8_u64").is_none());
    Ok(())
}

#[test]
fn no_forged_slot_or_unrelated_storage() {
    reset_shared();
    for s in [
        "fn f(pel__loan_0_ref: &mut [u64]) {}",
        "fn f(x: &[u8]) -> (v: &[u8]) { let mut tmp: [u8; 3]; return &tmp[0..2]; }",
        "fn f(x: &[u8]) -> (v: &mut [u8]) { return &mut x[0..2]; }",
        "fn f(x: &[u8]) -> (v: &[u64]) { return &x[0..2]; }",
        "fn f(x: &[u8], y: &[u8]) -> (v: &[u8]) { return &x[0..2]; }",
        "fn f(x: &'a [u8], y: &'a [u8]) -> (v: &'a [u8]) { return &x[0..2]; }",
        "fn f(x: &'a [u8], y: &'b [u8]) -> (v: &'a [u8]) { return &y[0..2]; }",
        "fn f(x: &[u8]) -> (v: &[u8]) requires v.offset() == 0 { return &x[0..2]; }",
        "fn f(x: &[u8]) -> (v: &[u8]) ensures v == 0 { return &x[0..2]; }",
        "fn f(x: &[u8]) -> (v: &[u8]) { if 0 < x.len() { return &x[0..1]; } }",
        "fn f(x: &[u8]) -> (v: &[u8]) { return; }",
        "fn f(x: &[u8]) -> (v: &[u8]) { return 0; }",
        "fn f(x: &[u8]) -> (v: &[u8]) { let x = &x[1..2]; return &x[0..1]; }",
    ] {
        assert!(parse(s).is_err(), "accepted {s}");
    }
}

#[test]
fn enforce_mutability_of_returned_slice() -> Res<()> {
    reset_shared();
    let read = "fn tail(x: &mut [u64]) -> (v: &[u64]) { return &x[1..x.len()]; }";
    let caller = "pub fn main(x: &mut [u64]) { let part = tail(x); part[0] = 0; }";
    let rejected = parse(&format!("{read} {caller}")).unwrap_err();
    assert!(rejected.contains("read-only borrow"), "{rejected}");
    let write = read
        .replace("v: &[", "v: &mut [")
        .replace("return &x", "return &mut x");
    check(&parse(&format!("{write} {caller}"))?)
}

#[test]
fn fallible_range_hides_two_words_and_binds_only_on_success() -> Res<()> {
    reset_shared();
    let take = include_str!("../../examples/slicefns/take.pel");
    templates(take)?;
    let expected = declared("take__pel_u64").unwrap();
    assert!(expected.fallible && !expected.write && expected.index == 0);
    let Item::Fn(f) = crate::syntax::parse_as(take, "take__pel_u64")?.remove(0) else {
        panic!()
    };
    assert!(origin(&f) == Some(expected));
    let hidden = f.params.iter().rev().take(2).map(|p| p.0.as_str()).collect::<Vec<_>>();
    assert_eq!(hidden, ["pel__loan_0_tryref", own::VALUE_STATUS]);
    reset_shared();
    let slot = "fn slot(s: &'a mut [u64], at: usize) -> (part: Result<&'a mut [u64], usize>) ensures part.is_ok() == (at < s.len()), part.is_ok() ==> part.offset() == at && part.len() == 1 { if at >= s.len() { return Err(1); } return Ok(&mut s[at..at + 1]); }";
    let good = "pub fn main(s: &mut [u64], at: usize) -> (r: usize) { match slot(s, at) { Ok(p) => { p[0] = 1; return 0; } Err(e) => { return e; } } }";
    check(&parse(&format!("{slot} {good}"))?)?;
    for (old, new) in [
        ("match slot(s, at) { Ok(p) => { p[0] = 1; return 0; } Err(e) => { return e; } }", "let p = slot(s, at); return 0;"),
        ("Err(e) => { return e; }", "Err(e) => { p[0] = 2; return e; }"),
        ("match slot(s, at)", "match slot(&mut s[0..1], at)"),
    ] {
        let bad = good.replace(old, new);
        assert_ne!(bad, good);
        assert!(parse(&format!("{slot} {bad}")).and_then(|items| check(&items)).is_err(), "accepted {bad}");
    }
    for (old, new) in [
        ("return Ok(&mut s[at..at + 1]);", "return &mut s[at..at + 1];"),
        ("return Ok(&mut s[at..at + 1]);", "return Ok(at);"),
        ("return Ok(&mut s[at..at + 1]);", "return Ok(&s[at..at + 1]);"),
        ("s: &'a mut [u64]", "s: &'a [u64]"),
        ("part.is_ok() == (at < s.len())", "part == 0"),
        ("part: Result<&'a mut [u64], usize>", "part: Result<&'a mut [u64], u8>"),
        ("{ return Err(1); }", "{ return; }"),
        ("fn slot(s", "fn slot(pel__loan_0_trymut: &mut [u64], s"),
    ] {
        let bad = slot.replace(old, new);
        assert_ne!(bad, slot);
        assert!(parse(&bad).is_err(), "accepted {bad}");
    }
    reset_shared();
    Ok(())
}
