use pel::{elab, prove, syntax};
use pel_kernel::check::Proof;
use pel_kernel::expand::expand;
use pel_kernel::interface::{compat_goals, hash, interface};
use pel_kernel::core::{Body, Hash, Module};
use pel_kernel::logic::Formula;
use pel_kernel::package::{
    encode_compat, ledger, modules, verify_compat, verify_link, Package, FORMAT,
};
use pel_kernel::semantics::obligations;
use pel_kernel::sha256::hex_digest;

const CONTENT: &str = include_str!("../../examples/content_length.pel");

fn build(src: &str) -> Package {
    build_with("main", src, &[]).unwrap()
}

fn build_with(name: &str, src: &str, deps: &[&Package]) -> Result<Package, String> {
    let deps: Vec<_> = deps.iter().map(|p| &p.module).collect();
    let module = elab::elaborate(name, &syntax::parse(src)?, &deps)?;
    Ok(seal(module))
}

fn seal(module: Module) -> Package {
    let (specs, goals) = obligations(&module).unwrap();
    let prove = |g| prove::prove(g, &specs).unwrap_or_else(|_| panic!("{}", g.name));
    let proofs = goals.iter().map(prove).collect();
    let package = Package { format: FORMAT.into(), module, proofs };
    let package = Package::decode(&package.encode()).unwrap();
    package.verify().unwrap();
    package
}

fn compat(old: &str, new: &str) -> Result<(), String> {
    compat_sets(&[build(old)], &[build(new)])
}

fn compat_sets(old: &[Package], new: &[Package]) -> Result<(), String> {
    let (specs, goals) = compat_goals(&modules(old), &modules(new))?;
    let mut proofs = vec![];
    for g in &goals {
        proofs.push(prove::prove(g, &specs).map_err(|_| g.name.clone())?);
    }
    verify_compat(old, new, &encode_compat(&proofs)).map(|_| ())
}

fn id(src: &str) -> String {
    hash(&build(src).module).unwrap()
}

#[test]
fn sha256_matches_known_vectors() {
    let cases = [
        ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (
            "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
    ];
    for (text, want) in cases {
        assert_eq!(hex_digest(text.as_bytes()), want);
    }
}

#[test]
fn weakened_contracts_that_still_verify_change_the_hash() {
    let want = id(CONTENT);
    for (from, to) in [
        ("Invalid => !all_digits(s),", "Invalid => true,"),
        ("&& v == value(s, s.len()),", ","),
        ("> 18446744073709551615,\n", "> 1844674407370955161,\n"),
    ] {
        assert!(CONTENT.contains(from), "{from}");
        assert_ne!(id(&CONTENT.replacen(from, to, 1)), want, "{from}");
    }
    let private = CONTENT.replacen("        0 <= k,\n        k <= n,", "        k <= n,\n        0 <= k,", 1);
    assert_ne!(private, CONTENT);
    assert_eq!(id(&private), want);
}

#[test]
fn changed_constants_never_keep_the_hash_of_a_different_interface() {
    let good = build(CONTENT);
    let text = good.encode();
    let (want, shown) = (hash(&good.module).unwrap(), interface(&good.module).unwrap());
    let mut rejected = 0;
    for (at, _) in text.match_indices("(n ") {
        let end = at + text[at..].find(')').unwrap();
        let Ok(n) = text[at + 3..end].parse::<i128>() else { continue };
        let bad = format!("{}(n {}{}", &text[..at], n + 1, &text[end..]);
        let bad = Package::decode(&bad).unwrap();
        if bad.verify().is_err() {
            rejected += 1;
        } else {
            let same = interface(&bad.module).unwrap() == shown;
            assert_eq!(hash(&bad.module).unwrap() == want, same);
        }
    }
    assert!(rejected > 20, "{rejected}");
}

#[test]
fn hash_ignores_bodies_and_private_code() {
    let a = id("pub fn f(x: u8) -> (r: u8) ensures r == x { return x; }");
    let b = id("fn helper() { return; } spec fn unused(n: nat) -> nat { n }
        pub fn f(x: u8) -> (r: u8) ensures r == x { let y = x; return y; }");
    assert_eq!(a, b);
}

#[test]
fn hash_covers_trust_lifetimes_and_spec_definitions() {
    let body = "pub fn f(x: u8) -> (r: u8) ensures r == x { return x; }";
    let trusted = "pub trust fn f(x: u8) -> (r: u8) ensures r == x;";
    assert_ne!(id(body), id(trusted));
    let hidden = format!("trust proof fn magic() ensures false; {body}");
    assert_ne!(id(body), id(&hidden));
    assert!(interface(&build(&hidden).module).unwrap().contains("trust proof fn magic"));
    let one = "pub fn f<'a>(x: &'a [u8], y: &'a [u8]) -> (r: &'a [u8]) { return x; }";
    let two = "pub fn f<'a, 'b>(x: &'a [u8], y: &'b [u8]) -> (r: &'a [u8]) { return x; }";
    assert_ne!(id(one), id(two));
    let spec = |k| format!("spec fn g(n: nat) -> nat {{ n + {k} }}
        pub proof fn p(n: nat) requires g(n) > 0 {{ }}");
    assert_ne!(id(&spec(1)), id(&spec(2)));
}

#[test]
fn misleading_names_are_rejected() {
    let mut p = build("pub fn f(x: u8, y: u8) -> (r: u8) ensures r == x { return x; }");
    p.module.funcs[0].slots[1].0 = "x".into();
    assert!(hash(&p.module).unwrap_err().contains("used twice"));
    p.module.funcs[0].slots[1].0 = "true".into();
    assert!(hash(&p.module).unwrap_err().contains("reserved"));
}

#[test]
fn contracts_may_only_get_stronger() {
    let f = |pre, post| format!("pub fn f(x: u8) -> (r: u8) requires {pre} ensures {post} {{ return x; }}");
    let base = f("x < 100", "r <= x");
    compat(&base, &base).unwrap();
    compat(&base, &f("x < 200", "r == x")).unwrap();
    let e = compat(&base, &f("x < 50", "r <= x")).unwrap_err();
    assert!(e.contains("new requires 1"), "{e}");
    let e = compat(&f("x < 100", "r == x"), &base).unwrap_err();
    assert!(e.contains("old ensures 1"), "{e}");
    compat(&f("x < 100", "r < 100"), &f("x < 200", "r == x")).unwrap();
}

#[test]
fn mutable_slices_are_compared_before_and_after() {
    let f = |post| format!("pub fn f(x: &mut [u8]) requires x.len() > 1 ensures {post} {{ x[0] = 7; }}");
    let strong = f("x[0] == 7, forall j in 1..x.len(): x[j] == old(x)[j]");
    compat(&f("x[0] > 5"), &strong).unwrap();
    compat(&f("x[1] == old(x)[1]"), &strong).unwrap();
    assert!(compat(&strong, &f("x[0] == 7")).unwrap_err().contains("old ensures 2"));
    assert!(compat(&f("x[1] == old(x)[1]"), &f("x[0] == 7")).is_err());
}

#[test]
fn signature_changes_are_rejected() {
    let base = "pub fn f(x: u8) -> (r: u8) { return x; }";
    for (new, want) in [
        ("fn f(x: u8) -> (r: u8) { return x; }", "removed"),
        ("pub fn g(x: u8) -> (r: u8) { return x; }", "removed"),
        ("pub fn f(x: u16) -> (r: u8) { return 0; }", "signature"),
        ("pub fn f(x: u8, y: u8) -> (r: u8) { return x; }", "signature"),
    ] {
        assert!(compat(base, new).unwrap_err().contains(want), "{new}");
    }
    compat(base, &format!("pub fn extra() {{ return; }} {base}")).unwrap();
    let wide = CONTENT.replacen("    Overflow,\n}", "    Overflow,\n    Extra,\n}", 1).replacen(
        "        Overflow => all",
        "        Extra => false,\n        Overflow => all",
        1,
    );
    assert!(compat(CONTENT, &wide).unwrap_err().contains("signature"));
}

#[test]
fn results_may_not_borrow_more() {
    let narrow = "pub fn f<'a, 'b>(x: &'a [u8], y: &'b [u8]) -> (r: &'a [u8]) { return x; }";
    let wide = "pub fn f<'a>(x: &'a [u8], y: &'a [u8]) -> (r: &'a [u8]) { return x; }";
    compat(wide, narrow).unwrap();
    assert!(compat(narrow, wide).unwrap_err().contains("borrows from more"));
}

#[test]
fn trust_may_shrink_but_not_grow() {
    let body = "pub fn f() -> (r: u8) ensures r > 0 { return 1; }";
    let trusted = "pub trust fn f() -> (r: u8) ensures r > 0;";
    compat(trusted, trusted).unwrap();
    compat(trusted, body).unwrap();
    assert!(compat(body, trusted).unwrap_err().contains("trusted assumption"));
    let lemma = |post| format!("trust proof fn m(n: nat) ensures {post}; {body}");
    compat(&lemma("n * n >= 0"), &lemma("n * n >= 0")).unwrap();
    assert!(compat(&lemma("n * n >= 0"), &lemma("false")).unwrap_err().contains("trusted"));
}

#[test]
fn spec_functions_match_by_definition() {
    let renamed = CONTENT.replace("value(", "number(").replace("value_grows", "grows");
    let shifted = format!("spec fn first(n: nat) -> nat {{ n }}\n{renamed}");
    compat(CONTENT, &shifted).unwrap();
    let src = |body| format!("spec fn g(n: nat) -> nat {{ {body} }}
        pub proof fn p(n: nat) requires n == g(5) ensures n == g(5) {{ }}");
    compat(&src("n + 1"), &src("1 + n")).unwrap();
    assert!(compat(&src("n + 1"), &src("n + 2")).is_err());
}

#[test]
fn compatibility_proofs_are_bound_to_both_packages() {
    let f = |post| build(&format!("pub fn f(x: u8) -> (r: u8) ensures {post} {{ return x; }}"));
    let (old, new) = ([f("r <= x")], [f("r == x")]);
    let (specs, goals) = compat_goals(&modules(&old), &modules(&new)).unwrap();
    let proofs: Vec<Proof> = goals.iter().map(|g| prove::prove(g, &specs).unwrap()).collect();
    let text = encode_compat(&proofs);
    verify_compat(&old, &new, &text).unwrap();
    assert!(verify_compat(&new, &old, &text).is_err());
    assert!(verify_compat(&old, &new, &encode_compat(&vec![])).is_err());
    let unproved = [Package { proofs: vec![], ..build("pub fn f(x: u8) -> (r: u8) ensures r == x {
        let y = x + 0; return y; }") }];
    assert!(verify_compat(&old, &unproved, &text).unwrap_err().contains("new package"));
}

const LOW: &str = "pub fn one() -> (r: u8) ensures r == 1 { return 1; }";

fn pin(p: &Package) -> String {
    format!("import {} \"{}\";", p.module.name, hash(&p.module).unwrap())
}

fn mid(low: &Package) -> Package {
    let src = format!("{} pub fn two() -> (r: u8) ensures r == 2
        {{ let x = low::one(); return x + 1; }}", pin(low));
    build_with("mid", &src, &[low]).unwrap()
}

#[test]
fn links_need_dependencies_first_and_nothing_extra() {
    let low = build_with("low", LOW, &[]).unwrap();
    let mid = mid(&low);
    verify_link(&[low.clone(), mid.clone()]).unwrap();
    let check = |list: &[&Package]| {
        verify_link(&list.iter().map(|p| (*p).clone()).collect::<Vec<_>>()).unwrap_err()
    };
    assert!(check(&[&mid, &low]).contains("listed before"));
    assert!(check(&[&mid]).contains("listed before"));
    assert!(check(&[&low, &low, &mid]).contains("twice"));
    assert!(check(&[&low, &build(LOW)]).contains("not imported"));
    assert!(check(&[]).contains("no packages"));
    assert!(ledger(&[&mid.module]).iter().any(|l| l.contains("unchecked import low")));
    assert!(!ledger(&[&low.module, &mid.module]).iter().any(|l| l.contains("unchecked")));
}

#[test]
fn mutual_imports_cannot_be_linked() {
    let fake = |name: &str, other: &str| {
        let mut m = build_with("x", "pub proof fn f() ensures true { }", &[]).unwrap().module;
        let mut call = m.funcs[0].clone();
        m.name = name.into();
        m.imports = vec![(other.into(), Hash("0".repeat(64)))];
        call.name = format!("{other}.f");
        call.public = false;
        call.ensures = vec![Formula::False];
        call.body = Body::Import(0);
        m.funcs.insert(0, call);
        m.funcs[1].ensures = vec![Formula::False];
        let lemma = pel_kernel::core::StmtKind::Lemma(0, vec![]);
        m.funcs[1].body = Body::Code(vec![pel_kernel::core::Stmt { line: 1, kind: lemma }]);
        seal(m)
    };
    let (a, b) = (fake("a", "b"), fake("b", "a"));
    a.verify().unwrap();
    b.verify().unwrap();
    assert!(verify_link(&[a.clone(), b.clone()]).unwrap_err().contains("listed before"));
    assert!(verify_link(&[b, a]).unwrap_err().contains("listed before"));
}

#[test]
fn forged_import_contracts_are_rejected() {
    let low = build_with("low", LOW, &[]).unwrap();
    let good = mid(&low).module;
    let link = |m: Module| verify_link(&[low.clone(), seal(m)]).unwrap_err();
    let mut m = good.clone();
    m.funcs[0].ensures = vec![Formula::False];
    assert!(link(m).contains("does not match"));
    let mut m = good.clone();
    m.funcs[0].name = "low.other".into();
    assert!(link(m).contains("does not match"));
    let mut m = good.clone();
    m.funcs[0].public = true;
    let goals = obligations(&m).unwrap().1.len();
    let p = Package { format: FORMAT.into(), module: m, proofs: vec![Proof::Absurd(0); goals] };
    assert!(p.verify().unwrap_err().contains("bad import"));
    let mut m = good.clone();
    m.imports[0].1 = Hash("0".repeat(64));
    assert!(link(m).contains("expected"));
}

#[test]
fn private_functions_cannot_be_imported() {
    let low = build_with("low", &LOW.replace("pub ", ""), &[]).unwrap();
    let src = format!("{} pub fn f() -> (r: u8) {{ let x = low::one(); return x; }}", pin(&low));
    assert!(build_with("mid", &src, &[&low]).unwrap_err().contains("unknown function"));
}

#[test]
fn implementations_can_change_without_rebuilding_callers() {
    let low = build_with("low", LOW, &[]).unwrap();
    let mid = mid(&low);
    let faster = LOW.replace("return 1;", "let x: u8 = 3; return x / 2;");
    let faster = build_with("low", &faster, &[]).unwrap();
    assert_ne!(low, faster);
    verify_link(&[faster, mid]).unwrap();
}

#[test]
fn deep_trust_reaches_the_root_hash_and_ledger() {
    let low = build_with("low", LOW, &[]).unwrap();
    let hidden = format!("trust proof fn magic() ensures false; {LOW}");
    let bad = build_with("low", &hidden, &[]).unwrap();
    let top = |low: &Package| {
        let mid = mid(low);
        let src = format!("{} pub fn top() -> (r: u8) ensures r == 2
            {{ let x = mid::two(); return x; }}", pin(&mid));
        let top = build_with("top", &src, &[&mid]).unwrap();
        [low.clone(), mid, top]
    };
    let (a, b) = (top(&low), top(&bad));
    verify_link(&a).unwrap();
    verify_link(&b).unwrap();
    assert_ne!(hash(&a[2].module), hash(&b[2].module));
    let line = "low: trust proof fn magic".to_string();
    assert!(ledger(&modules(&b)).contains(&line) && !ledger(&modules(&a)).contains(&line));
    let swapped = [b[0].clone(), a[1].clone(), a[2].clone()];
    assert!(verify_link(&swapped).unwrap_err().contains("expected"));
    assert!(compat_sets(&a, &b).unwrap_err().contains("low.magic"));
    compat_sets(&b, &a).unwrap();
}

#[test]
fn version_conflicts_are_rejected() {
    let v1 = build_with("low", LOW, &[]).unwrap();
    let v2 = build_with("low", &format!("{LOW} pub fn extra() {{ return; }}"), &[]).unwrap();
    let mid = mid(&v1);
    let src = format!("{} {} pub fn top() -> (r: u8) {{ let x = mid::two(); return x; }}",
        pin(&v2), pin(&mid));
    let top = build_with("top", &src, &[&v2, &mid]).unwrap();
    for low in [v1, v2] {
        assert!(verify_link(&[low, mid.clone(), top.clone()]).unwrap_err().contains("expected"));
    }
}

#[test]
fn shared_specs_unify_across_a_diamond() {
    let low = build_with("low", "spec fn pad(n: nat) -> nat { n }
        spec fn twice(n: nat) -> nat { pad(n) + pad(n) }
        spec fn big(n: nat) -> bool { twice(n) > 10 }
        pub fn f(x: u8) -> (r: bool) ensures r <==> big(x) { return x > 5; }", &[]).unwrap();
    let mid = build_with("mid", &format!("{} spec fn own(n: nat) -> nat {{ n + 1 }}
        spec fn huge(n: nat) -> bool {{ low::big(n) && own(n) > 100 }}
        pub fn g(x: u8) -> (r: bool) ensures r ==> huge(x) && low::big(x)
            {{ let a = low::f(x); return a && x > 99; }}", pin(&low)), &[&low]).unwrap();
    for order in [[&low, &mid], [&mid, &low]] {
        let src = format!("{} {} spec fn mine(n: nat) -> nat {{ n }}
            pub fn h(x: u8) -> (r: bool) ensures r ==> low::big(x) && mid::huge(x) && mine(x) == x
            {{ let a = mid::g(x); let b = low::f(x); return a && b; }}",
            pin(order[0]), pin(order[1]));
        let top = build_with("top", &src, &order).unwrap();
        verify_link(&[low.clone(), mid.clone(), top]).unwrap();
    }
}

#[test]
fn predicates_do_not_capture_bound_variables() {
    let src = |post| format!("spec fn below(s: &[u8], n: nat) -> bool {{
            forall i in 0..s.len(): s[i] <= n
        }}
        pub proof fn p(s: &[u8])
            requires s.len() > 3, forall k in 5..6: below(s, k)
            ensures {post} {{ }}");
    let module = |post| elab::elaborate("main", &syntax::parse(&src(post)).unwrap(), &[]).unwrap();
    let open = expand(&module("true")).unwrap();
    let shown = format!("{:?}", open.funcs[0].requires[1]);
    assert!(shown.contains("Le(Sel(0, Bound(0)), Bound(1))"), "{shown}");
    let (specs, list) = obligations(&module("s[2] <= 2")).unwrap();
    assert!(list.iter().any(|g| prove::prove(g, &specs).is_err()));
}

#[test]
fn enum_names_are_pinned_and_checked() {
    let text = interface(&build(CONTENT).module).unwrap();
    assert!(text.contains("if (r is Overflow):"));
    let swapped = CONTENT.replace("Invalid", "Tmp").replace("Overflow", "Invalid").replace("Tmp", "Overflow");
    assert_ne!(id(CONTENT), id(&swapped));
    assert!(compat(CONTENT, &swapped).unwrap_err().contains("enum changed"));
    let mut p = build(CONTENT);
    p.module.enums[0].variants.pop();
    assert!(hash(&p.module).unwrap_err().contains("does not match"));
}
