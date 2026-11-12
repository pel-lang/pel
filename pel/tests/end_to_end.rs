use pel::{elab, emit, prove, syntax};
use pel_kernel::check::{check, Proof};
use pel_kernel::package::{Package, FORMAT};
use pel_kernel::semantics::obligations;
use std::process::Command;

const SPAN: &str = include_str!("../../examples/json_span.pel");
const BYTES: &str = include_str!("../../examples/bytes.pel");
const KEY: &str = include_str!("../../examples/json_key.pel");
const SLICE: &str = include_str!("../../examples/json_slice.pel");

const CONTENT: &str = include_str!("../../examples/content_length.pel");
const WIRE: &str = include_str!("../../examples/wire.pel");

fn build(src: &str) -> Result<Package, String> {
    build_with("main", src, &[])
}

fn build_slice(src: &str) -> Result<Package, String> {
    build_with("json_slice", src, &[&build_with("bytes", BYTES, &[])?])
}

fn build_with(name: &str, src: &str, deps: &[&Package]) -> Result<Package, String> {
    let deps: Vec<_> = deps.iter().map(|p| &p.module).collect();
    let module = elab::elaborate(name, &syntax::parse(src)?, &deps)?;
    let mut proofs = vec![];
    let (specs, goals) = obligations(&module)?;
    for goal in goals {
        proofs.push(prove::prove(&goal, &specs).map_err(|_| goal.name.clone())?);
    }
    let package = Package { format: FORMAT.into(), module, proofs };
    let copy = Package::decode(&package.encode())?;
    assert_eq!(copy, package);
    copy.verify()?;
    Ok(copy)
}

#[test]
fn examples_verify() {
    build(CONTENT).unwrap();
    build(WIRE).unwrap();
    build(SPAN).unwrap();
    let bytes = build_with("bytes", BYTES, &[]).unwrap();
    let slice = build_with("json_slice", SLICE, &[&bytes]).unwrap();
    let key = build_with("json_key", KEY, &[&bytes, &slice]).unwrap();
    pel_kernel::package::verify_link(&[bytes, slice, key]).unwrap();
}

#[test]
fn broken_programs_are_rejected() {
    let cases = [
        (CONTENT, "s[i] > 57", "s[i] > 58", "invariant 2 is kept"),
        (CONTENT, "s[i] < 48 ||", "s[i] < 49 ||", "ensures 1 holds"),
        (CONTENT, "- d) / 10", "- d) / 10 + 1", "does not overflow"),
        (CONTENT, "if acc > (", "if acc >= (", "ensures 1 holds"),
        (CONTENT, "value_grows(s, k, n - 1);", "value_grows(s, k, n);", "recursion terminates"),
        (CONTENT, "value(s, n - 1) * 10", "value(s, n) * 10", "recursion terminates"),
        (CONTENT, "while i < s.len()", "while i <= s.len()", "in bounds"),
        (CONTENT, "        i = i + 1;", "        i = i;", "measure decreases"),
        (WIRE, "v / 256 % 256", "v / 256 % 128", "ensures 1 holds"),
        (WIRE, "out[at + 3] = (v % 256)", "out[at + 4] = (v % 256)", "in bounds"),
        (WIRE, "s.len() - 4 < n", "s.len() - 4 <= n", "ensures 1 holds"),
        (WIRE, "if s.len() < 4 {", "if s.len() < 3 {", "requires 1 of get_u32"),
        (WIRE, "ensures r == v\n", "ensures r == v + 1\n", "ensures 1 holds"),
    ];
    for (src, from, to, want) in cases {
        assert!(src.contains(from), "{from}");
        let e = build(&src.replacen(from, to, 1)).unwrap_err();
        assert!(e.contains(want), "{from} -> {to}: {e}");
    }
}

#[test]
fn proofs_do_not_transfer_to_changed_code() {
    let good = build(CONTENT).unwrap();
    let changed = CONTENT.replacen("acc * 10 + d;", "acc * 10;", 1);
    let module = elab::elaborate("main", &syntax::parse(&changed).unwrap(), &[]).unwrap();
    assert!(Package { module, ..good }.verify().is_err());
}

fn bump(p: &mut Proof) {
    match p {
        Proof::Linear(parts) => parts[0].1 += 1,
        Proof::Absurd(h) => *h += 1,
        Proof::And(_, n) | Proof::Inst(_, _, n) | Proof::Witness(_, _, n) | Proof::Axiom(_, n) => bump(n),
        Proof::Or(_, a, _) => bump(a),
    }
}

#[test]
fn damaged_linear_steps_are_rejected() {
    let p = build(CONTENT).unwrap();
    let (specs, goals) = obligations(&p.module).unwrap();
    let mut rejected = 0;
    for (goal, proof) in goals.iter().zip(&p.proofs) {
        let mut bad = proof.clone();
        bump(&mut bad);
        rejected += check(goal, &specs, &bad).is_err() as usize;
    }
    assert!(rejected * 2 > goals.len(), "{rejected} of {}", goals.len());
}

#[test]
fn trusted_functions_reach_the_ledger() {
    let src = "trust fn clock() -> (r: u64) ensures r > 0;
        fn half() -> (r: u64) ensures r < 9223372036854775808 { let t = clock(); return t / 2; }";
    let p = build(src).unwrap();
    assert!(pel_kernel::package::ledger(&[&p.module]).contains(&"main: trust fn clock".to_string()));
}

#[test]
fn casts_must_keep_the_value() {
    assert!(build("fn f(x: u64) -> (r: u8) { return x as u8; }").is_err());
    assert!(build("fn f(x: u64) -> (r: u8) requires x < 256 ensures r == x { return x as u8; }").is_ok());
    assert!(build("fn f(x: i64) -> (r: i64) { return x / 2; }").is_err());
}

#[test]
fn borrow_rules() {
    let rejected = [
        ("fn f(x: &mut [u8]) -> (r: u8) requires x.len() > 2
            { let v = &x[0..2]; x[0] = 1; return v[0]; }", "borrow has ended"),
        ("fn f(x: &mut [u8]) requires x.len() > 2 {
            let v = &x[0..2]; let mut i: usize = 0;
            while i < 2 invariant i <= 2 decreases 2 - i { let a = v[0]; x[0] = 1; i = i + 1; } }",
            "borrow has ended"),
        ("fn id(x: &[u8]) -> (r: &[u8]) ensures r.len() == x.len() { return x; }
          fn f(x: &mut [u8]) -> (r: u8) requires x.len() > 2
            { let v = id(x); x[0] = 1; return v[0]; }", "borrow has ended"),
        ("fn f<'a, 'b>(x: &'a [u8], y: &'b [u8]) -> (r: &'a [u8]) { return y; }", "long enough"),
        ("fn f(x: &mut [u8]) -> (r: &[u8]) { return x; }", "long enough"),
        ("fn f(x: &[u8], y: &[u8]) -> (r: &[u8]) { return x; }", "needs a lifetime"),
        ("fn g(x: &mut [u8], y: &[u8]) { return; }
          fn f(x: &mut [u8]) { let v = &x[0..x.len()]; g(x, v); }", "aliased"),
        ("fn f(x: &[u8], n: usize) -> (r: &[u8]) { return &x[n..x.len()]; }", "range is in bounds"),
    ];
    for (src, want) in rejected {
        let e = build(src).unwrap_err();
        assert!(e.contains(want), "{src}: {e}");
    }
    let accepted = [
        "fn f(x: &mut [u8]) -> (r: u8) requires x.len() > 2
            { let v = &x[0..2]; let a = v[0]; x[0] = 1; return a; }",
        "fn id<'a, 'b>(x: &'a [u8], y: &'b [u8]) -> (r: &'a [u8]) ensures r.len() == x.len()
            { return x; }
         fn f(x: &mut [u8], k: &[u8]) -> (r: u8) requires x.len() > 2, k.len() > 0
            { let v = id(k, x); x[0] = 1; return v[0]; }",
    ];
    for src in accepted {
        build(src).unwrap();
    }
}

#[test]
fn broken_json_parsers_are_rejected() {
    let builders: [(&str, fn(&str) -> Result<Package, String>); 2] = [(SPAN, build), (SLICE, build_slice)];
    for (src, build) in builders {
        for (from, to) in [
            ("if b < 32 {", "if b < 31 {"),
            ("i = i + 6;", "i = i + 7;"),
            ("s.len() - i < 6", "s.len() - i < 5"),
        ] {
            assert!(src.contains(from));
            assert!(build(&src.replacen(from, to, 1)).is_err(), "{from}");
        }
    }
    assert!(build_slice(&SLICE.replacen("&s[at + 1..end]", "&s[at..end]", 1)).is_err());
}

#[test]
fn spans_can_be_applied_to_the_wrong_buffer() {
    let mixed = "fn mixed(a: &[u8], b: &[u8], key: &[u8]) -> (r: bool) {
        match json_string(a, 0) {
            Text(start, end) => {
                if end <= b.len() { let x = same(b, start, end, key); return x; }
                return false;
            }
            Invalid => { return false; }
        }
    }";
    build(&format!("{SPAN}{mixed}")).unwrap();
}

const HARNESS: &str = r##"
mod trusted {}
mod content;
mod wire;
mod span;
mod bytes;
mod json_slice;
mod json_key;
use json_slice as slice;

fn json(s: &[u8], at: usize) -> Option<(usize, usize)> {
    if s.get(at) != Some(&b'"') {
        return None;
    }
    let mut i = at + 1;
    loop {
        match *s.get(i)? {
            b'"' => return Some((at + 1, i)),
            0..=31 => return None,
            b'\\' => match *s.get(i + 1)? {
                b'u' if s.get(i + 2..i + 6)?.iter().all(|b| b.is_ascii_hexdigit()) => i += 6,
                c if b"\"\\/bfnrt".contains(&c) => i += 2,
                _ => return None,
            },
            _ => i += 1,
        }
    }
}

fn reference(s: &[u8]) -> (u8, u64) {
    if s.is_empty() || !s.iter().all(|b| b.is_ascii_digit()) {
        return (1, 0);
    }
    match std::str::from_utf8(s).unwrap().parse::<u64>() {
        Ok(v) => (0, v),
        Err(_) => (2, 0),
    }
}

fn main() {
    let fixed = [
        "", "0", "00", "42", "+1", "-1", " 1", "1 ", "0x10", "1,1", "/", ":",
        "18446744073709551614", "18446744073709551615", "18446744073709551616",
        "18446744073709551620", "00000000000000000000018446744073709551615",
        "99999999999999999999999999999999", "9999999999999999999999999x",
    ];
    for s in fixed {
        assert_eq!(content::content_length(s.as_bytes()), reference(s.as_bytes()), "{s}");
    }
    let mut x: u64 = 0x9e3779b97f4a7c15;
    let mut rand = || { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x };
    let mut hits = 0;
    let mut members = 0;
    for _ in 0..200_000 {
        let n = rand() % 24;
        let mut s: Vec<u8> = (0..n).map(|_| b'0' + (rand() % 10) as u8).collect();
        if n > 0 && rand() % 4 == 0 {
            let i = (rand() % n) as usize;
            s[i] = rand() as u8;
        }
        assert_eq!(content::content_length(&s), reference(&s), "{s:?}");

        let alphabet = b"\"\"\\\\\\uuunaF09gz/:::\x1f\x20\xff";
        let n = rand() % 16;
        let mut s = vec![b'"'];
        s.extend((0..n).map(|_| alphabet[(rand() % alphabet.len() as u64) as usize]));
        if rand() % 2 == 0 {
            s.splice(1..1, *b"\\u00aF");
        }
        let at = (rand() % 3 / 2) as usize;
        let want = json(&s, at);
        hits += want.is_some() as u32;
        let (tag, start, end) = span::json_string(&s, at);
        assert_eq!((tag == 0).then_some((start, end)), want, "{s:?}");
        let (tag, body, next) = slice::json_string(&s, at);
        assert_eq!(tag == 0, want.is_some());
        if let Some((start, end)) = want {
            assert_eq!((body.as_ptr(), body.len()), (s[start..].as_ptr(), end - start));
            assert_eq!(next, end + 1);
            let key = s[start..end].to_vec();
            assert_eq!((span::has_key(&s, at, &key), slice::has_key(&s, at, &key)), ((1,), (1,)));
            let (tag, after) = json_key::member(&s, at, &key);
            let colon = s.get(end + 1) == Some(&b':');
            members += colon as u32;
            assert_eq!((tag == 0, tag != 0 || after == end + 2), (colon, true));
            assert_eq!((span::has_key(&s, at, b"no"), slice::has_key(&s, at, b"no")),
                ((( key == b"no") as u8,), ((key == b"no") as u8,)));
        }

        let v = rand() as u32;
        let mut buf = [7u8; 12];
        let at = (rand() % 9) as usize;
        assert_eq!(wire::round_trip(&mut buf, at, v), (v,));
        assert_eq!(buf[at..at + 4], v.to_be_bytes());
        assert!(buf[..at].iter().chain(&buf[at + 4..]).all(|b| *b == 7));

        let body = (rand() % 12) as usize;
        let size = (rand() % 16) as u32;
        let mut frame = size.to_be_bytes().to_vec();
        frame.extend(vec![0; body]);
        frame.truncate((rand() % 17) as usize);
        let want = if frame.len() < 4 { 1 } else if size > 10 { 2 }
            else if frame.len() < 4 + size as usize { 1 } else { 0 };
        let (tag, end) = wire::parse_frame(&frame, 10);
        assert_eq!(tag, want);
        assert!(tag != 0 || end == 4 + size as usize);
    }
    assert!(hits > 10_000 && members > 1_000, "{hits} {members}");
}
"##;

#[test]
fn compiled_code_matches_reference() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("harness");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, src) in [("content.rs", CONTENT), ("wire.rs", WIRE), ("span.rs", SPAN)] {
        std::fs::write(dir.join(name), emit::rust(&build(src).unwrap().module).unwrap()).unwrap();
    }
    let bytes = build_with("bytes", BYTES, &[]).unwrap();
    let slice = build_slice(SLICE).unwrap();
    let key = build_with("json_key", KEY, &[&bytes, &slice]).unwrap();
    for p in [bytes, slice, key] {
        let path = dir.join(&p.module.name).with_extension("rs");
        std::fs::write(path, emit::rust(&p.module).unwrap()).unwrap();
    }
    std::fs::write(dir.join("main.rs"), HARNESS).unwrap();
    let mut rustc = Command::new("rustc");
    rustc.args(["-O", "-C", "overflow-checks=on", "--edition=2021", "main.rs", "-o", "run"]);
    let built = rustc.current_dir(&dir).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let ran = Command::new(dir.join("run")).output().unwrap();
    assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
}
