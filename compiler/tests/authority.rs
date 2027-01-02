use pel_compiler::{
    arm64::{self, Abi},
    build, compile,
    workspace::{server, Analyzer, Generator, Session, Settings, Snapshot, Workspace},
};
use std::collections::BTreeSet;

const VECTOR: &str = include_str!("../programs/vector.pel");
const RUNS: &str = include_str!("../programs/frames/runs.pel");
const PACKETS: &str = include_str!("../programs/frames/packets.pel");
const TRANSCODE: &str = include_str!("../programs/frames/transcode.pel");
const POLICY: &str = include_str!("../programs/frames/checksum.peli");

fn set(w: &mut Workspace, module: &str, text: &str) {
    w.set(w.revision(), module, text).unwrap();
}
fn patch(w: &mut Workspace, module: &str, text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1);
    let at = text.find(from).unwrap();
    let change = w
        .edit(w.revision(), module, at..at + from.len(), to)
        .unwrap();
    assert!(change.changed);
    text.replace(from, to)
}

fn transcode() -> Workspace {
    let mut w = Workspace::default();
    for (module, text) in [
        ("main", TRANSCODE),
        ("vector", VECTOR),
        ("runs", RUNS),
        ("packets", PACKETS),
    ] {
        set(&mut w, module, text);
    }
    w.policy(w.revision(), "checksum", POLICY).unwrap();
    w
}
fn request(w: &mut Workspace) -> Snapshot {
    w.snapshot("main", "transcode").unwrap()
}

fn check(w: &mut Workspace, name: &str, reason: &str) {
    let snapshot = w.snapshot("main", name);
    let mut session = Session::default();
    for share in [false, true] {
        let direct = snapshot
            .as_ref()
            .map_err(Clone::clone)
            .and_then(|s| s.compile(share));
        let expected = direct.unwrap_err();
        assert!(expected.contains(reason), "{expected}, wanted {reason}");
        assert_eq!(
            session.analyze_with(w, "main", name, share).unwrap_err(),
            expected
        );
        assert!(session.program(w, "main", name).is_none());
        let mut g = Generator::default();
        let settings = Settings {
            width: 1,
            share_brands: share,
            ..Default::default()
        };
        assert_eq!(
            g.generate(w, "main", name, settings, 0).unwrap_err(),
            expected
        );
    }
}

#[test]
fn two_opaque_modules_keep_their_own_operations_and_layouts() {
    let mut w = transcode();
    let a = request(&mut w);
    assert_eq!(a.source().matches("seal {").count(), 2);
    let relay = a
        .inputs()
        .iter()
        .find(|item| item.text.starts_with("fn relay"))
        .unwrap();
    assert!(relay.text.contains("accept[A]"));
    assert_eq!(relay.links["accept"], ("runs".into(), "commit".into()));
    assert_eq!(relay.links["publish"], ("packets".into(), "commit".into()));
    let names: BTreeSet<_> = a
        .declarations()
        .iter()
        .map(|d| d.resolved.clone())
        .collect();
    assert_eq!(names.len(), a.declarations().len());
    for name in ["open", "next", "Stream", "Block", "issue", "commit"] {
        let defs: Vec<_> = a.declarations().iter().filter(|d| d.name == name).collect();
        assert_eq!(defs.len(), 2);
        assert_ne!(defs[0].resolved, defs[1].resolved);
        for d in defs {
            let source = if d.module == "packets" { PACKETS } else { RUNS };
            let header = &a.source()[d.source.start..d.interface_end];
            assert!(header.contains(&d.resolved));
            assert!(source[d.offset..].starts_with(header.split(&d.resolved).next().unwrap()));
            assert!(d.sealed && d.private == (name == "issue"));
            assert!(a.source()[d.source.clone()].ends_with('}'));
        }
    }
    assert_eq!(a.policies().len(), 1);
    assert_eq!(a.policies()[0].text.as_ref(), POLICY);
    assert!(build(a.source()).is_err());
    for share in [false, true] {
        let module = a.compile(share).unwrap();
        assert!(module.obligations().contains(POLICY));
        let mut session = Session::default();
        let update = session
            .analyze_with(&mut w, "main", "transcode", share)
            .unwrap();
        assert_eq!(update.selected_bytes, a.source().len());
        assert_eq!(update.declarations, a.declarations().len());
        let tracked = session.program(&w, "main", "transcode").unwrap();
        assert_eq!(module.obligations(), tracked.obligations());
        assert_eq!(format!("{module:?}"), format!("{tracked:?}"));
    }
}

#[test]
fn inaccessible_definitions_do_not_become_ambient_imports() {
    let mut w = transcode();
    for (source, error) in [
        ("use runs: issue; pub fn f()->usize{return 0;}", "private"),
        (
            "use runs; pub fn f()->usize{return issue();}",
            "unknown call",
        ),
        (
            "use runs: open; pub fn f()->usize{return available();}",
            "unknown call",
        ),
        (
            "use runs: open; fn f(x:&Stream[u8])->usize{return 0;}",
            "unknown record",
        ),
        (
            "use runs; use packets; pub fn f()->usize{return open();}",
            "ambiguous",
        ),
        (
            "use runs: open as x, next as x; pub fn f()->usize{return 7;}",
            "repeated imported name",
        ),
        (
            "use packets; pub fn f()->usize{return frame_sum();}",
            "unknown call",
        ),
        (
            "use runs: Stream; fn f(s:&Stream[u8])->usize{return s.pos;}",
            "is sealed",
        ),
        (
            "use runs: Stream; seal {fn f(s:&Stream[u8])->usize{return s.pos;}}",
            "is sealed",
        ),
        (
            "use runs: Stream; fn f(s:&Stream[u8])->usize requires s.pos==0{return 8;}",
            "sealed field",
        ),
        (
            "use packets: Stream; pub fn f(s:&[Stream[u8]])->usize{return s.len();}",
            "sealed values",
        ),
        (
            "use runs: open; pub fn f(d:&[u8])->usize {let x=open[usize](d);return 1;}",
            "generative",
        ),
    ] {
        set(&mut w, "main", source);
        check(&mut w, "f", error);
    }
    set(
        &mut w,
        "main",
        &format!("{RUNS}\nfn f()->usize{{return issue();}}"),
    );
    check(&mut w, "f", "private");
    assert!(w.snapshot("runs", "issue").is_err());
    assert!(w.snapshot("checksum", "frame_sum").is_err());
    assert!(w.snapshot("runs", "Stream").is_err());
    let private = "seal {private fn secret()->usize{return 7;} fn ok()->usize{return secret();}}";
    for share in [false, true] {
        compile(private, &[], share).unwrap();
        for extra in [
            "fn wrong()->usize{return secret();}",
            "seal {fn wrong()->usize{return secret();}}",
        ] {
            assert!(compile(&format!("{private}{extra}"), &[], share)
                .unwrap_err()
                .contains("private"));
        }
    }
    assert!(build("private fn f()->usize{return 1;}").is_err());
    assert!(build("seal {private pub fn f()->usize{return 1;}}").is_err());
}

const LIB: &str = "
seal {
   struct Ticket[A]{value:usize}
   private fn raw[A](n:usize)->Ticket[A]{return Ticket[A]{value:n};}
   generative fn make[A](n:usize)->Ticket[A]{return raw[A](n);}
   fn value[A](t:&Ticket[A])->usize{return t.value;}
}
fn price[A](t:&Ticket[A])->usize{return value[A](t)+13;}
fn spare()->usize{return true;}
";
const MIX: &str = "
use l: Ticket as Left, make as new_left, price as left;
use r: Ticket as Right, make as new_right, price as right;
fn wrap[T](v:T)->T{return move(v);}
pub fn total(n:usize)->usize {
    let a=brand A in new_left(n);
    let b=brand B in new_right(n+1);
    let x=wrap[Left[A]](a);
    let y=wrap[Right[B]](b);
    return left[A](x)+right[B](y);
}";

fn two() -> Workspace {
    let mut w = Workspace::default();
    set(&mut w, "main", MIX);
    set(&mut w, "l", LIB);
    set(&mut w, "r", LIB);
    w
}

#[test]
fn erasing_phantoms_cannot_merge_two_nominal_definitions() {
    let mut w = two();
    let a = w.snapshot("main", "total").unwrap();
    assert!(!a.source().contains("spare"));
    for shared in [false, true] {
        let m = a.compile(shared).unwrap();
        assert_eq!(
            m.graphs
                .iter()
                .filter(|f| f.symbol().starts_with("pel_local.local4_main_wrap."))
                .count(),
            2
        );
    }
    let broken = MIX.replace("right[B](y)", "right[A](x)");
    set(&mut w, "main", &broken);
    check(&mut w, "total", "record type");
    let forged = MIX.replace("let x=wrap[Left[A]](a);", "let x=Left[A]{value:1};");
    set(&mut w, "main", &forged);
    check(&mut w, "total", "is sealed");
    let guessed = MIX.replace("right[B](y)", "local1_r_raw[B](y)");
    set(&mut w, "main", &guessed);
    check(&mut w, "total", "unknown call");
    let forged = MIX.replace("wrap[Left[A]]", "wrap[Type1_l_Ticket[A]]");
    set(&mut w, "main", &forged);
    check(&mut w, "total", "unknown record");
    let injected = MIX.replace("let x=", "let Type1_l_Ticket=7;let x=");
    set(&mut w, "main", &injected);
    let current = w.snapshot("main", "total").unwrap();
    assert!(current.source().contains("let Type1_l_Ticket=7;"));
    assert!(current.source().contains("struct Type1_l_Ticket_"));
    current.compile(false).unwrap();
}

#[test]
fn lexical_type_and_value_names_do_not_select_records() {
    let mut w = Workspace::default();
    set(
        &mut w,
        "lib",
        "
        struct A{v:usize}
        struct Hidden{field:usize}
        struct From{v:usize}
        fn borrow[A](n:A)->A{return n;}
        fn read_a()->usize{let a=A{v:11};return a.v;}
        fn never()->usize{return Hidden{field:8}.field;}
    ",
    );
    set(
        &mut w,
        "main",
        "
        use lib;
        fn add[A](n:A)->A{return borrow[A](n);}
        pub fn run(n:usize)->usize{let Hidden=1;return add[usize](n)+read_a()+Hidden;}
    ",
    );
    let a = w.snapshot("main", "run").unwrap();
    let chosen: Vec<_> = a.declarations().iter().map(|b| b.name.as_str()).collect();
    assert!(chosen.contains(&"A") && !chosen.contains(&"Hidden") && !chosen.contains(&"From"));
    assert!(
        a.source().contains("fn local4_main_add[A](n:A)")
            && a.source().contains("struct Type3_lib_A")
    );
    a.compile(false).unwrap();
    let lib = "pub fn same()->usize{return 3;}";
    set(&mut w, "l", lib);
    set(&mut w, "r", lib);
    set(
        &mut w,
        "main",
        "use l:same as x;use r:same as y;fn run()->usize{return x()+y();}",
    );
    check(&mut w, "run", "duplicate machine");
}

#[test]
fn edited_specializations_and_complete_scopes_match_cold_graphs() {
    for shared in [false, true] {
        let mut w = two();
        let mut s = Session::default();
        let mut state = String::from(LIB);
        for (from, to, full) in [
            ("", "", "true"),
            ("+13", "+15555", "partial"),
            ("+15555", "+true", "refuse"),
            ("+true", "+7", "partial"),
            ("value:n", "value:n+9", "true"),
            ("return true;", "return 13;", "unused"),
            ("return 13;", "return false;", "unused"),
        ] {
            if !from.is_empty() {
                state = patch(&mut w, "r", &state, from, to);
                assert!(s.program(&w, "main", "total").is_none());
            }
            let selected = w.snapshot("main", "total").unwrap();
            let wanted = selected.compile(shared);
            let u = s.analyze_with(&mut w, "main", "total", shared);
            let got = s.program(&w, "main", "total");
            if full == "refuse" {
                assert_eq!(wanted.unwrap_err(), u.unwrap_err());
                assert!(got.is_none());
            } else {
                let u = u.unwrap();
                assert_eq!(u.selected_bytes, selected.source().len());
                assert_eq!(u.declarations, selected.declarations().len());
                assert_eq!(u.reused, full == "unused");
                assert_eq!(u.rebuilt, full == "true" || shared && full == "partial");
                if !shared && full == "partial" {
                    assert_eq!(u.changed.len(), 1);
                }
                let want = wanted.unwrap();
                let module = got.unwrap();
                assert_eq!(format!("{module:?}"), format!("{want:?}"));
                for abi in [Abi::Fields, Abi::Mixed, Abi::Indirect] {
                    let options = arm64::Options {
                        ranges: true,
                        abi,
                        ..Default::default()
                    };
                    assert_eq!(arm64::emit(module, &options), arm64::emit(&want, &options));
                }
            }
        }
    }
}

#[test]
fn the_complete_block_retains_its_access_boundary_and_target() {
    let text = "seal {
    pub fn first()->usize{return secret();}
    private fn secret()->usize{return 29;}
    pub fn second()->usize{return 41;}
}";
    let mut w = Workspace::default();
    set(&mut w, "main", text);
    let mut cache = Analyzer::new(8);
    let first = w.snapshot("main", "first").unwrap();
    assert_eq!(first.entry().name, "first");
    assert_eq!(first.declarations().len(), 3);
    let second = w.snapshot("main", "second").unwrap();
    assert_eq!(first.source(), second.source());
    assert!(!first.same_inputs(&second));
    assert!(!cache.check(first.clone()).reused);
    assert!(!cache.check(second).reused);
    let mut g = Generator::default();
    let mode = Settings {
        width: 1,
        ..Default::default()
    };
    let one = g.generate(&mut w, "main", "first", mode, 0).unwrap();
    let broken = patch(&mut w, "main", text, "41", "false");
    assert!(!w.current(&first));
    check(&mut w, "first", "expected");
    assert!(g
        .generate(&mut w, "main", "first", mode, one.generation)
        .is_err());
    let repaired = patch(&mut w, "main", &broken, "false", "42");
    let two = g
        .generate(&mut w, "main", "first", mode, one.generation)
        .unwrap();
    assert!(two.reset && two.chunks.len() == two.total);
    assert_ne!(one.chunks, two.chunks);
    let split = patch(
        &mut w,
        "main",
        &repaired,
        "private fn secret",
        "} seal { private fn secret",
    );
    check(&mut w, "first", "private");
    let unclosed = patch(&mut w, "main", &split, "} seal { private", "private");
    let missing = unclosed.strip_suffix('}').unwrap();
    set(&mut w, "main", missing);
    assert!(w.snapshot("main", "first").is_err());
    set(&mut w, "main", text);
    let restored = w.snapshot("main", "first").unwrap();
    assert!(first.same_inputs(&restored));
    assert!(cache.check(restored).reused);
    assert!(!w.current(&first));
    for fragment in [
        "seal",
        "seal {",
        "seal { fn ok()->usize{return 1;}",
        "}",
        "{ fn f()->usize{return 1;} }",
    ] {
        assert!(pel_compiler::parse::complete_file(fragment).is_err());
    }
    pel_compiler::parse::complete_file(text).unwrap();
}

#[test]
fn imported_lexical_names_cannot_reenter_an_introduction_or_a_sibling() {
    let mut w = transcode();
    set(
        &mut w,
        "left",
        "
        use runs: open as reader;
        use right: returned as callback;
        fn start[T](s:&[u8])->usize{
            let a=brand A in reader(s);
            return callback[A](s);
        }",
    );
    set(
        &mut w,
        "right",
        "use left;fn returned[Q](s:&[u8])->usize{return start[Q](s);}",
    );
    set(
        &mut w,
        "main",
        "use left;pub fn f(s:&[u8])->usize{return start[u8](s);}",
    );
    check(&mut w, "f", "pass a local brand back");
    let src = "
        use runs: open as reader, next as decode, commit as consume;
        pub fn f(s:&[u8])->(usize,error) with alloc{
            let mut a=brand A in reader(s);
            let mut b=brand B in reader(s);
            let entry=decode[A](a)?;
            let block=consume[A](a,move(entry))?;
            return (block.len(),0);
        }";
    set(&mut w, "main", src);
    let mut session = Session::default();
    assert!(session.analyze(&mut w, "main", "f").unwrap().rebuilt);
    let wrong = patch(&mut w, "main", src, "consume[A](a", "consume[B](b");
    assert!(session.analyze(&mut w, "main", "f").is_err());
    assert!(session.program(&w, "main", "f").is_none());
    check(&mut w, "f", "incompatible record");
    patch(&mut w, "main", &wrong, "consume[B](b", "consume[A](a");
    assert!(session.analyze(&mut w, "main", "f").unwrap().rebuilt);
    let forged = src.replace("let mut b=brand B in reader(s);", "let mut b=reader[A](s);");
    set(&mut w, "main", &forged);
    check(&mut w, "f", "generative");
    set(
        &mut w,
        "main",
        &src.replace(
            "return (block.len(),0);",
            "let extra=consume[A](a,move(entry))?; return (block.len(),0);",
        ),
    );
    check(&mut w, "f", "moved or released");
}

#[test]
fn policies_are_explicit_and_identical_machine_inputs_do_not_prove_the_new_page() {
    let mut w = transcode();
    let mut cache = Analyzer::new(8);
    let a = request(&mut w);
    let old = cache.check(a.clone());
    let s = Settings {
        width: 1,
        assume_inputs: true,
        ..Default::default()
    };
    let mut g = Generator::default();
    let first = g.generate(&mut w, "main", "transcode", s, 0).unwrap();
    let changed = patch(&mut w, "checksum", POLICY, "< 256", "< 255");
    let b = request(&mut w);
    assert_eq!(a.source(), b.source());
    assert!(!a.same_inputs(&b));
    let fresh = cache.check(b.clone());
    assert!(!fresh.reused);
    let left = old.result.as_ref().as_ref().unwrap();
    let right = fresh.result.as_ref().as_ref().unwrap();
    assert!(!w.current(&old.request));
    assert!(left.obligations().contains(POLICY));
    assert!(right.obligations().contains(&changed));
    assert_ne!(left.obligations(), right.obligations());
    let second = g
        .generate(&mut w, "main", "transcode", s, first.generation)
        .unwrap();
    assert!(second.reset && first.chunks == second.chunks);
    let stricter = patch(&mut w, "checksum", &changed, "65535", "65280");
    let third = g
        .generate(&mut w, "main", "transcode", s, second.generation)
        .unwrap();
    assert!(third.reset && second.chunks != third.chunks);
    assert!(third.chunks.iter().any(|(_, ir)| ir
        .as_chunks::<4>()
        .0
        .contains(&0xd4200000u32.to_le_bytes())
        && ir.windows(10).any(|s| s == b"frame_sum\0")));
    patch(&mut w, "checksum", &stricter, "&[u8]", "&[Stream[u8]]");
    assert!(w.snapshot("main", "transcode").is_err());
    assert!(g
        .generate(&mut w, "main", "transcode", s, third.generation)
        .is_err());
    w.policy(w.revision(), "checksum", POLICY).unwrap();
    let last = g
        .generate(&mut w, "main", "transcode", s, third.generation)
        .unwrap();
    assert!(last.reset && first.chunks == last.chunks);
    w.policy(w.revision(), "different", POLICY).unwrap();
    set(
        &mut w,
        "packets",
        &PACKETS.replace("use checksum:", "use different:"),
    );
    let rebound = request(&mut w);
    assert_eq!(a.source(), rebound.source());
    assert!(!a.same_inputs(&rebound));
    assert!(!cache.check(rebound).reused);
    set(&mut w, "different", POLICY);
    assert!(w.snapshot("main", "transcode").is_err());
}

#[test]
fn service_binds_mapping_and_exact_policy_to_one_snapshot() {
    let root = "use p: ext as read_value;pub fn run(x:usize)->usize{return read_value(x);}";
    let policy = "fn ext(x:usize)->usize requires x<128 ensures result==x;\n";
    let mut input = format!(
        "set 0 main {}\n{root}policy 1 p {}\n{policy}",
        root.len(),
        policy.len()
    );
    input.push_str("check 2 main run\nbindings 1\n");
    let i = policy.find("128").unwrap();
    input.push_str(&format!(
        "edit 2 p {i} {} 3\n127bindings 1\nconfirm 1\n",
        i + 3
    ));
    input.push_str("check 3 main run\nbindings 2\nconfirm 2\nconfirm 2\nquit\n");
    let mut reply = Vec::new();
    server::serve(input.as_bytes(), &mut reply).unwrap();
    let reply = String::from_utf8(reply).unwrap();
    assert!(reply.contains("bindings 2 1 1\nbinding main run run 0 0\n"));
    assert!(reply.contains(&format!("policy p ext {}\n{policy}", policy.len())));
    assert!(reply.contains("stale 3\nstale 3\nready 3 2 checked"));
    assert!(reply.contains(&policy.replace("128", "127")));
    assert!(reply.ends_with("current 3 2\nstale 3\n"));
}
