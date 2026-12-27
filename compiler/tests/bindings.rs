use pel_compiler::workspace::{Analyzer, Generator, Session, Settings, Workspace};
use pel_compiler::{arm64, contracts, implement};

const PAGE: &str = include_str!("../programs/sensor/sample.peli");
const FOREIGN: &str = include_str!("../programs/sensor/calibration.peli");
const BODY: &str = include_str!("../programs/sensor/sensor.pel");
const MAP: &str = include_str!("../programs/sensor/transform.pel");
const DATA: &str = include_str!("../programs/sensor/samples.pel");
const WIRE: &str = include_str!("../programs/sensor/wire.pel");

fn set(w: &mut Workspace, module: &str, code: &str) {
    w.set(w.revision(), module, code).unwrap();
}

fn bind(w: &mut Workspace, module: &str, symbol: &str, code: &str) {
    w.bind(w.revision(), module, symbol, code).unwrap();
}

fn edit(w: &mut Workspace, module: &str, source: &str, from: &str, to: &str) -> String {
    assert_eq!(source.matches(from).count(), 1);
    let start = source.find(from).unwrap();
    let change = w
        .edit(w.revision(), module, start..start + from.len(), to)
        .unwrap();
    assert!(change.changed);
    source.replace(from, to)
}

fn project() -> Workspace {
    let mut w = Workspace::default();
    bind(&mut w, "sensor", "normalize", PAGE);
    for (name, text) in [
        ("sensor", BODY),
        ("wire", WIRE),
        ("samples", DATA),
        ("transform", MAP),
    ] {
        set(&mut w, name, text);
    }
    w.policy(w.revision(), "calibration", FOREIGN).unwrap();
    w
}

#[test]
fn separate_selected_and_imported_bytes_survive_alias_resolution() {
    let mut w = project();
    let request = w.snapshot("sensor", "normalize").unwrap();
    assert_eq!(request.contracts().len(), 1);
    let contract = &request.contracts()[0];
    assert_eq!(
        (&*contract.module, &*contract.name, &*contract.text),
        ("sensor", "normalize", PAGE)
    );
    assert_eq!(request.policies().len(), 1);
    assert_eq!(&*request.policies()[0].text, FOREIGN);
    let root = request.entry();
    assert_eq!(
        &request.source()[root.source.start..root.interface_end],
        "impl normalize "
    );
    assert!(BODY[root.offset..].starts_with("impl normalize"));
    assert!(!request.source().contains("fn big"));
    assert!(!request.source().contains("fn normalize"));
    let input = request
        .inputs()
        .iter()
        .find(|s| s.module == "sensor")
        .unwrap();
    assert_eq!(input.links["adjust"], ("calibration".into(), "bias".into()));
    assert_eq!(input.links["decode"], ("wire".into(), "little".into()));
    assert!(pel_compiler::build(request.source()).is_err());
    for share in [false, true] {
        let unit = request.compile(share).unwrap();
        let ordered = implement(request.source(), &[FOREIGN], &[PAGE], share).unwrap();
        assert_eq!(format!("{unit:?}"), format!("{ordered:?}"));
        let selected = &unit.graphs[unit.find("normalize").unwrap()];
        assert!(selected.interface.is_none());
        assert_eq!(contracts::page(selected, 2048).unwrap(), PAGE);
        assert!(contracts::page(selected, 0).is_err());
        let obligations = unit.obligations();
        assert!(obligations.contains("open body normalize\npolicy "));
        assert!(obligations.contains(PAGE));
        assert!(obligations.contains("open binding bias "));
        assert!(obligations.contains(FOREIGN));
        assert!(!obligations.contains("open binding normalize"));
        assert!(!obligations.contains("receipt"));
    }
}

#[test]
fn exact_declaration_is_a_dependency_even_when_code_does_not_change() {
    let mut w = project();
    let mut cache = Analyzer::new(5);
    let first = w.snapshot("sensor", "normalize").unwrap();
    let before = cache.check(first.clone());
    assert!(!before.reused);
    let rev = w.revision();
    assert!(!w.bind(rev, "sensor", "normalize", PAGE).unwrap().changed);
    assert_eq!(rev, w.revision());
    let old = before.result.as_ref().as_ref().unwrap();
    let changed = format!("\n{}\r\n", PAGE.replace("result ==", "result !="));
    bind(&mut w, "sensor", "normalize", &changed);
    assert!(!w.current(&first));
    assert!(w.unbind(rev, "sensor", "normalize").is_err());
    let latest = w.snapshot("sensor", "normalize").unwrap();
    assert_eq!(first.source(), latest.source());
    assert!(!first.same_inputs(&latest));
    let after = cache.check(latest);
    assert!(!after.reused);
    let new = after.result.as_ref().as_ref().unwrap();
    assert_eq!(
        arm64::emit(old, &Default::default()),
        arm64::emit(new, &Default::default())
    );
    assert_ne!(old.obligations(), new.obligations());
    assert!(new.obligations().contains(&changed));
    assert_eq!(&*first.contracts()[0].text, PAGE);
    bind(&mut w, "sensor", "normalize", PAGE);
    let repaired = cache.check(w.snapshot("sensor", "normalize").unwrap());
    assert!(repaired.reused);
    assert!(w.current(&repaired.request));
    assert!(repaired.request.same_inputs(&first));
    let whitespace = format!("{PAGE}\n");
    bind(&mut w, "sensor", "normalize", &whitespace);
    assert!(
        !cache
            .check(w.snapshot("sensor", "normalize").unwrap())
            .reused
    );
}

#[test]
fn parameters_shadow_constants_only_for_the_bound_declaration() {
    let mut w = Workspace::default();
    set(&mut w, "app", "const x:usize=42; impl pick {return x;}");
    let a = "fn pick(x:usize)->usize ensures result==x;";
    let b = "fn pick(y:usize)->usize ensures result==y;";
    let mut live = Session::default();
    for (page, bindings) in [(a, 1), (b, 2), (a, 1)] {
        bind(&mut w, "app", "pick", page);
        let snap = w.snapshot("app", "pick").unwrap();
        assert_eq!(snap.declarations().len(), bindings);
        assert_eq!(snap.source().contains("const x"), bindings == 2);
        let update = live.analyze(&mut w, "app", "pick").unwrap();
        assert!(update.rebuilt);
        let current = live.program(&w, "app", "pick").unwrap();
        assert_eq!(
            format!("{current:?}"),
            format!("{:?}", snap.compile(false).unwrap())
        );
    }
    bind(
        &mut w,
        "app",
        "pick",
        "fn pick(y:usize)->usize ensures result==x;",
    );
    assert!(live.analyze(&mut w, "app", "pick").is_err());
    assert!(live.program(&w, "app", "pick").is_none());
}

#[test]
fn exact_keys_prevent_crossing_modules_renames_and_external_policies() {
    let mut w = Workspace::default();
    let page = "fn run(x:usize)->usize ensures result==x;";
    let body = "impl run {return x;}";
    for name in ["left", "right"] {
        set(&mut w, name, body);
    }
    bind(&mut w, "left", "run", page);
    let initial = w.snapshot("left", "run").unwrap();
    assert!(w
        .snapshot("right", "run")
        .unwrap_err()
        .contains("missing contract"));
    bind(&mut w, "right", "run", page);
    assert!(!w.snapshot("right", "run").unwrap().same_inputs(&initial));
    set(
        &mut w,
        "app",
        "use left: run as a; use right: run as b; pub fn test()->usize{return a(1)+b(2);}",
    );
    assert!(w
        .snapshot("app", "test")
        .unwrap_err()
        .contains("duplicate machine symbol"));
    set(
        &mut w,
        "app",
        "use left: run as invoke; pub fn test()->usize{return invoke(2);}",
    );
    let query = w.snapshot("app", "test").unwrap();
    assert_eq!(query.contracts(), initial.contracts());
    query.compile(false).unwrap();
    w.remove(w.revision(), "left").unwrap();
    assert!(w.snapshot("app", "test").is_err());
    set(&mut w, "left", "pub fn run(x:usize)->usize{return x;}");
    assert!(w
        .snapshot("app", "test")
        .unwrap_err()
        .contains("requires impl"));
    w.policy(w.revision(), "left", page).unwrap();
    assert!(w
        .snapshot("app", "test")
        .unwrap_err()
        .contains("requires impl"));
    set(&mut w, "left", "impl other {return x;}");
    assert!(w.snapshot("app", "test").is_err());
    assert!(w.snapshot("left", "other").is_err());
    bind(&mut w, "left", "other", page);
    assert!(w
        .snapshot("left", "other")
        .unwrap_err()
        .contains("expected contract for 'other'"));
    bind(&mut w, "left", "other", &page.replace("run", "other"));
    w.snapshot("left", "other").unwrap().compile(false).unwrap();
    assert!(w.unbind(w.revision(), "left", "other").unwrap().changed);
    assert!(!w.unbind(w.revision(), "left", "other").unwrap().changed);
    assert!(w.snapshot("left", "other").is_err());
}

#[test]
fn sealed_groups_require_all_members_and_never_pair_by_name_alone() {
    let mut w = Workspace::default();
    set(
        &mut w,
        "sealed",
        "
        seal {
            private fn offset(x:usize)->usize{return x + 1;}
            impl first {return offset(n);}
            impl later {return first(n);}
        }",
    );
    let a = "fn first(n:usize)->usize ensures result==n+1;";
    let b = "fn later(n:usize)->usize ensures result==n+1;";
    bind(&mut w, "sealed", "first", a);
    assert!(w
        .snapshot("sealed", "first")
        .unwrap_err()
        .contains("missing contract for impl 'later'"));
    bind(&mut w, "sealed", "later", a);
    bind(&mut w, "sealed", "first", b);
    assert!(w
        .snapshot("sealed", "later")
        .unwrap_err()
        .contains("expected contract"));
    bind(&mut w, "sealed", "first", a);
    bind(&mut w, "sealed", "later", b);
    let s = w.snapshot("sealed", "later").unwrap();
    assert!(s.declarations().iter().all(|b| b.sealed));
    assert_eq!(s.contracts().len(), 2);
    let obligations = s.compile(false).unwrap().obligations();
    assert!(obligations.contains(a) && obligations.contains(b));
    assert!(w.snapshot("sealed", "offset").is_err());
    set(
        &mut w,
        "app",
        "use sealed: offset; pub fn run()->usize{return offset(0);}",
    );
    assert!(w.snapshot("app", "run").unwrap_err().contains("private"));
}

#[test]
fn patching_impls_rechecks_ownership_types_and_keeps_the_claim() {
    let mut w = project();
    let mut live = Session::default();
    let mut body = BODY.to_owned();
    for (from, to, accept, reset) in [
        ("", "", true, true),
        ("input, out);", "input, out) + 0;", true, false),
        ("input, out) + 0;", "input, out) + false;", false, false),
        ("input, out) + false;", "input, out);", true, false),
        ("block(data, count)", "block(data, false)", false, false),
        ("block(data, false)", "block(data, count)", true, false),
        ("little as decode", "big as decode", true, true),
        ("big as decode", "little as decode", true, true),
    ] {
        if !from.is_empty() {
            body = edit(&mut w, "sensor", &body, from, to);
            assert!(live.program(&w, "sensor", "normalize").is_none());
        }
        let fresh = w.snapshot("sensor", "normalize").unwrap().compile(false);
        let result = live.analyze(&mut w, "sensor", "normalize");
        assert_eq!(result.is_ok(), accept, "{from}: {result:?}");
        if accept {
            let update = result.unwrap();
            assert_eq!(update.rebuilt, reset, "{from}");
            if !reset {
                assert_eq!(update.changed.len(), 1);
            }
            let current = live.program(&w, "sensor", "normalize").unwrap();
            assert_eq!(format!("{current:?}"), format!("{:?}", fresh.unwrap()));
            assert!(current.obligations().contains(PAGE));
        } else {
            assert_eq!(result.unwrap_err(), fresh.unwrap_err());
            assert!(live.program(&w, "sensor", "normalize").is_none());
        }
    }
    bind(
        &mut w,
        "sensor",
        "normalize",
        &PAGE.replace("count: usize", "count: u32"),
    );
    assert!(live.analyze(&mut w, "sensor", "normalize").is_err());
    assert!(live.program(&w, "sensor", "normalize").is_none());
    bind(&mut w, "sensor", "normalize", PAGE);
    assert!(live.analyze(&mut w, "sensor", "normalize").unwrap().rebuilt);
}

#[test]
fn code_generations_observe_byte_edits_and_typed_dependencies() {
    for width in [0, 1, 3] {
        let settings = Settings {
            width,
            ranges: true,
            assume_inputs: true,
            ..Default::default()
        };
        let mut w = project();
        let mut generator = Generator::default();
        let mut generation = 0;
        let mut pieces = vec![];
        let mut current = BODY.to_string();
        for step in 0..7 {
            match step {
                0 => {}
                1 => current = edit(&mut w, "sensor", &current, "count);", "count + 0);"),
                2 => bind(&mut w, "sensor", "normalize", &format!("{PAGE}\n")),
                3 => bind(&mut w, "sensor", "normalize", PAGE),
                4 => set(
                    &mut w,
                    "samples",
                    &DATA.replace("count: usize", "count: u32"),
                ),
                5 => set(&mut w, "samples", DATA),
                6 => current = edit(&mut w, "sensor", &current, "count + 0);", "count);"),
                _ => unreachable!(),
            }
            let update = generator
                .generate(&mut w, "sensor", "normalize", settings, generation)
                .unwrap();
            assert_eq!(update.reset, !matches!(step, 1 | 6));
            if update.reset {
                pieces.resize(update.total, Vec::new());
            }
            for (id, bytes) in update.chunks {
                pieces[id] = bytes;
            }
            generation = update.generation;
            let full = Generator::default()
                .generate(&mut w, "sensor", "normalize", settings, 0)
                .unwrap();
            assert_eq!(
                pieces,
                full.chunks.into_iter().map(|x| x.1).collect::<Vec<_>>()
            );
        }
    }
}

#[test]
fn original_bytes_are_recoverable_only_with_a_live_selection_ticket() {
    let page = "\nfn get(x:usize)->usize ensures result==x;\r\n";
    let body = "impl get {return x;}";
    let message=format!(
        "set 0 main {}\n{body}bind 1 main get {}\n{page}check 2 main get\nbindings 1\nunbind 2 main get\nbindings 1\nconfirm 1\ncheck 3 main get\nquit\n",
        body.len(),page.len());
    let mut output = Vec::new();
    pel_compiler::workspace::server::serve(message.as_bytes(), &mut output).unwrap();
    let reply = String::from_utf8(output).unwrap();
    assert!(
        reply.contains(&format!(
            "bindings 2 1 0 1\nbinding main get get 0 0\ncontract main get {}\n{page}",
            page.len()
        )),
        "{reply}"
    );
    assert!(reply.contains("stale 3\nstale 3\nerror 3 select"));
    assert!(reply.ends_with("missing contract for impl 'get'"));
}

#[test]
fn caller_checks_and_plain_image_restrictions_follow_project_dependencies() {
    let mut w = Workspace::default();
    let page = "fn value(x:usize)->usize stack 32 requires x<16 ensures result==x;";
    bind(&mut w, "api", "value", page);
    set(
        &mut w,
        "api",
        "use local: term; impl value {return term(x);}",
    );
    let helper = "fn term(x:usize)->usize{return x ^ 1;}";
    set(&mut w, "local", helper);
    set(
        &mut w,
        "client",
        "use api: value as take_value; pub fn run(x:usize)->usize{return take_value(x);}",
    );
    let options = arm64::Options {
        assume_inputs: true,
        ..Default::default()
    };
    let external = w.snapshot("api", "value").unwrap().compile(false).unwrap();
    let checked = |m: &pel_compiler::ir::Module| {
        let image = arm64::compile(m, &options).unwrap();
        let f = image.functions.iter().find(|s| s.name == "value").unwrap();
        image.text[f.offset..f.offset + f.size]
            .as_chunks::<4>()
            .0
            .contains(&0xd4200000u32.to_le_bytes())
    };
    assert!(!checked(&external));
    let mut session = Session::default();
    let mut current = helper.to_string();
    for (old, new, reset, plain) in [
        ("", "", true, true),
        ("x ^ 1", "x + \"x\"[0]", true, false),
        ("\"x\"", "\"y\"", false, false),
        ("x + \"y\"[0]", "x", true, true),
    ] {
        if !old.is_empty() {
            current = edit(&mut w, "local", &current, old, new);
        }
        let update = session.analyze(&mut w, "client", "run").unwrap();
        assert_eq!(update.rebuilt, reset);
        let program = session.program(&w, "client", "run").unwrap();
        let body = &program.graphs[program.find("value").unwrap()];
        let output = contracts::page(body, 32);
        if plain {
            assert_eq!(output.unwrap(), page);
        } else {
            assert!(output.unwrap_err().contains("static byte"));
        }
        let code = arm64::emit(program, &options).unwrap();
        assert!(checked(program));
        let cold = w.snapshot("client", "run").unwrap().compile(false).unwrap();
        assert_eq!(code, arm64::emit(&cold, &options).unwrap());
        assert_eq!(cold.obligations(), program.obligations());
        assert!(program.obligations().contains(page));
    }
}

#[test]
fn fresh_stores_in_a_bound_body_keep_distinct_authority() {
    let mut w = Workspace::default();
    set(
        &mut w,
        "store",
        "seal {
        struct Table[B]{initial:usize}
        struct Ticket[B]{price:usize}
        generative fn table[B](n:usize)->Table[B]{return Table[B]{initial:n};}
        fn issue[B](s:&Table[B])->Ticket[B]{return Ticket[B]{price:s.initial};}
        fn redeem[B](s:&Table[B],t:&Ticket[B])->usize{return t.price;}
    }",
    );
    let valid = "use store; impl total {
        let a=brand A in table(n);
        let b=brand B in table(n);
        let x=issue(a);
        let y=issue(b);
        return redeem(a,x)+redeem(b,y);
    }";
    let page = "fn total(n:usize)->usize requires n<=1024 ensures result==n+n;";
    bind(&mut w, "tickets", "total", page);
    set(&mut w, "tickets", valid);
    for share in [false, true] {
        let mut live = Session::default();
        let initial = live
            .analyze_with(&mut w, "tickets", "total", share)
            .unwrap();
        let wrong = edit(&mut w, "tickets", valid, "redeem(b,y)", "redeem(b,x)");
        let err = live
            .analyze_with(&mut w, "tickets", "total", share)
            .unwrap_err();
        assert!(err.contains("conflicting types"), "{err}");
        assert_eq!(
            err,
            w.snapshot("tickets", "total")
                .unwrap()
                .compile(share)
                .unwrap_err()
        );
        assert!(live.program(&w, "tickets", "total").is_none());
        edit(&mut w, "tickets", &wrong, "redeem(b,x)", "redeem(b,y)");
        let fixed = live
            .analyze_with(&mut w, "tickets", "total", share)
            .unwrap();
        assert!(fixed.rebuilt);
        assert_eq!(fixed.declarations, initial.declarations);
        assert!(live
            .program(&w, "tickets", "total")
            .unwrap()
            .obligations()
            .contains(page));
    }
}

#[test]
fn command_line_selects_the_requested_declaration_once() {
    let invoke = |extra: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_pel-compiler"))
            .current_dir("programs/sensor")
            .args([
                "page",
                "--select",
                "sensor",
                "normalize",
                "--entry",
                "normalize",
                "--import",
                "calibration.peli",
            ])
            .args(["sensor.pel", "samples.pel", "transform.pel", "wire.pel"])
            .args(extra)
            .output()
            .unwrap()
    };
    let pair = ["--bind", "sensor", "normalize", "sample.peli"];
    let ok = invoke(&pair);
    assert!(ok.status.success());
    assert_eq!(ok.stdout, PAGE.as_bytes());
    for (args, reason) in [
        (vec![], "missing contract"),
        (pair.repeat(2), "repeated binding"),
        (
            [pair, ["--bind", "other", "normalize", "sample.peli"]].concat(),
            "unused --bind",
        ),
        (
            vec!["--contract", "sample.peli"],
            "use --contract with the ordered source files",
        ),
    ] {
        let reply = invoke(&args);
        assert!(!reply.status.success() && reply.stdout.is_empty());
        assert!(String::from_utf8(reply.stderr).unwrap().contains(reason));
    }
}
