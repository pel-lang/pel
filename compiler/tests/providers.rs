use pel_compiler::{
    build, compile, contracts, proposal,
    workspace::{Session, Workspace},
};

const PARTS: &str = include_str!("../programs/parts.pel");
const ARENA: &str = concat!(
    include_str!("../programs/parts.pel"),
    include_str!("../programs/arena.pel")
);
const HEAP: &str = include_str!("../programs/heap.pel");
const PUSH: &str = include_str!("../programs/push.pel");
const BREADTH: &str = include_str!("../programs/breadth.pel");
const BOUNDED: &str = include_str!("../programs/bounded.pel");
const DYNAMIC: &str = include_str!("../programs/dynamic.pel");
const POOLED: &str = include_str!("../programs/pooled.pel");
const BASIC: &str = "
struct State { n:usize }
affine struct Lease { size:usize }
fn refund(s:&mut State,v:&mut Lease)->error { s.n=s.n-v.size; return 0; }
fn debit(s:&mut State,n:usize)->(Lease,error) finally refund {
    s.n=s.n+n; return (Lease{size:n},0);
}
pub fn run(n:usize)->(usize,error) ensures result<=n {
    let mut s=State{n:0};
    using k=debit(s,n)?;
    return (k.size,0);
}";

fn reject(text: &str, reason: &str) {
    for erased in [false, true] {
        let error = compile(text, &[], erased).expect_err("unexpected acceptance");
        assert!(error.contains(reason), "wanted {reason}, got {error}");
    }
}

#[test]
fn blocks_and_loop_exits_follow_lexical_scope() {
    let source = "
        fn keep[T](value: T) -> T {
            { let tmp = value; return tmp; }
        }
        pub fn pick(n: usize) -> usize {
            { let expired = 7; }
            let mut i = 0;
            while true {
                while true { break; }
                { if i == n { return keep(i); } }
                i = i + 1;
            }
        }
    ";
    build(source).unwrap();
    reject(
        &source.replace("return keep(i)", "return expired"),
        "expired",
    );
    reject(
        &source.replace("return keep(i);", "break;"),
        "missing return",
    );
    reject(
        &source.replace("i = i + 1;", "continue; i = i + 1;"),
        "unreachable",
    );
    reject("fn bad() -> usize { { break; } }", "outside a loop");
    reject(
        "fn bad() -> usize { while true { continue; } return 0; }",
        "unreachable",
    );
}

#[test]
fn finalizer_can_use_just_the_resource() {
    let source = "
    seal {
        affine struct Handle { id: usize }
        private fn finish(h: &mut Handle) -> error { return h.id; }
        fn open(n: usize) -> (Handle, error) finally finish {
            return (Handle { id: n }, 0);
        }
        fn next() -> (Handle, error) finally finish { return (Handle { id: 0 }, 0); }
    }
    pub fn run(n: usize) -> error {
        using first = next()?;
        using second = open(n + 1)?;
        return 0;
    }";
    let graph = build(source).unwrap();
    let calls = graph.obligations();
    assert!(calls.contains("to pel_local.finish"));
    for (before, after, reason) in [
        ("using first", "let first", "using binding"),
        ("&mut Handle", "&Handle", "compatible finalizer"),
        ("h: &mut Handle", "", "compatible finalizer"),
        (
            "-> error { return h.id;",
            "-> error with io { return h.id;",
            "compatible finalizer",
        ),
        (
            "using second",
            "let stolen = move(first); using second",
            "borrowed record",
        ),
    ] {
        reject(&source.replace(before, after), reason);
    }
}

#[test]
fn accounting_and_obligations() {
    let graph = build(BASIC).unwrap();
    let run = &graph.graphs[graph.find("run").unwrap()];
    let page = contracts::page(run, 256).unwrap();
    assert!(page.contains("result.0 <= n"));
    assert!(contracts::exact_result(run, 256).is_err());
    assert!(proposal::synthesize(run).is_err());
    assert!(graph.obligations().contains("to pel_local.refund"));
    let all = format!("{ARENA}{HEAP}{PUSH}{BREADTH}{BOUNDED}{DYNAMIC}{POOLED}");
    let graph = build(&all).unwrap();
    let inventory = graph.obligations();
    for name in ["bounded", "dynamic", "pooled"] {
        assert!(contracts::page(&graph.graphs[graph.find(name).unwrap()], 256).is_err());
    }
    for target in [
        "claim.",
        "relinquish.",
        "request.",
        "discard.",
        "acquire.",
        "restore.",
    ] {
        assert!(inventory.contains(&format!("to pel_local.{target}")));
    }
}

#[test]
fn resource_protocol_is_part_of_the_callable_type() {
    for (before, after, reason) in [
        ("using k", "let k", "using binding"),
        ("debit(s,n)?", "debit(s,n)", "fallible scoped call"),
        (" finally refund", "", "with a finalizer"),
        ("finally refund", "finally missing", "unknown finalizer"),
        ("v:&mut Lease", "v:&Lease", "compatible finalizer"),
        (
            "->error { s.n",
            "->error with alloc { s.n",
            "compatible finalizer",
        ),
        (
            "debit(s,n)?",
            "debit(State{n:0},n)?",
            "stable named context",
        ),
        (
            "return (k.size,0)",
            "let x=move(k); return (x.size,0)",
            "borrowed record",
        ),
    ] {
        reject(&BASIC.replace(before, after), reason);
    }
    let defs = format!("{ARENA}{PUSH}{BREADTH}{BOUNDED}");
    reject(
        &defs.replace("get: scoped fn", "get: fn"),
        "incompatible scoped lifetime",
    );
    reject(
        &defs.replace("fn claim[B,usize]", "fn claim[B,u8]"),
        "incompatible input types",
    );
    let inferred = build(&defs.replace("fn claim[B,usize]", "fn claim")).unwrap();
    assert_eq!(inferred.info(), build(&defs).unwrap().info());
    reject(
        &defs.replace("fn claim[B,usize]", "fn claim[B]"),
        "concrete operation",
    );
    reject(
        &defs.replace("fn reshape[B,usize]", "fn relinquish[B,usize]"),
        "private to its seal",
    );
    reject(
        &defs.replace("grow: fn(&mut P", "grow: fn(&P"),
        "incompatible input types",
    );
    reject(&format!("{BASIC} fn borrow[P](p:&mut P)->error{{return 0;}} fn fail_type()->error{{borrow[usize](1)?;return 0;}}"), "requires an editable place");
}

#[test]
fn lease_neither_escapes_nor_authorizes_unrelated_storage() {
    let source = format!(
        "{ARENA}
    pub fn demo(buf:&mut[u8],tags:&mut[u8],other:&mut[u8],spare:&mut[u8])->(usize,error){{
        let mut p=brand A in arena[u8](buf,tags)?;
        let mut q=brand Z in arena[u8](other,spare)?;
        using k=claim[A,u8](p,2)?;
        let mut x=access[A,u8](p,k)?;
        x[0]=4;
        return (x[0],0);
    }}"
    );
    compile(&source, &[], true).unwrap();
    for (edit, reason) in [
        ("reshape[A,u8](p,k,3)?;", "conflict"),
        ("using another=claim[A,u8](p,1)?;", "conflict"),
        ("let y=access[A,u8](p,k)?; let v=y[0];", "conflict"),
        ("let y=access[Z,u8](q,k)?;", "type or access mode mismatch"),
        ("let y=k.first;", "is sealed"),
        ("let y=move(k);", "borrowed record"),
        ("relinquish[A,u8](p,k)?;", "private to its seal"),
    ] {
        reject(&source.replace("x[0]=4;", edit), reason);
    }
    let escaping = source
        .replace("pub fn demo", "fn demo")
        .replace("->(usize,error)", "->(&mut[u8],error)")
        .replace("return (x[0],0)", "return (x,0)");
    reject(&escaping, "conflict");
    reject(
        &source
            .replace("x[0]=4;", "let y=allocate[Extent[A,u8]](1)?;")
            .replace("->(usize,error)", "->(usize,error) with alloc"),
        "without a zero constructor",
    );
}

#[test]
fn a_joint_loan_needs_distinct_leases_and_stable_backing() {
    let demo = format!(
        "{ARENA}
        pub fn run(n:usize)->(usize,error) with alloc {{
            let mut p=brand B in reservoir[usize](100)?;
            using a=acquire[B,usize](p,n)?;
            using b=acquire[B,usize](p,n)?;
            let pair=borrow_two[B,usize](p,a,b)?;
            pair.first[0]=42;
            return (pair.first[0]+pair.second[0],0);
        }}"
    );
    build(&demo).unwrap();
    reject(
        &demo.replace("(p,a,b)", "(p,a,a)"),
        "overlapping loans of an affine value",
    );
    reject(
        &demo.replace("pair.first[0]=42;", "expand[B,usize](p,a,n+1)?;"),
        "conflict",
    );
    reject(
        &demo.replace("pair.first[0]=42;", "let other=move(p);"),
        "moved or released",
    );
}

#[test]
fn shared_unwind_handles_owner_transfers_and_early_returns() {
    let samples = format!(
        "{PARTS}{HEAP}
    pub fn choose(n:usize)->(usize,error) with alloc {{
        let source=allocate[u8](n)?;
        let mut hp=brand B in heap[u8](8);
        using scratch=request[B,u8](hp,1)?;
        if n==1 {{
            let x=move(source);
            return (x[0],0);
        }}
        if n==2 {{ drop(source); fail 45; }}
        return (source[0],0);
    }}"
    );
    build(&samples).unwrap();
    reject(
        &samples.replace("let x=move(source)", "let x=move(scratch)"),
        "borrowed record",
    );
    let many = (0..48)
        .map(|i| format!("using p{i}=debit(s,1)?;"))
        .collect::<String>();
    let graph = build(&BASIC.replace(
        "using k=debit(s,n)?;",
        &format!("{many} using k=debit(s,n)?;"),
    ))
    .unwrap();
    assert!(graph.obligations().matches("to pel_local.refund").count() <= 98);
}

#[test]
fn repeated_typed_acquisitions_share_cleanup_for_the_same_exit() {
    let provider = BASIC.split_once("pub fn run").unwrap().0;
    for count in [4, 16, 48] {
        let guards = "using _=debit(s,1)?; audit(s)?;".repeat(count);
        let source = format!(
            "{provider}
            enum Status {{ error(usize), ok }}
            fn audit(s:&State)->Status {{ if s.n>600 {{ fail 0; }} return Status::ok; }}
            fn borrow_all(s:&mut State)->Status {{
                {guards}
                return Status::ok;
            }}"
        );
        let graph = build(&source).unwrap();
        let calls = graph.obligations().matches("to pel_local.refund").count();
        assert!(
            (count..=2 * count).contains(&calls),
            "{count} acquisitions generated {calls} calls"
        );
    }
}

#[test]
fn local_brands_cannot_reenter_through_static_arguments() {
    reject(
        &format!(
            "{ARENA}
        fn constant[B]()->usize{{return 1;}}
        fn start()->usize{{return 0;}}
        fn repeat[f:fn()->usize](x:&mut[u8],y:&mut[u8])->error{{
            let mut p=brand Live in arena[u8](x,y)?;
            repeat[fn constant[Live]](x,y)?;
            return 0;
        }}
        pub fn run(x:&mut[u8],y:&mut[u8])->error{{ repeat[fn start](x,y)?; return 0; }}
    "
        ),
        "pass a local brand back",
    );
}

#[test]
fn selected_edit_rechecks_finalizers_and_operation_types() {
    let mut w = Workspace::default();
    for (name, text) in [
        ("arena", ARENA.to_owned()),
        ("push", PUSH.to_owned()),
        ("breadth", format!("use push;\n{BREADTH}")),
        ("bounded", format!("use arena; use breadth;\n{BOUNDED}")),
    ] {
        w.set(w.revision(), name, &text).unwrap();
    }
    let mut session = Session::default();
    let snapshot = w.snapshot("bounded", "bounded").unwrap();
    let fresh = snapshot.compile(false).unwrap();
    session.analyze(&mut w, "bounded", "bounded").unwrap();
    assert_eq!(
        session.program(&w, "bounded", "bounded").unwrap().info(),
        fresh.info()
    );
    let original = "claim[B,usize]";
    let start = format!("use arena; use breadth;\n{BOUNDED}")
        .find(original)
        .unwrap();
    w.edit(
        w.revision(),
        "bounded",
        start..start + original.len(),
        "claim[B,u8]",
    )
    .unwrap();
    assert!(!w.current(&snapshot));
    let reason = session.analyze(&mut w, "bounded", "bounded").unwrap_err();
    assert!(reason.contains("incompatible input"), "{reason}");
    assert!(session.program(&w, "bounded", "bounded").is_none());
    let mut w = Workspace::default();
    let mut session = Session::default();
    w.set(w.revision(), "bank", BASIC).unwrap();
    session.analyze(&mut w, "bank", "run").unwrap();
    let original = "v:&mut Lease";
    let start = BASIC.find(original).unwrap();
    w.edit(
        w.revision(),
        "bank",
        start..start + original.len(),
        "v:&Lease",
    )
    .unwrap();
    assert!(session
        .analyze(&mut w, "bank", "run")
        .unwrap_err()
        .contains("compatible finalizer"));
    assert!(session.program(&w, "bank", "run").is_none());
}

#[test]
fn cleanup_and_generic_application_cannot_erase_permissions() {
    let source = include_str!("scoped.pel");
    build(source).unwrap();
    reject(
        &source.replace(
            "using packet = begin(a, 1)?;",
            "match try begin(a, 1) {ok(p) { } error(e) { fail e; }}",
        ),
        "using binding",
    );
    reject(
        &source.replace("using marker = begin(a, 2)?;", "let marker = begin(a, 2)?;"),
        "using binding",
    );
    reject(
        "struct Item{x:usize}
        fn ask[T](y:&mut T)->usize{return 1;}
        pub fn entry(x:&mut[u8])->usize{return ask[&mut[u8]](x);}",
        "must select a record",
    );
    build(
        "struct Box[T]{items:T} fn ask[T](x:T)->usize{return 0;}
        fn forward[T](x:&T)->usize{return ask[&T](x);}
        fn run(x:&Box[usize])->usize{return forward[Box[usize]](x);}",
    )
    .unwrap();
    reject(
        "struct Box[T]{items:T} fn ask[T](x:&T)->usize{return 0;}
        fn forward[T](x:&T)->usize{return ask[&T](x);}
        fn run(x:&Box[usize])->usize{return forward[Box[usize]](x);}",
        "must select a record",
    );
    reject(
        "struct Box[T]{items:T} fn ask[T](x:&T)->usize{return 0;}
        fn forward[T](x:&T)->usize{return ask[&mut T](x);}
        fn run(x:&Box[usize])->usize{return forward[Box[usize]](x);}",
        "must select a record",
    );
}
