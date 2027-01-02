pub mod support;

use pel_compiler::workspace::{Session, Workspace};
use pel_compiler::{arm64, compile};

const EXAMPLE: &str = include_str!("instantiated_values.pel");

fn refusal(source: &str, why: &str) {
    for share in [false, true] {
        let error = compile(source, &[], share).expect_err(source);
        assert!(error.contains(why), "{source}\n{error}, expected {why}");
    }
}

#[test]
fn concrete_targets_and_selectors_follow_the_complete_type() {
    for share in [false, true] {
        let module = compile(EXAMPLE, &[], share).unwrap();
        for name in [
            "hash",
            "same",
            "alternate",
            "before",
            "unwrap",
            "owns_storage",
        ] {
            let prefix = format!("pel_local.{name}.");
            let lifts = format!("pel_local.lift..{name}.");
            for symbol in [prefix, lifts] {
                let count = module
                    .graphs
                    .iter()
                    .filter(|g| g.symbol().starts_with(&symbol))
                    .count();
                assert_eq!(count, 2, "{symbol}");
            }
        }
        let options = arm64::Options {
            entry: Some("main"),
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for make in [arm64::compile, arm64::compile_without_search] {
            support::run(&make(&module, &options).unwrap(), "");
        }
    }
    for (from, to) in [
        ("fn same[A]", "fn same[B]"),
        ("first.key(a)", "first.key(b)"),
        ("fn replace[Peer[A]]", "fn replace[Peer[B]]"),
    ] {
        refusal(&EXAMPLE.replace(from, to), "record");
    }
    refusal(
        &EXAMPLE.replace("fn hash[A]", "fn alternate[A]"),
        "private to its seal",
    );
}

#[test]
fn explicit_type_arguments_are_required_at_every_site() {
    let body = "fn id[T](n:T)->T{return move(n);}
        fn valid()->usize{let f=fn id[usize];return f(2);}";
    for (value, why) in [
        ("fn id", "explicit type argument, got 0"),
        ("fn id[usize,usize]", "explicit type argument, got 2"),
        ("fn valid[usize]", "explicit type arguments, got 1"),
        ("fn id[usize,fn valid]", "only type arguments"),
    ] {
        refusal(&format!("{body}\nfn bad[T](){{let f={value};}}"), why);
    }
    for (source, why) in [
        ("fn map[T,op:fn(T)->T](x:T)->T{return op(x);} fn bad(){let f=fn map[usize];}", "operation parameters"),
        ("fn map[T,op:fn(T)->T](x:T)->T{let f=fn op;return f(x);}", "concrete named function"),
        ("seal {struct Key[S]{n:usize} generative fn new[S]()->Key[S]{return Key[S]{n:2};}} fn bad(){let f=fn new[usize];}", "generative function"),
        ("affine struct Handle{n:usize} fn close(h:&mut Handle)->error{return 0;} fn start[T]()->(Handle,error) finally close {return (Handle{n:1},0);} fn bad(){let f=fn start[usize];}", "finalizer"),
        (r#"unsafe extern "C" fn raw(n:usize)->usize with io = "some_function"; fn bad(){let f=fn raw;}"#, "external function"),
    ] {
        refusal(source, why);
    }
}

#[test]
fn callback_edges_obey_specialization_limits() {
    let recursive = "struct Box[T]{item:T}
        fn step[T]()->usize{let f=fn step[Box[T]];return 1;}";
    let unused = compile(recursive, &[], false).unwrap();
    assert!(unused.graphs.is_empty());
    refusal(
        &format!("{recursive} fn run()->usize{{return step[u8]();}}"),
        "grow on a recursive path",
    );
    refusal(
        "seal {
            struct Name[S]{id:usize}
            generative fn fresh[S]()->Name[S]{return Name[S]{id:1};}
        }
        fn start[T]()->usize{
            let one=brand A in fresh();
            let op=fn start[A];
            return 0;
        }
        fn run()->usize{return start[usize]();}",
        "pass a local brand back",
    );
}

#[test]
fn effects_owners_and_returned_loans_survive_specialization() {
    let borrowed = "
        fn suffix[T](v:&mut [T])->&mut [T]{return v[1..];}
        fn size(v:&mut [u8])->usize{
            let tail=fn suffix[u8];
            let live=tail(v);
            return live.len();
        }";
    compile(borrowed, &[], false).unwrap();
    refusal(
        &borrowed.replace("return live", "v[0]=1;return live"),
        "conflicts with live view",
    );
    refusal(
        "fn inspect[T](x:&mut T)->usize{return 0;}
        fn read_only(){let op:fn(&usize)->usize=fn inspect[usize];}",
        "incompatible record",
    );
    refusal(
        "fn log[T](x:T)->error with io{return 0;}
        fn send()->error{let op=fn log[usize];return op(1);}",
        "needs Io effects",
    );
    refusal(
        "fn consume[T](x:Buffer[T])->usize with alloc{return x.len();}
        fn run()->(usize,error) with alloc{
            let f=fn consume[u8];
            let bytes=allocate[u8](10)?;
            return (f(move(bytes))+bytes.len(),0);
        }",
        "moved or released",
    );
}

#[test]
fn references_in_parameter_types_do_not_become_stored_or_returned_loans() {
    let library = "struct A{n:usize} struct Box[T]{v:T}
        fn inspect[T](x:T)->usize{return x.n;}
        fn edit[T](x:T,y:T)->error{return 0;}
        fn identity[T](x:T)->T{return move(x);}
        fn store[T](x:T)->Box[T]{return Box[T]{v:move(x)};}";
    for (body, why) in [
        (
            "let f:fn(&A)->usize=fn inspect[&mut A];",
            "different function signatures",
        ),
        (
            "let f:fn(A)->usize=fn inspect[&A];",
            "different function signatures",
        ),
        ("let f=fn identity[&A];", "indexed element"),
        ("let f=fn store[&A];", "indexed element"),
        ("let f=fn edit[&mut A];f(a,a)?;", "conflicting arguments"),
    ] {
        refusal(
            &format!("{library} fn run(a:&mut A)->error{{{body} return 0;}}"),
            why,
        );
    }
}

#[test]
fn returned_origins_remain_distinct_across_branded_dispatchers() {
    let source = "seal {
            struct Key[S]{n:usize}
            generative fn key[S]()->Key[S]{return Key[S]{n:0};}
        }
        fn left[S](k:Key[S],a:&[u8],b:&[u8])->&[u8]{return a;}
        fn right[S](k:Key[S],a:&[u8],b:&[u8])->&[u8]{return b;}
        fn choose(a:&[u8],b:&[u8])->usize{
            let first=brand A in key();
            let second=brand B in key();
            let f=fn left[A];
            let g=fn right[B];
            return f(first,a,b).len()+g(second,a,b).len();
        }";
    for share in [false, true] {
        compile(source, &[], share).unwrap();
    }
    let shared = source
        .replace("right[B]", "right[A]")
        .replace("g(second", "g(first");
    for share in [false, true] {
        compile(&shared, &[], share).unwrap();
    }
    refusal(
        &shared
            .replace("b:&[u8])->usize", "b:&mut[u8])->usize")
            .replace(
                "return f(first,a,b).len()",
                "let v=f(first,a,b);b[0]=0;return v.len()",
            ),
        "conflicts",
    );
}

#[test]
fn unrelated_callbacks_do_not_prevent_brand_sharing() {
    let source = "seal {
            struct Key[S]{n:usize}
            generative fn key[S]()->Key[S]{return Key[S]{n:0};}
        }
        fn identity[T](x:T)->T{return move(x);}
        fn run()->usize{
            let first=brand A in key();
            let second=brand B in key();
            let f=fn identity[usize];
            return f(7);
        }";
    for (share, count) in [(false, 2), (true, 1)] {
        let m = compile(source, &[], share).unwrap();
        assert_eq!(
            m.graphs
                .iter()
                .filter(|g| g.symbol().starts_with("pel_local.key."))
                .count(),
            count
        );
    }
}

#[test]
fn imported_specializations_after_edits_match_fresh_selection() {
    let library = "seal {
        struct Key[S]{id:usize}
        generative fn key[S](n:usize)->Key[S]{return Key[S]{id:n};}
        fn number[S](k:Key[S])->usize{return k.id;}
        fn doubled[S](k:Key[S])->usize{return k.id*2;}
        private fn hidden[S](k:Key[S])->usize{return k.id+3;}
    }";
    for share in [false, true] {
        let mut workspace = Workspace::default();
        let mut session = Session::default();
        let mut main = "use ids;
            pub fn run(n:usize)->usize{
                let a=brand A in key(n);
                let b=brand B in key(n+1);
                let first=fn number[A];
                let second=fn number[B];
                return first(a)+second(b);
            }"
        .to_owned();
        workspace.set(workspace.revision(), "ids", library).unwrap();
        workspace
            .set(workspace.revision(), "client", &main)
            .unwrap();
        for (from, to, allowed) in [
            ("", "", true),
            ("number[A]", "doubled[A]", true),
            ("number[B]", "doubled[A]", false),
            ("second=fn doubled[A]", "second=fn doubled[B]", true),
            ("doubled[B]", "hidden[B]", false),
            ("hidden[B]", "number[B]", true),
        ] {
            if !from.is_empty() {
                let at = main.find(from).unwrap();
                let range = at..at + from.len();
                workspace
                    .edit(workspace.revision(), "client", range.clone(), to)
                    .unwrap();
                main.replace_range(range, to);
            }
            let expected = workspace
                .snapshot("client", "run")
                .and_then(|s| s.compile(share));
            let update = session.analyze_with(&mut workspace, "client", "run", share);
            let current = session.program(&workspace, "client", "run");
            if allowed {
                update.unwrap();
                let fresh = expected.unwrap();
                assert_eq!(format!("{fresh:?}"), format!("{:?}", current.unwrap()));
            } else {
                assert_eq!(update.unwrap_err(), expected.unwrap_err());
                assert!(current.is_none());
            }
        }
    }
}
