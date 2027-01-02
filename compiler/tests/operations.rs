use pel_compiler::{
    build,
    workspace::{Generator, Settings, Workspace},
};

const PARTS: &str = include_str!("../programs/parts.pel");
const STABLE: &str = include_str!("../programs/stable.pel");
const REORDER: &str = include_str!("../programs/reorder.pel");

fn reject(text: &str, reason: &str) {
    let err = build(text).expect_err("expected rejection");
    assert!(err.contains(reason), "{err}, wanted {reason}");
}

#[test]
fn forward_through_helpers_and_recursive_calls() {
    let m = build(&format!("{PARTS}{STABLE}{REORDER}")).unwrap();
    for prefix in ["stable_sort", "merge_pass"] {
        for actual in ["ascending", "descending", "by_rank"] {
            let target = format!("pel_local.{prefix}.64.8.fn.{actual}");
            assert_eq!(m.graphs.iter().filter(|g| g.symbol() == target).count(), 1);
        }
    }
    let variants = "
    fn zero(n:usize)->usize{return 0;}
    fn one(n:usize)->usize{return 1;}
    fn cycle[f:fn(usize)->usize,g:fn(usize)->usize](n:usize)->usize {
        if n==0 {return f(n);}
        return cycle[fn g,fn f](n-1);
    }
    pub fn run(n:usize)->usize {return cycle[fn one,fn zero](n)+cycle[fn one,fn zero](n);}";
    assert_eq!(build(variants).unwrap().graphs.len(), 5);
}

#[test]
fn signature_checks_do_not_depend_on_reaching_a_call() {
    let caller = "
        fn guard[T,p:fn(&[T])->bool](n:usize)->usize{return n;}
        pub fn f(n:usize)->usize{return guard[u8,fn pred](n);}";
    for (definition, why) in [
        ("fn pred(x:&[u32])->bool{return true;}", "input types"),
        ("fn pred(x:&mut[u8])->bool{return true;}", "input types"),
        ("fn pred(x:&[u8])->usize{return 0;}", "result type"),
        (
            "fn pred(x:&[u8])->(bool,error){return (true,0);}",
            "result type",
        ),
        ("fn pred(x:&[u8])->bool with io{return true;}", "effects"),
        (
            "fn pred[T,U](x:&[T])->bool{return true;}",
            "cannot infer type argument 2 of 'pred'",
        ),
        (
            "seal {private fn pred(x:&[u8])->bool{return true;}}",
            "private to its seal",
        ),
        ("", "unknown operation"),
    ] {
        reject(&format!("{definition}{caller}"), why);
    }
    let good = format!("fn pred(x:&[u8])->bool{{return true;}}{caller}");
    let specialized = build(&good).unwrap();
    let inferred = build(&format!("fn pred[T](x:&[T])->bool{{return true;}}{caller}")).unwrap();
    assert_eq!(specialized.graphs.len(), inferred.graphs.len());
    assert!(inferred
        .graphs
        .iter()
        .any(|g| g.symbol() == "pel_local.pred.8"));
    reject(&good.replace(",fn pred", ""), "expects 1 operation");
    reject(
        &good.replace(",fn pred", ",fn pred,fn pred"),
        "expects 1 operation",
    );
    reject(&good.replace("p:fn(", "drop:fn("), "distinct operation");
    reject(&good.replace("fn guard", "pub fn guard"), "generic exports");
    reject(
        "pub fn bad[f:fn()->bool]()->bool{return f();}",
        "generic exports",
    );
}

#[test]
fn operation_keeps_effects_permissions_and_nominal_types() {
    let text="
        struct Element { value: usize }
        struct Other { value: usize }
        fn take_key(e:Element)->usize{return e.value;}
        fn transform[T,U,convert:fn(T)->U](x:T)->U{return convert(x);}
        pub fn read_key(n:usize)->usize{return transform[Element,u64,fn take_key](Element{value:n});}";
    build(text).unwrap();
    reject(&text.replace("e:Element", "e:Other"), "input types");
    let route = "
        fn select(x:&mut[u8],y:&mut[u8])->&mut[u8]{return x;}
        fn apply[T,get:fn(&mut[T],&mut[T])->&mut[T]](x:&mut[T],y:&mut[T])->&mut[T]{return get(x,y);}
        pub fn entry(x:&mut[u8],y:&mut[u8])->error{
            let view=apply[u8,fn select](x,y);
            y[0]=1;
            view[0]=2;
            return 0;
        }";
    build(route).unwrap();
    reject(&route.replace("{return x;}", "{return y;}"), "conflict");
    let fallible="
        fn fresh(n:usize)->(Buffer[u8],error) with alloc{let p=allocate[u8](n)?;return (move(p),0);}
        fn run[T, action:fn(usize)->(Buffer[T],error) with alloc](n:usize)->(usize,error) with alloc {
            let p=action(n)?;
            return (p.len(),0);
        }
        pub fn f(n:usize)->(usize,error) with alloc {return (run[u8,fn fresh](n)?,0);}";
    build(fallible).unwrap();
    reject(
        &fallible.replace("Buffer[T],error) with alloc", "Buffer[T],error)"),
        "effects",
    );
}

fn set(w: &mut Workspace, name: &str, code: &str) {
    w.set(w.revision(), name, code).unwrap();
}

#[test]
fn bound_operations_are_hygienic_under_aliases() {
    let mut w = Workspace::default();
    set(&mut w, "a", "pub fn local(x:usize)->usize{return x+5;}");
    set(&mut w, "b", "fn local(x:usize)->usize{return x+3;}");
    set(
        &mut w,
        "client",
        "use a: local as first;
    use b: local as second;
    fn both[local:fn(usize)->usize](n:usize)->usize {return first(n)+local(n);}
    pub fn entry(n:usize)->usize{return both[fn second](n);}",
    );
    let snap = w.snapshot("client", "entry").unwrap();
    let body = snap.source();
    assert!(body.contains("local_:fn("), "{body}");
    assert!(body.contains("local(n)+local_(n)"), "{body}");
    assert_eq!(snap.compile(false).unwrap().graphs.len(), 4);
}

#[test]
fn edits_to_static_arguments_bind_exact_implementations() {
    let mut w = Workspace::default();
    set(&mut w, "parts", PARTS);
    set(&mut w, "stable", &format!("use parts;\n{STABLE}"));
    let mut client = format!("use parts; use stable;\n{REORDER}");
    set(&mut w, "client", &client);
    let cfg = Settings {
        width: 1,
        ..Settings::default()
    };
    let mut g = Generator::default();
    let mut state = vec![];
    let mut generation = 0;
    for (label, from, to, delta) in [
        ("open", "", "", 0),
        ("body", "< (y >> 32)", "<= (y >> 32)", 1),
        ("generic", "if i == mid", "if mid == i", 3),
        ("swap", "fn ascending](rank", "fn descending](rank", 0),
        (
            "remove",
            "fn descending](rank, parts",
            "fn ascending](rank, parts",
            0,
        ),
        ("refuse", "y: u64) -> bool", "y: u8) -> bool", 0),
        ("repair", "y: u8) -> bool", "y: u64) -> bool", 0),
    ] {
        if !from.is_empty() {
            let (module, text) = if label == "generic" {
                ("stable", format!("use parts;\n{STABLE}"))
            } else {
                ("client", client.clone())
            };
            let at = text.find(from).unwrap();
            w.edit(w.revision(), module, at..at + from.len(), to)
                .unwrap();
            if module == "client" {
                client.replace_range(at..at + from.len(), to);
            }
        }
        let r = g.generate(&mut w, "client", "reorder", cfg, generation);
        let mut fresh = Generator::default();
        let current = fresh.generate(&mut w, "client", "reorder", cfg, 0);
        if label == "refuse" {
            let error = r.unwrap_err();
            assert_eq!(error, current.unwrap_err());
            assert!(error.contains("incompatible input"), "{error}");
            continue;
        }
        let r = r.unwrap();
        generation = r.generation;
        if delta > 0 {
            assert!(!r.reset, "{label}");
            assert_eq!(r.chunks.len(), delta, "{label}");
        } else {
            assert!(r.reset, "{label}");
        }
        if r.reset {
            state = vec![Vec::new(); r.total];
        }
        for (i, text) in r.chunks {
            state[i] = text;
        }
        let all = current
            .unwrap()
            .chunks
            .into_iter()
            .map(|(_, text)| text)
            .collect::<Vec<_>>();
        assert_eq!(all, state, "{label}");
    }
}

#[test]
fn selected_operations_can_consume_owners_and_borrow_slices() {
    let owners = "
        fn apply[T, cost:fn(T)->usize with alloc](x:T)->usize with alloc {
            return cost(move(x));
        }
        fn measure(value:Buffer[u16])->usize with alloc {return value.len();}
        pub fn probe(n:usize)->(usize,error) with alloc{
            let items=allocate[u16](n)?;
            return (apply[Buffer[u16],fn measure](move(items)),0);
        }";
    build(owners).unwrap();
    reject(
        &owners.replace("value:Buffer[u16]", "value:Buffer[u32]"),
        "incompatible input",
    );
    reject(
        &owners.replace("move(items)),0", "move(items))+items.len(),0"),
        "moved or released",
    );
    let views = "
        fn forward[T,pick:fn(T)->usize](v:T)->usize{return pick(v);}
        fn length(v:&[u8])->usize{return v.len();}
        pub fn size(v:&[u8])->usize{return forward[&[u8],fn length](v);}";
    build(views).unwrap();
    reject(
        &views.replace("fn length(v:&[u8])", "fn length(v:&mut[u8])"),
        "incompatible input",
    );
}

#[test]
fn recovery_and_byte_field_edits_are_compositional() {
    let stable = include_str!("../programs/stable.pel");
    let workspace = include_str!("../programs/workspace.pel");
    let client = include_str!("workspace.pel");
    let mut w = Workspace::default();
    let mut session = pel_compiler::workspace::Session::default();
    set(&mut w, "sort", stable);
    set(&mut w, "library", &format!("use sort;\n{workspace}"));
    for (from, to) in [
        ("", ""),
        ("le u32", "be u32"),
        ("le u32", "le u16"),
        ("le u32", "le Buffer[u8]"),
        ("rank.len() / 4", "rank.len() / 2"),
        ("fn precedes]", "fn natural]"),
        ("values, spare)?", "values, values)?"),
        ("", ""),
    ] {
        let app = client.replace(from, to);
        set(&mut w, "app", &format!("use library;\n{app}"));
        let got = session.analyze(&mut w, "app", "by_rank");
        let live = session.program(&w, "app", "by_rank");
        let fresh = w.snapshot("app", "by_rank").and_then(|s| s.compile(true));
        let accepted = !matches!(to, "le Buffer[u8]" | "fn natural]" | "values, values)?");
        assert_eq!(fresh.is_ok(), accepted, "{to} {:?}", fresh.as_ref().err());
        if let Ok(current) = fresh {
            got.unwrap();
            let options = pel_compiler::arm64::Options {
                ranges: true,
                ..Default::default()
            };
            assert_eq!(
                pel_compiler::arm64::emit(live.unwrap(), &options),
                pel_compiler::arm64::emit(&current, &options)
            );
        } else {
            got.unwrap_err();
            assert!(live.is_none());
        }
    }
}

#[test]
fn function_arguments_can_specialize_to_loans() {
    let loans = "
        struct Row { index:usize, data:Buffer[u8] }
        fn apply[T, op:fn(T)->usize](x:T)->usize { return op(x); }
        fn pass[T](x:T)->usize { return x.index; }
        fn bump(x:&mut Row)->usize { x.index=x.index+1; return x.index; }
        fn size(x:&mut Buffer[u8])->usize { return x.len(); }
        fn both[T](x:T, y:T)->usize { return x.index + y.index; }
        fn run(x:&mut Row)->usize {
            let first=apply[&Row, fn pass[&Row]](x);
            let second=apply[&mut Row, fn bump](x);
            let n=apply[&mut Buffer[u8], fn size](x.data);
            return first+second+n+both[&Row](x,x);
        }";
    let module = build(loans).unwrap();
    for suffix in ["ref.Row", "unique.Row", "edit.8"] {
        assert!(module
            .graphs
            .iter()
            .any(|g| g.symbol().contains(&format!(".apply.{suffix}."))));
    }
    for (before, after, why) in [
        (
            "both[&Row](x,x)",
            "both[&mut Row](x,x)",
            "conflicting arguments",
        ),
        (
            "apply[&mut Row, fn bump]",
            "apply[&Row, fn bump]",
            "incompatible input",
        ),
        (
            "fn run(x:&mut Row)",
            "fn run(x:&Row)",
            "expected &mut Row, found &Row",
        ),
        (
            "fn size(x:&mut Buffer[u8])",
            "fn size(x:&[u8])",
            "incompatible input",
        ),
    ] {
        reject(&loans.replace(before, after), why);
    }
}

#[test]
fn parameter_loans_do_not_supply_indexed_storage() {
    let head = "struct Row { index:usize } struct Box[T] { row:T }";
    build(&format!(
        "{head} fn f(x:Box[&Row])->usize {{return x.row.index;}}"
    ))
    .unwrap();
    for (body, why) in [
        ("fn f(x:&[Box[&Row]])->usize {return 0;}", "stored records"),
        (
            "fn keep[T](x:T)->usize {let b=Box[T]{row:x};return 1;}
          fn f(x:&Row)->usize {return keep[&Row](x);}",
            "indexed element",
        ),
        (
            "fn keep[T](x:T)->usize {let b=Box[T]{row:x};return 1;}
          fn f(x:&mut Buffer[u8])->usize {return keep[&mut Buffer[u8]](x);}",
            "indexed element",
        ),
        (
            "fn keep[T](x:T)->T{return x;}
          fn f(x:&Row)->usize {let y=keep[&Row](x);return 0;}",
            "indexed element",
        ),
        (
            "fn keep[T](x:T)->T{return x;}
          fn f(x:&mut Buffer[u8])->usize {let y=keep[&mut Buffer[u8]](x);return 0;}",
            "indexed element",
        ),
    ] {
        reject(&format!("{head} {body}"), why);
    }
}
