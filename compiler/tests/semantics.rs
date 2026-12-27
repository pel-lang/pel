use pel_compiler::{
    arm64::{self, Options},
    compile,
    workspace::{Session, Workspace},
};

const COPY: &str = include_str!("typed.pel");

fn reject(source: &str, reason: &str) {
    for share in [false, true] {
        let error = compile(source, &[], share).expect_err("expected rejection");
        assert!(error.contains(reason), "{error}, expected {reason}");
    }
}

fn same(full: &str, short: &str) {
    for share in [false, true] {
        let explicit = compile(full, &[], share).unwrap();
        let inferred = compile(short, &[], share).unwrap();
        assert_eq!(explicit.info(), inferred.info());
        for ranges in [false, true] {
            let options = Options {
                ranges,
                ..Default::default()
            };
            assert_eq!(
                arm64::emit(&explicit, &options),
                arm64::emit(&inferred, &options)
            );
        }
    }
}

#[test]
fn generic_factory_returns_an_owner_with_metadata() {
    let full = COPY
        .replace(
            "duplicate[fn measured]",
            "duplicate[u16,Stamp,fn measured[u16]]",
        )
        .replace("duplicate[fn counted]", "duplicate[X,usize,fn counted[X]]")
        .replace("again(first.", "again[u16](first.");
    same(&full, COPY);
    reject(
        &COPY.replace(
            "return (move(saved), 0);",
            "let lost=move(saved); return (move(saved),0);",
        ),
        "moved or released",
    );
    reject(
        &COPY.replace(
            "make: fn(usize) -> (Packet[T,M], error) with alloc",
            "make: fn(usize) -> (Packet[T,M], error)",
        ),
        "incompatible effects",
    );
    reject(
        &COPY.replace("fn measured](input)", "fn measured[u8]](input)"),
        "conflicting types",
    );
}

#[test]
fn occurs_check_tracks_links_across_multiple_operation_signatures() {
    let direct = "
    struct Wrap[T]{ value:T }
    fn lift[T](x:T)->Wrap[T]{return Wrap[T]{value:x};}
    fn use_op[A,f:fn(A)->A]()->usize{return 0;}
    pub fn run()->usize{return use_op[fn lift]();}";
    reject(direct, "infinite type");
    let two = direct
        .replace("A,f:fn(A)->A", "A,B,f:fn(A)->B,g:fn(B)->A")
        .replace("[fn lift]", "[fn lift,fn lift]");
    reject(&two, "infinite type");
    let chain = two.replace("Wrap[T]{return Wrap[T]{value:x};}", "T{return x;}");
    reject(&chain, "cannot infer");
    compile(
        &chain.replace("[fn lift,fn lift]", "[fn lift[u32],fn lift]"),
        &[],
        false,
    )
    .unwrap();
}

#[test]
fn independent_selection_variables_preserve_nested_views() {
    let source="
    struct Meta[A,B]{tag:A, extra:B}
    fn inspect[Z](input:&[Meta[Z,u16]])->usize{return input.len();}
    fn pair[A,B,C,D,first:fn(&[Meta[A,B]])->usize,second:fn(&[Meta[C,D]])->usize](x:A,y:C)->(usize,error) with alloc {
        let a=allocate[Meta[A,B]](1)?;
        let b=allocate[Meta[C,D]](2)?;
        return (first(a)+second(b),0);
    }
    pub fn run(x:u8,y:u32)->(usize,error) with alloc {return (pair[fn inspect,fn inspect](x,y)?,0);}";
    let full = source.replace(
        "pair[fn inspect,fn inspect]",
        "pair[u8,u16,u32,u16,fn inspect[u8],fn inspect[u32]]",
    );
    same(&full, source);
    reject(
        &source.replace("input:&[Meta", "input:&mut [Meta"),
        "cannot infer",
    );
    reject(
        &full.replace("input:&[Meta", "input:&mut [Meta"),
        "incompatible input types",
    );
}

#[test]
fn two_selected_operations_exchange_partial_nominal_bindings() {
    let source = "
    struct Pair[A,B]{x:A,y:B}
    fn leaf[T](x:Pair[T,u16])->T{return x.x;}
    fn swap[T](p:Pair[T,u32])->Pair[u32,T]{return Pair[u32,T]{x:p.y,y:p.x};}
    fn apply[A,B,C,fetch:fn(Pair[B,C])->B,flip:fn(Pair[A,B])->Pair[B,A]](x:A)->usize{return 7;}
    pub fn run(x:u8)->usize{return apply[fn leaf,fn swap](x);}";
    let full = source.replace(
        "apply[fn leaf,fn swap]",
        "apply[u8,u32,u16,fn leaf[u32],fn swap[u8]]",
    );
    same(&full, source);
    reject(
        &source.replace("Pair[u32,T]{return", "Pair[u8,T]{return"),
        "conflicting types",
    );
}

#[test]
fn interleaved_fresh_identities_do_not_collapse_during_equation_solving() {
    let source = "
    seal {
        struct Store[B]{ initial:usize }
        struct Ticket[B,V]{ payload:V }
        generative fn issuer[B](n:usize)->Store[B]{return Store[B]{initial:n};}
        fn placeholder[B]()->Ticket[B,u32]{return Ticket[B,u32]{payload:0};}
        fn read_ticket[B,T](s:&Store[B],t:&Ticket[B,T])->T{return t.payload;}
    }
    fn make[B,V,create:fn()->Ticket[B,V]](s:&Store[B])->Ticket[B,V]{return create();}
    pub fn probe(n:usize)->usize{
        let a=brand A in issuer(n);
        let b=brand B in issuer(n);
        let h=make[fn placeholder](a);
        let k=make[fn placeholder](b);
        return read_ticket(a,h)+read_ticket(b,k);
    }";
    let full = source
        .replace(
            "make[fn placeholder](a)",
            "make[A,u32,fn placeholder[A]](a)",
        )
        .replace(
            "make[fn placeholder](b)",
            "make[B,u32,fn placeholder[B]](b)",
        )
        .replace("read_ticket(a,h)", "read_ticket[A,u32](a,h)")
        .replace("read_ticket(b,k)", "read_ticket[B,u32](b,k)");
    same(&full, source);
    reject(
        &source.replace("read_ticket(b,k)", "read_ticket(b,h)"),
        "conflicting types",
    );
    reject(
        &source.replace("fn placeholder[B]()", "private fn placeholder[B]()"),
        "private to its seal",
    );
    reject(&source.replace("read_ticket(b,k)", "k.payload"), "sealed");
}

#[test]
fn symbolic_replay_depends_on_the_selected_signature_and_nominal_owner() {
    let library = "
    struct Node[A,B]{value:A,stamp:B}
    fn use_node[T,E,fetch:fn(&Node[T,E])->usize](v:T)->usize{return 1;}";
    let maker = "use data: Node; fn fetch[T](x:&Node[T,u16])->usize{return x.stamp;}";
    let client = "use data: use_node; use ops: fetch;
    pub fn run(x:u8)->usize{let a:u8=x;return use_node[fn fetch](a);}";
    let mut w = Workspace::default();
    for (name, text) in [("data", library), ("ops", maker), ("app", client)] {
        w.set(w.revision(), name, text).unwrap();
    }
    let mut live = Session::default();
    let mut text = client.to_owned();
    let mut provider = maker.to_owned();
    for (module, before, after, expected) in [
        ("", "", "", Some(true)),
        ("app", "u8=x", "u8=x+1", Some(false)),
        ("app", "u8=x+1", "u32=x+1", Some(true)),
        ("ops", "u16])->usize", "u32])->usize", Some(true)),
        ("ops", "fetch[T]", "fetch[T,H]", None),
        ("ops", "fetch[T,H]", "fetch[T]", Some(true)),
        ("app", "u32=x+1", "u8=x", Some(true)),
        ("ops", "u32])->usize", "u16])->usize", Some(true)),
    ] {
        if !module.is_empty() {
            let source = if module == "app" {
                &mut text
            } else {
                &mut provider
            };
            let start = source.find(before).unwrap();
            let range = start..start + before.len();
            w.edit(w.revision(), module, range.clone(), after).unwrap();
            source.replace_range(range, after);
        }
        let update = live.analyze(&mut w, "app", "run");
        let mut fresh = Workspace::default();
        for (name, source) in [
            ("data", library),
            ("ops", provider.as_str()),
            ("app", text.as_str()),
        ] {
            fresh.set(fresh.revision(), name, source).unwrap();
        }
        let check = fresh.snapshot("app", "run").unwrap().compile(false);
        assert_eq!(
            update.as_ref().ok().map(|r| r.rebuilt),
            expected,
            "{after}, {update:?}"
        );
        if expected.is_some() {
            let current = live.program(&w, "app", "run").unwrap();
            assert_eq!(
                arm64::emit(current, &Options::default()),
                arm64::emit(&check.unwrap(), &Options::default())
            );
        } else {
            assert_eq!(update.unwrap_err(), check.unwrap_err());
            assert!(live.program(&w, "app", "run").is_none());
        }
    }
}

#[test]
fn arity_and_equation_sites_have_specific_diagnostics() {
    reject(
        "fn pass[T](x:T)->T{return x;} pub fn f()->usize{return pass();}",
        "wrong number of inputs to 'pass'",
    );
    reject("fn by[T,k:fn(T)->T](x:T)->T{return k();} fn id[T](x:T)->T{return x;} pub fn f()->usize{return by[fn id](1);}", "wrong number of inputs to 'k'");
    reject("fn shift(v:u8)->u32{return v;} fn use_op[T,f:fn(T)->T]()->usize{return 0;} pub fn f()->usize{return use_op[fn shift]();}", "from operation 1 input 1 and operation 1 result");
}

#[test]
fn explicit_operations_retain_instance_dependent_checks() {
    let good = "
        fn id[T](x:T)->T{return x;}
        fn convert[A,B,op:fn(A)->B](x:A)->B{return op(x);}
        fn forward[P,Q](x:P)->Q{return convert[P,Q,fn id[P]](x);}
        pub fn run(n:u8)->usize{return forward[u8,u8](n);}";
    compile(good, &[], false).unwrap();
    reject(
        &good.replace("forward[u8,u8]", "forward[u8,u16]"),
        "incompatible result type",
    );
}

#[test]
fn operation_aliases_with_equal_headers_preserve_declaration_identity() {
    let library = "
        struct Product[A,B]{value:A,stamp:B}
        fn apply[A,B,create:fn(A)->Product[A,B]](x:A)->usize{let p=create(x);return p.stamp;}";
    let a = "use product: Product; fn produce[T](x:T)->Product[T,u8]{return Product[T,u8]{value:x,stamp:1};}";
    let b = a.replace("stamp:1", "stamp:2");
    let app = "use product: apply; use a: produce as left; use b: produce as right;
        pub fn run(n:usize)->usize{return apply[fn left](n)*10+apply[fn right](n);}";
    let mut w = Workspace::default();
    for (name, text) in [
        ("product", library),
        ("a", a),
        ("b", b.as_str()),
        ("app", app),
    ] {
        w.set(w.revision(), name, text).unwrap();
    }
    let mut session = Session::default();
    session.analyze(&mut w, "app", "run").unwrap();
    let before = arm64::emit(
        session.program(&w, "app", "run").unwrap(),
        &Options::default(),
    );
    let old = "left](n)*10+apply[fn right";
    let new = "right](n)*10+apply[fn left";
    let start = app.find(old).unwrap();
    w.edit(w.revision(), "app", start..start + old.len(), new)
        .unwrap();
    let updated = session.analyze(&mut w, "app", "run").unwrap();
    assert!(updated.rebuilt);
    let after = arm64::emit(
        session.program(&w, "app", "run").unwrap(),
        &Options::default(),
    );
    let fresh = w.snapshot("app", "run").unwrap().compile(false).unwrap();
    assert_eq!(after, arm64::emit(&fresh, &Options::default()));
    assert_ne!(before, after);
}
