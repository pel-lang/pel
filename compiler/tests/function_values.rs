mod support;

use pel_compiler::{arm64, build};

const BODY: &str = include_str!("function_values.pel");

#[test]
fn pass_choose_store_and_invoke() {
    let program = build(BODY).unwrap();
    for linux in [false, true] {
        let options = arm64::Options {
            ranges: true,
            linux,
            ..Default::default()
        };
        for image in [
            arm64::compile(&program, &options).unwrap(),
            arm64::compile_without_search(&program, &options).unwrap(),
        ] {
            support::function(&image, "keep", false, &[]);
            if linux == cfg!(target_os = "linux") {
                support::run(&image, include_str!("function_values.c"));
            } else {
                image.encode(linux).unwrap();
            }
        }
    }
}

fn refusal(source: &str, why: &str) {
    let error = build(source).expect_err(source);
    assert!(error.contains(why), "{source}\n{error}, expected {why}");
}

#[test]
fn effects_authority_and_access_are_part_of_the_type() {
    for (source, why) in [
        ("fn f(x:usize)->usize{return x;} fn g()->usize {return f(3)(1);}", "expected a function value"),
        ("fn f(x:usize)->usize{return x;} fn g()->usize {let op=fn f;return op();}", "wrong number of inputs"),
        ("fn f(x:usize)->usize with io{return x;} fn g(x:usize)->usize {let op=fn f;return op(x);}", "needs Io effects"),
        ("fn f(x:usize)->usize with io{return x;} fn g()->usize {let op:fn(usize)->usize=fn f;return 1;}", "incompatible record"),
        ("fn f(x:usize)->(usize,error){return (x,0);} fn g()->usize {let op:fn(usize)->usize=fn f;return 1;}", "incompatible record"),
        ("fn f(x:&mut[u8])->usize{return 1;} fn g()->usize {let op:fn(&[u8])->usize=fn f;return 1;}", "incompatible record"),
        ("fn f(x:usize)->usize{return 1;} fn g()->usize {let op:fn(i64)->usize=fn f;return 1;}", "incompatible record"),
        ("fn f(x:&mut[u8])->usize{return 1;} fn g(a:&[u8])->usize {let op=fn f;return op(a);}", "expected &mut [u8], found &[u8]"),
        ("fn f(a:&mut[u8],b:&[u8])->error{return 0;} fn g(a:&mut[u8])->error {let op=fn f;return op(a,a);}", "conflicting arguments"),
        ("fn f[T](a:T)->T{return a;} fn g()->usize{let v=fn f;return 0;}", "explicit type argument"),
        ("seal {private fn f()->usize{return 1;}} fn g()->usize{let v=fn f;return v();}", "private to its seal"),
        ("seal {private fn f[T](x:T)->T{return x;} fn g()->usize{let v=fn f;return 0;}}", "explicit type argument"),
        ("fn main()->error{let op=fn main;return op();}", "program entry"),
        ("fn f()->usize{return 0;} fn g()->usize{let op=fn f;return op.selector;}", "sealed"),
        ("fn g()->usize{let op:fn()->usize=0;return 0;}", "expected a function value, found usize"),
        ("fn g()->error with alloc {let x=allocate[fn()->usize](1)?;return 0;}", "zero"),
        ("pub fn g(x:fn()->usize)->usize{return 0;}", "public ABI"),
        ("pub fn g(x:&[fn()->usize])->usize{return x.len();}", "sealed"),
    ] {
        refusal(source, why);
    }
}

#[test]
fn private_function_values_require_access_at_every_reference() {
    let inside = "seal {
        fn choose()->fn(usize)->usize{return fn bump;}
        private fn bump(n:usize)->usize{return n+1;}
        fn again()->fn(usize)->usize{return fn bump;}
    }";
    build(&format!(
        "{inside} fn run()->usize{{let op=choose();return op(3);}}"
    ))
    .unwrap();
    for outside in [
        "fn bad()->fn(usize)->usize{return fn bump;}",
        "seal {fn bad()->fn(usize)->usize{return fn bump;}}",
        "fn bad[T](v:T)->fn(usize)->usize{return fn bump;}",
        "fn bad()->usize{return bump(3);}",
    ] {
        refusal(
            &format!("{inside}\n{outside}"),
            "line 6: 'bump' is private to its seal",
        );
        refusal(
            &format!("{outside}\n{inside}"),
            "line 1: 'bump' is private to its seal",
        );
    }
}

#[test]
fn private_callbacks_preserve_effects_owners_and_loan_origins() {
    let consume = "
        seal {
            private fn length(b:Buffer[u8])->usize with alloc {return b.len();}
            fn measure()->fn(Buffer[u8])->usize with alloc {return fn length;}
        }
        fn run(n:usize)->(usize,error) with alloc {
            let b=allocate[u8](n)?;
            let op=measure();
            return (op(move(b)),0);
        }";
    build(consume).unwrap();
    refusal(
        &consume.replace("op(move(b))", "op(move(b))+b.len()"),
        "moved or released",
    );
    refusal(
        "seal {
            private fn emit()->error with io {return 0;}
            fn writer()->fn()->error with io {return fn emit;}
        }
        fn run()->error {let op=writer();return op();}",
        "needs Io effects",
    );
    let choose = "
        seal {
            private fn first(x:&[u8],y:&[u8])->&[u8]{return x;}
            private fn last(x:&[u8],y:&[u8])->&[u8]{return y;}
            fn which()->fn(&[u8],&[u8])->&[u8]{return fn first;}
            fn other(x:&[u8],y:&[u8])->&[u8]{return last(x,y);}
        }
        fn select(x:&[u8],y:&[u8])->&[u8]{let op=which();return op(x,y);}";
    build(choose).unwrap();
    let shared = choose.replace("return last(x,y);", "let op=fn last;return op(x,y);");
    build(&shared).unwrap();
    refusal(
        &format!("{shared} fn run(a:&[u8],b:&mut[u8])->usize{{let v=select(a,b);b[0]=0;return v.len();}}"),
        "conflicts",
    );
}

#[test]
fn loans_and_owners_reach_the_selected_body() {
    let transfer = "
        fn length(b:Buffer[u8])->usize with alloc {return b.len();}
        fn capacity(b:Buffer[u8])->usize with alloc {return b.len()*2;}
        fn run(n:usize)->(usize,error) with alloc {
            let b=allocate[u8](n)?;
            let mut op=fn length;
            if n>5 {op=fn capacity;}
            return (op(move(b)),0);
        }";
    build(transfer).unwrap();
    let contested = "
        fn first(x:&[u8], y:&[u8])->&[u8]{return x;}
        fn second(x:&[u8], y:&[u8])->&[u8]{return y;}
        fn forward(x:&[u8],y:&[u8],b:bool)->&[u8]{
            let mut op=fn first;
            if b {op=fn second;}
            return op(x,y);
        }";
    build(contested).unwrap();
    for target in ["x", "y"] {
        refusal(
            &format!(
                "{contested} fn run(x:&mut[u8],y:&mut[u8],b:bool)->usize{{
                let v=forward(x,y,b);{target}[0]=0;return v.len();}}"
            ),
            "conflicts",
        );
    }
    refusal(
        &transfer.replace("op(move(b))", "op(move(b))+b.len()"),
        "moved or released",
    );
    let borrowed = "
        fn a(v:&mut[u8])->&mut[u8] {return v;}
        fn b(v:&mut[u8])->&mut[u8] {return v[1..];}
        fn run(v:&mut[u8],x:bool)->usize {
            let mut op=fn a;
            if x {op=fn b;}
            let part=op(v);
            return part.len();
        }";
    build(borrowed).unwrap();
    refusal(
        &borrowed.replace("return part.len();", "v[0]=1;return part.len();"),
        "conflicts with live view",
    );
}
#[test]
fn module_rebinding_and_target_set_edits_agree_with_a_fresh_build() {
    use pel_compiler::workspace::{Generator, Settings, Workspace};
    let mut w = Workspace::default();
    for (module, extra) in [("a", 5), ("b", 9), ("c", 17)] {
        w.set(
            w.revision(),
            module,
            &format!("fn adjust(x:usize)->usize{{return x+{extra};}}"),
        )
        .unwrap();
    }
    let mut client = "use a: adjust as first;use b: adjust as second;use c: adjust as third;
        fn select(x:usize)->fn(usize)->usize{
            if x>10 {return fn first;}
            return fn second;
        }
        pub fn entry(x:usize)->usize{
            let adjust=select(x);
            return adjust(x);
        }"
    .to_string();
    w.set(w.revision(), "client", &client).unwrap();
    let cfg = Settings {
        width: 1,
        ..Default::default()
    };
    let mut g = Generator::default();
    let mut generation = 0;
    let mut state = vec![];
    for (from, to, bad) in [
        ("", "", false),
        ("fn first;", "fn third;", false),
        ("fn second;", "fn third;", false),
        ("fn third;", "fn first;", false),
        ("adjust(x);", "adjust(x,1);", true),
        ("adjust(x,1);", "adjust(x);", false),
        ("x>10", "x>23", false),
    ] {
        if !from.is_empty() {
            let at = client.find(from).unwrap();
            w.edit(w.revision(), "client", at..at + from.len(), to)
                .unwrap();
            client.replace_range(at..at + from.len(), to);
        }
        let r = g.generate(&mut w, "client", "entry", cfg, generation);
        let mut fresh = Generator::default();
        let now = fresh.generate(&mut w, "client", "entry", cfg, 0);
        if bad {
            let error = r.unwrap_err();
            assert!(error.contains("wrong number of inputs"));
            assert_eq!(error, now.unwrap_err());
            continue;
        }
        let r = r.unwrap();
        generation = r.generation;
        if r.reset {
            state = vec![Vec::new(); r.total];
        }
        for (i, text) in r.chunks {
            state[i] = text;
        }
        assert_eq!(
            now.unwrap()
                .chunks
                .into_iter()
                .map(|(_, text)| text)
                .collect::<Vec<_>>(),
            state,
            "{to}"
        );
    }
}
#[test]
fn callbacks_may_be_nested_and_specialized() {
    let source = "
        fn ident[T](x:T)->T {return move(x);}
        fn pass(x:usize)->usize{return x;}
        fn shift(x:usize)->usize{return x>>1;}
        fn load()->(fn(usize)->usize) with io {
            return ident[fn(usize)->usize](fn shift);
        }
        fn run(op:fn(usize)->usize,n:usize)->usize{return op(n);}
        fn outer(n:usize)->usize with io {
            let call=fn run;
            return call(load(),n)+call(fn pass,n);
        }
        fn status()->error{return 17;}
        fn once()->error{let f=fn status;return f();}
        fn fresh(n:usize)->(Buffer[u8],error) with alloc{
            let items=allocate[u8](n)?;
            return (move(items),0);
        }
        fn start(n:usize)->(usize,error) with alloc{
            let alloc_fn=fn fresh;
            let items=alloc_fn(n)?;
            return (items.len(),0);
        }";
    build(source).unwrap();
    refusal(
        &source.replace("outer(n:usize)->usize with io", "outer(n:usize)->usize"),
        "needs Io effects",
    );
}

#[test]
fn copying_a_callback_preserves_its_type_and_the_borrow_of_its_container() {
    for (extra, reason) in [
        (
            "fn bad(h:&Hook[usize])->Hook[usize]{return h;}",
            "cannot take ownership of a borrowed record",
        ),
        (
            "fn own(h:Hook[usize])->usize{return 0;}
             fn bad(h:&Hook[usize])->usize{return own(h);}",
            "record type or access mode mismatch",
        ),
        (
            "seal {struct Token{selector:usize}}
             fn bad(t:&Token)->Token{return t;}",
            "cannot take ownership of a borrowed record",
        ),
        (
            "fn bad(h:&Hook[usize])->usize{return h.run.selector;}",
            "sealed",
        ),
        (
            "fn bad(h:&Hook[usize])->fn(i64)->usize{return h.run;}",
            "incompatible record",
        ),
        (
            "fn bad(h:&Hook[usize])->error{h.run=fn double;return 0;}",
            "assignment requires a mutable place",
        ),
        (
            "fn set[T](dst:&mut T,src:T)->error{dst=move(src);return 0;}
             fn bad(h:&Hook[usize])->error{return set(h.run,fn double);}",
            "record type or access mode mismatch",
        ),
        (
            "struct Writer{send:fn(usize)->usize with io}
             fn write_one(x:usize)->usize with io{return x;}
             fn bad(w:&Writer)->usize{let send=w.send;return send(0);}
             fn enter()->usize{let w=Writer{send:fn write_one};return bad(w);}",
            "needs Io effects",
        ),
        (
            "struct Loan{part:fn(&mut[u8])->&mut[u8]}
             fn tail(x:&mut[u8])->&mut[u8]{return x[1..];}
             fn bad(l:&Loan,a:&mut[u8])->usize{let f=l.part;let s=f(a);a[0]=9;return s.len();}
             fn enter(a:&mut[u8])->usize{let l=Loan{part:fn tail};return bad(l,a);}",
            "conflicts with live view",
        ),
    ] {
        refusal(&format!("{BODY}\n{extra}"), reason);
    }
}
