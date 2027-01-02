use pel_compiler::{
    arm64::{self, Options},
    build, compile,
    workspace::{Session, Workspace},
};

fn reject(source: &str, why: &str) {
    for share in [false, true] {
        let err = compile(source, &[], share).expect_err("unexpected acceptance");
        assert!(err.contains(why), "{err}, expected {why}");
    }
}

fn same(explicit: &str, inferred: &str) {
    for share in [false, true] {
        let original = compile(explicit, &[], share).unwrap();
        let short = compile(inferred, &[], share).unwrap();
        assert_eq!(original.info(), short.info());
        for ranges in [false, true] {
            let options = Options {
                ranges,
                ..Default::default()
            };
            assert_eq!(
                arm64::emit(&original, &options),
                arm64::emit(&short, &options)
            );
        }
    }
}

#[test]
fn nominal_products_indices_and_symbolic_forwarding() {
    let source = "
    struct Cell[T]{value:T}
    struct Pair[T]{first:T,second:T}
    fn get[T](x:&Pair[Cell[T]])->T{return x.first.value;}
    fn echo[T](x:T)->T{return x;}
    fn select[T](xs:&[Pair[Cell[T]]],n:usize)->T {
        let cell=xs[n].second;
        if n==0 {return echo(cell.value);}
        return echo(get(xs[n-1]));
    }
    pub fn f(n:usize)->(usize,error) with alloc {
        let mut cells=allocate[Pair[Cell[u16]]](2)?;
        cells[0].first.value=77;
        return (select(cells,n),0);
    }";
    let explicit = source
        .replace("echo(", "echo[T](")
        .replace("get(", "get[T](")
        .replace("select(", "select[u16](");
    same(&explicit, source);
    let controls = "
    struct One[T]{value:T}
    struct Two[T]{value:T}
    fn get[T](x:&One[T])->T{return x.value;}
    pub fn probe(x:usize)->usize{return get(Two[usize]{value:x});}";
    reject(controls, "cannot infer type argument 1 of 'get'");
    reject(
        &controls.replace("get(", "get[usize]("),
        "incompatible record or returned value type",
    );
}

#[test]
fn calls_use_typed_values_without_result_context() {
    let source = "
    const TAG:u16=9;
    const NINE:usize=9;
    fn echo[T](x:T)->T{return x;}
    fn pick[T](a:T,b:T)->T{return a;}
    pub fn f(input:&[u8],flag:bool)->usize {
        let a:u16=input[0];
        if echo(flag) {return pick(a,TAG);}
        return echo(input[0:le u32])+echo(input.len())+echo(0xFF);
    }";
    let m = build(source).unwrap();
    for symbol in ["echo.bool", "pick.16", "echo.32", "echo.64"] {
        let expected = format!("pel_local.{symbol}");
        assert_eq!(
            m.graphs.iter().filter(|g| g.symbol() == expected).count(),
            1
        );
    }
    for wrong in [
        "pick(a,input[0])",
        "pick(a,NINE)",
        "pick(a,input.len())",
        "pick(a,4+5)",
        "pick(a,echo(9))",
    ] {
        reject(
            &source.replace("pick(a,TAG)", wrong),
            "conflicting types for type argument 1 of 'pick' from input 1 and input 2",
        );
    }
    same(
        &source.replace("pick(a,TAG)", "pick[u16](a,9)"),
        &source.replace("pick(a,TAG)", "pick(a,9)"),
    );
    reject(
        "fn make[T]()->usize{return 0;} pub fn f()->usize{let x:usize=make();return x;}",
        "cannot infer type argument 1 of 'make'",
    );
    reject(
        "fn first[A,B](x:A,y:B)->A{return x;} pub fn f()->usize{return first[usize](1,2);}",
        "expects 2 type arguments, got 1",
    );
    reject("fn same[T](x:T,y:T)->T{return x;} fn test[A,B](x:A,y:B)->A{return same(x,y);} pub fn f()->usize{return test(1,2);}", "conflicting types");
}

#[test]
fn literal_width_follows_typed_inputs_then_operations_or_defaults_to_word() {
    let source = "
    fn pick[T](a:T,b:T)->T{return b;}
    fn id[T](x:T)->T{return x;}
    fn widen(x:u8)->usize{return x;}
    fn pipe[A,B,f:fn(A)->B,g:fn(B)->usize](x:A)->usize{return g(f(x));}
    fn repeat[T](x:T)->T{return pick(3,x);}
    pub fn run(x:u8,y:u32)->usize{
        let a=pick((0xFE),x);
        let b=pick(y,4294967295);
        let c=pick(3,4);
        let d=pipe[fn id,fn widen](9);
        return a+b+c+d+repeat(x);
    }";
    let explicit = source
        .replace("pick(3,x)", "pick[T](3,x)")
        .replace("pick((0xFE)", "pick[u8]((0xFE)")
        .replace("pick(y,", "pick[u32](y,")
        .replace("pick(3,4)", "pick[usize](3,4)")
        .replace("pipe[fn id,fn widen]", "pipe[u8,u8,fn id[u8],fn widen]");
    same(&explicit, source);
    reject(
        &source.replace("pick((0xFE),x)", "pick(3,true)"),
        "conflicting types",
    );
    reject(
        &source.replace("let a=pick((0xFE),x)", "let n=3; let a=pick(n,x)"),
        "conflicting types",
    );
}

#[test]
fn negative_literals_default_per_parameter_after_all_other_constraints() {
    let sign = "
    fn id[T](x:T)->T{return x;}
    fn choose_num[T](a:T,b:T)->T{return a;}
    fn save[T,U](a:T,b:U)->T{return a;}
    fn clamp(x:i16)->i16{return x;}
    fn pipe[T,f:fn(T)->T](x:T)->T{return f(x);}
    pub fn run(x:i8)->i64{
        let a=id(-1);
        let b=choose_num(3,-2);
        let c=choose_num(-3,2);
        let d=choose_num(-4,x);
        let e=save(-5,6);
        let f=pipe[fn clamp](-6);
        return a+b+c+d+e+f;
    }";
    let explicit = sign
        .replace("id(-1)", "id[i64](-1)")
        .replace("choose_num(3,", "choose_num[i64](3,")
        .replace("choose_num(-3,", "choose_num[i64](-3,")
        .replace("choose_num(-4,", "choose_num[i8](-4,")
        .replace("save(-5,6)", "save[i64,usize](-5,6)")
        .replace("pipe[fn clamp]", "pipe[i16,fn clamp]");
    same(&explicit, sign);
}

#[test]
fn shared_and_mutable_views_owners_and_recovery() {
    let source = "
    enum Message[T] { end, entry(T) }
    fn count[T](x:T)->usize{return x.len();}
    fn measure[T](v:&[T])->usize{return v.len();}
    fn touch[T](v:&mut[T])->error{if v.len()==0{fail 9;} return 0;}
    fn use_owner[T](v:T)->usize with alloc{return v.len();}
    fn echo[T](x:T)->T{return x;}
    pub fn run(n:usize)->(usize,error) with alloc {
        let mut bytes=allocate[u8](n)?;
        touch(bytes[..])?;
        let a=count(bytes[..]);
        let b=measure(bytes);
        let part=bytes[..];
        let c=count(part);
        let status=Message[u32]::entry(5);
        match status {
            end {fail 44;}
            entry(k) {
                match try part[0] {
                    error(err){fail echo(err);}
                    ok(x){ return (a+b+c+echo(k)+echo(x)+use_owner(move(bytes)),0); }
                }
            }
        }
    }";
    let explicit = source
        .replace("count(bytes", "count[&mut[u8]](bytes")
        .replace("count(part)", "count[&[u8]](part)")
        .replace("touch(bytes", "touch[u8](bytes")
        .replace("measure(bytes", "measure[u8](bytes")
        .replace("echo(k)", "echo[u32](k)")
        .replace("echo(x)", "echo[u8](x)")
        .replace("echo(err)", "echo[usize](err)")
        .replace("use_owner(move", "use_owner[Buffer[u8]](move");
    same(&explicit, source);
    reject(
        &source.replace(
            "use_owner(move(bytes))",
            "use_owner(move(bytes))+bytes.len()",
        ),
        "moved or released",
    );
    reject(
        &source.replace("let mut bytes", "let bytes"),
        "expected &mut [u8], found &[u8]",
    );
}

#[test]
fn bidirectional_selected_signatures_are_order_independent() {
    let source = "
    fn ident[T](x:T)->T{return x;}
    fn then[A,B,C,after:fn(B)->C,before:fn(A)->B](x:A)->C{return after(before(x));}
    fn apply[X,Y,f:fn(X)->Y](x:X)->Y{return f(x);}
    fn through[A,B,op:fn(A)->B](x:A)->B{return apply[fn op](x);}
    fn wide(x:u8)->usize{return x;}
    pub fn run(input:&[u8])->usize {
        let v=then[fn ident,fn ident](input[0]);
        return through[fn wide](v);
    }";
    let full = source
        .replace(
            "then[fn ident,fn ident]",
            "then[u8,u8,u8,fn ident[u8],fn ident[u8]]",
        )
        .replace("apply[fn op]", "apply[A,B,fn op]")
        .replace("through[fn wide]", "through[u8,usize,fn wide]");
    same(&full, source);
    reject(
        &source.replace("x:T)->T{return x;", "x:T)->T with alloc{return x;"),
        "incompatible effects",
    );
    reject(
        &source.replace("fn ident[T]", "fn ident[T,U]"),
        "cannot infer",
    );
    reject(
        &source.replace("fn wide(x:u8)", "fn wide(x:u16)"),
        "conflicting types",
    );
    let cycle="fn id[T](x:T)->T{return x;} fn mystery[T,f:fn(T)->T]()->usize{return 0;} pub fn f()->usize{return mystery[fn id]();}";
    reject(cycle, "cannot infer type argument 1 of 'mystery'");
    build(&cycle.replace("mystery[fn id]", "mystery[fn id[u32]]")).unwrap();
    build(&cycle.replace("mystery[fn id]", "mystery[u32,fn id]")).unwrap();
}

#[test]
fn operation_result_supplies_a_missing_element_type() {
    let source = "
    fn create[T](n:usize)->(Buffer[T],error) with alloc {
        let bytes=allocate[T](n)?;
        return (move(bytes),0);
    }
    fn room[T,make:fn(usize)->(Buffer[T],error) with alloc](data:&[T])->(usize,error) with alloc {
        let buf=make(data.len())?;
        return (buf.len(),0);
    }
    pub fn run(data:&[u16])->(usize,error) with alloc {
        return (room[fn create](data)?,0);
    }";
    same(
        &source.replace("room[fn create]", "room[u16,fn create[u16]]"),
        source,
    );
    reject(
        &source.replace("room[fn create]", "room[fn create[u8]]"),
        "incompatible result type",
    );
}

#[test]
fn partly_known_operation_arguments_solve_together() {
    let source = "
    struct Duo[A,B]{left:A,right:B}
    fn fixed[T](p:Duo[T,u32])->usize{return 0;}
    fn apply[A,B,check:fn(Duo[A,B])->usize](a:A)->usize{return 1;}
    pub fn run(x:u8)->usize{return apply[fn fixed](x);}";
    same(
        &source.replace("apply[fn fixed]", "apply[u8,u32,fn fixed[u8]]"),
        source,
    );
    reject(
        &source
            .replace("Duo[T,u32]", "Duo[T,V]")
            .replace("fixed[T]", "fixed[T,V]"),
        "cannot infer",
    );
    same(
        &source.replace("apply[fn fixed]", "apply[u8,u32,fn fixed[u8]]"),
        &source.replace("apply[fn fixed]", "apply[fn fixed[u8]]"),
    );
}

#[test]
fn brands_stay_generative_and_conflicts_precede_erasure() {
    let source = format!(
        "{}{}
        pub fn run(n:usize)->(usize,error) with alloc{{
            let mut a=brand A in pool[usize]()?;
            let mut b=brand B in pool[usize]()?;
            let h=insert(a,n)?;
            let k=insert(b,n)?;
            return (lookup(a,h)?[0]+lookup(b,k)?[0],0);
        }}",
        include_str!("../programs/vector.pel"),
        include_str!("../programs/pool.pel")
    );
    let explicit = source
        .replace("insert(a,", "insert[A,usize](a,")
        .replace("insert(b,", "insert[B,usize](b,")
        .replace("lookup(a,", "lookup[A,usize](a,")
        .replace("lookup(b,", "lookup[B,usize](b,");
    same(&explicit, &source);
    reject(
        &source.replace("lookup(b,k)", "lookup(b,h)"),
        "conflicting types for type argument 1 of 'lookup'",
    );
    reject(&source.replace("lookup(b,k)?[0]", "h.slot"), "sealed");
    reject(
        &source.replace("brand A in pool[usize]()", "pool()"),
        "generative function",
    );
    reject(
        &source.replace("pool[usize]()", "pool()"),
        "cannot infer type argument 2 of 'pool'",
    );
}

#[test]
fn provider_handle_follows_the_scoped_operation_result() {
    let full = concat!(
        include_str!("../programs/parts.pel"),
        include_str!("../programs/arena.pel"),
        include_str!("../programs/push.pel"),
        include_str!("../programs/breadth.pel"),
        include_str!("../programs/bounded.pel")
    );
    let source = full
        .replace("arena[usize](", "arena(")
        .replace("breadth[Arena[B,usize], Extent[B,usize],", "breadth[")
        .replace(
            "fn claim[B,usize], fn reshape[B,usize], fn access[B,usize]",
            "fn claim, fn reshape, fn access",
        )
        .replace("frontier[P,H,fn grow,fn lend]", "frontier[fn grow,fn lend]")
        .replace("push[usize,P,H,fn grow,fn lend]", "push[fn grow,fn lend]");
    same(full, &source);
    reject(
        &source.replace("get: scoped fn", "get: fn"),
        "incompatible scoped lifetime",
    );
    reject(
        &source.replace("fn reshape, fn access", "fn relinquish, fn access"),
        "private to its seal",
    );
    reject(
        &source
            .replace("get(p, n)?", "get(p, n)")
            .replace("using seen", "let seen"),
        "using binding",
    );
}

#[test]
fn generation_is_limited_to_reached_generic_bodies() {
    let declarations = "fn absent[T]()->usize{return 0;}
        fn dormant[T](a:T)->usize{return absent();}";
    assert!(build(declarations).unwrap().graphs.is_empty());
    reject(
        &format!("{declarations} pub fn entry()->usize{{return dormant(1);}}"),
        "cannot infer type argument 1 of 'absent'",
    );
}

#[test]
fn nested_arguments_still_participate_in_growth_checks() {
    let growing = "
    struct Wrap[T]{v:T}
    fn recur[T](x:T)->usize{return recur(Wrap[T]{v:x});}
    pub fn run()->usize{return recur(1);}";
    reject(growing, "type arguments grow on a recursive path");
    let mut input=String::from("struct Phantom[A,B]{v:usize} fn double[T](x:T)->Phantom[T,T]{return Phantom[T,T]{v:0};} pub fn run()->usize{let x0=0;");
    for i in 1..20 {
        input.push_str(&format!("let x{i}=double(x{});", i - 1));
    }
    input.push_str("return 0;}");
    reject(&input, "exceeds type expression limits");
}

fn set(w: &mut Workspace, module: &str, text: &str) {
    w.set(w.revision(), module, text).unwrap();
}

#[test]
fn storage_determines_value_width_in_either_argument_order() {
    let source = "
        struct Slot[T] {value:T}
        fn put[T](v:T,s:&mut Slot[T]) {s.value=move(v);}
        fn take_value[T](a:&[T], n:T)->T{return n;}
        fn exchange[T](x:&mut T,y:T)->error{x=move(y);return 0;}
        pub fn run(a:&[u16],n:usize)->(usize,error){
            let mut s=Slot[u8]{value:0};
            put(n+1,s);
            let mut z:u32=1;
            exchange(z,n)?;
            return (take_value(a,n)+s.value+z,0);
        }";
    let explicit = source
        .replace("put(n+1", "put[u8](n+1")
        .replace("exchange(z", "exchange[u32](z")
        .replace("take_value(a", "take_value[u16](a");
    same(&explicit, source);
    reject(
        &source.replace("put(n+1,s)", "put(true,s)"),
        "conflicting types",
    );
    reject(
        "fn f[T](l:&[T],v:T,r:&[T]){} pub fn g(a:&[u8],b:&[u16],n:usize){f(a,n,b);}",
        "conflicting types",
    );
}

#[test]
fn byte_vector_checks_integer_values_and_rejects_type_changes_after_an_edit() {
    let mut w = Workspace::default();
    set(&mut w, "vector", include_str!("../../lib/vector.pel"));
    let mut session = Session::default();
    for rhs in ["3", "0x100", "THREE", "true", "THREE + 1", "3"] {
        let source = format!(
            "use vector: vector, append, items;
             const THREE:usize = 3;
             pub fn run() -> (usize,error) with alloc {{
                 let mut bytes = vector[u8]()?;
                 append(bytes, {rhs})?;
                 return (items(bytes).len()+THREE, 0);
             }}"
        );
        set(&mut w, "client", &source);
        let live = session.analyze(&mut w, "client", "run");
        let cold = w.snapshot("client", "run").unwrap().compile(false);
        if rhs == "true" {
            let e = live.unwrap_err();
            assert!(e.contains("conflicting types"), "{e}");
            assert_eq!(e, cold.unwrap_err());
            assert!(session.program(&w, "client", "run").is_none());
        } else {
            live.unwrap();
            let checked = session.program(&w, "client", "run").unwrap();
            assert_eq!(checked.info(), cold.unwrap().info());
            let entry = &checked.graphs[checked.find("run").unwrap()];
            assert!(entry
                .blocks
                .iter()
                .flat_map(|b| &b.steps)
                .any(|s| matches!(s.op, pel_compiler::ir::Op::Fits(_))));
        }
    }
}

#[test]
fn imported_aliases_project_declaration_types_without_structural_subtyping() {
    let mut w = Workspace::default();
    set(
        &mut w,
        "one",
        "struct Cell[T]{value:T} fn take_value[T](x:&Cell[T])->T{return x.value;}",
    );
    set(
        &mut w,
        "two",
        "struct Cell[T]{value:T} fn take_value[T](x:&Cell[T])->T{return x.value;}",
    );
    let client = "use one: Cell as ACell, take_value as first;
        use two: Cell as BCell, take_value as second;
        pub fn run(n:usize)->usize {
            let a=ACell[usize]{value:n};
            let b=BCell[usize]{value:n};
            return first(a)+second(b);
        }";
    set(&mut w, "app", client);
    let m = w.snapshot("app", "run").unwrap().compile(false).unwrap();
    assert_eq!(m.graphs.len(), 3);
    set(&mut w, "app", &client.replace("first(a)", "first(b)"));
    let err = w
        .snapshot("app", "run")
        .unwrap()
        .compile(false)
        .unwrap_err();
    assert!(err.contains("cannot infer"), "{err}");
}

#[test]
fn replay_reinfers_types_and_refuses_stale_targets() {
    let mut w = Workspace::default();
    let library = "struct Boxed[T]{v:T}
    fn copy[T](x:T)->T{return x;}
    fn read_item[T,op:fn(T)->T](b:&Boxed[T])->T{return op(b.v);}
    fn pair[T](x:T,y:T)->T{return x;}";
    set(&mut w, "values", library);
    let mut session = Session::default();
    let mut prior = String::new();
    for (slot, typ, rhs, accepted, rebuilt, expected) in [
        ("u8", "u8", "3", true, true, ".8."),
        ("u8", "u8", "4", true, false, ".8."),
        ("u32", "u32", "4", true, true, ".32."),
        ("u32", "u8", "4", false, true, "conflicting types"),
        ("u16", "u16", "4", true, true, ".16."),
        ("u16", "u16", "7", true, false, ".16."),
    ] {
        let text = format!(
            "use values; pub fn run()->usize {{
            let x:{slot}={rhs}; let y:{typ}=2;
            let a=Boxed[{slot}]{{v:x}};
            return pair(read_item[fn copy](a),y);
        }}"
        );
        if prior.is_empty() {
            set(&mut w, "driver", &text);
        } else {
            let begin = prior.find("let x:").unwrap();
            let end = prior.find("return pair").unwrap();
            let replacement = &text[begin..text.find("return pair").unwrap()];
            w.edit(w.revision(), "driver", begin..end, replacement)
                .unwrap();
        }
        prior = text.clone();
        let update = session.analyze(&mut w, "driver", "run");
        let mut clean = Workspace::default();
        set(&mut clean, "values", library);
        set(&mut clean, "driver", &text);
        let fresh = clean.snapshot("driver", "run").unwrap().compile(false);
        assert_eq!(update.is_ok(), accepted, "{:?}", update.as_ref().err());
        if accepted {
            let current = session.program(&w, "driver", "run").unwrap();
            let opts = Options {
                ranges: true,
                ..Default::default()
            };
            assert_eq!(
                arm64::emit(current, &opts),
                arm64::emit(&fresh.unwrap(), &opts)
            );
            assert!(current.graphs.iter().any(|g| g.symbol().contains(expected)));
            assert_eq!(update.unwrap().rebuilt, rebuilt);
        } else {
            let err = update.unwrap_err();
            assert_eq!(err, fresh.unwrap_err());
            assert!(err.contains(expected), "{err}");
            assert!(session.program(&w, "driver", "run").is_none());
        }
    }
}
