use pel_compiler::build;

const VECTOR: &str = include_str!("../programs/vector.pel");
const CATALOG: &str = include_str!("../programs/catalog.pel");

fn reject(source: &str, reason: &str) {
    let msg = build(source).expect_err(source);
    assert!(msg.contains(reason), "expected {reason}\n{msg}\n{source}");
}

fn consumer(body: &str) -> String {
    format!(
        "{VECTOR}\n{CATALOG}
        pub fn test(incoming:&[u8])->(usize,error) with alloc {{
            let mut t=open_catalog(incoming)?;
            {body}
        }}"
    )
}

#[test]
fn returned_fields_have_precise_origins() {
    let program = build(&consumer(
        "let n=record(t,0);append[u64](t.ends,1)?;return (summarize(n),0);",
    ))
    .unwrap();
    let g = &program.graphs[program.find("test").unwrap()];
    for field in ["n.key", "n.value"] {
        let q = g.places.iter().position(|p| p.name == field).unwrap();
        assert_eq!(g.places[g.root(q)].name, "t.content.data");
    }
    build(&consumer(
        "let n=record(t,0);let r=summarize(n);ingest(t,incoming)?;return (r,0);",
    ))
    .unwrap();
    build(&consumer(
        "let mut v=move(t);ingest(v,incoming)?;return (v.content.count,0);",
    ))
    .unwrap();
    build(&consumer(
        "let n=record(t,0);append[u64](t.ends,9)?;return (n.key.len(),0);",
    ))
    .unwrap();
}

#[test]
fn callee_cannot_hide_a_live_view() {
    for source in [
        "let n=record(t,0);ingest(t,incoming)?;return (summarize(n),0);",
        "let n=record(t,0);append[u8](t.content,9)?;return (n.value.len(),0);",
        "let n=record(t,0);let m=move(t);return (summarize(n),0);",
        "let n=record(t,0);drop(t.content.data);return (n.key[0],0);",
        "let n=record(t,0);t.content.data[0]=0;return (n.key[0],0);",
        "let n=record(t,0);let v=n.key[1..];resize(t.content.data,0)?;return (v.len(),0);",
        "let n=record(t,0);let m=move(n);resize(t.content.data,0)?;return (summarize(m),0);",
        "let n=record(t,0);if incoming.len()!=0 {ingest(t,incoming)?;}return (summarize(n),0);",
        "let n=record(t,0);for j in 0..10 {let s=summarize(n);ingest(t,incoming)?;}return (0,0);",
    ] {
        assert!(build(&consumer(source)).is_err(), "{source}");
    }
}

#[test]
fn return_ownership_cannot_be_forged() {
    reject(
        "fn leak()->(&[u8],error) with alloc {let x=allocate[u8](4)?;return (x[..],0);}",
        "escapes local",
    );
    reject("struct Pair {a:&[u8],b:&[u8]} fn leak(x:&[u8])->(Pair,error) with alloc {let y=allocate[u8](3)?;return (Pair{a:x,b:y[..]},0);}","escapes local");
    reject(
        "fn pick(x:&mut[u8],y:&mut[u8],b:bool)->&mut[u8]{if b{return x;}return y;}",
        "different origins",
    );
    reject(
        "fn looped(x:&[u8])->&[u8]{let y=looped(x);return y;}",
        "finite return loan",
    );
    reject("fn f(x:&[u8])->&mut [u8]{return x;}", "expected");
    reject(
        "fn f(x:&mut Buffer[u8])->Buffer[u8]{return move(x);}",
        "move needs",
    );
    reject(
        &consumer("let v=move(t);return (t.content.data.len(),0);"),
        "moved or released",
    );
    reject(
        &consumer("let v=move(t);ingest(t,incoming)?;return (0,0);"),
        "moved or released",
    );
    reject(
        &consumer("let v=record(t,0);let mut mut_key=v.key[..];return (mut_key.len(),0);"),
        "expected",
    );
}

#[test]
fn type_layouts_avoid_crossing_fields() {
    reject("struct A {self:A}", "recursive");
    reject("struct A {b:B} struct B {a:A}", "recursive");
    reject("struct Foo {x:usize,x:usize}", "duplicate field");
    reject(
        "struct Foo {x:usize,y:usize} fn s()->Foo{return Foo{x:0,x:1};}",
        "repeated",
    );
    reject(
        "struct Foo {x:usize,y:usize} fn s()->Foo{return Foo{x:0};}",
        "missing field 'Foo.y'",
    );
    reject(
        "struct Foo {x:usize} fn s()->Foo{return Foo{y:0};}",
        "unknown field 'Foo.y'",
    );
    reject(
        "struct Row[T]{value:T, count:usize}
         fn measure(row:Row[u8])->usize{return row.count;}
         fn f()->usize{return measure(Row[u8]{count:1});}",
        "missing field 'Row[u8].value'",
    );
    reject(
        "struct Foo {x:usize} pub fn s()->Foo{return Foo{x:1};}",
        "public ABI",
    );
    reject(
        "struct Foo {x:usize} fn f(s:&Foo)->usize{s.x=2;return 1;}",
        "mutable",
    );
    reject(
        &format!("{VECTOR} fn f(v:&Vector[u8])->error with alloc {{append[u8](v,1)?;return 0;}}"),
        "mode",
    );
    reject(
        &format!(
            "{VECTOR} fn f(v:&mut Vector[u8])->error with alloc {{append[u64](v,1)?;return 0;}}"
        ),
        "mode",
    );
    reject(
        &consumer("let v = record(t,0);ingest(t,v.value)?;return (0,0);"),
        "conflicting arguments",
    );
    reject(
        &consumer("let n=record(t,0);let mut m=move(n);m.value[0]=5;return (0,0);"),
        "shared slice",
    );
}

#[test]
fn multiple_views_and_branch_joins() {
    let p = "struct Pair {a:&[u8],b:&[u8]}
          fn slices(a:&[u8],b:&[u8])->Pair {return Pair{b:b,a:a};}
          fn use_it()->(usize,error) with alloc {
              let mut x=allocate[u8](2)?;
              let mut y=allocate[u8](3)?;
              let pair=slices(x,y);
              resize(x,7)?;
              return (pair.b.len(),0);
          }";
    build(p).unwrap();
    reject(&p.replace("pair.b.len()", "pair.a.len()"), "conflict");
    let q = "fn view(a:&mut Buffer[u8])->&mut [u8] {return a[0..1];}
           fn test()->(usize,error) with alloc {
               let mut a=allocate[u8](2)?;
               let mut b=view(a);
               b[0]=9;
               return (a[0],0);
           }";
    build(q).unwrap();
    reject(&q.replace("b[0]=9;", "a[0]=1;b[0]=9;"), "conflict");
    reject(&q.replace("b[0]=9;", "resize(a,1)?;b[0]=9;"), "conflict");
}

#[test]
fn sibling_fields_are_independent() {
    let p = "struct A {x:Buffer[u8],y:Buffer[u8]}
           fn swapv(x:&mut Buffer[u8],y:&mut Buffer[u8])->usize {return x.len()+y.len();}
           fn go()->(usize,error) with alloc {
               let mut a=A{x:allocate[u8](2)?,y:allocate[u8](3)?};
               return (swapv(a.x,a.y),0);
           }";
    build(p).unwrap();
    reject(&p.replace("a.x,a.y", "a.x,a.x"), "conflict");
}
