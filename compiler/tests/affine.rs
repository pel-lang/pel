use pel_compiler::build;

const API: &str = "
affine struct Credit { number:usize }
struct Pair[T] { left:T, right:T }
zero enum Slot[T] { vacant, ready(T) }
fn make(n:usize)->Credit {return Credit{number:n};}
fn peek(c:&Credit)->usize {return c.number;}
fn reset(c:&mut Credit)->usize {c.number=0; return 1;}
fn spend(c:Credit)->usize {return c.number;}
fn same[T](a:T)->T {return move(a);}
fn join(a:&Credit, b:Credit)->usize {return a.number+b.number;}
fn add(a:&Credit, b:&Credit)->usize {return a.number+b.number;}
";
fn valid(text: &str) {
    let source = format!("{API}{text}");
    build(&source).unwrap_or_else(|e| panic!("{e}\n{source}"));
}
fn reject(text: &str, reason: &str) {
    let source = format!("{API}{text}");
    let error = build(&source).expect_err(&source);
    assert!(error.contains(reason), "{error}\n{text}");
}
fn closed(text: &str) {
    reject(text, "moved");
}

#[test]
fn scalar_ownership_does_not_require_storage() {
    valid("pub fn f(n:usize)->usize{let c=make(n);let a=peek(c);let b=same(move(c));return a+spend(move(b));}");
    valid("fn ignore(c:Credit)->usize{return 0;}");
    valid("pub fn f(n:usize)->usize{let c=make(n);return add(c,c);}");
    reject("fn f(c:Credit)->usize{return spend(c);}", "use move");
    reject(
        "fn f(c:&Credit)->Credit{return move(c);}",
        "borrowed record",
    );
    closed("fn f(c:Credit)->usize{let x=move(c);return peek(c);}");
    closed("fn f(c:Credit)->usize{let x=move(c);return c.number;}");
    closed("fn f(c:Credit)->usize{return spend(move(c))+spend(move(c));}");
    closed("fn f(c:Credit)->usize{return join(c,move(c));}");
    closed("fn f(c:Credit)->usize{let mut x=move(c);let a=move(x);x.number=1;return a.number;}");
    closed("fn f(c:Credit)->usize{let mut x=move(c);x.number=spend(move(x));return 1;}");
}

#[test]
fn rights_follow_semantic_fields() {
    valid("fn f(p:Pair[Credit])->usize{let v=spend(move(p.left));return v+spend(move(p.right));}");
    valid("fn f(p:Pair[Credit])->usize{return join(p.left,move(p.right));}");
    closed("fn f(p:Pair[Credit])->Credit{let q=move(p);return move(p.left);}");
    closed("fn f(p:Pair[Credit])->Pair[Credit]{let x=move(p.right);return move(p);}");
    closed("fn both(p:&Pair[Credit])->usize{return peek(p.right);} fn f(p:Pair[Credit])->usize{let x=move(p.left);return both(p);}");
    closed("struct Row { tag:usize, data:Credit } fn f(x:Row)->usize{let y=move(x);return x.tag;}");
    valid("struct Row { tag:usize, data:Credit } fn f(x:Row)->usize{let y=move(x.data);return x.tag;}");
}

#[test]
fn repeated_paths_and_partial_consumption() {
    valid("fn f(c:Credit,x:usize)->usize{if x==7{let y=move(c);}return x;}");
    valid("fn f(c:Credit,x:usize)->usize{if x==7{return spend(move(c));}return spend(move(c));}");
    valid("fn f(x:usize)->usize{let mut s=0;for i in 0..x{let t=make(i);s=s+spend(move(t));}return s;}");
    closed("fn f(c:Credit,x:usize)->usize{if x==7{let y=move(c);}return peek(c);}");
    closed("fn f(c:Credit,x:usize)->usize{for i in 0..x{let a=spend(move(c));}return x;}");
    closed("fn f(c:Credit,x:usize)->usize{if x==0 || spend(move(c))>0{return x;}return peek(c);}");
    closed("fn lose(c:Credit)->(usize,error){fail 12;} fn f(c:Credit)->usize{match try lose(move(c)){ok(x){return x;}error(e){return peek(c);}}}");
}

#[test]
fn enum_views_retain_the_borrowed_origin() {
    valid("fn f(v:Slot[Credit])->usize{match &v{vacant{}ready(c){let a=peek(c);}} match v{vacant{return 1;} ready(c){return spend(move(c));}}}");
    closed("fn f(v:Slot[Credit])->usize{match v{vacant{}ready(_){}} match &v{vacant{return 0;}ready(c){return peek(c);}}}");
    closed("fn f(v:Slot[Credit])->usize{match &v{vacant{return 0;}ready(c){let x=move(v);return peek(c);}}}");
    closed("fn f(v:Slot[Pair[Credit]])->usize{match &v{vacant{return 0;}ready(p){let x=move(v);return peek(p.left);}}}");
    reject(
        "fn f(v:Slot[Credit])->usize{match &v{vacant{return 0;}ready(c){return spend(move(c));}}}",
        "borrowed record",
    );
}

#[test]
fn empty_variant_supports_ownership_in_collections() {
    valid("fn f(s:&mut [Slot[Credit]])->usize{let a=take(s[0]);s[1]=move(a);return 0;}");
    reject(
        "fn f(s:&mut [Slot[Credit]])->usize{let a=s[0];return 0;}",
        "take",
    );
    reject(
        "fn f(s:&mut [Slot[Credit]],v:Slot[Credit])->usize{s[0]=v;return 0;}",
        "move",
    );
    closed(
        "fn f(s:&mut [Slot[Credit]],v:Slot[Credit])->usize{s[0]=move(v);s[1]=move(v);return 0;}",
    );
    reject("fn f(s:&mut [Credit])->usize{return s.len();}", "zero");
    reject(
        "pub fn f(s:&[Slot[Credit]])->usize{return s.len();}",
        "sealed",
    );
}

#[test]
fn implied_loans_include_the_storage_behind_a_match() {
    let head = "fn shift(s:&mut [Slot[Credit]])->usize{let q=take(s[0]);return 1;}
    fn both(a:&Slot[Credit],b:Slot[Credit])->usize{return 3;}
    fn inspect(a:&Credit,n:usize)->usize{return a.number;}
    fn f(s:&mut [Slot[Credit]])->usize";
    let call = |args: &str| format!("{head}{{return both(s[0],{args});}}");
    reject(&call("take(s[0])"), "live affine loan");
    valid(&call("take(s[1])"));
    let borrowed =
        |code: &str| format!("{head}{{match &s[0]{{vacant{{return 0;}} ready(c){{{code}}}}}}}");
    for code in [
        "let x=take(s[0]);return peek(c);",
        "let x=shift(s);return c.number;",
        "return inspect(c,shift(s));",
        "s[0]=Slot[Credit]::vacant;return peek(c);",
        "if s.len()==1{let x=shift(s);}return peek(c);",
        "for i in 0..s.len(){let n=peek(c);let x=shift(s);}return 0;",
    ] {
        reject(&borrowed(code), "live affine loan");
    }
    for code in [
        "let n=peek(c);let x=shift(s);return n;",
        "let x=take(s[1]);return peek(c);",
        "if s.len()==1{let x=shift(s);return x;}return peek(c);",
        "let x=take(s[0]);return 7;",
    ] {
        valid(&borrowed(code));
    }
}

#[test]
fn passing_an_affine_value_by_reference_does_not_copy_its_authority() {
    let head = "fn inspect(c:&Credit,n:usize)->usize{return c.number;}
    fn both(c:&Credit,d:&mut Credit)->usize{return 3;}
    fn f(c:&mut Credit)->usize";
    reject(
        &format!("{head}{{return inspect(c, reset(c));}}"),
        "live affine loan",
    );
    reject(&format!("{head}{{return both(c,c);}}"), "overlapping loans");
    valid(&format!(
        "{head}{{let x=reset(c);return inspect(c,peek(c));}}"
    ));
    valid("fn both(c:&Credit,d:&mut Credit)->usize{return 3;} fn f(p:&mut Pair[Credit])->usize{return both(p.left,p.right);}");
    valid("fn f(v:Slot[Credit])->usize{match &v{vacant{return 0;}ready(c){let n=peek(c);let x=move(v);return n;}}}");
    reject("fn m(v:&mut Slot[Credit])->usize{return 1;} fn f()->usize{let mut s=Slot[Credit]::ready(make(5));match &s{vacant{return 0;}ready(t){let n=m(s);return peek(t);}}}", "live affine loan");
}

#[test]
fn incremental_resolution_includes_the_consumption_rule() {
    use pel_compiler::workspace::{Session, Workspace};
    let mut workspace = Workspace::default();
    let mut session = Session::default();
    let ty="struct Ticket{x:usize} fn make(n:usize)->Ticket{return Ticket{x:n};} fn inspect(t:&Ticket)->usize{return t.x;}";
    let valid="use lib: Ticket, make, inspect; pub fn f(n:usize)->usize{let c=make(n);let v=move(c);return inspect(v);}";
    let invalid = valid.replace("inspect(v)", "inspect(c)");
    let change = format!("affine {ty}");
    workspace.set(0, "lib", ty).unwrap();
    workspace
        .set(workspace.revision(), "client", &invalid)
        .unwrap();
    session.analyze(&mut workspace, "client", "f").unwrap();
    for (module, source, ok) in [
        ("lib", change.as_str(), false),
        ("client", valid, true),
        ("client", invalid.as_str(), false),
        ("lib", ty, true),
    ] {
        workspace.set(workspace.revision(), module, source).unwrap();
        let live = session.analyze(&mut workspace, "client", "f").err();
        let fresh = workspace
            .snapshot("client", "f")
            .unwrap()
            .compile(false)
            .err();
        assert_eq!(live, fresh);
        assert_eq!(live.is_none(), ok, "{live:?}");
        assert_eq!(session.program(&workspace, "client", "f").is_some(), ok);
        if let Some(reason) = live {
            assert!(reason.contains("moved"), "{reason}");
        }
    }
}
