use pel_compiler::{
    build,
    workspace::{Session, Workspace},
};

fn reject(source: &str, reason: &str) {
    let msg = build(source).expect_err(source);
    assert!(msg.contains(reason), "expected {reason}\n{msg}\n{source}");
}

#[test]
fn alternatives_are_nominal_and_exhaustive() {
    let header = "enum Maybe[T] { none, some(T) } fn test(p:Maybe[u8])->usize";
    for (arms, problem) in [
        ("some(x){return x;}", "missing match arm 'none'"),
        (
            "none{return 0;} none{return 1;} some(x){return x;}",
            "duplicate match arm",
        ),
        (
            "none{return 0;} some(x){return x;} other{return 4;}",
            "unknown match arm",
        ),
        ("none{return 0;} some{return 1;}", "wrong payload binding"),
        (
            "none(x){return x;} some(_){return 1;}",
            "wrong payload binding",
        ),
        ("none{} some(x){}", "missing return"),
    ] {
        reject(&format!("{header}{{match p{{{arms}}}}}"), problem);
    }
    for (x, why) in [
        ("Maybe[u8]::none(0)", "wrong payload"),
        ("Maybe[u8]::some", "wrong payload"),
        ("Maybe[u8]::missing", "unknown variant"),
        ("Maybe[u64]::some(0)", "incompatible record"),
        ("Maybe[u8]::some(false)", "expected u8, found bool"),
        ("Maybe[u8] { some: 4 }", "representation of"),
    ] {
        reject(
            &format!("enum Maybe[T]{{none,some(T)}} fn make()->Maybe[u8]{{return {x};}}"),
            why,
        );
    }
    reject(
        "enum A{x} enum B{x} fn f(a:A)->B{return move(a);}",
        "incompatible record",
    );
    reject("enum Broken{unit,unit}", "repeated variant");
    reject("enum Broken{}", "between 1");
    reject(
        "enum Loan{binary(&mut Buffer[u8])} fn f(a:&[Buffer[u8]])->Loan{return Loan::binary(a[0]);}",
        "needs a mutable element",
    );
    reject(
        "struct Box{n:u8} fn f(x:Box)->usize{match x{n(a){return a;}}}",
        "not an enum",
    );
    reject("enum Tree{leaf,child(Tree)}", "recursive record");
    reject(
        "enum Exposed{a,b} pub fn f(a:Exposed)->usize{return 0;}",
        "public ABI",
    );
    reject(
        "enum Choice{a,b} fn f(c:Choice)->usize{return c.tag;}",
        "representation",
    );
    reject(
        "enum Amount{n(usize)} fn f(a:Amount)->usize{match a{n(q){}} return q;}",
        "unknown binding",
    );
}

#[test]
fn layout_uses_typed_storage_and_explicit_default() {
    let m = build(include_str!("outcomes.pel")).unwrap();
    assert_eq!(m.memory.frame_bytes("Piece").unwrap(), 32);
    assert_eq!(m.memory.frame_bytes("Outcome.Cargo.Failed").unwrap(), 48);
    assert_eq!(m.memory.layout("Cell.Cargo").unwrap().stride, 24);
    assert!(m.memory.layout("Piece").is_err());
    for (n, width) in [(1, 1), (256, 1), (257, 2)] {
        let cases = (0..n)
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let arms = (0..n)
            .map(|i| format!("v{i}{{return {i};}}"))
            .collect::<Vec<_>>()
            .join("");
        let m = build(&format!(
            "enum Signal{{{cases}}} pub fn check()->usize{{match Signal::v0{{{arms}}}}}"
        ))
        .unwrap();
        assert_eq!(m.memory.frame_bytes("Signal").unwrap(), width);
    }
    reject("zero enum V{some(u8),none}", "first variant");
    reject(
        "enum V{none,some(u8)} fn f()->error with alloc{let a=allocate[V](1)?;return 0;}",
        "without a zero constructor",
    );
    reject(
        "zero enum V{none,some(u8)} pub fn f(a:&[V])->usize{return a.len();}",
        "public slices cannot convey",
    );
    reject(
        "zero enum V{none,some(&[u8])} fn f()->error with alloc{let a=allocate[V](1)?;return 0;}",
        "stored records require",
    );
    reject(
        "seal{enum Key{a,b}} fn f()->Key{return Key::b;}",
        "variants of 'Key' are sealed",
    );
    reject(
        "seal{enum Key{a,b}} fn f(x:&Key)->usize{match x{a{return 0;}b{return 1;}}}",
        "variants of 'Key' are sealed",
    );
}

#[test]
fn owned_payloads_move_once_and_borrows_cannot_be_stolen() {
    let owner = "enum V{none,bytes(Buffer[u8])} fn test(v:V)->usize with alloc";
    for body in [
        "match v{none{}bytes(_){}} match v{none{return 0;}bytes(_){return 0;}}",
        "let q=move(v);match &v{none{return 0;}bytes(_){return 0;}}",
        "match v{none{return 0;}bytes(b){drop(b);return b.len();}}",
    ] {
        reject(&format!("{owner}{{{body}}}"), "moved or released");
    }
    for (body, reason) in [
        (
            "match &v{none{return 0;}bytes(b){let q=move(b);return q.len();}}",
            "move needs an owner",
        ),
        (
            "match &v{none{return 0;}bytes(mut b){return 0;}}",
            "immutable binding",
        ),
        (
            "match &v{none{return 0;}bytes(b){let q=move(v);return b.len();}}",
            "moved or released",
        ),
        (
            "match &v{none{return 0;}bytes(b){b[0]=1;return 0;}}",
            "shared slice",
        ),
    ] {
        reject(&format!("{owner}{{{body}}}"), reason);
    }
    reject(
        "enum V{none,bytes(Buffer[u8])} fn f()->V{return V::none;}",
        "needs Alloc",
    );
    reject(
        "enum V{none,bytes(Buffer[u8])} fn f(v:V)->usize{return 0;}",
        "allocation authority",
    );
    reject("enum V{none,bytes(Buffer[u8])} fn f(v:&V)->usize{match v{none{return 0;}bytes(b){drop(b);return 0;}}}","only an owner");
    build("enum V{none,bytes(Buffer[u8])} fn f(v:V,b:Buffer[u8])->usize with alloc{match v{none{drop(b);}bytes(_){}}return 0;}").unwrap();
    reject("enum V{none,bytes(Buffer[u8])} fn f(v:V,b:Buffer[u8])->usize with alloc{match v{none{drop(b);}bytes(_){}}return b.len();}","moved or released");
    reject("zero enum V{none,bytes(Buffer[u8])} fn f(a:&mut [V])->(usize,error) with alloc{match &a[0]{none{return (0,0);}bytes(b){let v=take(a[0]);return (b.len(),0);}}}","live");
}

#[test]
fn inactive_views_have_no_authority_and_active_loans_keep_their_origin() {
    let header = "enum Slice{none,present(&[u8])}";
    reject(&format!("{header}fn bad()->(Slice,error) with alloc{{let a=allocate[u8](1)?;return (Slice::present(a),0);}}"),"escapes local");
    let choose = "fn choose(a:&[u8],b:&[u8],cond:bool)->Slice{
        if a.len()==0{return Slice::none;}
        if cond{return Slice::present(a);}return Slice::present(b);}";
    build(&format!("{header}{choose}")).unwrap();
    for source in ["a", "b"] {
        reject(
            &format!(
                "{header}{choose}fn run(a:&mut[u8],b:&mut[u8],c:bool)->usize{{
            let v=choose(a,b,c);{source}[0]=1;
            match v{{none{{return 0;}}present(s){{return s.len();}}}}}}"
            ),
            "live",
        );
    }
    let function =
        "fn f(a:&[u8])->Slice{if a.len()==0{return Slice::none;}return Slice::present(a);}";
    let caller="fn test()->(usize,error) with alloc{let mut b=allocate[u8](1)?;let v=f(b);resize(b,8)?;match v{none{return (0,0);}present(xs){return (xs.len(),0);}}}";
    reject(&format!("{header}{function}{caller}"), "live");
    build(&format!(
        "{header}fn f(a:&[u8])->Slice{{return Slice::none;}}{caller}"
    ))
    .unwrap();
    build(&format!(
        "{header}{function}fn valid(a:&[u8])->Slice{{return f(a);}}"
    ))
    .unwrap();
    reject("enum Change{empty,edit(&mut [u8])} fn f(a:&mut [u8])->usize{let c=Change::edit(a);a[0]=10;match c{empty{return 0;}edit(s){return s[0];}}}","live");
}

#[test]
fn attempts_are_local_and_retain_effect_and_join_rules() {
    reject(
        "fn f()->usize{match try 3{ok(n){return n;}error(code){return code;}}}",
        "checked operation",
    );
    reject(
        "fn f()->usize{match try allocate[u8](1){ok(_){return 1;}error(c){return c;}}}",
        "needs Alloc",
    );
    reject("fn f(a:&[u8])->usize with alloc{match try write(1,a){ok(n){return n;}error(c){return c;}}}","needs Io");
    reject("fn f()->usize with alloc{match try allocate[u8](1){ok(_){return 0;}error(c){let b=allocate[u8](1)?;return c;}}}","fallible result");
    reject("fn f(a:&mut Buffer[u8])->usize with alloc{match try resize(a,1){ok(n){return n;}error(c){return c;}}}","wrong payload binding");
    reject("fn consume(x:Buffer[u8])->error with alloc{fail 19;} fn f(x:Buffer[u8])->usize with alloc{match try consume(move(x)){ok{return 0;}error(c){return x.len();}}}","moved or released");
    build("fn consume(a:usize,x:Buffer[u8])->error with alloc{fail 19;} fn f(x:Buffer[u8],a:usize)->usize with alloc{match try consume(a+1,move(x)){ok{return 0;}error(c){return c;}}}").unwrap();
    reject("fn consume(a:usize,x:Buffer[u8])->error with alloc{fail 19;} fn f(x:Buffer[u8],a:usize)->usize with alloc{match try consume(a+1,move(x)){ok{return 0;}error(c){return x.len();}}}","moved or released");
    reject(
        "fn f(a:usize)->usize{match try a+1{ok(n){return n;}error(c){return n;}}}",
        "unknown binding",
    );
    reject(
        "fn f(x:usize)->usize{match try x+1{ok(n){return n;}}}",
        "missing match arm",
    );
}

#[test]
fn imported_variants_and_incremental_presence_changes_recheck_callers() {
    let mut workspace = Workspace::default();
    let mut session = Session::default();
    let lib = "enum Packet{end,block(&[u8])} fn read_block(x:&[u8])->Packet{return Packet::end;}";
    let start="use source: Packet as Event, read_block; pub fn start()->(usize,error) with alloc{let mut b=allocate[u8](8)?;let x:Event=read_block(b);resize(b,19)?;match x{end{return (0,0);}block(buf){return (buf.len(),0);}}}";
    workspace.set(0, "source", lib).unwrap();
    workspace.set(workspace.revision(), "front", start).unwrap();
    session.analyze(&mut workspace, "front", "start").unwrap();
    let at = lib.find("::end").unwrap() + 2;
    workspace
        .edit(workspace.revision(), "source", at..at + 3, "block(x)")
        .unwrap();
    let err = session
        .analyze(&mut workspace, "front", "start")
        .unwrap_err();
    assert!(err.contains("live"), "{err}");
    assert!(session.program(&workspace, "front", "start").is_none());
    assert_eq!(
        workspace
            .snapshot("front", "start")
            .unwrap()
            .compile(false)
            .unwrap_err(),
        err
    );
    workspace
        .edit(workspace.revision(), "source", at..at + 8, "end")
        .unwrap();
    session.analyze(&mut workspace, "front", "start").unwrap();
    let opening = lib.find("end,block").unwrap();
    workspace
        .edit(workspace.revision(), "source", opening..opening, "invalid,")
        .unwrap();
    let err = session
        .analyze(&mut workspace, "front", "start")
        .unwrap_err();
    assert!(err.contains("missing match arm 'invalid'"), "{err}");
}

#[test]
fn identical_storage_can_share_a_lane_while_loans_remain_separate() {
    let module=build("
        struct Page{bytes:Buffer[u8]}
        struct Borrowed{bytes:&[u8]}
        zero enum Cell[T]{empty,sleeping(T),awake(T)}
        enum Decision{end,ok(usize),error(usize)}
        enum Read{left(Borrowed),right(Borrowed)}
        fn active(c:&Cell[Page])->bool{match c{sleeping(_){return false;}awake(_){return true;}empty{return false;}}}
        fn lease(x:&[u8],y:&[u8],choose:bool)->Read{
            if choose{return Read::left(Borrowed{bytes:x});}
            return Read::right(Borrowed{bytes:y});
        }
    ").unwrap();
    assert_eq!(module.memory.layout("Cell.Page").unwrap().stride, 24);
    assert_eq!(module.memory.frame_bytes("Decision").unwrap(), 16);
    assert_eq!(module.memory.frame_bytes("Read").unwrap(), 40);
}

#[test]
fn values_can_contain_loans_but_storage_cannot_hold_them() {
    let m = build(include_str!("outcomes.pel")).unwrap();
    assert_eq!(m.memory.frame_bytes("Outcome.buf.8.mut.8").unwrap(), 40);
    let source = "enum Option[T]{none,some(T)} ";
    build(&format!(
        "{source}fn f(a:Option[&mut Buffer[u8]])->usize{{return 0;}}"
    ))
    .unwrap();
    for (body,why) in [
        ("fn f()->error with alloc{let b=allocate[&mut [u8]](2)?;return 0;}","element must"),
        ("fn f()->error with alloc{let b=allocate[&[u8]](2)?;return 0;}","element must"),
        ("fn f(a:&[Option[&mut Buffer[u8]]])->usize{return a.len();}","without a zero constructor"),
        ("fn f()->(Option[&[u8]],error) with alloc{let b=allocate[u8](1)?;return (Option[&[u8]]::some(b),0);}","escapes local"),
        ("fn f(x:&[u8])->Option[&mut [u8]]{return Option[&mut [u8]]::some(x);}","expected &mut [u8], found &[u8]"),
        ("fn f(v:Option[Buffer[u8]])->usize{return 0;}","allocation authority"),
        ("fn looped[T]()->usize{return looped[Buffer[T]]();} pub fn g()->usize{return looped[usize]();}","grow on a recursive path"),
        ("struct List[T]{items:Buffer[T]} fn f(x:&List[&[u8]])->usize{return 0;}","element must"),
        ("fn f(x:&[u8])->Option[&[u8]]{let o=Option[&mut [u8]]::none;return move(o);}","incompatible record"),
    ]{
        reject(&format!("{source}{body}"),why);
    }
    build(&format!(
        "{source}fn f(a:bool)->Option[bool]{{return Option[bool]::some(a);}}"
    ))
    .unwrap();
}
