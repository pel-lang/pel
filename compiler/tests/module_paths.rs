pub mod support;

use pel_compiler::{
    arm64,
    workspace::{Session, Workspace},
};

fn set(w: &mut Workspace, module: &str, text: &str) {
    w.set(w.revision(), module, text).unwrap();
}

fn execute(w: &mut Workspace) {
    let request = w.snapshot("app", "main").unwrap();
    let module = request.compile(false).unwrap();
    let options = arm64::Options {
        entry: Some("main"),
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for compile in [arm64::compile, arm64::compile_without_search] {
        support::run(&compile(&module, &options).unwrap(), "");
    }
}

#[test]
fn an_imported_function_cannot_turn_into_a_local_callback() {
    for visibility in ["", "pub "] {
        let mut w = Workspace::default();
        set(
            &mut w,
            "math",
            &format!("{visibility}fn step(x:usize)->usize{{return x+1;}}"),
        );
        for (import, call) in [
            ("use math: step as next;", "next"),
            ("use math as ops;", "ops::step"),
            ("use math;", "math::step"),
        ] {
            let text = "
                struct Count { value:usize }
                fn dec(n:usize)->usize {return n-1;}
                fn run[step:fn(usize)->usize](n:usize)->usize {
                    let step_=n+1;
                    return next(step(n))+step_;
                }
                fn main()->error {
                    let step=fn dec;
                    if step(5)!=4 || next(5)!=6 {return 1;}
                    let record=Count{value:next(5)};
                    if record.value!=6 {return 3;}
                    let saved=fn next;
                    if saved(5)!=6 || run[fn dec](5)!=11 {return 2;}
                    return 0;
                }"
            .replace("next", call);
            set(&mut w, "app", &format!("{import}{text}"));
            execute(&mut w);
        }
    }
}

#[test]
fn paths_follow_their_module_through_types_operations_and_values() {
    let mut w = Workspace::default();
    set(
        &mut w,
        "rows",
        "
        enum Row[T] { empty, full(T) }
        struct Cell[T] { value:T }
        type Update[T]=fn(T)->T;
        const START:usize=7;
        fn step(n:usize)->usize{return n+1;}
        fn unused()->usize{return missing();}
    ",
    );
    set(
        &mut w,
        "indexes",
        "
        const START:usize=2;
        fn step(n:usize)->usize{return n+3;}
    ",
    );
    set(
        &mut w,
        "app",
        "
        use rows as r;
        use indexes as i;
        const BASE:usize=i::START+r::START;
        fn apply[f:r::Update[usize]](x:&r::Cell[usize])->r::Row[usize] {
            return r::Row::full(f(x.value));
        }
        fn main()->error {
            let r=fn r::step;
            let row=r::Cell[usize]{ value:r(BASE) };
            let full(x)=apply[fn i::step](row) else {return 1;};
            let saved:r::Row[usize]=r::Row::full(x);
            match saved {
                empty {return 2;}
                full(v) {if v!=13 || i ::
                    step(0)!=3 {return 3;}}
            }
            return 0;
        }",
    );
    let selected = w.snapshot("app", "main").unwrap();
    assert!(!selected.source().contains("missing"));
    assert!(selected
        .inputs()
        .iter()
        .any(|x| x.links.get("i::step") == Some(&("indexes".to_owned(), "step".to_owned()))));
    execute(&mut w);
}

#[test]
fn a_qualifier_does_not_open_the_module_or_grant_access_to_other_names() {
    let mut w = Workspace::default();
    set(
        &mut w,
        "source",
        "seal { private fn raw()->usize{return 4;} fn item()->usize{return raw();} }",
    );
    set(
        &mut w,
        "other",
        "use source as s; fn read_item()->usize{return s::item();}",
    );
    for (header, body, reason) in [
        ("use source as s;", "item()", "unknown call"),
        (
            "use source as s;",
            "source::item()",
            "unknown module qualifier",
        ),
        ("use source as s;", "s::missing()", "missing 'missing'"),
        ("use source as s;", "s::raw()", "private to its seal"),
        ("use source as s;", "s::item", "wrong declaration kind"),
        (
            "use source as s;use other as s;",
            "s::item()",
            "repeated module qualifier",
        ),
        ("use source as Origin;", "0", "invalid module alias"),
        ("use source as fn;", "0", "invalid module alias"),
        (
            "use source: item;",
            "source::item()",
            "unknown module qualifier",
        ),
        ("use other as o;", "o::item()", "missing 'item'"),
        ("use other as o;", "s::item()", "unknown module qualifier"),
    ] {
        set(
            &mut w,
            "app",
            &format!("{header} fn main()->error{{return {body};}}"),
        );
        let err = w.snapshot("app", "main").err().expect(body);
        assert!(err.contains(reason), "{header} {body} produced {err}");
    }
}

#[test]
fn editing_a_namespace_or_its_target_invalidates_the_previous_answer() {
    let mut w = Workspace::default();
    let mut session = Session::default();
    let app = "use first as source;fn main()->error{return source::status();}";
    let ready = "fn status()->error{return 0;}";
    set(&mut w, "first", ready);
    set(&mut w, "other", ready);
    set(&mut w, "app", app);
    session.analyze(&mut w, "app", "main").unwrap();
    let original = w.snapshot("app", "main").unwrap();
    let from = app.find("first").unwrap();
    w.edit(w.revision(), "app", from..from + 5, "other")
        .unwrap();
    assert!(session.program(&w, "app", "main").is_none());
    let second = w.snapshot("app", "main").unwrap();
    assert_eq!(original.source(), second.source());
    assert!(!second.same_inputs(&original));
    session.analyze(&mut w, "app", "main").unwrap();
    set(&mut w, "first", "fn status()->error{return bad;}");
    assert!(w.snapshot("app", "main").unwrap().same_inputs(&second));
    for bad in [
        "fn unused()->error{return 0;}",
        "fn status()->error{return true;}",
    ] {
        set(&mut w, "other", bad);
        assert!(session.analyze(&mut w, "app", "main").is_err());
        assert!(session.program(&w, "app", "main").is_none());
        set(&mut w, "other", ready);
        session.analyze(&mut w, "app", "main").unwrap();
        assert!(w.snapshot("app", "main").unwrap().same_inputs(&second));
    }
}

#[test]
fn the_defining_module_owns_the_contract_and_the_public_symbol() {
    let mut w = Workspace::default();
    let page = "fn apply(x:usize)->usize ensures result==x;";
    for module in ["first", "other"] {
        set(&mut w, module, "impl apply {return x;}");
        w.bind(w.revision(), module, "apply", page).unwrap();
    }
    let app =
        "use first as f; use other as g; pub fn call(apply:usize)->usize{return f::apply(apply);}";
    set(&mut w, "app", app);
    let first = w.snapshot("app", "call").unwrap();
    first.compile(false).unwrap();
    assert_eq!(first.contracts().len(), 1);
    assert_eq!(first.contracts()[0].module, "first");
    assert_eq!(first.declarations()[0].resolved, "apply");
    set(&mut w, "app", &app.replace("f::apply", "g::apply"));
    let other = w.snapshot("app", "call").unwrap();
    other.compile(false).unwrap();
    assert_eq!(other.contracts()[0].module, "other");
    assert!(!first.same_inputs(&other));
    w.bind(
        w.revision(),
        "other",
        "apply",
        &page.replace("result==x", "result>=x"),
    )
    .unwrap();
    let changed = w.snapshot("app", "call").unwrap();
    assert_eq!(changed.source(), other.source());
    assert!(!changed.same_inputs(&other));
    set(
        &mut w,
        "app",
        &app.replace("f::apply(apply)", "g::apply(f::apply(apply))"),
    );
    assert!(w
        .snapshot("app", "call")
        .unwrap_err()
        .contains("duplicate machine symbol"));
}

#[test]
fn a_path_can_start_a_block_after_a_constant() {
    let mut w = Workspace::default();
    set(
        &mut w,
        "limits",
        "const MAX:usize=3; fn tick(n:&mut usize) {n=n+1;}",
    );
    set(
        &mut w,
        "app",
        "
        use limits as counts;
        const LIMIT:usize=2;
        const ON:bool=true;
        struct State { n:usize }
        fn main()->error {
            let mut n=0;
            if n<LIMIT {counts::tick(n);}
            if n!=1 {return 1;}
            while n<counts::MAX {counts::tick(n);}
            if n!=3 {return 2;}
            if ON {counts :: tick(n);}
            if ON {}
            let s=State{n};
            if s.n!=4 {return 3;}
            return 0;
        }",
    );
    execute(&mut w);
}

#[test]
fn shorthand_keeps_its_field_label_when_a_constant_is_renamed() {
    let mut w = Workspace::default();
    set(&mut w, "defaults", "const PAGES:usize=12;");
    set(
        &mut w,
        "format",
        "struct Row[T] {count:usize, first:T, last:T}",
    );
    let explicit = "
        use defaults: PAGES as count;
        use format as f;
        fn row(PAGES:usize)->f::Row[usize] {
            let last=PAGES;
            return f::Row{last:last,count:count,first:count+1};
        }
        fn main()->error {
            let record=row(17);
            if record.count!=12 || record.first!=13 || record.last!=17 {return 1;}
            let count=5;
            let first=4;
            let last=3;
            let another=f::Row[usize]{count:count,first:first,last:last,};
            if another.count+another.first+another.last!=12 {return 2;}
            return 0;
        }";
    let short = explicit
        .replace("count:count", "count")
        .replace("last:last", "last")
        .replace("first:first", "first");
    let mut control = None;
    for text in [explicit, short.as_str()] {
        set(&mut w, "app", text);
        execute(&mut w);
        let m = w.snapshot("app", "main").unwrap().compile(false).unwrap();
        let code = arm64::compile(
            &m,
            &arm64::Options {
                entry: Some("main"),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(control.get_or_insert_with(|| code.text.clone()), &code.text);
    }
}

#[test]
fn shorthand_preserves_evaluation_order_loans_and_transfers() {
    let mut w = Workspace::default();
    let src = "
        struct Pair { first:usize, second:usize }
        struct View[T] { data:&mut T }
        struct Payload { data: Buffer[u8] }
        fn bump(n:&mut usize)->usize {n=n+1;return n;}
        fn hold[T](items:&mut [T])->View[T] {
            let mut data:&mut T=items[0];
            return View{data};
        }
        fn main()->error with alloc {
            let mut first=4;
            let pair=Pair{second:bump(first),first};
            if pair.second!=5 || pair.first!=5 {return 1;}
            let mut data=allocate[u8](1)?;
            let mut view=hold(data);
            view.data=9;
            let owned=Payload{data:move(data)};
            if owned.data[0]!=9 {return 2;}
            return 0;
        }";
    set(&mut w, "app", src);
    execute(&mut w);
    for (from, to, reason) in [
        ("data:move(data)", "data", "expected Buffer[u8]"),
        (
            "view.data=9",
            "resize(data,2)?;view.data=9",
            "conflicts with live view",
        ),
        (
            "second:bump(first),first",
            "first,first",
            "repeated field 'Pair.first'",
        ),
        (
            "second:bump(first),first",
            "second:bump(first),missing",
            "unknown constant 'missing'",
        ),
        (
            "return View{data};",
            "return View{items};",
            "unknown field 'View[u8].items'",
        ),
    ] {
        set(&mut w, "app", &src.replace(from, to));
        let err = w
            .snapshot("app", "main")
            .and_then(|q| q.compile(false))
            .err()
            .expect(to);
        assert!(err.contains(reason), "{to} produced {err}");
    }
}
