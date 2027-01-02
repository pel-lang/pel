pub mod support;

use pel_compiler::{
    arm64, build,
    ir::Op,
    workspace::{Session, Workspace},
};
use std::fmt::Write;

fn reject(text: &str, reason: &str) {
    let error = build(text).expect_err(text);
    assert!(
        error.contains(reason),
        "expected {reason}, got {error}\n{text}"
    );
}

#[test]
fn only_a_visible_payload_and_a_diverging_fallback_introduce_a_name() {
    let prefix = "enum Step{end,got(usize),bad(usize)} fn f(s:Step)->usize";
    for (body, reason) in [
        ("let got(x)=s; return x;", "expected 'else'"),
        ("let got(x)=s else{return 0;} return x;", "expected ';'"),
        ("let got(x)=s else{}; return x;", "must not fall through"),
        (
            "let got(x)=s else{if true{return 0;}}; return x;",
            "must not fall through",
        ),
        ("let got(x)=s else{break;}; return x;", "outside a loop"),
        (
            "let got(x)=s else{return x;}; return x;",
            "unknown binding 'x'",
        ),
        (
            "let got(x)=s else{let z=2;return z;}; return z;",
            "unknown binding 'z'",
        ),
        (
            "{let got(x)=s else{return 0;};} return x;",
            "unknown binding 'x'",
        ),
        (
            "let got(s)=s else{return 0;}; return 1;",
            "duplicate or reserved binding 's'",
        ),
        (
            "let got(error)=s else{return 0;}; return 1;",
            "reserved payload binding",
        ),
        ("let end(x)=s else{return 0;}; return x;", "has no payload"),
        (
            "let missing(x)=s else{return 0;}; return x;",
            "unknown variant 'missing'",
        ),
        (
            "let got(x)=1 else{return 0;}; return x;",
            "expected an enum",
        ),
        (
            "let mut got(x)=s else{return 0;}; return x;",
            "before the payload name",
        ),
        (
            "let got(mut x)=&s else{return 0;}; return x;",
            "immutable binding",
        ),
        (
            "let got(x)=s else{return 0;}; x=1; return x;",
            "assignment requires a mutable place",
        ),
        (
            "let got(_)=s else{return 0;}; return _;",
            "discards a value",
        ),
        (
            "match s{end{return 0;} got(x){return x;}}",
            "missing match arm 'bad'",
        ),
    ] {
        reject(&format!("{prefix}{{{body}}}"), reason);
    }
    reject(
        "seal{enum Key{a,b(usize)}} fn f(k:Key)->usize{let b(x)=k else{return 0;};return x;}",
        "variants of 'Key' are sealed",
    );
    build(&format!(
        "{prefix}{{let got(mut n)=s else{{let n=7;return n;}};n=n+1;return n;}}"
    ))
    .unwrap();
}

#[test]
fn both_paths_respect_transfers_and_only_the_selected_path_borrows() {
    let owner = "enum Slot{empty,full(Buffer[u8])} fn f(s:Slot)->usize with alloc";
    for (body, reason) in [
        (
            "let full(x)=s else{let a=move(s);return 0;};return x.len();",
            "moved or released",
        ),
        (
            "let full(x)=s else{return 0;};let a=move(s);return x.len();",
            "moved or released",
        ),
        (
            "let full(x)=&s else{return 0;};let a=move(s);return x.len();",
            "moved or released",
        ),
        (
            "let full(x)=&s else{return 0;};let a=move(x);return a.len();",
            "move needs an owner",
        ),
    ] {
        reject(&format!("{owner}{{{body}}}"), reason);
    }
    build(&format!(
        "{owner}{{
            let full(x)=&s else{{let a=move(s);return 0;}};
            let n=x.len();let b=move(s);return n;
        }}"
    ))
    .unwrap();
    reject(
        "enum Lease{none,view(&mut [u8])}
        fn f(a:&mut [u8])->usize{
            let view(mut v)=Lease::view(a) else{return 0;};
            a[0]=1;return v[0];
        }",
        "live",
    );
    reject(
        "zero enum Cell{empty,row(Buffer[u8])}
        fn f(a:&mut [Cell])->usize with alloc{
            let row(b)=&a[0] else{return 0;};
            let other=take(a[0]);return b.len();
        }",
        "live",
    );
    reject(
        "affine struct Ticket{n:usize}
        zero enum Cell{empty,row(Ticket)}
        fn f(a:&mut [Cell])->usize{
            let row(t)=&a[0] else{return 0;};
            let other=take(a[0]);return t.n;
        }",
        "live affine loan",
    );
}

#[test]
fn an_imported_constant_can_share_a_name_with_a_generic_payload() {
    let mut project = Workspace::default();
    let mut session = Session::default();
    let lib = "const fallback:usize=7; enum Entry[T]{missing,found(T)}
        fn identity[T](x:T)->T{return move(x);}";
    let client = "use source: fallback, Entry as Item, identity;
        pub fn run(n:usize)->usize{
            let found(fallback)=Item[usize]::found(n) else{return identity(fallback);};
            return identity(fallback);
        }";
    project.set(0, "source", lib).unwrap();
    project.set(project.revision(), "client", client).unwrap();
    session.analyze(&mut project, "client", "run").unwrap();
    let snapshot = project.snapshot("client", "run").unwrap();
    assert!(snapshot.source().contains("let found(fallback)"));
    assert_eq!(snapshot.source().matches("(fallback)").count(), 2);
    let at = client.find("found(fallback)").unwrap();
    project
        .edit(project.revision(), "client", at..at + 5, "missing")
        .unwrap();
    let error = session.analyze(&mut project, "client", "run").unwrap_err();
    assert_eq!(
        project
            .snapshot("client", "run")
            .unwrap()
            .compile(false)
            .unwrap_err(),
        error
    );
    assert!(session.program(&project, "client", "run").is_none());
}

#[test]
fn sequential_bindings_do_not_nest_or_repeat_the_subject() {
    let mut src = String::from(
        "enum Step{stop,next(usize)}
        fn read_at(x:&[usize],i:usize)->Step{
            if i>=x.len(){return Step::stop;}
            return Step::next(x[i]);
        }
        pub fn walk(rows:&[usize],p0:usize)->usize{",
    );
    for i in 0..128 {
        writeln!(
            src,
            "let next(p{})=read_at(rows,p{i}) else{{return {i};}};",
            i + 1
        )
        .unwrap();
    }
    src.push_str("return p128;}");
    let module = build(&src).unwrap();
    let walk = &module.graphs[module.find("walk").unwrap()];
    let calls = walk
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter(|s| matches!(s.op, Op::Call(..)));
    assert_eq!(calls.count(), 128);
}

fn run(entry: &str, driver: &str) {
    let mut project = Workspace::default();
    for (module, source) in [
        ("slice", include_str!("../../lib/slice.pel")),
        ("vector", include_str!("../../lib/vector.pel")),
        ("digits", include_str!("../../lib/digits.pel")),
        ("client", include_str!("let_else.pel")),
    ] {
        project.set(project.revision(), module, source).unwrap();
    }
    let compiled = project
        .snapshot("client", entry)
        .unwrap()
        .compile(false)
        .unwrap();
    let options = arm64::Options {
        abi: arm64::Abi::Mixed,
        hooks: true,
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let driver = format!("{}\n{driver}", include_str!("host.h"));
    for compile in [arm64::compile, arm64::compile_without_search] {
        let image = compile(&compiled, &options).unwrap();
        support::run(&image, &driver);
    }
}

#[test]
fn stream_fields_advance_once_and_keep_the_slice_origin() {
    run(
        "total",
        r#"
typedef struct { W value, code; } Result;
Result total(const char *, W, const char *, W);

int main(void) {
    reset(0);
    const char *text = "units=3\nother=bad\nskip\nunits=8\n";
    for (W n = 0; n <= strlen(text); n++) {
        Result r = total(text, n, "units", 5);
        if (n && text[n - 1] != '\n') require(!r.value && r.code == 34);
        else require(!r.code && r.value == (!n ? 0 : n == strlen(text) ? 11 : 3));
    }
    Result bad = total(text, strlen(text), "other", 5);
    require(!bad.value && bad.code == 22);
    require(!attempts);
    clean();
    return 0;
}
"#,
    );
}

#[test]
fn skipped_and_extracted_owners_are_released_once_even_on_allocation_failure() {
    run(
        "drain",
        r#"
typedef struct { W value, code; } Result;
Result drain(const uint8_t *, W);

int main(void) {
    uint8_t sizes[] = {0, 3, 17, 0, 4, 255, 7, 0, 1, 33, 0, 52, 55, 0, 0, 1, 2};
    W expected = 0;
    for (W n = 0; n <= sizeof sizes; ++n) {
        if (n) expected += sizes[n - 1];
        reset(0);
        Result r = drain(sizes, n);
        require(!r.code && r.value == expected);
        require(releases == n + (n != 0));
        clean();
        W count = attempts;
        for (W fail = 1; fail <= count; ++fail) {
            reset(fail);
            r = drain(sizes, n);
            require(!r.value && r.code == ENOMEM && attempts == fail);
            clean();
        }
    }
    return 0;
}
"#,
    );
}

#[test]
fn fallback_finalizers_run_before_owned_results_are_published() {
    run(
        "retry",
        r#"
typedef struct { W value, code; } Result;
Result retry(W, W);

int main(void) {
    reset(0);
    Result r = retry(0, 19);
    require(!r.code && r.value == 7 && releases == 1);
    clean();
    for (W status = 0; status <= 19; status += 19) {
        reset(0);
        r = retry(1, status);
        require(r.code == status && r.value == (status ? 0 : 13) && releases == 2);
        clean();
        reset(2);
        r = retry(1, status);
        require(r.code == ENOMEM && !r.value && releases == 1);
        clean();
    }
    return 0;
}
"#,
    );
}
