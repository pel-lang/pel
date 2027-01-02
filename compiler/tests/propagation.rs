pub mod support;

use pel_compiler::{
    arm64, build,
    workspace::{Session, Workspace},
};

const TYPES: &str = "enum Result[T,E] { ok(T), error(E) } enum Status[E] { ok, error(E) }";
const SHAPE: &str = "typed propagation needs exactly two variants";

fn accept(body: &str) {
    build(&format!("{TYPES}\n{body}")).unwrap_or_else(|e| panic!("{e}\n{body}"));
}

fn reject(body: &str, expected: &str) {
    let reason = build(&format!("{TYPES}\n{body}")).expect_err(body);
    assert!(reason.contains(expected), "{reason}\n{body}");
}

#[test]
fn a_typed_error_wins_over_cleanup_even_when_the_payload_is_zero() {
    let module = build(include_str!("scoped_result.pel")).unwrap();
    for abi in [arm64::Abi::Mixed, arm64::Abi::Fields, arm64::Abi::Indirect] {
        let options = arm64::Options {
            abi,
            hooks: true,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for compile in [arm64::compile, arm64::compile_without_search] {
            support::run(
                &compile(&module, &options).unwrap(),
                concat!(include_str!("host.h"), include_str!("scoped_result.c")),
            );
        }
    }
}

#[test]
fn a_short_write_preserves_the_pending_buffer_and_stops_the_batch() {
    let module = build(include_str!("propagation.pel")).unwrap();
    let options = arm64::Options {
        hooks: true,
        ranges: true,
        abi: arm64::Abi::Mixed,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for compile in [arm64::compile, arm64::compile_without_search] {
        let image = compile(&module, &options).unwrap();
        support::run(
            &image,
            concat!(include_str!("host.h"), include_str!("propagation.c")),
        );
    }
}

#[test]
fn a_call_without_a_success_value_propagates_as_a_statement() {
    let persist = "fn persist()->Status[usize]{return Status::ok;}";
    for (statement, reason) in [
        ("let n = persist()?;", "no success value"),
        ("let n:usize = persist()?;", "no success value"),
        ("let n:&usize = persist()?;", "expected an indexed element"),
        ("return Status::error(persist()?);", "no success value"),
        ("if persist()? == 0 { fail 5; }", "expected a result"),
        ("persist();", "expected a field or scalar value"),
    ] {
        reject(
            &format!("{persist} fn f()->Status[usize]{{{statement} return Status::ok;}}"),
            reason,
        );
    }
    reject(
        "fn read_number()->Result[usize,usize]{return Result::ok(1);}
        fn f()->Status[usize]{read_number()?;return Status::ok;}",
        "unused result",
    );
    accept(
        "seal {
            enum Saved {error(usize),ok}
            fn persist()->Saved{fail 0;}
            fn twice()->Saved{persist()?;persist()?;return Saved::ok;}
        }",
    );
}

#[test]
fn expression_and_local_inference_follow_the_success_case() {
    accept(
        "
        struct Issue { code: usize }
        enum Read { error(Issue), ok(u8) }
        fn read_byte(n: u8) -> Read {
            if n == 0 { fail Issue { code: 35 }; }
            return Read::ok(n);
        }
        fn same[T](x: T) -> T { return move(x); }
        fn check(n: u8) -> Result[bool,Issue] {
            let a = read_byte(n)?;
            let b = same(a);
            return Result[bool,Issue]::ok(b == same(read_byte(b)?));
        }
    ",
    );
    accept(
        "
        enum Shared { ok(usize), error(usize) }
        fn token() -> Shared { fail 0; }
        fn next() -> Shared { return Shared::ok(token()?); }
    ",
    );
}

#[test]
fn only_visible_two_case_outcomes_propagate() {
    for (cases, value) in [
        ("ok(usize),other(usize)", "ok(1)"),
        ("ok(usize),error(usize),pending", "ok(1)"),
        ("ok,error(usize),pending", "ok"),
        ("ok,error", "ok"),
        ("ok(usize),error", "error"),
    ] {
        reject(
            &format!(
                "enum Read{{{cases}}} fn get()->Read{{return Read::{value};}}
            fn f()->Result[usize,usize]{{return Result[usize,usize]::ok(get()?);}}"
            ),
            SHAPE,
        );
    }
    reject(
        "seal { enum Read{ok(usize),error(usize)} fn get()->Read{return Read::ok(1);} }
        fn f()->Result[usize,usize]{return Result[usize,usize]::ok(get()?);}",
        "sealed",
    );
    reject(
        "seal { enum Hidden{ok(usize),error(usize)} }
        fn f()->Hidden{fail 7;}",
        "sealed",
    );
    reject(
        "seal { enum Saved{ok,error(usize)} fn persist()->Saved{fail 0;} }
        fn f()->Status[usize]{persist()?;return Status::ok;}",
        "sealed",
    );
    reject(
        "seal { enum Hidden{ok,error(usize)} }
        fn f()->Hidden{fail 0;}",
        "sealed",
    );
    reject(
        "enum Other{ok(usize),error(usize),waiting}
        fn get()->Result[usize,usize]{fail 7;}
        fn f()->Other{return Other::ok(get()?);}",
        SHAPE,
    );
}

#[test]
fn error_identity_is_nominal_and_distinct_from_status() {
    reject(
        "struct A{n:usize} struct B{n:usize}
        fn persist()->Status[A]{fail A{n:0};}
        fn f()->Status[B]{persist()?;return Status::ok;}",
        "expected B, found A",
    );
    reject(
        "fn persist()->Status[usize]{fail 0;}
        fn f()->error{persist()?;return 0;}",
        "typed propagation",
    );
    accept(
        "fn persist()->error{return 0;}
        fn f()->Status[usize]{persist()?;return Status::ok;}",
    );
    reject(
        "fn persist()->error{return 0;}
        fn f()->Status[u8]{persist()?;return Status::ok;}",
        "Use 'match try'",
    );
    accept(
        "fn get()->(Result[usize,usize],error){return (Result[usize,usize]::error(0),0);}
        fn f()->(usize,error){match get()?{ok(n){return (n,0);}error(code){return (code,0);}}}",
    );
    reject(
        "struct A{n:usize} struct B{n:usize}
        fn get()->Result[usize,A]{fail A{n:7};}
        fn f()->Result[usize,B]{return Result[usize,B]::ok(get()?);}",
        "expected B, found A",
    );
    reject(
        "fn get()->Result[usize,u8]{fail 7;}
        fn f()->Result[usize,usize]{return Result[usize,usize]::ok(get()?);}",
        "expected usize, found u8",
    );
    reject(
        "fn get()->Result[usize,usize]{fail 7;}
        fn f()->(usize,error){return (get()?,0);}",
        "typed propagation",
    );
    accept(
        "fn get()->(usize,error){fail 7;}
        fn f()->Result[usize,usize]{return Result[usize,usize]::ok(get()?);}",
    );
    reject(
        "enum Reason{io(usize)} fn get()->(usize,error){fail 7;}
        fn f()->Result[usize,Reason]{return Result::ok(get()?);}",
        "expected Reason, found usize",
    );
    reject(
        "struct Issue{n:usize} fn f()->Result[usize,Issue]{fail 7;}",
        "expected Issue",
    );
    reject(
        "fn get()->Result[usize,usize] with io {fail 7;}
        fn f()->Result[usize,usize]{return Result[usize,usize]::ok(get()?);}",
        "needs Io",
    );
}

#[test]
fn numeric_status_conversion_obeys_visibility_effects_and_loan_origins() {
    reject(
        "seal {enum Secret{ok,error(usize)}}
         fn send()->error{return 42;}
         fn f()->Secret{send()?;return Secret::ok;}",
        "sealed",
    );
    reject(
        "enum Step{ok,error(usize),busy}
         fn send()->error{return 42;}
         fn f()->Step{send()?;return Step::ok;}",
        SHAPE,
    );
    reject(
        "fn send()->error with io{return 42;}
         fn f()->Status[usize]{send()?;return Status::ok;}",
        "needs Io",
    );
    reject(
        "fn send()->(usize,error){return (7,42);}
         fn f()->Status[usize]{send()?;return Status::ok;}",
        "unused result",
    );
    reject(
        "fn at(a:&mut [usize])->(&mut usize,error){return (a[0],0);}
         fn f(a:&mut Buffer[usize])->Status[usize] with alloc{
             let mut value=at(a)?;
             resize(a,2)?;
             value=7;
             return Status::ok;
         }",
        "conflicts with live view",
    );
    reject(
        "seal { affine struct Handle { id:usize }
         fn close(h:&mut Handle)->error{return 0;}
         fn open()->(Handle,error) finally close {return (Handle{id:1},0);} }
         fn f()->Status[u32]{using h=open()?;return Status::ok;}",
        "error(usize) variant for cleanup",
    );
    accept(
        "fn send()->error{return 42;}
         fn f()->Status[usize] {
             match try send() {
                 ok {return Status::ok;}
                 error(code){fail code+1;}
             }
         }",
    );
}

#[test]
fn transfers_keep_owners_and_loans_linear() {
    reject(
        "fn persist(data:Buffer[u8])->Status[Buffer[u8]] with alloc {fail move(data);}
        fn f(data:Buffer[u8])->Status[Buffer[u8]] with alloc {
            persist(move(data))?;
            fail move(data);
        }",
        "moved or released",
    );
    reject(
        "fn borrow(a:&[u8])->Status[&[u8]]{fail a;}
        fn f()->Status[&[u8]]{
            let mut local=local_array[u8](8);
            borrow(local)?;
            return Status::ok;
        }",
        "escapes local",
    );
    accept(
        "enum Both { error(Buffer[u8]), ok(Buffer[u8]) }
        fn get(data:Buffer[u8])->Both with alloc {
            if data.len()==0 {fail move(data);}
            return Both::ok(move(data));
        }
        fn f(data:Buffer[u8])->Result[usize,Buffer[u8]] with alloc {
            let bytes=get(move(data))?;
            return Result[usize,Buffer[u8]]::ok(bytes.len());
        }",
    );
    reject(
        "fn get(data:Buffer[u8])->Result[usize,Buffer[u8]] with alloc {fail move(data);}
        fn f(data:Buffer[u8])->Result[usize,Buffer[u8]] with alloc {
            let n=get(move(data))?;
            return Result[usize,Buffer[u8]]::ok(data.len());
        }",
        "moved or released",
    );
    reject(
        "affine struct Ticket{number:usize}
        fn get(t:Ticket)->Result[Ticket,usize]{return Result[Ticket,usize]::ok(move(t));}
        fn f(t:Ticket)->Result[usize,usize]{
            let x=get(move(t))?;
            let y=move(x);
            return Result[usize,usize]::ok(x.number);
        }",
        "moved",
    );
    reject(
        "fn borrow(a:&[u8])->Result[usize,&[u8]]{fail a;}
        fn f()->Result[usize,&[u8]]{
            let mut local=local_array[u8](8);
            return Result[usize,&[u8]]::ok(borrow(local)?);
        }",
        "escapes local",
    );
    reject(
        "fn borrow(a:&mut [u8])->Result[&mut [u8],usize]{return Result[&mut [u8],usize]::ok(a);}
        fn f(a:&mut [u8])->Result[usize,usize]{
            let mut view=borrow(a)?;
            a[0]=1;
            return Result[usize,usize]::ok(view[0]);
        }",
        "live",
    );
}

#[test]
fn edited_imports_recheck_the_error_type_and_shape() {
    let lib = "enum Response {ok(usize),error(usize)}
        enum Status[E] {ok,error(E)}
        fn persist[E](n:E)->Status[E]{fail move(n);}
        fn read_number(n:usize)->Response{if n==0{fail 7;} return Response::ok(n);}";
    let start = "use source: read_number, persist;
        enum Reply{error(usize),ok(usize)}
        fn step(n:usize)->Reply{persist(n)?;return Reply::ok(read_number(n)?);}
        pub fn start(n:usize)->usize{match step(n){ok(r){return r;}error(code){return code;}}}";
    let mut inputs = Workspace::default();
    let mut session = Session::default();
    inputs.set(0, "source", lib).unwrap();
    inputs.set(inputs.revision(), "front", start).unwrap();
    session.analyze(&mut inputs, "front", "start").unwrap();
    for (file, text, before, after, why) in [
        (
            "source",
            lib,
            "ok,error(E)",
            "ok(E),error(E)",
            "unused result",
        ),
        ("source", lib, "ok,error(E)", "ok,error(E),pending", SHAPE),
        (
            "front",
            start,
            "persist(n)?",
            "persist(true)?",
            "expected usize, found bool",
        ),
        (
            "front",
            start,
            "persist(n)?",
            "let x=persist(n)?",
            "no success value",
        ),
        (
            "source",
            lib,
            "error(usize)",
            "error(u8)",
            "expected usize, found u8",
        ),
        ("source", lib, "error(usize)", "error(usize),busy", SHAPE),
        (
            "front",
            start,
            "read_number(n)?",
            "read_number(n)",
            "expected usize",
        ),
    ] {
        let at = text.find(before).unwrap();
        inputs
            .edit(inputs.revision(), file, at..at + before.len(), after)
            .unwrap();
        let err = session.analyze(&mut inputs, "front", "start").unwrap_err();
        assert!(err.contains(why), "{err}");
        assert!(session.program(&inputs, "front", "start").is_none());
        assert_eq!(
            inputs
                .snapshot("front", "start")
                .unwrap()
                .compile(false)
                .unwrap_err(),
            err
        );
        inputs
            .edit(inputs.revision(), file, at..at + after.len(), before)
            .unwrap();
        session.analyze(&mut inputs, "front", "start").unwrap();
        let restored = session.program(&inputs, "front", "start").unwrap();
        let fresh = inputs
            .snapshot("front", "start")
            .unwrap()
            .compile(false)
            .unwrap();
        let options = arm64::Options::default();
        for compile in [arm64::compile, arm64::compile_without_search] {
            let bytes = |module| {
                compile(module, &options)
                    .unwrap()
                    .encode(options.linux)
                    .unwrap()
            };
            assert_eq!(bytes(restored), bytes(&fresh));
        }
    }
}
