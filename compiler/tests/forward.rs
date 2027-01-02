pub mod support;

use pel_compiler::{arm64, build, contracts, ir::Module, workspace::Workspace};

fn run_both(module: &Module, abi: arm64::Abi, hooks: bool, driver: &str) {
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        abi,
        hooks,
        ..Default::default()
    };
    support::run(
        &arm64::compile_without_search(module, &options).unwrap(),
        driver,
    );
    support::run(&arm64::compile(module, &options).unwrap(), driver);
}

#[test]
fn direct_results_keep_partial_progress_and_obligations() {
    let source = "fn portion(n:usize)->(usize,error) requires n<100 ensures result==0 {
        if n>7 {return (7,42);} return (n,0);
    }
    pub fn project(n:usize)->(usize,error) {return portion(n);}";
    for (call, value) in [("portion(n)", 7), ("(portion(n)?,0)", 0)] {
        let module = build(&source.replace("portion(n)", call)).unwrap();
        let page = contracts::program_page(&module, module.find("project").unwrap(), 0).unwrap();
        for clause in [
            "n < 100",
            &format!("n > 7 ==> result.0 == {value} && result.1 == 42"),
            "n <= 7 ==> result.0 == n && result.1 == 0",
        ] {
            assert!(page.contains(clause), "{page}");
        }
        let open = module.obligations();
        for clause in [
            "open body project",
            "open body pel_local.portion",
            "open call project",
            "line 4 to pel_local.portion",
        ] {
            assert!(open.contains(clause), "{open}");
        }
    }
}

#[test]
fn the_error_arm_observes_the_outer_calls_value() {
    let source = "
    fn inner(n:usize)->(usize,error) {
        if n==0 {return (123,63);}
        return (n,0);
    }
    fn portion(n:usize)->(usize,error) ensures result==0 {
        if n>7 {return (7,28);}
        return (n,0);
    }
    pub fn project(n:usize)->(usize,error) {
        match try portion(inner(n)?) {
            ok(v) {return (v,0);}
            error(done,code) {return (done,code);}
        }
    }";
    let module = build(source).unwrap();
    let page = contracts::program_page(&module, module.find("project").unwrap(), 0).unwrap();
    for clause in [
        "n == 0 ==> result.0 == 0 && result.1 == 63",
        "n > 7 ==> result.0 == 7 && result.1 == 28",
        "n <= 7 ==> result.0 == n && result.1 == 0",
    ] {
        assert!(page.contains(clause), "{page}");
    }
}

#[test]
fn an_error_pair_cannot_create_a_missing_or_owned_payload() {
    let cases = [
        (
            "fn f()->error{return 1;}",
            "f()",
            "ok",
            "a scalar and error",
        ),
        (
            "fn f()->usize{return 2;}",
            "f()",
            "ok(n)",
            "a scalar and error",
        ),
        ("", "allocate[u8](1)", "ok(a)", "a scalar and error"),
        ("", "2+3", "ok(n)", "a scalar and error"),
        (
            "fn f()->(Buffer[u8],error) with alloc {return (allocate[u8](8)?,0);}",
            "f()",
            "ok(a)",
            "a scalar and error",
        ),
        (
            "fn f()->(usize,error){return (1,2);}",
            "f()",
            "ok(n,e)",
            "only a match try",
        ),
    ];
    for (helper, input, arm, reason) in cases {
        let source = format!(
            "{helper} fn use_it()->usize with alloc {{
                match try {input} {{ {arm} {{return 0;}} error(done,code) {{return code;}} }}
            }}"
        );
        let message = build(&source).expect_err(&source);
        assert!(message.contains(reason), "{message}, expected {reason}");
    }
}

#[test]
fn forwarding_checks_the_whole_result_and_each_input() {
    let reject = |source: &str, reason: &str| {
        let err = build(source).expect_err("unexpected acceptance");
        assert!(err.contains(reason), "{err}, expected {reason}");
    };
    for result in ["error", "(u8,error)", "(bool,error)"] {
        reject(
            &format!(
                "fn f()->(usize,error) {{return (1,2);}}
            fn g()->{result} {{return f();}}"
            ),
            "matching fallible results",
        );
    }
    reject(
        "fn f()->error {return 5;} fn g()->(usize,error) {return f();}",
        "matching fallible results",
    );
    reject(
        "fn f()->(u8,error) {return (2,5);} fn g()->(usize,error) {return f();}",
        "matching fallible results",
    );
    reject(
        "fn f()->(usize,error) {return (1,2);} fn g()->(usize,error) {return f()?;}",
        "wrong return shape",
    );
    reject(
        "fn f()->(usize,error) {return (1,2);} fn g()->(usize,error) {return (f(),0);}",
        "check error propagation",
    );
    reject(
        "fn f()->(usize,error) {return (1,2);} fn g()->usize {return f();}",
        "check error propagation",
    );
    reject(
        "fn f()->(usize,error) with io {return (1,2);} fn g()->(usize,error) {return f();}",
        "Io effects",
    );
    reject(
        "fn f[T](x:T,y:T)->(T,error) {return (x,0);} fn g(x:u8,y:u16)->(u8,error) {return f(x,y);}",
        "conflicting types",
    );
    reject(
        "fn f(x:&mut [u8],y:&[u8])->(usize,error) {return (y.len(),0);}
        fn g(a:&mut [u8])->(usize,error) {return f(a,a);}",
        "conflicting arguments",
    );
    reject(
        "fn f(x:Buffer[u8])->(usize,error) with alloc {return (x.len(),0);}
        fn g(a:Buffer[u8])->(usize,error) with alloc {return f(a);}",
        "expected Buffer",
    );
    reject(
        "affine struct H {id:usize} fn close(h:&mut H)->error {return 0;}
        fn f()->(H,error) finally close {return (H{id:1},0);}
        fn g()->(H,error) {return f();}",
        "using binding",
    );
    reject(
        "fn f(a:&[u8])->(&[u8],error) {return (a,0);}
        fn g(a:&[u8])->(&mut [u8],error) {return f(a);}",
        "matching fallible results",
    );
    reject(
        "fn f(a:&[u8])->(&[u8],error) {return (a,0);}
        fn g()->(&[u8],error) with alloc {let a=allocate[u8](3)?;return f(a);}",
        "escapes local",
    );
    reject(
        "fn f(a:&[u8])->(&[u8],error) {return (a,0);}
        fn g(a:&[u8])->(&[u8],error) {return f(a);}
        fn h()->(usize,error) with alloc {
            let mut a=allocate[u8](2)?;let x=g(a)?;resize(a,1)?;return (x[0],0);
        }",
        "conflict",
    );
    reject(
        "fn f()->(Buffer[u8],error) with alloc {return (allocate[u8](2)?,0);}
        fn g()->(Buffer[u8],error) {return f();}",
        "Alloc effects",
    );
    reject(
        "fn f()->(Buffer[u8],error) with alloc {return (allocate[u8](2)?,0);}
        fn g()->(Buffer[u8],error) with alloc {return f()?;}",
        "return a complete value",
    );
}

#[test]
fn direct_builtin_results_keep_their_types_and_effects() {
    for (source, message) in [
        (
            "fn g()->(u8,error) with io {return write(1,\"x\");}",
            "matching fallible results",
        ),
        (
            "fn g()->(usize,error) {return write(1,\"x\");}",
            "Io effects",
        ),
        (
            "fn g(a:&[u8])->(&[u16],error) {return le_view[u32](a);}",
            "matching fallible results",
        ),
        (
            "fn g()->(Buffer[u16],error) with alloc {return allocate[u8](4);}",
            "matching fallible results",
        ),
        (
            "fn g(a:&mut Buffer[u8])->(usize,error) with alloc {return resize(a,8);}",
            "matching fallible results",
        ),
        (
            "fn g()->(&[u16],error) with alloc {let a=allocate[u8](4)?;return le_view[u16](a);}",
            "escapes local",
        ),
    ] {
        let err = build(source).expect_err(source);
        assert!(err.contains(message), "{err}, expected {message}");
    }
    let module = build(
        r#"
        fn grow(data:&mut Buffer[usize],n:usize)->error with alloc {return resize(data,n);}
        pub fn size(n:usize)->(usize,error) with alloc {
            let mut data=allocate[usize](1)?;
            grow(data,n)?;
            return (data.len(),0);
        }
    "#,
    )
    .unwrap();
    let driver = concat!(
        include_str!("host.h"),
        r#"
typedef struct { W value, status; } Pair;
Pair size(W);
int main(void) {
    Pair p;
    for(W fail=0;fail<=2;fail++) {
        reset(fail);
        p=size(4096);
        require(p.status==(fail ? 12 : 0) && p.value==(fail ? 0 : 4096));
        clean();
    }
    return 0;
}
"#
    );
    for abi in [arm64::Abi::Fields, arm64::Abi::Indirect] {
        run_both(&module, abi, true, driver);
    }
}

#[test]
fn forwarding_keeps_views_and_delays_publication_until_cleanup() {
    let module = build(
        r#"
        struct Window { data:&[u8], off:usize }
        fn select(s:&[u8],i:usize)->(Window,error) {
            return (Window{data:s[i..],off:i},0);
        }
        fn position(s:&[u8],i:usize)->(Window,error) {return select(s,i);}
        fn view[T](s:&[T],i:usize)->(&[T],error) {return (s[..i],0);}
        fn prefix[T](s:&[T],i:usize)->(&[T],error) {return view(s,i);}
        fn suffix(s:&mut [u8],i:usize)->(&mut [u8],error) {return (s[i..],0);}
        fn rest(s:&mut [u8],i:usize)->(&mut [u8],error) {return suffix(s,i);}
        pub fn change(s:&mut [u8],i:usize)->(usize,error) {
            let w=position(s,i)?;
            let old=prefix(w.data,1)?[0];
            let mut tail=rest(s,i)?;
            tail[0]=old+1;
            return (old,0);
        }
        struct Packet { data:Buffer[u8], offsets:Buffer[usize] }
        affine struct Token { code:usize }
        fn finish(t:&mut Token)->error {return t.code;}
        fn begin(code:usize)->(Token,error) finally finish {return (Token{code:code},0);}
        fn zeros(n:usize)->(Buffer[u8],error) with alloc {return allocate[u8](n);}
        fn make(n:usize)->(Buffer[u8],error) with alloc {return zeros(n);}
        fn load(code:usize)->(Packet,error) with alloc {
            let first=make(7)?;
            let second=allocate[usize](3)?;
            if code!=0 {fail code;}
            return (Packet{data:move(first),offsets:move(second)},0);
        }
        fn stage(primary:usize,cleanup:usize)->(Packet,error) with alloc {
            using token=begin(cleanup)?;
            let allocate_packet=fn load;
            return allocate_packet(primary);
        }
        pub fn use_packet(primary:usize,cleanup:usize)->(usize,error) with alloc {
            let p=stage(primary,cleanup)?;
            return (p.data.len()+p.offsets.len(),0);
        }
        "#,
    )
    .unwrap();
    let driver = concat!(
        include_str!("host.h"),
        r#"
typedef struct { W value, status; } Pair;
Pair change(uint8_t *, W, W), use_packet(W, W);
int main(void) {
    uint8_t data[] = {3,5,7,9};
    for(W i=0;i<6;i++) {
        Pair p=change(data,4,i);
        require(p.status==(i<4 ? 0 : 34));
        require(p.value==(i<4 ? 3+2*i : 0));
        for(W j=0;j<4;j++) require(data[j]==3+2*j+(j<=i));
    }
    for(W failure=0;failure<=2;failure++)
    for(W first=0;first<=31;first+=31)
    for(W last=0;last<=32;last+=32) {
        reset(failure);
        Pair result=use_packet(first,last);
        W code=failure ? 12 : first ? first : last;
        require(result.status==code && result.value==(code ? 0 : 10));
        require(attempts==(failure ? failure : 2) && releases==(failure ? failure-1 : 2));
        clean();
    }
    return 0;
}
"#
    );
    for abi in [arm64::Abi::Fields, arm64::Abi::Indirect] {
        run_both(&module, abi, true, driver);
    }
}

#[test]
fn paired_and_status_returns_survive_argument_checks_and_cleanup() {
    let source = "
        fn given[T](v:T,code:usize)->(T,error) {return (v,code);}
        fn pass[T,apply:fn(T,usize)->(T,error)](v:T,code:usize)->(T,error) {
            return apply(v,code);
        }
        pub fn narrow(v:u8,c:usize)->(u8,error) {return pass[fn given](v,c);}
        pub fn flag(v:bool,c:usize)->(bool,error) {return given(v,c);}
        pub fn relay(v:usize,c:usize)->(usize,error) {return given(v,c);}
        pub fn propagate(v:usize,c:usize)->(usize,error) {return (given(v,c)?,0);}
        fn number(c:usize)->usize {return c;}
        fn status(c:usize)->error {return number(c);}
        fn take_owner(a:Buffer[u8],c:u8)->(usize,error) with alloc {return (a.len(),c);}
        pub fn consume(c:usize)->(usize,error) with alloc {
            let data=allocate[u8](10)?;
            return take_owner(move(data),c);
        }
        struct State {log:&mut [usize], used:usize, mask:usize}
        affine struct Handle {id:usize}
        fn mark(s:&mut State,n:usize)->error {
            s.log[s.used]=n;
            s.used=s.used+1;
            return 0;
        }
        fn finish(s:&mut State,h:&mut Handle)->error {
            mark(s,100+h.id)?;
            if (s.mask & h.id)!=0 {return 80+h.id;}
            return 0;
        }
        fn open(s:&mut State,id:usize)->(Handle,error) finally finish {
            mark(s,id)?;
            return (Handle{id:id},0);
        }
        pub fn through(log:&mut [usize],c:usize)->error {
            let mut state=State{log:log,used:0,mask:1};
            using a=open(state,1)?;
            return status(c);
        }
        fn arg(s:&mut State,n:usize,stop:usize)->(usize,error) {
            mark(s,10+n)?;
            if stop==n {return (999,40+n);}
            return (n,0);
        }
        fn pair(a:usize,b:usize,code:usize,s:&mut State)->(usize,error) {
            mark(s,30)?;
            return (10*a+b,code);
        }
        pub fn run(log:&mut [usize],mask:usize,stop:usize,code:usize)->(usize,error) {
            let mut state=State{log:log,used:0,mask:mask};
            using a=open(state,1)?;
            using b=open(state,2)?;
            return pair(arg(state,1,stop)?,arg(state,2,stop)?,code,state);
        }";
    let driver = concat!(
        include_str!("host.h"),
        r#"
typedef struct { W value, status; } Pair;
Pair narrow(W, W), flag(W, W), relay(W, W), propagate(W, W), run(W *, W, W, W, W);
Pair consume(W);
W through(W *, W, W);
static int differs(Pair out, W value, W status) {
    return out.value != value || out.status != status;
}
int main(void) {
    W codes[] = {0, 22, UINT64_MAX};
    for (W i = 0; i < 3; i++) {
        W c = codes[i], n = UINT64_MAX - i;
        if (differs(relay(n, c), n, c) || differs(propagate(n, c), c ? 0 : n, c)) return 1;
        if (differs(narrow(250, c), 250, c) || differs(flag(1, c), 1, c)) return 2;
        W events[2] = {0};
        if (through(events, 2, c) != (c ? c : 81) || events[0] != 1 || events[1] != 101) return 8;
        reset(0);
        require(!differs(consume(c), c > 255 ? 0 : 10, c > 255 ? 34 : c));
        require(attempts == 1 && releases == 1);
        clean();
        reset(1);
        require(!differs(consume(c), 0, ENOMEM));
        clean();
        for (W mask = 0; mask < 4; mask++) for (W stop = 0; stop < 3; stop++) {
            W log[8] = {0};
            Pair out = run(log, 8, mask, stop, c);
            W cleanup = mask & 2 ? 82 : mask & 1 ? 81 : 0;
            W first = stop ? 40 + stop : c ? c : cleanup;
            if (differs(out, stop || (!c && cleanup) ? 0 : 12, first)) return 3;
            if (log[0] != 1 || log[1] != 2 || log[2] != 11) return 4;
            W k = 3;
            if (stop != 1 && log[k++] != 12) return 5;
            if (!stop && log[k++] != 30) return 6;
            if (log[k] != 102 || log[k+1] != 101 || log[k+2]) return 7;
        }
    }
    return 0;
}
"#
    );
    let inspected = source
        .replace(
            "return pair(arg(state,1,stop)?,arg(state,2,stop)?,code,state);",
            "match try pair(arg(state,1,stop)?,arg(state,2,stop)?,code,state) {
                ok(v) {return (v,0);}
                error(partial,status) {return (partial,status);}
            }",
        )
        .replace(
            "return take_owner(move(data),c);",
            "match try take_owner(move(data),c) {
                ok(v) {return (v,0);}
                error(done,status) {return (done,status);}
            }",
        )
        .replace(
            "return apply(v,code);",
            "match try apply(v,code) {
                ok(value) {return (value,0);}
                error(mut value,mut status) {return (value,status);}
            }",
        )
        .replace(
            "pub fn flag(v:bool,c:usize)->(bool,error) {return given(v,c);}",
            "pub fn flag(v:bool,c:usize)->(bool,error) {
                match try given(v,c) {
                    error(bit,status) {return (bit,status);}
                    ok(bit) {return (bit,0);}
                }
            }",
        );
    assert_eq!(inspected.matches("match try").count(), 4);
    for program in [source, &inspected] {
        let module = build(program).unwrap();
        for abi in [arm64::Abi::Fields, arm64::Abi::Indirect] {
            run_both(&module, abi, true, driver);
        }
    }
}

#[test]
fn an_io_failure_leaves_no_count_for_that_operation() {
    let source = "
        pub fn fetch(data:&mut [u8], n:usize)->(usize,error) with io {
            match try read(0,data[..n]) {
                ok(count) {return (count,0);}
                error(count,status) {return (count,status);}
            }
        }
        pub fn send_part(data:&[u8])->(usize,error) with io {
            match try write(1,data) {
                ok(count) {return (count,0);}
                error(count,status) {return (count,status);}
            }
        }";
    let driver = concat!(
        include_str!("host.h"),
        r#"
typedef struct { W value, status; } Pair;
Pair fetch(uint8_t *, W, W), send_part(const uint8_t *, W);
int main(void) {
    reset(0);
    uint8_t data[] = {0, 1, 2};
    io_mode = 2;
    from[0] = 42;
    end = 3;
    read_size = 1;
    Pair p = fetch(data, 3, 3);
    require(p.value == 1 && !p.status && data[0] == 42 && data[1] == 1);
    p = fetch(data, 3, 3);
    require(!p.value && p.status == EIO && reads == 2);
    p = fetch(data, 3, 4);
    require(!p.value && p.status == 34 && reads == 2);
    io_mode = 4;
    write_size = 2;
    p = send_part(data, 3);
    require(p.value == 2 && !p.status && written == 2);
    p = send_part(data + 2, 1);
    require(!p.value && p.status == EPIPE && written == 2 && !memcmp(data,to,2));
    clean();
    return 0;
}
"#
    );
    let direct = "
        pub fn fetch(data:&mut [u8], n:usize)->(usize,error) with io {
            return read(0,data[..n]);
        }
        pub fn send_part(data:&[u8])->(usize,error) with io {
            return write(1,data);
        }";
    for function in [source, direct] {
        run_both(&build(function).unwrap(), arm64::Abi::Fields, true, driver);
    }
}

#[test]
fn returning_a_file_read_closes_the_file_even_on_a_bad_slice() {
    let flags = if cfg!(target_os = "linux") {
        include_str!("../../lib/file_flags.linux.pel")
    } else {
        include_str!("../../lib/file_flags.macos.pel")
    };
    let source = "
        use file: open_file, read_file;
        pub fn fetch(path:&[u8], out:&mut [u8], length:usize)->(usize,error) with io {
            using file=open_file(path)?;
            return read_file(file,out[..length]);
        }";
    let mut workspace = Workspace::default();
    workspace
        .set(0, "io", include_str!("../../lib/io.pel"))
        .unwrap();
    workspace.set(1, "file_flags", flags).unwrap();
    workspace
        .set(2, "file", include_str!("../../lib/file.pel"))
        .unwrap();
    workspace.set(3, "client", source).unwrap();
    let module = workspace
        .snapshot("client", "fetch")
        .unwrap()
        .compile(false)
        .unwrap();
    let driver = r#"
#include <fcntl.h>
#include <unistd.h>
typedef struct { W value, status; } Pair;
Pair fetch(const char *, W, uint8_t *, W, W);
int main(void) {
    const char path[] = "/dev/zero";
    int slot = open(path, O_RDONLY);
    if (slot < 0 || close(slot)) return 1;
    for (W n = 1; n <= 2; n++) {
        uint8_t out = 9;
        Pair result = fetch(path, sizeof path - 1, &out, 1, n);
        if (n == 1 && (result.value != 1 || result.status || out)) return 2;
        if (n == 2 && (result.value || result.status != 34 || out != 9)) return 3;
        if (open(path, O_RDONLY) != slot || close(slot)) return 4;
    }
    return 0;
}
"#;
    run_both(&module, arm64::Abi::Mixed, false, driver);
}
