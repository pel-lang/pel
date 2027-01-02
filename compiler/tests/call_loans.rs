pub mod support;
use pel_compiler::{arm64, build};

const COMMON: &str = "
struct Counter {n:usize}
struct Pair {x:Counter, y:Counter}
struct Session[T] { counter:&mut T, start:&Counter, data:&mut Buffer[usize] }
fn add(a:&mut Counter,x:usize)->usize {a.n=a.n+x;return a.n;}
fn report(s:&Session[Counter])->usize {return s.counter.n+s.start.n+s.data.len();}
";

fn rejected(text: &str, reason: &str) {
    let source = format!("{COMMON}{text}");
    let why = build(&source).expect_err(text);
    assert!(why.contains(reason), "{why}\n{text}");
}

#[test]
fn a_call_passes_each_record_with_its_own_access_and_layout() {
    let module = build(&format!(
        "{COMMON}{}",
        r#"
        fn emit(s:&mut Session[Counter],i:usize)->error with alloc {
            resize(s.data, i+1)?;
            s.data[i]=add(s.counter,s.start.n+i);
            return 0;
        }
        fn repeat[T,step:fn(&mut T,usize)->error with alloc](s:&mut T,n:usize)->error with alloc {
            for i in 0..n {step(s,i)?;}
            return 0;
        }
        fn apply(s:&mut Session[Counter],n:usize)->(usize,error) with alloc {
            repeat[Session[Counter],fn emit](s,n)?;
            return (report(s),0);
        }
        pub fn generate(n:usize)->(usize,error) with alloc {
            let mut a=Pair{x:Counter{n:7},y:Counter{n:3}};
            let mut bytes=allocate[usize](0)?;
            let score=apply(Session[Counter]{data:bytes,start:a.y,counter:a.x},n)?;
            if a.y.n!=3 || bytes.len()!=n || score!=a.x.n+3+n {fail 80;}
            let mut total=7;
            for i in 0..n {
                total=total+3+i;
                if bytes[i]!=total {fail 81;}
            }
            return (a.x.n,0);
        }
    "#
    ))
    .unwrap();
    for abi in [arm64::Abi::Fields, arm64::Abi::Mixed, arm64::Abi::Indirect] {
        let opts = arm64::Options {
            abi,
            hooks: true,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for image in [
            arm64::compile(&module, &opts).unwrap(),
            arm64::compile_without_search(&module, &opts).unwrap(),
        ] {
            support::run(
                &image,
                concat!(
                    include_str!("host.h"),
                    r#"
typedef struct { W value, code; } Result;
extern Result generate(W);
int main(void) {
    for(W n=0;n<64;n++) {
        reset(0);
        Result r=generate(n);
        clean();
        require(!r.code && r.value==7+3*n+n*(n-1)/2);
    }
    for(W f=1;f<=8;f++) {
        reset(f);
        Result r=generate(12);
        clean();
        require(r.code==12);
    }
    return 0;
}
"#
                ),
            );
        }
    }
}

#[test]
fn fields_do_not_acquire_ownership_or_stronger_permissions() {
    for (source, reason) in [
        ("fn own(s:&Session[Counter])->Session[Counter]{return s;}","borrowed record"),
        ("fn copy(s:&Session[Counter])->usize{let v=s;return 1;}","borrowed record"),
        ("fn give(s:&mut Session[Counter])->Session[Counter]{return move(s);}","cannot move a borrowed record"),
        ("fn update(s:&Session[Counter])->usize{s.counter.n=1;return 1;}","mutable"),
        ("fn update(s:&mut Session[Counter])->usize{s.start.n=1;return 1;}","mutable"),
        ("fn update(s:&mut Session[Counter])->usize{return add(s.start,1);}","access mode"),
        ("fn update(s:&Session[Counter])->error with alloc{resize(s.data,1)?;return 0;}","buffer"),
        ("fn f(s:&mut Session[Counter])->usize{let a=take(s);return 1;}","stored records"),
        ("struct Group{x:&Counter} struct Held{g:Group} fn f()->(Held,error) with alloc{let a=allocate[Counter](1)?; return (Held{g:Group{x:a[0]}},0);}","escapes local"),
        ("struct Mixed{x:&Counter,n:usize} fn f(x:&mut [Counter])->Mixed{return Mixed{x:x[0],n:false};}","expected usize"),
        ("struct Group{x:&Counter} fn f(x:&Counter)->usize{let s=Group{x:x};return 1;}","indexed element"),
        ("struct Group{x:&Counter} pub fn f(n:usize)->(usize,error) with alloc{let b=allocate[Group](n)?;return (b.len(),0);}","stored records"),
    ] {
        rejected(source,reason);
    }
}

#[test]
fn argument_errors_name_the_field_and_the_source_types() {
    let submit = "fn submit(s:&mut Session[Counter])->usize{return s.counter.n;}";
    let call = "
        fn run(c:&mut Counter,p:&mut Pair,b:&mut Buffer[u8])->usize{
            return submit(Session[Counter]{start:p.x,counter:c,data:b});
        }";
    rejected(
        &format!("{submit}{}", call.replace("counter:c", "counter:p")),
        "expected &mut Counter, found &mut Pair for 'Session[Counter].counter'",
    );
    rejected(
        &format!("{submit}{call}"),
        "expected &mut Buffer[usize], found &mut Buffer[u8] for 'Session[Counter].data'",
    );
    rejected(
        &call.replace("submit(", "report("),
        "expected &[usize], found &mut [u8] for 'Session[Counter].data'",
    );
    rejected(
        &format!("{submit}fn f(s:&Session[Counter])->usize{{return submit(s);}}"),
        "expected &mut Session[Counter], found &Session[Counter]",
    );
    rejected(
        &format!(
            "{submit}{}",
            call.replace("Session[Counter]", "Session[Pair]")
        ),
        "expected &mut Session[Counter], found Session[Pair]",
    );
    rejected(
        "fn words(b:&mut Buffer[usize])->usize{return b.len();}
         fn f(b:&mut Buffer[u8])->usize{return words(b);}",
        "expected &mut Buffer[usize], found &mut Buffer[u8]",
    );
}

#[test]
fn fields_follow_the_same_overlap_rules_as_separate_arguments() {
    let methods = "
        struct Write {left:&mut Counter,right:&mut Counter}
        fn call(s:&mut Write,x:&mut Counter)->usize{return s.left.n+s.right.n+x.n;}
        fn test(p:&mut Pair,q:&mut Counter)->usize{";
    for (args, why) in [
        ("Write{left:p.x,right:p.x},q", "conflicting arguments"),
        ("Write{left:q,right:p.x},q", "conflicting arguments"),
        ("Write{left:p.x,left:p.y},q", "repeated loan"),
        ("Write{left:p.x,other:p.y},q", "missing loan"),
        ("Write{left:p.x},q", "missing loan"),
        ("Write{left:p.x,right:Counter{n:1}},q", "named binding"),
    ] {
        rejected(&format!("{methods}return call({args});}}"), why);
    }
    rejected(
        "struct State{a:&mut Buffer[usize],b:&mut Buffer[usize]}
        fn reset(s:&mut State)->usize{return 1;}
        fn bad(b:&mut Buffer[usize])->usize{return reset(State{a:b,b:b});}",
        "conflicting arguments",
    );
    rejected(
        "affine struct Lease {id:usize}
        struct State{a:&Lease,b:&mut Lease}
        fn reset(s:&mut State)->usize{return 1;}
        fn bad(b:&mut Lease)->usize{return reset(State{a:b,b:b});}",
        "overlapping loans",
    );
    rejected(
        "affine struct Lease {id:usize}
        struct State{a:&Lease}
        fn done(s:&State,b:Lease)->usize{return 1;}
        fn bad(b:Lease)->usize{return done(State{a:b},move(b));}",
        "moved",
    );
}

#[test]
fn a_returned_view_keeps_the_specific_source_field_live() {
    let source = "
        struct Buffers { first:&mut Buffer[u8], second:&mut Buffer[u8] }
        fn select(b:&Buffers)->&[u8] { return b.second[..]; }
        fn forward(b:&mut Buffers)->&[u8] { return select(b); }
        fn read_from(a:&mut Buffer[u8],b:&mut Buffer[u8])->(usize,error) with alloc {
            let data=forward(Buffers{second:a,first:b});
            resize(b,0)?;
            return (data.len(),0);
        }";
    build(source).unwrap();
    let bad = source.replace("resize(b", "resize(a");
    rejected(&bad, "live view");
    rejected(
        "struct Pairing {one:&Counter, other:&Counter}
        fn same(p:&Pairing)->usize {return p.one.n+p.other.n;}
        fn f(c:&Counter)->usize{return same(Pairing{one:c,other:c,third:c});}",
        "unknown field 'Pairing.third'",
    );
    rejected(
        "fn f(c:&Counter,b:&mut Buffer[usize])->usize{
        return report(Session[Counter]{start:c,data:b});
    }",
        "missing loan for 'Session[Counter].counter'",
    );
}
