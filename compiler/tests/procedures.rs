pub mod support;

use pel_compiler::{arm64, build, build_with, contracts, tree::ResultType};

#[test]
fn no_result_is_distinct_from_an_error_or_a_value() {
    for text in [
        "fn f() {return 1;}",
        "fn f() -> error {return;}",
        "fn f() -> usize {return;}",
        "fn f() -> error {}",
        "fn f() -> usize {}",
        "fn f() {fail 5;}",
        "fn f() {} fn g() {let x=f();}",
        "fn f() {} fn g() -> error {f()?;return 0;}",
        "fn f() -> error {return 37;} fn g() {return f();}",
        "fn f() -> usize {return 1;} fn g() {return f();}",
        "fn f() -> error {return 37;} fn g() {f();}",
        "fn f() -> error {return 37;} fn g() {f()?;}",
        "fn f() {} fn g() {let op:fn()->error=fn f;}",
        "fn f() -> error {return 0;} fn g() {let op:fn()=fn f;}",
        "fn f() with io {} fn g() {let op=fn f;op();}",
        "fn f() ensures result==0 {}",
        "fn f() ensures error==0 {}",
        "fn f(data:&mut [u8]){data[0]=1;} fn g(data:&[u8]){f(data);}",
        "fn f[T,op:fn(T)](a:T){op(a);} fn g(x:usize)->error{return 0;} fn main(){f[fn g](1);}",
        "unsafe extern \"posix\" fn a(n:u32) with io;",
        "fn main(n:usize) {}",
        "fn main() -> usize {return 5;}",
    ] {
        assert!(build(text).is_err(), "{text}");
    }
    let source = "pub fn f(x:usize) requires x>0 {}";
    let module = build(source).unwrap();
    let f = &module.graphs[module.find("f").unwrap()];
    assert_eq!(f.sig.result, ResultType::Void);
    assert!(!f.sig.result.fails());
    assert!(f.sig.result.value().is_none());
    assert!(contracts::page(f, 0).is_err());
    assert!(contracts::program_page(&module, module.find("f").unwrap(), 0).is_err());
    assert!(build_with(source, &["fn f(x:usize) -> error"]).is_err());
    assert!(build_with(source, &["fn f(x:usize)"]).is_err());
}

#[test]
fn context_and_cleanup_survive_direct_and_indirect_calls() {
    let module = build(
        r#"
        fn set(a:&mut [u8],i:usize) {
            if i>=a.len() {return;}
            a[i]=i+1;
        }
        fn back(a:&mut [u8],i:usize)->() {
            if i<a.len() {a[i]=a.len()-i;}
        }
        fn walk[apply:fn(&mut [u8],usize)](a:&mut [u8]) {
            for i in 0..a.len()+1 {apply(a,i);}
        }
        fn invoke(op:fn(&mut [u8],usize),a:&mut [u8],i:usize) {
            return op(a,i);
        }
        fn sink(row:Buffer[u8],early:bool) with alloc {
            if early {return;}
            drop(row);
        }
        pub fn paint(a:&mut [u8],x:usize) {
            walk[fn set](a);
            let mut next=fn set;
            if x>0 {next=fn back;}
            for i in 0..x {invoke(next,a,i);}
        }
        pub fn discard(n:usize) -> error with alloc {
            let row=allocate[u8](8)?;
            sink(move(row),n>0);
            return 0;
        }
        pub fn check(a:&mut [u8]) {
            a[0]=9;
        }
    "#,
    )
    .unwrap();
    let driver = concat!(
        include_str!("host.h"),
        r#"
void paint(uint8_t *,W,W), check(uint8_t *,W);
W discard(W);
int main(void) {
    uint8_t a[11]={0};
    for(W n=0;n<11;n++) {
        for(W x=0;x<=12;x++) {
            a[n]=72;
            paint(a,n,x);
            for(W i=0;i<n;i++) require(a[i]==(i<x ? n-i : i+1));
            require(a[n]==72);
        }
        reset(0);
        require(discard(n)==0 && releases==1);
        clean();
        reset(1);
        require(discard(n)==12 && !releases);
        clean();
    }
    signal(SIGTRAP,trapped);
    check(a,0);
    return 4;
}
"#
    );
    for abi in [arm64::Abi::Fields, arm64::Abi::Indirect] {
        let options = arm64::Options {
            abi,
            hooks: true,
            linux: cfg!(target_os = "linux"),
            ranges: true,
            ..Default::default()
        };
        support::run(
            &arm64::compile_without_search(&module, &options).unwrap(),
            driver,
        );
        support::run(&arm64::compile(&module, &options).unwrap(), driver);
    }
}

#[test]
fn hosted_entry_adapter_and_c_calls_need_no_return_register() {
    let module = build(
        r#"
        unsafe extern "C" fn note(n:u32) with io;
        extern fn consume(data:&[u8]) with io;
        fn notify(n:u32) with io {note(n);}
        fn main() with io {
            consume("ok");
            return notify(77);
        }
    "#,
    )
    .unwrap();
    let driver = r#"
#include <assert.h>
static W phase;
W pel_entry(void);
void pel_host_consume(const uint8_t *p,W n) {
    assert(!phase && n==2 && p[0]=='o' && p[1]=='k');
    phase=1;
}
void note(uint32_t n) {
    assert(phase==1 && n==77);
    phase=2;
}
int main(void) {
    assert(pel_entry()==0 && phase==2);
    return 0;
}
"#;
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        entry: Some("main"),
        ..Default::default()
    };
    support::run(
        &arm64::compile_without_search(&module, &options).unwrap(),
        driver,
    );
    support::run(&arm64::compile(&module, &options).unwrap(), driver);
}
