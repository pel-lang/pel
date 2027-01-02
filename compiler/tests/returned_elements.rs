pub mod support;

use pel_compiler::{arm64, build};

#[test]
fn direct_returns_reach_the_selected_element() {
    let module = build(include_str!("returned_elements.pel")).unwrap();
    for abi in [arm64::Abi::Fields, arm64::Abi::Indirect, arm64::Abi::Mixed] {
        let options = arm64::Options {
            entry: Some("main"),
            abi,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for compile in [arm64::compile, arm64::compile_without_search] {
            support::run(&compile(&module, &options).unwrap(), "");
        }
    }
}

fn reject(source: &str, reason: &str) {
    let why = build(source).expect_err(source);
    assert!(
        why.contains(reason),
        "expected {reason}, got {why} for {source}"
    );
}

#[test]
fn a_loan_must_refer_to_one_live_element_of_the_declared_type() {
    for (source, reason) in [
        ("fn f(a:&[u8])->usize{let mut e:&mut u8=a[0];e=1;return 0;}", "mutable element"),
        ("fn f(a:&mut [u8])->usize{let e:&u8=a[0];a[0]=1;return e;}", "conflict"),
        ("fn f(a:&mut [u8])->usize{let mut e:&u8=a[0];e=1;return 0;}", "immutable binding"),
        ("fn f()->&usize{let mut a=local_array[usize](2);return a[0];}", "escapes local"),
        ("fn f()->(&mut usize,error) with alloc{let mut a=allocate[usize](1)?;return (a[0],0);}", "escapes local"),
        ("fn f(a:Buffer[usize])->&usize with alloc{return a[0];}", "escapes local"),
        ("fn f(x:&usize)->&usize{return x;}", "indexed element"),
        ("fn f(a:&[usize])->&usize{return a[..];}", "indexed element"),
        ("fn f(a:&[u8])->&usize{return a[0];}", "expected usize"),
        ("fn f(a:&[u8])->&mut u8{return a[0];}", "mutable element"),
        ("fn f(a:&mut [u8],b:&mut [u8],yes:bool)->&mut u8{if yes{return a[0];}return b[0];}", "different origins"),
        ("pub fn give(a:&[u8])->&u8{return a[0];}", "public ABI"),
        ("fn f(a:&[u8])->&u8{return a[0];} fn g(a:&mut [u8])->&mut u8{return f(a);}", "expected &mut"),
        ("fn f(a:&[u8])->&u8{return a[0];} fn g(a:&mut [u8])->error{let mut x=f(a); x=1; return 0;}", "immutable binding"),
        ("fn f(a:&[u8])->&u8{return a[0];} fn g(a:&mut [u8])->&[u8]{return f(a);}", "expected"),
        ("fn f(a:&[u8])->&[u8]{return a;} fn g(a:&mut [u8])->&u8{return f(a);}", "indexed element"),
        ("fn f(a:&mut [u8])->(&mut u8,error){return (a[0],0);} fn g(a:&mut [u8])->error{let mut x=f(a); x=1; return 0;}", "propagation"),
    ] {
        reject(source, reason);
    }
}

#[test]
fn editing_a_call_result_obeys_the_same_conflicts_as_a_named_loan() {
    let header = "
        fn head(a:&mut [usize])->&mut usize{return a[0];}
        fn view(a:&[usize])->&usize{return a[0];}
        fn reset(a:&mut Buffer[usize])->(usize,error) with alloc{resize(a,0)?;return (4,0);}
        fn touch(a:&mut usize,b:&mut usize)->error{a=b;return 0;}
        fn main()->error with alloc{
            let mut a=allocate[usize](2)?;
            let mut b=0;
    ";
    for (statement, reason) in [
        ("touch(head(a),head(a))?;", "conflict"),
        ("touch(head(a),a[0])?;", "conflict"),
        ("head(a)=reset(a)?;", "conflict"),
        ("view(a)=0;", "immutable binding"),
        ("touch(view(a),b)?;", "immutable binding"),
        ("reset(a)?=1;", "assignable place"),
    ] {
        reject(&format!("{header}{statement}return 0;}}"), reason);
    }
}

#[test]
fn calls_and_relays_keep_the_original_storage_live() {
    for invoke in ["pick(a)", "through(callback,a)", "through(fn pick, a[..])"] {
        for action in ["resize(a,5)?;", "a[0]=4;", "drop(a);", "let y=a[0];"] {
            let program = format!("
                fn pick(a:&mut [usize])->&mut usize{{return a[0];}}
                fn through(f:fn(&mut [usize])->&mut usize,a:&mut [usize])->&mut usize{{return f(a);}}
                fn main()->error with alloc{{
                    let callback=fn pick;
                    let mut a=allocate[usize](2)?;
                    let mut held={invoke};
                    {action}
                    held=8;
                    return 0;
                }}");
            reject(&program, "conflict");
        }
    }
    for root in ["a", "b"] {
        let program = format!(
            "
            fn choose(a:&[usize],b:&[usize],c:bool)->&usize{{if c{{return a[0];}}return b[0];}}
            fn bad(a:&mut [usize],b:&mut [usize],c:bool)->usize{{
                let held=choose(a,b,c);
                {root}[0]=0;
                return held;
            }}"
        );
        reject(&program, "conflict");
    }
}
