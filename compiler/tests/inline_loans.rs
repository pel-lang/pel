pub mod support;

use pel_compiler::{arm64, build};

const TABLE: &str = "
struct Position { index:usize, found:bool }

fn position(a:&[u16], key:u16)->Position {
    for i in 0..a.len() {
        if a[i]==key {return Position{index:i,found:true};}
    }
    return Position{index:a.len(),found:false};
}

fn locate(a:&mut [u16], key:u16)->(&mut u16,error) {
    let hit=position(a,key);
    if !hit.found {fail 2;}
    return (a[hit.index],0);
}

fn main()->error with alloc {
    let mut a=allocate[u16](17)?;
    for i in 0..a.len(){a[i]=i+1;}
    for i in 0..a.len(){
        let mut held=locate(a,i+1)?;
        held=held+100;
        if a[i]!=i+101{return 1;}
    }
    match try locate(a,2) {
        ok(_) {return 3;}
        error(code) {if code!=2{return 4;}}
    }
    return 0;
}";

#[test]
fn promote_the_record_before_deciding_whether_to_inline_its_consumer() {
    let module = build(TABLE).unwrap();
    let pos = "pel_local.position";
    let locate = "pel_local.locate";
    let names = [pos.to_string()];
    for abi in [arm64::Abi::Mixed, arm64::Abi::Fields, arm64::Abi::Indirect] {
        let options = arm64::Options {
            entry: Some("main"),
            abi,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        let keep = arm64::Options {
            keep_calls: &names,
            ..options
        };
        let ordinary = arm64::program(&module, &options, true).unwrap();
        let fast = arm64::program(&module, &options, false).unwrap();
        let retained = arm64::program(&module, &keep, false).unwrap();
        assert_eq!(retained.direct[pos], 1);
        if abi == arm64::Abi::Mixed {
            assert_eq!(ordinary.direct[pos], 1);
            for name in [pos, locate] {
                assert!(fast.inlined.contains(name), "{name} {:?}", fast.direct);
                assert!(!fast.direct.contains_key(name));
            }
        }
        for image in [
            arm64::compile_without_search(&module, &options).unwrap(),
            arm64::compile(&module, &options).unwrap(),
            arm64::compile(&module, &keep).unwrap(),
        ] {
            support::run(&image, "");
        }
    }
}

#[test]
fn a_successful_loan_needs_no_spill_or_second_bounds_check() {
    let module = build(
        "
        fn get[T](a:&[T], i:usize)->(&T,error) {return (a[i],0);}
        fn put[T](a:&mut [T], i:usize)->(&mut T,error) {return (a[i],0);}

        pub fn borrowed(a:&[u8], i:usize)->(usize,error) {
            let item=get(a,i)?;
            return (item,0);
        }
        enum Reading[T] { ok(&T), error(usize) }
        fn load[T](a:&[T], i:usize)->Reading[T] {
            return Reading::ok(get(a,i)?);
        }
        pub fn tagged(a:&[u8], i:usize)->(usize,error) {
            match load(a,i) {
                ok(item) {return (item,0);}
                error(code) {return (0,code);}
            }
        }
        pub fn indexed(a:&[u8], i:usize)->(usize,error) {
            return (a[i],0);
        }
        fn update(a:&mut [u16], i:usize, count:&mut usize)->error {
            let mut cell=put(a,i)?;
            count=count+1;
            cell=count;
            return 0;
        }
        fn main()->error {
            let text=\"abc\";
            let mut words=local_array[u16](3);
            let mut n=0;
            for i in 0..text.len() {
                if borrowed(text,i)?!=97+i {return 1;}
                if tagged(text,i)?!=97+i {return 8;}
                update(words,i,n)?;
                if words[i]!=i+1 {return 2;}
            }
            for i in 0..2 {
                let mut index=text.len();
                if i==1 {index=18446744073709551615;}
                match try borrowed(text,index) {
                    ok(_) {return 3;}
                    error(code) {if code!=34 {return 4;}}
                }
                match try tagged(text,index) {
                    ok(_) {return 9;}
                    error(code) {if code!=34 {return 10;}}
                }
                match try update(words,index,n) {
                    ok {return 5;}
                    error(code) {if code!=34 {return 6;}}
                }
            }
            if n!=3 || words[0]!=1 || words[2]!=3 {return 7;}
            return 0;
        }",
    )
    .unwrap();
    for abi in [arm64::Abi::Mixed, arm64::Abi::Fields, arm64::Abi::Indirect] {
        let options = arm64::Options {
            entry: Some("main"),
            abi,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        let fast = arm64::compile(&module, &options).unwrap();
        let bytes = |name: &str| {
            let f = fast.functions.iter().find(|f| f.name == name).unwrap();
            &fast.text[f.offset..f.offset + f.size]
        };
        assert_eq!(bytes("borrowed"), bytes("indexed"), "{abi:?}");
        assert_eq!(bytes("tagged"), bytes("indexed"), "{abi:?}");
        support::run(&fast, "");
        support::run(
            &arm64::compile_without_search(&module, &options).unwrap(),
            "",
        );
    }
}
