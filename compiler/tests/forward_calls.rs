pub mod support;

use pel_compiler::{arm64, build};

const SOURCE: &str = "
    enum Lookup[T] { found(T), missing(usize) }
    fn identity(x:usize)->usize { return x; }
    fn locate(data:&mut [u16], i:usize, visits:&mut usize)->Lookup[&mut u16] {
        visits=visits+1;
        if i>=data.len() { return Lookup[&mut u16]::missing(identity(i)); }
        return Lookup[&mut u16]::found(data[i]);
    }
    fn relay(a:&mut [u16], n:usize, count:&mut usize)->Lookup[&mut u16] {
        return locate(a,n,count);
    }
    fn access(a:&mut [u16], n:usize, count:&mut usize)->Lookup[&mut u16] {
        return relay(a,n,count);
    }
    fn main()->error {
        let mut a=local_array[u16](4);
        let mut count=0;
        for i in 0..7 {
            match access(a,i,count) {
                found(mut cell) { cell=i+23; }
                missing(k) { if k!=i || k<4 {return 1;} }
            }
        }
        if count!=7 {return 2;}
        for i in 0..4 {if a[i]!=i+23 {return 3;}}
        return 0;
    }
";

fn options(abi: arm64::Abi) -> arm64::Options<'static> {
    arm64::Options {
        entry: Some("main"),
        ranges: true,
        linux: cfg!(target_os = "linux"),
        abi,
        ..Default::default()
    }
}

#[test]
fn forwarding_a_product_preserves_its_loan_and_its_source_calls() {
    let m = build(SOURCE).unwrap();
    let original = m.obligations();
    let direct = build(&SOURCE.replace("match access(", "match locate(")).unwrap();
    assert_ne!(original, direct.obligations());
    assert!(
        original
            .lines()
            .any(|s| s.starts_with("open call pel_local.main ")
                && s.ends_with(" to pel_local.access"))
    );
    for abi in [arm64::Abi::Mixed, arm64::Abi::Fields, arm64::Abi::Indirect] {
        let options = options(abi);
        let ordinary = arm64::program(&m, &options, true).unwrap();
        let fast = arm64::program(&m, &options, false).unwrap();
        for name in ["pel_local.access", "pel_local.relay"] {
            assert!(ordinary.direct.contains_key(name));
            assert!(fast.inlined.contains(name));
            assert!(!fast.direct.contains_key(name));
        }
        let plain = arm64::compile_without_search(&m, &options).unwrap();
        let image = arm64::compile(&m, &options).unwrap();
        assert!(image.text.len() < plain.text.len());
        assert_eq!(
            fast.object,
            arm64::program(&direct, &options, false).unwrap().object
        );
        support::run(&plain, "");
        support::run(&image, "");
    }
    assert_eq!(original, m.obligations());
}

#[test]
fn retained_calls_remain_direct_across_cached_edits() {
    let mut cache = arm64::Cache::default();
    let m = build(SOURCE).unwrap();
    let options = options(arm64::Abi::Mixed);
    let original = cache.emit(&m, &options).unwrap();
    for name in [
        "pel_local.access",
        "pel_local.relay",
        "pel_local.locate",
        "pel_local.identity",
    ] {
        let keep_calls = [name.to_string()];
        let kept = arm64::Options {
            keep_calls: &keep_calls,
            ..options
        };
        let output = cache.emit(&m, &kept).unwrap();
        assert!(!output.inlined.contains(name));
        assert_eq!(output.direct[name], 1);
        support::run(&arm64::compile(&m, &kept).unwrap(), "");
    }
    let edited = build(
        &SOURCE
            .replace(
                "return locate(a,n,count);",
                "count=count+2; return locate(a,n,count);",
            )
            .replace("count!=7", "count!=21"),
    )
    .unwrap();
    let output = cache.emit(&edited, &options).unwrap();
    assert_ne!(output.object, original.object);
    assert_eq!(
        output.object,
        arm64::program(&edited, &options, false).unwrap().object
    );
    support::run(&arm64::compile(&edited, &options).unwrap(), "");
    assert_eq!(cache.emit(&m, &options).unwrap().object, original.object);
}

#[test]
fn a_forwarded_failure_preserves_partial_progress() {
    let m = build(
        "
        fn produce(code:usize)->(usize,error) with alloc {
            let data=allocate[u8](7)?;
            return (data.len(),code);
        }
        fn relay(code:usize)->(usize,error) with alloc {return produce(code);}
        fn main()->error with alloc {
            if relay(0)?!=7 {return 1;}
            match try relay(31) {
                ok(_) {return 2;}
                error(n,code) {if n!=7 || code!=31 {return 3;}}
            }
            return 0;
        }
    ",
    )
    .unwrap();
    let options = options(arm64::Abi::Mixed);
    let fast = arm64::program(&m, &options, false).unwrap();
    assert!(fast.inlined.contains("pel_local.relay"));
    assert_eq!(fast.direct["pel_local.produce"], 2);
    support::run(&arm64::compile_without_search(&m, &options).unwrap(), "");
    support::run(&arm64::compile(&m, &options).unwrap(), "");
}
