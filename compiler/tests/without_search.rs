use pel_compiler::{arm64, build};

#[test]
fn changing_search_preserves_ranges_and_separates_cached_fragments() {
    let module = build(
        "pub fn finish(start: usize, end: usize) -> usize
            requires start <= end
            {return start + (end - start);}
         fn main() -> error {
            if finish(3, 9) == 9 {return 0;}
            return 1;
         }",
    )
    .unwrap();
    for linux in [false, true] {
        let mut options = arm64::Options {
            linux,
            entry: Some("main"),
            ranges: true,
            abi: arm64::Abi::Mixed,
            ..Default::default()
        };
        let searched = arm64::emit(&module, &options).unwrap();
        let plain = arm64::compile_without_search(&module, &options)
            .unwrap()
            .encode(linux)
            .unwrap();
        assert_ne!(searched, plain);
        let mut cache = arm64::Cache::default();
        for search in [true, false, true, false] {
            let output = if search {
                cache.emit(&module, &options)
            } else {
                cache.emit_without_search(&module, &options)
            }
            .unwrap();
            assert_eq!(&output.object, if search { &searched } else { &plain });
            assert!(output.reused < output.total);
        }
        let repeat = cache.emit_without_search(&module, &options).unwrap();
        assert_eq!(repeat.reused, repeat.total);
        assert_eq!(repeat.object, plain);
        options.ranges = false;
        let unoptimized = arm64::emit(&module, &options).unwrap();
        assert_ne!(plain, unoptimized);
        let output = cache.emit_without_search(&module, &options).unwrap();
        assert_eq!(output.object, unoptimized);
    }
}

#[test]
fn an_inlined_read_uses_the_current_helper_and_caller_guards() {
    let source = "pub fn field(a:&[u8],i:usize)->(usize,error) {return (a[i:le u16],0);}
    pub fn parse(a:&[u8],pos:usize)->(usize,error) {
        if pos>a.len() || a.len()-pos<4 {fail 1;}
        return (field(a,pos+2)?,0);
    }
    fn main()->error {if parse(\"abcd\",0)?==0 {return 1;} return 0;}";
    let keep = ["field".to_owned()];
    let mut options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        entry: Some("main"),
        ranges: true,
        abi: arm64::Abi::Mixed,
        ..Default::default()
    };
    let mut cache = arm64::Cache::default();
    let original = build(source).unwrap();
    let first = cache.emit(&original, &options).unwrap();
    assert_eq!(cache.emit(&original, &options).unwrap().reused, first.total);
    for text in [
        source.replace("le u16", "be u16"),
        source.replace("le u16", "le u32"),
        source.replace("pos<4", "pos<3"),
    ] {
        let program = build(&text).unwrap();
        let changed = cache.emit(&program, &options).unwrap();
        assert_eq!(changed.object, arm64::emit(&program, &options).unwrap());
        assert_ne!(changed.object, first.object);
        assert!(changed.reused < changed.total);
    }
    options.keep_calls = &keep;
    let held = cache.emit(&original, &options).unwrap();
    assert_eq!(held.object, arm64::emit(&original, &options).unwrap());
    assert!(held.direct["field"] >= 1);
    options.keep_calls = &[];
    assert_eq!(
        cache.emit(&original, &options).unwrap().object,
        first.object
    );
}
