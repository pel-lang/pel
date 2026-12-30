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
