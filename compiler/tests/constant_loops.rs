mod support;

use pel_compiler::{arm64, build, object::Object};

const PROGRAM: &str = r#"
    pub fn bucket(values: &[u8], d: usize, out: &mut [usize]) -> (usize, error) {
        for i in 0..values.len() {
            let n = values[i];
            out[i] = n % d;
            out[i] = n / d + out[i];
        }
        return (values.len(), 0);
    }

    fn main() -> error {
        let mut output = local_array[usize](3);
        let n = bucket("abc", 13, output)?;
        if output[0] != 13 || output[1] != 14 || output[2] != 15 { return 2; }
        let divisor = output[1];
        let m = bucket("abc", divisor, output)?;
        if n != m { return 1; }
        if output[0] != 19 || output[1] != 7 || output[2] != 8 { return 3; }
        return 0;
    }
"#;

fn instructions<'a>(image: &'a Object, name: &str) -> &'a [[u8; 4]] {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size].as_chunks::<4>().0
}

fn count(instructions: &[[u8; 4]], operation: u32) -> usize {
    instructions
        .iter()
        .filter(|b| u32::from_le_bytes(**b) & 0xffe0fc00 == operation)
        .count()
}

#[test]
fn a_literal_edge_keeps_the_general_export_and_other_direct_calls() {
    let module = build(PROGRAM).unwrap();
    for linux in [false, true] {
        let mut options = arm64::Options {
            entry: Some("main"),
            linux,
            ranges: true,
            abi: arm64::Abi::Mixed,
            ..Default::default()
        };
        let chosen = arm64::compile(&module, &options).unwrap();
        let ordinary = arm64::program(&module, &options, true).unwrap();
        assert_eq!(ordinary.direct["bucket"], 2);
        assert!(!ordinary.inlined.contains("bucket"));
        let optimized = arm64::program(&module, &options, false).unwrap();
        assert_eq!(optimized.direct["bucket"], 1);
        assert!(optimized.inlined.contains("bucket"));
        let caller = instructions(&chosen, "pel_local.main");
        assert_eq!(count(caller, 0x9ac00800), 0);
        assert_eq!(count(caller, 0x9bc07c00), 1);
        let export = instructions(&chosen, "bucket");
        assert!(count(export, 0x9ac00800) >= 1);
        let keep = ["bucket".into()];
        options.keep_calls = &keep;
        let kept = arm64::program(&module, &options, false).unwrap();
        assert_eq!(kept.direct["bucket"], 2);
        assert!(!kept.inlined.contains("bucket"));
        let kept = arm64::compile(&module, &options).unwrap();
        assert_eq!(export, instructions(&kept, "bucket"));
        if linux == cfg!(target_os = "linux") {
            support::function(&chosen, "pel_local.main", false, &["bucket"]);
            support::run(&chosen, "");
            support::run(&kept, "");
        }
    }
}

#[test]
fn editing_arguments_and_bodies_refreshes_the_inlined_fragment() {
    let options = arm64::Options {
        entry: Some("main"),
        ranges: true,
        abi: arm64::Abi::Mixed,
        ..Default::default()
    };
    let mut cache = arm64::Cache::default();
    let mut previous = Vec::new();
    for text in [
        PROGRAM.to_owned(),
        PROGRAM.replace(", 13,", ", 3,"),
        PROGRAM.replace(", 13,", ", 8,"),
        PROGRAM.replace(", 13,", ", 7,"),
        PROGRAM.replace(", 13,", ", 0,"),
        PROGRAM.replace("n / d + out[i]", "n / d"),
        PROGRAM.to_owned(),
    ] {
        let module = build(&text).unwrap();
        let warm = cache.emit(&module, &options).unwrap();
        let cold = arm64::program(&module, &options, false).unwrap();
        assert_eq!(warm.object, cold.object);
        assert_eq!(warm.direct, cold.direct);
        assert_eq!(warm.inlined, cold.inlined);
        assert_ne!(warm.object, previous);
        assert!(warm.reused < warm.total);
        assert_eq!(cache.emit(&module, &options).unwrap().reused, warm.total);
        previous = warm.object;
    }
}

#[test]
fn dynamic_and_narrow_operands_keep_the_call() {
    for text in [
        PROGRAM.replace(
            "let n = bucket(\"abc\", 13",
            "let first = output[1]; let n = bucket(\"abc\", first",
        ),
        PROGRAM
            .replace("d: usize", "d: u8")
            .replace("let divisor = output[1]", "let divisor = 4"),
    ] {
        let module = build(&text).unwrap();
        let options = arm64::Options {
            entry: Some("main"),
            ranges: true,
            abi: arm64::Abi::Mixed,
            ..Default::default()
        };
        let result = arm64::program(&module, &options, false).unwrap();
        assert_eq!(result.direct["bucket"], 2);
        assert!(!result.inlined.contains("bucket"));
    }
}

#[test]
fn expansion_is_bounded_even_when_the_same_leaf_is_used_many_times() {
    let calls = (2..18)
        .map(|d| format!("let n{d} = bucket(\"abc\", {d}, output)?;"))
        .collect::<String>();
    let source = format!(
        "{}fn main() -> error {{ let mut output = local_array[usize](3); {calls} return 0; }}",
        PROGRAM.split("fn main").next().unwrap()
    );
    let module = build(&source).unwrap();
    let options = arm64::Options {
        entry: Some("main"),
        ranges: true,
        abi: arm64::Abi::Mixed,
        ..Default::default()
    };
    let result = arm64::program(&module, &options, false).unwrap();
    assert!((12..16).contains(&result.direct["bucket"]));
    assert!(result.inlined.contains("bucket"));
}
