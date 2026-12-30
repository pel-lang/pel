pub mod support;

use pel_compiler::{arm64, build, range};

const CASES: &str = include_str!("counts.pel");

#[test]
fn loops_keep_checked_quotient_limits_for_fixed_extents() {
    let m = build(CASES).unwrap();
    for (name, remaining) in [
        ("decode_fresh", 1),
        ("decode_into", 2),
        ("encode_into", 3),
        ("off_by_one", 1),
        ("local_view", 0),
        ("changed", 1),
        ("dynamic", 3),
        ("moved_offset", 2),
        ("declared", 3),
    ] {
        let g = &m.graphs[m.find(name).unwrap()];
        let p = range::plan(g);
        let report = p.report(g);
        assert_eq!(
            p.decisions.len() - p.removable().len(),
            remaining,
            "{report}"
        );
        assert_eq!(
            report.contains("complete overwrite"),
            name == "decode_fresh",
            "{report}"
        );
    }
}

#[test]
fn offsets_short_outputs_and_narrowing_keep_errors_and_written_prefixes() {
    let m = build(CASES).unwrap();
    let options = arm64::Options {
        hooks: true,
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    for image in [
        arm64::compile_without_search(&m, &options).unwrap(),
        arm64::compile(&m, &options).unwrap(),
    ] {
        support::run(
            &image,
            concat!(
                "#define pel_free host_free\n",
                include_str!("host.h"),
                include_str!("counts.c")
            ),
        );
    }
}
