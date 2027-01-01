mod support;

use pel_compiler::object::{Kind, Object};
use pel_compiler::{arm64, build};

const PAIR: &str = include_str!("parallel.pel");

#[test]
fn disjoint_workers_and_ordered_failures() {
    let module = build(PAIR).unwrap();
    let pair = module
        .graphs
        .iter()
        .find(|g| g.parallel_workers().is_some())
        .unwrap();
    let [a, b] = pair.parallel_workers().unwrap();
    assert_eq!(module.graphs[a].symbol(), "pel_local.measure");
    assert_eq!(module.graphs[b].symbol(), "pel_local.record");
    for name in [pair.symbol(), "paired"] {
        let id = module
            .graphs
            .iter()
            .position(|g| g.symbol() == name)
            .unwrap();
        assert!(module.graphs[id]
            .require_plain_image()
            .unwrap_err()
            .contains("parallel"));
    }
    for linux in [false, true] {
        for abi in [arm64::Abi::Mixed, arm64::Abi::Indirect, arm64::Abi::Fields] {
            let opt = arm64::Options {
                abi,
                linux,
                ranges: true,
                ..Default::default()
            };
            for make in [arm64::compile, arm64::compile_without_search] {
                let mut image = make(&module, &opt).unwrap();
                image.encode(linux).unwrap();
                let threaded = abi != arm64::Abi::Fields;
                let relocations = &image.relocations;
                for symbol in ["pthread_create", "pthread_join"] {
                    let n = relocations.iter().filter(|r| r.name == symbol).count();
                    assert_eq!(n, usize::from(threaded));
                }
                if threaded {
                    support::function(
                        &image,
                        &format!("{}.start", pair.symbol()),
                        false,
                        &["pel_local.measure"],
                    );
                    for kind in [Kind::CodePage21, Kind::CodePageOff12] {
                        let r = relocations.iter().find(|r| r.kind == kind).unwrap();
                        assert_eq!(r.name, format!("{}.start", pair.symbol()));
                    }
                }
                if linux == cfg!(target_os = "linux") {
                    support::run(
                        &image,
                        r#"
#include <assert.h>

extern W paired(W, W);

int main(void) {
    for (W x = 0; x < 20; x++) {
        for (W y = 0; y < 5; y++) {
            assert(paired(x, y) == (x ? x : y));
        }
        assert(paired(UINT64_MAX - x, x) == UINT64_MAX - x);
    }
    return 0;
}
"#,
                    );
                    if threaded {
                        check_runtime(&mut image);
                    }
                }
            }
        }
    }
}

fn check_runtime(image: &mut Object) {
    for r in &mut image.relocations {
        r.name = match r.name.as_str() {
            "pthread_create" => "checked_create",
            "pthread_join" => "checked_join",
            "pel_local.measure" => "checked_measure",
            "pel_local.record" => "checked_record",
            _ => continue,
        }
        .into();
    }
    support::run(image, include_str!("parallel.c"));
}

#[test]
fn both_borrows_cover_the_join() {
    let source = "struct Cell { n: usize }
        fn f(c: &mut Cell)->error {c.n = 4; return 0;}
        fn pair(a: &mut Cell, b: &mut Cell)->error with alloc {
            return parallel(f(a), f(b));
        }";
    build(source).unwrap();
    for (before, after, reason) in [
        ("f(b)", "f(a)", "conflicting"),
        ("f(b)", "f(b)?", "expected parallel"),
        ("f(b)", "f(b, a)", "wrong number of inputs"),
        ("f(b)", "b", "expected parallel"),
        ("f(a), f(b)", "f(a)", "expected parallel"),
        ("b: &mut", "b: &", "access mode"),
        ("with alloc", "", "needs Alloc"),
        ("->error {c.n", "->error with io {c.n", "effects"),
        ("->error {c.n", "->usize {c.n", "result type"),
    ] {
        let error = build(&source.replace(before, after)).unwrap_err();
        assert!(error.contains(reason), "{before} -> {after}: {error}");
    }
}

#[test]
fn wide_argument_lists_use_the_worker_calling_convention() {
    let module = build(
        r#"
        struct Scale { base: usize, factor: usize }
        fn transform(x: &mut [usize], a: &[usize], c: &Scale, begin: usize,
                 offset: usize, r: usize, s: usize, t: usize) -> error {
            for i in 0..x.len() {
                x[i] = a[i+begin]*c.factor + c.base + offset + r*7 + s*3 + t;
            }
            return 0;
        }
        pub fn work(y: &mut [usize], a: &[usize], p: usize) -> error with alloc {
            let c = Scale { base: 12, factor: 17 };
            let d = Scale { base: 1, factor: 33 };
            return parallel(
                transform(y[..p], a, c, 0, 2, 3, 4, 5),
                transform(y[p..], a, d, p, 1, 5, 3, 2)
            );
        }
    "#,
    )
    .unwrap();
    for abi in [arm64::Abi::Mixed, arm64::Abi::Indirect, arm64::Abi::Fields] {
        let opt = arm64::Options {
            abi,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for make in [arm64::compile, arm64::compile_without_search] {
            let image = make(&module, &opt).unwrap();
            support::run(
                &image,
                r#"
#include <assert.h>

extern W work(W *, W, const W *, W, W);

int main(void) {
    W x[128], y[128];
    for (W i = 0; i < 128; ++i) x[i] = i * i;
    for (W p = 0; p <= 128; ++p) {
        assert(work(y, 128, x, 128, p) == 0);
        for (W i = 0; i < 128; ++i)
            assert(y[i] == (i < p ? 17 * i * i + 52 : 33 * i * i + 48));
    }
    return 0;
}
"#,
            );
        }
    }
}
