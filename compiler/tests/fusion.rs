pub mod support;

use pel_compiler::{
    arm64, build,
    object::{Kind, Object},
};

const SOURCE: &str = "pub fn retain(a:&mut[u8])->usize {
    let mut n=0;
    for i in 0..a.len() {
        let b=a[i];
        if b>=160 {a[n]=b; n=n+1;}
    }
    return n;
}

pub fn scale(a:&mut[u8])->usize
    requires forall i in 0..a.len(): a[i]>=160
{
    for i in 0..a.len() { a[i]=a[i]-160; }
    return a.len();
}

pub fn run(a:&mut[u8])->usize {
    let live=retain(a);
    let n=scale(a[..live]);
    return n;
}";

fn options() -> arm64::Options<'static> {
    arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    }
}

fn calls<'a>(image: &'a Object, caller: &str) -> Vec<&'a str> {
    let f = image.functions.iter().find(|f| f.name == caller).unwrap();
    let span = f.offset..f.offset + f.size;
    image
        .relocations
        .iter()
        .filter(|r| r.kind == Kind::Branch26 && span.contains(&r.offset))
        .map(|r| r.name.as_str())
        .collect()
}

const DRIVER: &str = r#"
#include <assert.h>
#include <string.h>
extern W run(uint8_t *, W);
extern W scale(uint8_t *, W);
extern W retain(uint8_t *, W);
int main(void) {
    uint8_t original[521], input[521], output[521];
    for (W seed = 0; seed < 17; seed++) {
        for (W j = 0; j < sizeof input; j++) {
            uint8_t b = (uint8_t)((j+seed)*67 + j*j*seed);
            original[j] = seed == 0 ? b % 160 : seed == 1 ? b | 192 : b;
        }
        for (W size = 0; size <= sizeof input; size++) {
            memcpy(input, original, sizeof input);
            memcpy(output, original, sizeof input);
            W n = 0;
            for (W i = 0; i < size; i++) {
                if (original[i] >= 160) output[n++] = original[i]-160;
            }
            assert(run(input,size) == n);
            assert(memcmp(input,output,sizeof input)==0);
            memcpy(input, original, sizeof input);
            assert(retain(input,size) == n);
            for (W i = 0; i < n; i++) assert(input[i] == output[i]+160);
            assert(memcmp(input+n,original+n,sizeof input-n)==0);
            assert(scale(input,n) == n);
            assert(memcmp(input,output,sizeof input)==0);
        }
    }
}
"#;

#[test]
fn a_stable_selection_and_a_total_update_share_one_pass() {
    let module = build(SOURCE).unwrap();
    let image = arm64::compile(&module, &options()).unwrap();
    assert_eq!(calls(&image, "run"), ["pel_compose_6_retain_scale"]);
    support::run(&image, DRIVER);
    let ordinary = arm64::compile_without_search(&module, &options()).unwrap();
    assert!(!calls(&ordinary, "run")
        .iter()
        .any(|name| name.starts_with("pel_compose_")));
    support::run(&ordinary, DRIVER);
}

fn fused(image: &Object) -> bool {
    calls(image, "run")
        .iter()
        .any(|s| s.starts_with("pel_compose_"))
}

#[test]
fn a_partial_map_keeps_the_completed_first_pass_and_the_first_failure() {
    let trap = r#"
#include <assert.h>
#include <setjmp.h>
#include <string.h>
extern W run(uint8_t *, W);
static sigjmp_buf checkpoint;
static void failed(int sig) { siglongjmp(checkpoint, sig); }
static uint8_t a[] = {4, 200, 1, 160, 190, 5};
int main(void) {
    signal(SIGTRAP, failed);
    int sig=sigsetjmp(checkpoint,1);
    if (sig == 0) {
        run(a,sizeof a);
        return 1;
    }
    assert(sig == SIGTRAP);
    assert(!memcmp(a,(uint8_t[]){FIRST,160,190,160,190,5},sizeof a));
}
"#;
    for (source, expected) in [
        (SOURCE.replace("a[i]>=160", "a[i]>160"), "200"),
        (SOURCE.replace("a[i]-160", "a[i]-161"), "39"),
    ] {
        let module = build(&source).unwrap();
        let driver = trap.replace("FIRST", expected);
        for image in [
            arm64::compile(&module, &options()).unwrap(),
            arm64::compile_without_search(&module, &options()).unwrap(),
        ] {
            assert!(!fused(&image));
            support::run(&image, &driver);
        }
    }
}

#[test]
fn recompute_the_relation_when_either_callee_or_the_slice_changes() {
    let mut cache = arm64::Cache::default();
    let opts = options();
    for (source, expected) in [
        (SOURCE.to_owned(), true),
        (SOURCE.replace("b>=160", "b>=159"), false),
        (SOURCE.replace("b>=160", "b>=161"), true),
        (SOURCE.replace("a[i]-160", "a[i]-159"), true),
        (SOURCE.replace("a[i]>=160", "a[i]>160"), false),
        (SOURCE.replace("a[..live]", "a[1..live]"), false),
        (
            SOURCE.replace("let n=scale", "let old=a[0]; let n=scale"),
            false,
        ),
        (
            SOURCE.replace("let n=scale", "a[0]=127; let n=scale"),
            false,
        ),
        (
            SOURCE
                .replace(
                    "usize {\n    let mut n",
                    "usize ensures result == 0 {\n    let mut n",
                )
                .replace("b>=160", "b>=159"),
            false,
        ),
        (SOURCE.replace("a[i]>=160", "a[i]>=160 && a[i]!=241"), false),
        (SOURCE.to_owned(), true),
    ] {
        let module = build(&source).unwrap();
        let image = arm64::compile(&module, &opts).unwrap();
        assert_eq!(fused(&image), expected, "{source}");
        let warm = cache.emit(&module, &opts).unwrap();
        let cold = arm64::program(&module, &opts, false).unwrap();
        assert_eq!(warm.object, cold.object);
        assert_eq!(warm.direct, cold.direct);
        assert_eq!(warm.inlined, cold.inlined);
        assert_eq!(warm.compositions, cold.compositions);
        assert_eq!(warm.compositions.len(), usize::from(expected));
        let reused = cache.emit(&module, &opts).unwrap();
        assert_eq!(reused.reused, warm.total);
        assert_eq!(reused.compositions, warm.compositions);
    }
}

#[test]
fn requesting_either_direct_call_disables_fusion() {
    let source = format!(
        "{SOURCE}
        fn main() -> error {{
            let mut data=local_array[u8](512);
            return run(data);
        }}"
    );
    let module = build(&source).unwrap();
    let opts = arm64::Options {
        entry: Some("main"),
        ..options()
    };
    let mut cache = arm64::Cache::default();
    for name in [None, Some("retain"), Some("scale"), None] {
        let keep = name.into_iter().map(str::to_owned).collect::<Vec<_>>();
        let request = arm64::Options {
            keep_calls: &keep,
            ..opts
        };
        let result = cache.emit(&module, &request).unwrap();
        let fresh = arm64::program(&module, &request, false).unwrap();
        assert_eq!(result.object, fresh.object);
        assert_eq!(result.direct, fresh.direct);
        assert_eq!(result.compositions, fresh.compositions);
        assert_eq!(result.compositions.is_empty(), name.is_some());
        assert_eq!(
            result.direct.contains_key("pel_compose_6_retain_scale"),
            name.is_none()
        );
        if let Some(name) = name {
            assert!(result.direct.contains_key(name));
            assert!(!result.inlined.contains(name));
        }
    }
}

#[test]
fn emitted_compositions_follow_the_branches_and_keep_source_symbols() {
    let source = SOURCE
        .replace("pub fn retain", "fn retain")
        .replace("pub fn scale", "fn scale")
        .replace(
            "let n=scale(a[..live]);",
            "let x=scale(a[..live]);
            let m=retain(a);
            let y=scale(a[..m]);
            let k=retain(a);
            let n=adjust(a[..k]);",
        );
    let module = build(&format!(
        "{source}
        pub fn adjust(a:&mut[u8])->usize {{
            for i in 0..a.len() {{ a[i]=a[i]-130; }}
            return a.len();
        }}"
    ))
    .unwrap();
    let image = arm64::compile(&module, &options()).unwrap();
    let output = arm64::program(&module, &options(), false).unwrap();
    let entries = &output.compositions;
    let branches = calls(&image, "run");
    assert_eq!(entries.len(), 3);
    assert_eq!(
        entries
            .iter()
            .map(|c| c.symbol.as_str())
            .collect::<Vec<_>>(),
        branches
    );
    assert!(entries
        .iter()
        .all(|c| c.caller == "run" && c.first == "pel_local.retain"));
    assert_eq!(entries[0].second, "pel_local.scale");
    assert_eq!(entries[0], entries[1]);
    assert_eq!(entries[2].second, "adjust");
    assert_ne!(entries[0].symbol, entries[2].symbol);
    assert_eq!(output.direct[&entries[0].symbol], 2);
    assert!(arm64::program(&module, &options(), true)
        .unwrap()
        .compositions
        .is_empty());
}
