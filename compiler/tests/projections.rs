mod support;

use pel_compiler::{arm64, build, object::Object};

const READINGS: &str = r#"
struct Reading {
    sequence: usize, channel: u16, verified: bool, lane: u8, flags: u32, stamp: usize,
}

pub fn group(channel: usize, lane: usize) -> usize {
    return (channel ^ lane) & 7;
}

fn selected(r: Reading, category: usize) -> bool {
    return r.verified && group(r.channel, r.lane) == category;
}

fn collect(rows: &[Reading], out: &mut [Reading], category: usize) -> (usize, error) {
    let mut n = 0;
    for i in 0..rows.len() {
        let row = rows[i];
        if selected(row, category) {
            if n == out.len() { fail 73; }
            out[n] = row;
            n = n + 1;
        }
    }
    return (n, 0);
}

pub fn apply(rows: &[Reading], out: &mut [Reading], category: usize) -> (usize, error) {
    let n = collect(rows, out, category)?;
    return (n, 0);
}

fn main() -> error with alloc {
    let rows = allocate[Reading](0)?;
    let mut out = allocate[Reading](0)?;
    let n = apply(rows, out, 0)?;
    return 0;
}
"#;

const ABI: &str = r#"
#include <assert.h>
#include <string.h>
typedef struct {
    W sequence;
    uint16_t channel;
    uint8_t verified, lane;
    uint32_t flags;
    W stamp;
} Reading;

typedef struct { W value, status; } Result;
Result apply(const Reading *, W, Reading *, W, W);
W group(W, W);
"#;

const HOST: &str = r#"
int main(void) {
    assert(sizeof(Reading) == 24);
    assert(group(65535, 252) == 3);
    Reading input[128], saved[128], out[131], expected[131];
    for (unsigned i = 0; i < 128; ++i)
        input[i] = (Reading){~(W)i, 65535-3*i, i%5, i*48, 0xfedc0000+i, 0x8000000000000000+i};
    memcpy(saved, input, sizeof input);
    for (unsigned k = 0; k <= 8; ++k) {
        for (unsigned cap = 0; cap <= 129; ++cap) {
            memset(out, 0xa5, sizeof out);
            memcpy(expected, out, sizeof out);
            unsigned n = 0;
            for (unsigned i = 0; i < 128; ++i) {
                Reading r = saved[i];
                if (!r.verified || ((r.channel ^ r.lane) & 7) != k) continue;
                r.verified = 1;
                if (n++ < cap) expected[n] = r;
            }
            Result result = apply(input, 128, out+1, cap, k);
            assert(result.status == (n > cap ? 73 : 0));
            assert(result.value == (n > cap ? 0 : n));
            assert(!memcmp(input, saved, sizeof input));
            assert(!memcmp(out, expected, sizeof out));
        }
    }
    return 0;
}
"#;

const CHECKED: &str = r#"
int main(void) {
    Reading rows[] = {
        {.sequence=1, .channel=65535, .verified=1, .lane=127},
        {.sequence=2, .channel=128, .verified=0, .lane=128},
    };
    Reading out;
    Result r = apply(rows, 2, &out, 1, 0);
    assert(r.status == 0 && r.value == 1);
    assert(!memcmp(&out, rows, sizeof out));
    rows[1].verified = 1;
    r = apply(rows, 2, &out, 0, 0);
    assert(r.status == 73 && r.value == 0);
    signal(SIGTRAP, trapped);
    apply(rows, 2, &out, 1, 0);
    return 1;
}
"#;

fn options() -> arm64::Options<'static> {
    arm64::Options {
        entry: Some("main"),
        ranges: true,
        abi: arm64::Abi::Mixed,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    }
}

fn selected(image: &Object) -> bool {
    image
        .functions
        .iter()
        .any(|f| f.name == "pel_local.selected")
}

fn retained_group(image: &Object, compiled: &arm64::Emitted, checked: bool) {
    assert_eq!(compiled.inlined, ["pel_local.selected".to_owned()].into());
    assert!(!compiled.direct.contains_key("pel_local.selected"));
    assert_eq!(compiled.direct["group"], 1);
    assert!(!selected(image));
    support::function(image, "pel_local.collect", false, &["group"]);
    support::function(image, "group", checked, &[]);
}

#[test]
fn selected_fields_preserve_partial_output_and_short_circuiting() {
    let m = build(READINGS).unwrap();
    let options = options();
    let plain = arm64::compile_without_search(&m, &options).unwrap();
    let fast = arm64::compile(&m, &options).unwrap();
    assert!(selected(&plain));
    support::function(&plain, "pel_local.collect", false, &["pel_local.selected"]);
    support::function(&plain, "pel_local.selected", false, &["group"]);
    assert!(!selected(&fast));
    support::function(&fast, "pel_local.collect", false, &[]);
    assert!(fast.text.len() < plain.text.len());
    let compiled = arm64::program(&m, &options, false).unwrap();
    assert!(compiled.inlined.contains("group"));
    assert!(!compiled.direct.contains_key("group"));
    let hold = ["group".to_owned()];
    let kept = arm64::Options {
        keep_calls: &hold,
        ..options
    };
    let direct = arm64::program(&m, &kept, false).unwrap();
    let retained = arm64::compile(&m, &kept).unwrap();
    retained_group(&retained, &direct, false);
    let both = arm64::Options {
        keep_calls: &["pel_local.selected".to_owned(), "group".to_owned()],
        ..options
    };
    let separate = arm64::program(&m, &both, false).unwrap();
    assert!(separate.inlined.is_empty());
    assert_eq!(separate.direct["pel_local.selected"], 1);
    assert_eq!(separate.direct["group"], 1);
    let mut code = arm64::Cache::default();
    for (o, expect) in [
        (&options, &compiled),
        (&kept, &direct),
        (&both, &separate),
        (&options, &compiled),
    ] {
        let output = code.emit(&m, o).unwrap();
        assert_eq!(output.object, expect.object);
        assert_eq!(output.direct, expect.direct);
        assert_eq!(output.inlined, expect.inlined);
    }
    let ordinary = arm64::program(&m, &options, true).unwrap();
    assert!(ordinary.inlined.is_empty());
    assert_eq!(ordinary.direct["group"], 1);
    support::function(&fast, "group", false, &[]);
    for image in [plain, fast, retained] {
        run(image, &format!("{ABI}{HOST}"));
    }
}

fn run(mut image: Object, driver: &str) {
    image
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .unwrap()
        .name = "program".into();
    support::run(&image, driver);
}

#[test]
fn public_checks_and_narrow_inputs_stay_at_the_boundary() {
    for (source, checked, driver) in [
        (
            READINGS.replace("group(channel: usize", "group(channel: u16"),
            false,
            HOST,
        ),
        (
            READINGS.replace("-> usize {", "-> usize requires lane <= 127 {"),
            true,
            CHECKED,
        ),
    ] {
        let m = build(&source).unwrap();
        let image = arm64::compile(&m, &options()).unwrap();
        let compiled = arm64::program(&m, &options(), false).unwrap();
        retained_group(&image, &compiled, checked);
        run(image, &format!("{ABI}{driver}"));
    }
}

#[test]
fn editing_a_projection_invalidates_its_users() {
    let mut cache = arm64::Cache::default();
    let options = options();
    let changed = READINGS.replace("channel ^ lane", "channel | lane");
    let mut objects = Vec::new();
    for source in [READINGS, &changed, READINGS] {
        let m = build(source).unwrap();
        let fresh = arm64::emit(&m, &options).unwrap();
        assert_eq!(cache.emit(&m, &options).unwrap().object, fresh);
        objects.push(fresh);
    }
    assert_ne!(objects[0], objects[1]);
    assert_eq!(objects[0], objects[2]);
}

const LOOKUP: &str = r#"
pub fn next(a: &[u8], start: usize) -> usize
    requires start <= a.len()
{
    for j in start..a.len() {
        if a[j] == 47 { return j; }
    }
    return a.len();
}

fn main() -> error {
    let pos = next("a/b/c", 2);
    if pos != 3 { return 33; }
    return 0;
}
"#;

#[test]
fn exported_readers_keep_their_own_checks_and_share_the_body_locally() {
    let source = build(LOOKUP).unwrap();
    let plain = arm64::compile_without_search(&source, &options()).unwrap();
    let chosen = arm64::compile(&source, &options()).unwrap();
    support::function(&plain, "pel_local.main", false, &["next"]);
    support::function(&chosen, "pel_local.main", false, &[]);
    let driver = r#"
W program(void);
W next(const uint8_t*, W, W);
int main(void) {
    uint8_t bytes[] = {1,47,47,255};
    if (next(bytes,4,0)!=1) return 10;
    if (next(bytes,4,2)!=2) return 11;
    if (next(bytes,4,3)!=4) return 12;
    if (next(bytes,4,4)!=4) return 13;
    if (program()!=0) return 2;
    signal(SIGTRAP,trapped);
    next(bytes,4,5);
    return 3;
}
"#;
    for obj in [plain, chosen] {
        support::function(&obj, "next", true, &[]);
        run(obj, driver);
    }
    let bad = build(&LOOKUP.replace(", 2);", ", 6);")).unwrap();
    let changed = arm64::compile(&bad, &options()).unwrap();
    support::function(&changed, "pel_local.main", true, &[]);
    run(
        changed,
        r#"
W program(void);
int main(void) {
    signal(SIGTRAP,trapped);
    program();
    return 14;
}
"#,
    );
}

#[test]
fn narrow_reader_arguments_keep_the_exported_call() {
    let body = build(&LOOKUP.replace("start: usize", "start: u16")).unwrap();
    let obj = arm64::compile(&body, &options()).unwrap();
    support::function(&obj, "pel_local.main", false, &["next"]);
}
