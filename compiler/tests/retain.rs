pub mod support;

use pel_compiler::{arm64, build, object::Object};

const SOURCE: &str = "pub fn sift(a:&mut[u8])->usize {
    let mut n=0;
    for i in 0..a.len() {
        let b=a[i];
        if b!=0 {a[n]=b; n=n+1;}
    }
    return n;
}";

fn options() -> arm64::Options<'static> {
    arm64::Options {
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    }
}

fn instructions(image: &Object, name: &str) -> (usize, usize) {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    let code = &image.text[f.offset..f.offset + f.size];
    let mut tables = 0;
    let mut stores = 0;
    for word in code.as_chunks::<4>().0 {
        let op = u32::from_le_bytes(*word);
        tables += usize::from(op & 0xffe0_fc00 == 0x4e00_2000);
        stores += usize::from(op & 0xbfe0_fc00 == 0x0d80_8400);
    }
    (tables, stores)
}

#[test]
fn search_installs_a_relocation_free_leaf_and_retains_its_callers() {
    let local = SOURCE.replace("pub fn sift", "fn select_bytes");
    let module = build(&format!(
        "{local}
         pub fn use_filter(p:&mut[u8])->usize {{return select_bytes(p);}}"
    ))
    .unwrap();
    let name = module.graphs[0].symbol();
    let mut expected = None;
    for linux in [false, true] {
        for abi in [arm64::Abi::Fields, arm64::Abi::Indirect, arm64::Abi::Mixed] {
            let opts = arm64::Options {
                linux,
                abi,
                ..options()
            };
            let image = arm64::compile(&module, &opts).unwrap();
            support::function(&image, name, false, &[]);
            support::function(&image, "use_filter", false, &[name]);
            assert_eq!(instructions(&image, name), (2, 8));
            assert!(image.data.is_empty());
            assert_eq!(
                expected.get_or_insert_with(|| image.text.clone()),
                &image.text
            );
            assert_eq!(
                arm64::emit(&module, &opts).unwrap(),
                image.encode(linux).unwrap()
            );
        }
    }
}

#[test]
fn only_the_full_zero_seeded_leaf_uses_the_shuffle() {
    for (from, to) in [
        ("n=0", "n=1"),
        ("n=0", "n=a.len()"),
        ("0..a.len()", "1..a.len()"),
        ("0..a.len()", "0..8"),
        ("0..a.len()", "0..a.len()+1"),
        ("0..a.len()", "0..a.len()/2"),
        ("for i", "a[0]=7; for i"),
        ("for i", "let unused=5/a.len(); for i"),
        ("b!=0", "b!=n"),
        ("b!=0", "b!=0 && b!=11"),
        ("a[n]=b;", "a[n]=b; a[i]=0;"),
        ("a[n]=b;", "a[i]=b;"),
        ("a[n]=b;", "a[n]=a[0];"),
        ("n+1", "n+2"),
        ("n+1", "n.wrapping_add(1)"),
        ("n=n+1;", "n=n+1; break;"),
        ("return n;", "a[n]=0; return n;"),
        ("return n;", "return a.len();"),
        ("return n;", "return n+1;"),
        ("usize {", "usize requires 0<a.len() {"),
        ("usize {", "usize requires forall j in 0..a.len(): a[j]>0 {"),
        ("a:&mut[u8]", "a:&mut[u8], extra:usize"),
        ("a:&mut[u8]", "a:&mut[u16]"),
    ] {
        let source = SOURCE.replace(from, to);
        let module = build(&source).unwrap_or_else(|e| panic!("{source}: {e}"));
        let image = arm64::compile(&module, &options()).unwrap();
        assert_eq!(instructions(&image, "sift"), (0, 0), "{source}");
    }
    let module = build(SOURCE).unwrap();
    for opts in [
        arm64::Options::default(),
        arm64::Options {
            assume_inputs: true,
            ..options()
        },
    ] {
        let image = arm64::compile(&module, &opts).unwrap();
        assert_eq!(instructions(&image, "sift"), (0, 0));
    }
}

#[test]
fn editing_the_predicate_or_the_entry_invalidates_the_cached_leaf() {
    let opts = options();
    let mut cache = arm64::Cache::default();
    for source in [
        SOURCE.to_owned(),
        SOURCE.replace("b!=0", "b!=239"),
        SOURCE.replace("b!=0", "b<=239"),
        SOURCE.replace("n=0", "n=1"),
        SOURCE.to_owned(),
    ] {
        let module = build(&source).unwrap();
        let built = cache.emit(&module, &opts).unwrap();
        assert_eq!(built.reused, 0);
        assert_eq!(built.object, arm64::emit(&module, &opts).unwrap());
        assert_eq!(cache.emit(&module, &opts).unwrap().reused, 1);
    }
    let module = build(SOURCE).unwrap();
    let ordinary = cache.emit_without_search(&module, &opts).unwrap();
    assert_eq!(ordinary.reused, 0);
    assert_ne!(ordinary.object, cache.emit(&module, &opts).unwrap().object);
}

#[test]
fn six_comparisons_preserve_the_complete_slice_and_never_store_into_the_suffix() {
    let mut source = SOURCE.to_owned();
    for (name, test) in [
        ("equal", "b==173"),
        ("below", "b<128"),
        ("through", "176>=b"),
        ("above", "!(b<=33)"),
        ("atleast", "b>=245"),
        ("every", "b<256"),
        ("never", "b==18446744073709551615"),
    ] {
        source.push_str(&SOURCE.replace("sift", name).replace("b!=0", test));
    }
    source.push_str(
        "pub fn skipped(p:&mut[u8])->usize ensures result == 0 {
        let zero=0; let end=p.len(); let mut count=zero;
        for k in zero..end {
            if p[k]==1 {continue;}
            p[count]=p[k]; count=1+count;
        }
        return count;
    }",
    );
    let module = build(&source).unwrap();
    let selected = arm64::compile(&module, &options()).unwrap();
    let ordinary = arm64::compile_without_search(&module, &options()).unwrap();
    for g in &module.graphs {
        assert_eq!(
            instructions(&selected, g.symbol()),
            (2, 8),
            "{}",
            g.symbol()
        );
        assert_eq!(instructions(&ordinary, g.symbol()), (0, 0));
    }
    for image in [selected, ordinary] {
        support::run(&image, include_str!("retain.c"));
    }
}

#[test]
fn rejected_loops_keep_effects_subranges_results_and_failure_order() {
    let mut program = String::new();
    for (name, from, to) in [
        ("seed", "n=0", "n=1"),
        ("subrange", "0..", "2.."),
        ("before", "for i", "a[0]=9; for i"),
        ("after", "return n;", "a[n]=99; return n+1;"),
    ] {
        program.push_str(&SOURCE.replace("sift", name).replace(from, to));
    }
    program.push_str(
        &SOURCE
            .replace("sift", "bounds")
            .replace("->usize", "->(usize,error)")
            .replace("0..a.len()", "0..a.len()+1")
            .replace("return n;", "return (n,0);"),
    );
    let module = build(&program).unwrap();
    let image = arm64::compile(&module, &options()).unwrap();
    for g in &module.graphs {
        assert_eq!(instructions(&image, g.symbol()), (0, 0));
    }
    support::run(
        &image,
        r#"
#include <string.h>
typedef W Filter(uint8_t *, W);
extern Filter seed, subrange, before, after;
typedef struct {W value, error;} Reply;
extern Reply bounds(uint8_t *, W);
static int check(Filter *f, W n, uint8_t *expected) {
    uint8_t p[] = {0,7,0,13,0};
    return f(p,5) == n && !memcmp(p,expected,5);
}
int main(void) {
    if (!check(seed,3,(uint8_t[]){0,7,13,13,0})) return 1;
    if (!check(subrange,1,(uint8_t[]){13,7,0,13,0})) return 2;
    if (!check(before,3,(uint8_t[]){9,7,13,13,0})) return 3;
    if (!check(after,3,(uint8_t[]){7,13,99,13,0})) return 4;
    uint8_t p[] = {0,7,0,13,0};
    Reply r = bounds(p,5);
    if (r.error != 34 || r.value || memcmp(p,(uint8_t[]){7,13,0,13,0},5)) return 5;
    signal(SIGTRAP,trapped);
    seed(p,1);
    return 6;
}
"#,
    );
}

#[test]
fn switching_the_accepted_domain_or_conversion_invalidates_the_byte_plan() {
    let opts = options();
    let mut cache = arm64::Cache::default();
    for (condition, value, packed) in [
        ("b >= 160", "b - 160", true),
        ("b >= 160", "b - 159", true),
        ("b >= 159", "b - 160", false),
        ("b >= 160", "b - 160", true),
        ("b <= 254", "b + 1", true),
        ("b <= 255", "b + 1", false),
        ("b <= 255", "b * b % 256", false),
        ("b % 3 == 0", "b ^ 27", false),
        ("b >= 160", "b - 160", true),
    ] {
        let source = SOURCE
            .replace("b!=0", condition)
            .replace("a[n]=b;", &format!("a[n]={value};"));
        let module = build(&source).unwrap();
        let image = arm64::compile(&module, &opts).unwrap();
        assert_eq!(instructions(&image, "sift").0 != 0, packed, "{source}");
        let built = cache.emit(&module, &opts).unwrap();
        assert_eq!(built.reused, 0);
        assert_eq!(built.object, arm64::emit(&module, &opts).unwrap());
        assert_eq!(cache.emit(&module, &opts).unwrap().reused, 1);
        let ordinary = arm64::compile_without_search(&module, &opts).unwrap();
        assert_eq!(instructions(&ordinary, "sift"), (0, 0));
    }
}

#[test]
fn packed_selection_evaluates_the_written_value_only_on_the_retained_domain() {
    use std::fmt::Write;
    let cases = [
        ("untag", "b >= 160", "b - 160"),
        ("decimal", "b <= 9", "b + 48"),
        ("reflect", "b <= 201", "201 - b"),
        ("scale", "b < 86", "b * 3"),
        ("paint", "b != 32", "b | 32"),
        ("invert", "b > 1", "b ^ 195"),
        ("field", "b < 249", "b & 51"),
        ("emit", "b >= 100", "173"),
        ("adjust", "b <= 42", "b * 5 + 12"),
        ("fold", "b != 0", "(b & 83) ^ 6"),
        ("guarded", "b == 0 || 100 / b > 1", "2 * b"),
        ("dense", "b < 256", "(b + 19) & 255"),
    ];
    let mut source = String::new();
    let mut driver = String::from(
        "#include <assert.h>\n#include <string.h>\n#include <sys/mman.h>\n#include <unistd.h>\n",
    );
    for (name, condition, value) in cases {
        source.push_str(
            &SOURCE
                .replace("sift", name)
                .replace("b!=0", condition)
                .replace("a[n]=b;", &format!("a[n]={value};")),
        );
        writeln!(driver, "extern W {name}(uint8_t *, W);").unwrap();
    }
    driver.push_str("static W (*const ops[])(uint8_t *, W) = {");
    for (name, _, _) in cases {
        write!(driver, "{name},").unwrap();
    }
    driver.push_str("};\nstatic int reference(W op, W b) { switch (op) {\n");
    for (i, (_, test, value)) in cases.iter().enumerate() {
        writeln!(driver, "case {i}: if ({test}) return {value}; break;").unwrap();
    }
    driver.push_str(
        r#"}
    return -1;
}

int main(void) {
    W page = sysconf(_SC_PAGESIZE);
    void *base;
    assert(page >= 4096 && !posix_memalign(&base, page, page * 3));
    uint8_t *buf = (uint8_t *)base + page;
    assert(!mprotect(base, page, PROT_NONE));
    assert(!mprotect(buf + page, page, PROT_NONE));
    uint8_t expected[1024];
    for (W op = 0; op < sizeof ops / sizeof *ops; ++op) {
        assert(ops[op](NULL, 0) == 0);
        for (W k = 0; k < 256; ++k) {
            W n = 129 + k;
            memset(buf, k, n);
            int b = reference(op, k);
            assert(ops[op](buf, n) == (b < 0 ? 0 : n));
            for (W j = 0; j < n; ++j) assert(buf[j] == (b < 0 ? (int)k : b));
        }
        for (W n = 1; n <= sizeof expected; ++n) {
            for (W edge = 0; edge < 2; ++edge) {
                uint8_t *p = edge ? buf + page - n : buf;
                for (W i = 0; i < n; ++i) p[i] = (uint8_t)(i * 79 + n * 53);
                memcpy(expected, p, n);
                W count = 0;
                for (W i = 0; i < n; ++i) {
                    int value = reference(op, p[i]);
                    if (value >= 0) expected[count++] = (uint8_t)value;
                }
                assert(ops[op](p, n) == count);
                assert(!memcmp(p, expected, n));
            }
        }
    }
    assert(!mprotect(base, page * 3, PROT_READ | PROT_WRITE));
    free(base);
    return 0;
}
"#,
    );
    let module = build(&source).unwrap();
    let candidate = arm64::compile(&module, &options()).unwrap();
    let control = arm64::compile_without_search(&module, &options()).unwrap();
    for (name, _, _) in cases {
        assert_eq!(instructions(&candidate, name), (2, 8), "{name}");
        assert_eq!(instructions(&control, name), (0, 0), "{name}");
    }
    support::run(&candidate, &driver);
    support::run(&control, &driver);
}
