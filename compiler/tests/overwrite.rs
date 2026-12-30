mod support;

use pel_compiler::{
    arm64::{self, Options},
    build,
    object::Object,
};

const CASES: &str = r#"
pub fn copy_all(src: &[u8], out: &mut [u8]) -> error with alloc {
    let mut a = allocate[u8](src.len())?;
    for i in 0..src.len() { a[i] = src[i]; }
    for i in 0..a.len() { out[i] = a[i]; }
    return 0;
}

pub fn stamp(n: usize) -> error with alloc {
    let mut a = allocate[u64](n)?;
    for i in 0..a.len() { a[i] = i; }
    resize(a, n + 1)?;
    return 0;
}

pub fn short_input(src: &[u8], n: usize) -> error with alloc {
    let mut a = allocate[u8](n)?;
    for i in 0..n { a[i] = src[i]; }
    return 0;
}

pub fn narrow(src: &[usize]) -> error with alloc {
    let mut a = allocate[u8](src.len())?;
    for i in 0..src.len() { a[i] = src[i]; }
    return 0;
}

pub fn stop(n: usize, k: usize) -> error with alloc {
    let mut a = allocate[u8](n)?;
    for i in 0..n {
        if i == k { fail 29; }
        a[i] = 3;
    }
    return 0;
}

struct Row { a: u8, b: usize }
pub fn padded(n: usize) -> error with alloc {
    let mut a = allocate[Row](n)?;
    for i in 0..n { a[i].b = i; }
    return 0;
}

pub fn receive(n: usize) -> (usize, error) with io {
    let mut a = allocate[u8](n)?;
    return (read(0, a)?, 0);
}
"#;

fn options() -> Options<'static> {
    Options {
        hooks: true,
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    }
}

fn clears_elided(image: &Object, name: &str) -> bool {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    let body = f.offset..f.offset + f.size;
    image
        .relocations
        .iter()
        .any(|r| body.contains(&r.offset) && r.name == "pel.allocate.overwrite")
}

#[test]
fn allocation_observers_see_the_complete_state_even_on_failure() {
    let module = build(CASES).unwrap();
    let options = options();
    for search in [false, true] {
        let image = if search {
            arm64::compile(&module, &options)
        } else {
            arm64::compile_without_search(&module, &options)
        }
        .unwrap();
        for name in [
            "copy_all",
            "stamp",
            "short_input",
            "narrow",
            "stop",
            "padded",
            "receive",
        ] {
            let eligible = matches!(name, "copy_all" | "stamp");
            assert_eq!(clears_elided(&image, name), search && eligible, "{name}");
        }
        support::function(&image, "pel.allocate", false, &["pel_realloc", "memset"]);
        if search {
            support::function(&image, "pel.allocate.overwrite", false, &["pel_realloc"]);
            assert!(!image
                .functions
                .iter()
                .any(|f| f.name == "pel.allocate.overwrite" && f.public));
        }
        support::run(&image, concat!(
            "#define pel_free host_free\n#define pel_realloc host_realloc\n#define pel_read host_read\n",
            include_str!("host.h"),
            include_str!("overwrite.c")
        ));
    }
}

#[test]
fn only_total_infallible_unobserved_overwrites_qualify() {
    for (eligible, body) in [
        (true, "for i in 0..n { a[i] = 7; }"),
        (true, "for i in 0..a.len() { a[i] = i.wrapping_mul(k); }"),
        (false, "for i in 1..n { a[i] = 7; }"),
        (false, "for i in 0..k { a[i] = 7; }"),
        (false, "for i in 0..n { a[0] = 7; }"),
        (false, "for i in 0..n { a[i] = a[i]; }"),
        (false, "for i in 0..n { a[i] = i + k; }"),
        (false, "for i in 0..n { a[i] = k / i; }"),
        (false, "for i in 0..n { if i == k { continue; } a[i] = 7; }"),
        (false, "for i in 0..n { if i == k { break; } a[i] = 7; }"),
        (false, "for i in 0..n { a[i] = helper(i); }"),
        (false, "let mut v = a[..]; for i in 0..n { v[i] = v[i]; }"),
        (
            false,
            "let t = allocate[u8](3)?; for i in 0..n { a[i] = 7; }",
        ),
    ] {
        let src = format!(
            "fn helper(i:usize)->usize {{return i;}}
             pub fn trial(n:usize,k:usize)->error with alloc {{
                let mut a=allocate[usize](n)?;
                {body}
                return 0;
             }}"
        );
        let m = build(&src).unwrap_or_else(|e| panic!("{body}: {e}"));
        let image = arm64::compile(&m, &options()).unwrap();
        assert_eq!(clears_elided(&image, "trial"), eligible, "{body}");
    }
}

#[test]
fn zeroed_storage_uses_the_allocator_for_fresh_buffers_only() {
    let source = r#"
        pub fn initial(n: usize) -> error with alloc {
            let mut a = allocate[usize](n)?;
            for i in 0..n {
                if a[i] != 0 { return 1; }
                a[i] = i + 1;
            }
            resize(a, n + 3)?;
            for j in 0..n { if a[j] != j + 1 { return 2; } }
            for j in n..a.len() { if a[j] != 0 { return 3; } }
            return 0;
        }
    "#;
    let m = build(source).unwrap();
    let opts = Options {
        hooks: false,
        ..options()
    };
    let zero = arm64::compile(&m, &opts).unwrap();
    let ordinary = arm64::compile_without_search(&m, &opts).unwrap();
    support::function(&zero, "pel.allocate", false, &["calloc"]);
    support::function(&ordinary, "pel.allocate", false, &["realloc", "memset"]);
    for obj in [zero, ordinary] {
        support::function(
            &obj,
            "pel.resize",
            false,
            &["realloc", "memset", "pel.release"],
        );
        support::run(
            &obj,
            r#"
W initial(W);
int main(void) {
    for(W i=0;i<=160;i++) if(initial(i)) return 1;
    if(initial(65537)) return 2;
    return initial(UINT64_MAX)==75 ? 0 : 3;
}
"#,
        );
    }
}
