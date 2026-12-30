pub mod support;

use pel_compiler::{arm64, build, object::Object};
use std::fmt::Write;

fn options() -> arm64::Options<'static> {
    arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    }
}

fn wide(image: &Object, name: &str) -> bool {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .any(|chunk| {
            let word = u32::from_le_bytes(*chunk);
            word & 0xffc00000 == 0x3dc00000
        })
}

#[test]
fn first_active_element_is_preserved_for_each_numeric_lane_and_predicate() {
    let mut source = String::new();
    let mut header = String::new();
    let mut driver = String::from("int main(void) {\n");
    let mut names = Vec::new();
    for (bits, elem) in [(8, "u8"), (16, "u16"), (32, "u32"), (64, "usize")] {
        let ct = format!("uint{bits}_t");
        for (k, op) in ["==", "!=", "<", "<=", ">", ">="].into_iter().enumerate() {
            let name = format!("hit_{bits}_{k}");
            let test = match k % 3 {
                0 => format!("a[i] {op} x"),
                1 => format!("a[i] {op} b[i]"),
                _ => format!("x {op} a[i]"),
            };
            let condition = if k >= 3 {
                format!("if {test} {{ continue; }} return i;")
            } else {
                format!("if {test} {{ return i; }}")
            };
            writeln!(
                source,
                "pub fn {name}(a:&[{elem}], b:&[{elem}], start:usize, x:usize) -> usize {{
                for i in start..a.len() {{ {condition} }}
                return a.len();
            }}"
            )
            .unwrap();
            writeln!(header, "W {name}(const {ct}*,W,const {ct}*,W,W,W);").unwrap();
            writeln!(
                driver,
                "{{
                {ct} a[144], b[144];
                for (W p=0;p<=137;p++) {{
                    W x=127;
                    for(W i=0;i<144;i++) {{
                        a[i]=i==p || i==p+3 ? {} : {};
                        b[i]={};
                    }}
                    for(W j=0;j<5;j++) {{
                        W n=(W[]){{137,64,63,16,0}}[j];
                        for(W start=0;start<5;start++) {{
                            W expected=n;
                            for(W i=start;i<n;i++) if({}) {{expected=i;break;}}
                            if({name}(a,n,b,n,start,x)!=expected) return {};
                        }}
                    }}
                }}
            }}",
                [127, 127, 128, 128, 127, 128][k],
                [0, 0, 0, 0, 254, 0][k],
                [0, 0, 0, 0, 127, 0][k],
                if k >= 3 { format!("!({test})") } else { test },
                names.len() + 1
            )
            .unwrap();
            names.push(name);
        }
    }
    driver.push_str("return 0;}\n");
    let m = build(&source).unwrap();
    let fast = arm64::compile(&m, &options()).unwrap();
    let ordinary = arm64::compile_without_search(&m, &options()).unwrap();
    for name in &names {
        assert!(wide(&fast, name), "{name}");
        assert!(!wide(&ordinary, name), "{name}");
    }
    for obj in [fast, ordinary] {
        support::run(&obj, &format!("{header}{driver}"));
    }
}

#[test]
fn preserve_partial_effects_and_the_first_error_on_the_original_path() {
    let source = r#"
        pub fn shifted(a:&[u8], log:&mut [usize], n:usize, off:usize, target:usize)->(usize,error) {
            let mut count=0;
            let mut threshold=target;
            for i in 0..n {
                if a[off+i] != threshold { continue; }
                log[count]=i;
                count=count+1;
                threshold=0;
            }
            return (count,0);
        }
        pub fn checked(a:&[u8], n:usize, pos:usize)->(usize,error) {
            for i in 0..n {
                let other=a[pos];
                if a[i]==0 {return (i,0);}
            }
            return (n,0);
        }
        pub fn far(a:&[u8], n:usize)->(usize,error) {
            for i in 0..n { if a[18446744073709551615+i]==7 {return (i,0);} }
            return (n,0);
        }
        pub fn tiny(a:&[u8], n:usize)->usize requires n<=7, n<=a.len() {
            for i in 0..n { if a[i]==7 {return i;} }
            return n;
        }
    "#;
    let m = build(source).unwrap();
    let obj = arm64::compile(&m, &options()).unwrap();
    assert!(wide(&obj, "shifted"));
    for name in ["checked", "far", "tiny"] {
        assert!(!wide(&obj, name), "{name}");
    }
    support::run(
        &obj,
        r#"
typedef struct { W value,error; } Result;
Result shifted(const uint8_t*,W,W*,W,W,W,W);
Result checked(const uint8_t*,W,W,W);
Result far(const uint8_t*,W,W);
int main(void) {
    uint8_t buf[144]={0};
    W log[4]={0};
    buf[100]=7;
    Result r=shifted(buf,144,log,4,103,1,7);
    if(r.error || r.value!=4 || log[0]!=99 || log[1]!=100 || log[3]!=102) return 1;
    log[0]=log[1]=0;
    r=shifted(buf,104,log,4,144,1,7);
    if(r.error!=34 || log[0]!=99 || log[3]!=102) return 2;
    r=shifted(buf,144,log,4,144,0,263);
    if(r.error || r.value) return 3;
    if(shifted(buf,144,log,4,144,UINT64_MAX,0).error!=34) return 4;
    if(checked(buf,144,144,144).error!=34) return 5;
    if(checked(NULL,0,0,1).error) return 6;
    if(far(buf,144,144).error!=34) return 7;
    return 0;
}
"#,
    );
}

#[test]
fn reuse_cannot_suppress_a_changed_bounds_check_or_switch_search_modes() {
    let mut cache = arm64::Cache::default();
    for pre in ["requires n<=a.len()", "", "requires n<=a.len(), n<=7", ""] {
        let src = format!(
            "pub fn find(a:&[u8], n:usize)->(usize,error) {pre} {{
            for i in 0..n {{ if a[i]==0 {{ return (i,0); }} }}
            return (n,0);
        }}"
        );
        let m = build(&src).unwrap();
        let opts = options();
        let expected = arm64::emit(&m, &opts).unwrap();
        let ordinary = arm64::compile_without_search(&m, &opts)
            .unwrap()
            .encode(opts.linux)
            .unwrap();
        assert_eq!(cache.emit(&m, &opts).unwrap().object, expected);
        let warm = cache.emit(&m, &opts).unwrap();
        assert_eq!(warm.total, warm.reused);
        assert_eq!(warm.object, expected);
        assert_eq!(
            cache.emit_without_search(&m, &opts).unwrap().object,
            ordinary
        );
        assert_eq!(cache.emit(&m, &opts).unwrap().object, expected);
    }
}

#[test]
fn a_lagging_read_stays_in_its_own_view() {
    let m = build(
        r#"
        pub fn lag(a:&[u16], b:&[u16], low:usize, high:usize, shift:usize)->(usize,error) {
            for i in low..high {
                if a[i-shift]!=b[i] {return (i,0);}
            }
            return (high,0);
        }
    "#,
    )
    .unwrap();
    let obj = arm64::compile(&m, &options()).unwrap();
    assert!(wide(&obj, "lag"));
    for image in [obj, arm64::compile_without_search(&m, &options()).unwrap()] {
        support::run(
            &image,
            r#"
typedef struct { W value,error; } Result;
Result lag(const uint16_t*,W,const uint16_t*,W,W,W,W);
int main(void) {
    uint16_t a[135],b[136];
    for(W i=0;i<135;i++) { a[i]=i; b[i+1]=i; }
    for(W i=1;i<=135;i++){
        b[i]++;
        Result r=lag(a,135,b,136,1,136,1);
        if(r.value!=i || r.error) return 1;
        b[i]--;
    }
    if(lag(a,135,b,136,1,136,1).value!=136) return 2;
    if(lag(a,135,b,136,1,136,2).error!=75) return 3;
    if(lag(a,135,b,136,1,136,UINT64_MAX).error!=75) return 4;
    if(lag(a,134,b,136,1,136,1).error!=34) return 5;
    if(lag(a,135,b,135,1,136,1).error!=34) return 6;
    b[121]=0;
    if(lag(a,134,b,135,1,136,1).value!=121) return 7;
    if(lag(NULL,0,NULL,0,9,3,UINT64_MAX).value!=3) return 8;
    return 0;
}
"#,
        );
    }
}
