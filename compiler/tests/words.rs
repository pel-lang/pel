mod support;

use pel_compiler::{arm64, build, contracts, implement};

#[test]
fn word_methods_match_full_width_arithmetic() {
    let module = build(
        r#"
        const MAX: usize = 0.wrapping_sub(1);
        const ONE: usize = MAX.add_high(17);
        const TWO: usize = ONE.wrapping_mul(2);
        const THREE: usize = TWO.wrapping_add(MAX.mul_high(2));
        pub fn words(x:usize,y:usize,out:&mut [usize]) -> error {
            out[0]=x.wrapping_add(y);
            out[1]=x.wrapping_sub(y);
            out[2]=x.wrapping_mul(y);
            out[3]=x.add_high(y);
            out[4]=x.mul_high(y);
            out[5]=x.wrapping_mul(y).wrapping_add(THREE);
            return 0;
        }
        pub fn checked(x:usize,y:usize) -> (usize,error) {
            return (x+y,0);
        }
    "#,
    )
    .unwrap();
    let image = arm64::compile(
        &module,
        &arm64::Options {
            ranges: true,
            ..Default::default()
        },
    )
    .unwrap();
    support::function(&image, "words", false, &[]);
    support::run(
        &image,
        r#"
typedef struct { W value, error; } Result;
W words(W,W,W*,W);
Result checked(W,W);
static int test(W x,W y) {
    W out[6]={0};
    if (words(x,y,out,6)!=0) return 1;
    __uint128_t sum=(__uint128_t)x+y, product=(__uint128_t)x*y;
    if (out[0]!=x+y || out[1]!=x-y || out[2]!=x*y) return 2;
    if (out[3]!=(W)(sum>>64) || out[4]!=(W)(product>>64)) return 3;
    if (out[5]!=x*y+3) return 4;
    Result r=checked(x,y);
    if (sum>UINT64_MAX ? r.error!=75 : (r.error || r.value!=x+y)) return 5;
    return 0;
}
int main(void) {
    W limits[]={0,1,2,255,256,UINT32_MAX,INT64_MAX,UINT64_C(1)<<63,UINT64_MAX-1,UINT64_MAX};
    for (W i=0;i<10;++i)
        for (W j=0;j<10;++j)
            if (test(limits[i],limits[j])) return 1;
    W x=31;
    for (W i=0;i<100000;++i) {
        W y=x*UINT64_C(6364136223846793005)+1;
        int err=test(x,y);
        if (err) return err;
        x=y;
    }
    return 0;
}
"#,
    );
}

#[test]
fn word_methods_round_trip_through_the_contract() {
    for method in [
        "wrapping_add",
        "wrapping_sub",
        "wrapping_mul",
        "add_high",
        "mul_high",
    ] {
        let expr = format!("(x ^ 5).{method}(y.wrapping_add(x))");
        let page = format!("fn f(x:usize,y:usize)->usize stack 0 ensures result=={expr};");
        let body = format!("impl f {{ return {expr}; }}");
        let module = implement(&body, &[], &[&page], false).unwrap();
        let root = &module.graphs[module.find("f").unwrap()];
        let rendered = contracts::page(root, 0).unwrap();
        assert!(rendered.contains(&expr), "{rendered}");
        let again = implement(&body, &[], &[&rendered], false).unwrap();
        assert_eq!(
            contracts::page(&again.graphs[again.find("f").unwrap()], 0).unwrap(),
            rendered
        );
    }
    for expr in [
        "x.wrapping_add(true)",
        "x.add_high()",
        "x.mul_high(1, 2)",
        "true.wrapping_sub(x)",
        "x.wrapping_addd(x)",
    ] {
        assert!(
            build(&format!("pub fn f(x:usize)->usize {{return {expr};}}")).is_err(),
            "{expr}"
        );
    }
}

#[test]
fn high_products_require_a_nonempty_interval() {
    let check = |contract: &str, index: &str, removes: bool| {
        let source = format!(
            "pub fn sample(table:&[u8],x:usize)->usize {contract} {{return table[{index}];}}"
        );
        let m = build(&source).unwrap();
        let g = &m.graphs[m.find("sample").unwrap()];
        let plan = pel_compiler::range::plan(g);
        assert_eq!(plan.decisions.len(), 1, "{}", plan.report(g));
        assert_eq!(
            plan.decisions[0].justified(),
            removes,
            "{source}\n{}",
            plan.report(g)
        );
    };
    let positive = "requires table.len()>0";
    check(positive, "x.mul_high(table.len())", true);
    check(positive, "table.len().mul_high(x)", true);
    check("", "x.mul_high(table.len())", false);
    check("ensures table.len()>0", "x.mul_high(table.len())", false);
    check(positive, "x.wrapping_mul(table.len())", false);
    check(positive, "x.add_high(table.len())", false);
    check("requires table.len()>=2", "x.add_high(table.len())", true);
    check(positive, "x.mul_high(table.len()).wrapping_add(1)", false);
}

#[test]
fn shifted_arithmetic_immediates_preserve_full_word_values_and_flags() {
    use std::fmt::Write;
    let cases = [
        (4095u64, true),
        (4096, true),
        (4097, false),
        (65536, true),
        (0xffefff, false),
        (0xfff000, true),
        (0xfff001, false),
        (0x1000000, false),
        (0x1_0000_1000, false),
        (u64::MAX, false),
    ];
    let mut source = String::new();
    let mut driver = String::from(
        r#"
typedef W (*Unary)(W);
static int test(W n, Unary add, Unary sub, Unary less, Unary left) {
    W values[]={0,1,n-1,n,n+1,UINT32_MAX,INT64_MAX,UINT64_C(1)<<63,UINT64_MAX-n,0-n,UINT64_MAX};
    for (W i=0;i<sizeof(values)/sizeof(W);i++) {
        W x=values[i];
        if (add(x)!=x+n || sub(x)!=x-n || less(x)!=(x<n) || left(x)!=(x<n ? 0 : x-n)) return 1;
    }
    return 0;
}
int main(void) {
"#,
    );
    for (n, _) in cases {
        writeln!(
            source,
            r#"
            pub fn add{n}(x:usize)->usize {{ return x.wrapping_add({n}); }}
            pub fn sub{n}(x:usize)->usize {{ return x.wrapping_sub({n}); }}
            pub fn less{n}(x:usize)->usize {{ if x<{n} {{ return 1; }} return 0; }}
            pub fn left{n}(x:usize)->usize {{ if x<{n} {{ return 0; }} return x-{n}; }}
        "#
        )
        .unwrap();
        writeln!(
            driver,
            r#"
            W add{n}(W), sub{n}(W), less{n}(W), left{n}(W);
            if (test(UINT64_C({n}),add{n},sub{n},less{n},left{n})) return 1;
        "#
        )
        .unwrap();
    }
    driver.push_str("return 0; }");
    let image = arm64::compile(
        &build(&source).unwrap(),
        &arm64::Options {
            ranges: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (n, fits) in cases {
        for (name, op) in [
            ("add", 0x91000000),
            ("sub", 0xd1000000),
            ("less", 0xf1000000),
            ("left", 0xf1000000),
        ] {
            let symbol = format!("{name}{n}");
            let f = image.functions.iter().find(|f| f.name == symbol).unwrap();
            let first = u32::from_le_bytes(image.text[f.offset..f.offset + 4].try_into().unwrap());
            let immediate = (first & 0xff800000 == op).then(|| {
                let field = (first >> 10) & 4095;
                u64::from(field) << (12 * ((first >> 22) & 1))
            });
            assert_eq!(immediate, fits.then_some(n), "{symbol}");
            if fits && op == 0xf1000000 {
                assert_eq!(first & 31 == 31, name == "less", "{symbol}");
            }
        }
    }
    support::run(&image, &driver);
}

#[test]
fn zero_counts_use_all_64_bits_in_code_constants_and_contracts() {
    let source = r#"
        const LOW:usize = MASK.trailing_zeros();
        const MASK:u64 = 0x8000000000000000;
        const BYTE:u8 = 1;
        const TOTAL:usize = LOW + BYTE.leading_zeros() + 0.leading_zeros() + 0.trailing_zeros();
        fn position[T](x:T) -> usize { return x.trailing_zeros(); }
        pub fn total() -> usize { return TOTAL; }
        pub fn lead(x:u64) -> usize { return x.leading_zeros(); }
        pub fn trail(x:usize) -> u64 { return x.trailing_zeros(); }
        pub fn chained(x:usize) -> usize { return x.trailing_zeros().leading_zeros(); }
        pub fn first(bytes:&[u8]) -> usize requires bytes.len()>0 {
            return bytes[0].leading_zeros();
        }
        pub fn byte_trail(x:u8) -> usize { return position(x); }
        pub fn half_lead(x:u16) -> usize { return x.leading_zeros(); }
        pub fn short_trail(x:u32) -> usize { return x.trailing_zeros(); }
        pub fn promised(x:usize) -> usize ensures result == 0 { return x.trailing_zeros(); }
        pub fn next(x:usize) -> (usize,error) { return ((x+1).trailing_zeros(),0); }
        pub fn pair(a:usize,b:usize) -> usize
            requires (a ^ b).trailing_zeros() <= 64
            ensures result == (a ^ b).leading_zeros().wrapping_add(a.trailing_zeros())
        {
            return (a ^ b).leading_zeros().wrapping_add(a.trailing_zeros());
        }
    "#;
    let module = build(source).unwrap();
    let exact = |name| contracts::program_page(&module, module.find(name).unwrap(), 0).unwrap();
    for (name, term) in [
        ("lead", "result == x.leading_zeros()"),
        ("trail", "result == x.trailing_zeros()"),
        ("chained", "result == x.trailing_zeros().leading_zeros()"),
        ("first", "result == bytes[0].leading_zeros()"),
        ("promised", "result == x.trailing_zeros()"),
        ("next", "result.0 == (x + 1).trailing_zeros()"),
    ] {
        let page = exact(name);
        assert!(page.contains(term), "{page}");
    }
    let page = contracts::page(&module.graphs[module.find("pair").unwrap()], 0).unwrap();
    let expr = "(a ^ b).leading_zeros().wrapping_add(a.trailing_zeros())";
    assert!(
        page.contains("requires (a ^ b).trailing_zeros() <= 64"),
        "{page}"
    );
    assert!(page.contains(expr), "{page}");
    let body = format!("impl pair {{ return {expr}; }}");
    let again = implement(&body, &[], &[&page], false).unwrap();
    assert_eq!(
        contracts::page(&again.graphs[again.find("pair").unwrap()], 0).unwrap(),
        page
    );
    for name in ["leading_zeros", "trailing_zeros"] {
        for source in [
            format!("pub fn f(x:bool)->usize {{return x.{name}();}}"),
            format!("pub fn f(x:&[u8])->usize {{return x.{name}();}}"),
            format!("pub fn f(x:usize)->usize {{return x.{name}(1);}}"),
            format!("pub fn f(x:usize)->bool {{return x.{name}();}}"),
            format!("pub fn f(x:bool)->usize requires x.{name}()==0 {{return 0;}}"),
            format!("pub fn f()->bool ensures result.{name}()==0 {{return true;}}"),
            format!("const BAD:usize=true.{name}();"),
        ] {
            assert!(build(&source).is_err(), "{source}");
        }
    }
    let options = arm64::Options {
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for image in [
        arm64::compile(&module, &options).unwrap(),
        arm64::compile_without_search(&module, &options).unwrap(),
    ] {
        for name in ["lead", "trail", "chained"] {
            support::function(&image, name, false, &[]);
        }
        support::run(
            &image,
            r#"
typedef struct { W value, code; } Pair;
W total(void), lead(W), trail(W), chained(W), first(const uint8_t*, W);
W byte_trail(uint8_t), half_lead(uint16_t), short_trail(uint32_t), promised(W), pair(W, W);
Pair next(W);
static W high(W x) {
    W n = 0;
    for (W bit = UINT64_C(1) << 63; bit && !(bit & x); bit >>= 1) ++n;
    return n;
}
static W low(W x) {
    W n = 0;
    for (W bit = 1; bit && !(bit & x); bit <<= 1) ++n;
    return n;
}
static int check(W x) {
    W y = 0xBB23AC944E202020ULL;
    if (lead(x) != high(x) || trail(x) != low(x) || chained(x) != high(low(x))) return 1;
    if (promised(x) != low(x) || pair(x, y) != high(x ^ y) + low(x)) return 2;
    if (half_lead(x) != high((uint16_t)x) || short_trail(x) != low((uint32_t)x)) return 3;
    Pair p = next(x);
    return x == UINT64_MAX ? p.value != 0 || p.code != 75 : p.value != low(x + 1) || p.code != 0;
}
int main(void) {
    if (total() != 254 || check(0) || check(UINT64_MAX)) return 1;
    for (W i = 0; i < 256; i++) {
        uint8_t b = i;
        if (first(&b, 1) != high(i) || byte_trail(b) != low(i)) return 2;
    }
    for (W bit = 1; bit; bit <<= 1) if (check(bit) || check(~bit)) return 3;
    W x = 37;
    for (W i = 0; i < 20000; ++i) {
        x = x * UINT64_C(6364136223846793005) + 1;
        if (check(x)) return 4;
    }
    return 0;
}
"#,
        );
    }
}
