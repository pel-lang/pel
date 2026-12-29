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
