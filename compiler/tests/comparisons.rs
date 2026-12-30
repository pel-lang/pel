pub mod support;

use pel_compiler::{arm64, build};

#[test]
fn conditions_share_live_flags_and_preserve_errors_and_effects() {
    let module = build(
        r#"
        pub fn ordering(a:usize,b:usize)->usize
            ensures a<b ==> result==1, a==b ==> result==2, a>b ==> result==0
        {
            let mut code=0;
            if a<b {code=1;}
            if b==a {code=2;}
            return code;
        }
        pub fn distance(a:usize,b:usize)->usize {
            let mut lo=a;
            if b<a {lo=b;}
            let mut hi=a;
            if b>a {hi=b;}
            return hi-lo;
        }
        pub fn difference(a:usize,b:usize)->(usize,error) {return (a-b,0);}
        pub fn rank(a:usize,b:usize,out:&mut [usize])->(usize,error) {
            let mut n=0;
            if a<=b {n=1;}
            out[0]=n;
            if b>a {n=0;}
            return (n,0);
        }
        pub fn marked(a:usize,b:usize)->usize {
            let mut order=0;
            if a<b {order=1;}
            let carry=a.add_high(b);
            if a==b {return carry;}
            return order.wrapping_add(carry);
        }
    "#,
    )
    .unwrap();
    let driver = r#"
typedef struct { W value,error; } Result;
W ordering(W,W), distance(W,W), marked(W,W);
Result difference(W,W), rank(W,W,W*,W);
int main(void) {
    W ns[]={0,1,2,34,75,4096,UINT32_MAX,INT64_MAX,UINT64_C(1)<<63,UINT64_MAX-1,UINT64_MAX};
    for (W i=0;i<11;i++) for (W j=0;j<11;j++) {
        W a=ns[i], b=ns[j];
        if (ordering(a,b)!=(a<b?1:a==b?2:0)) return 1;
        if (distance(a,b)!=(a>=b?a-b:b-a)) return 2;
        Result d=difference(a,b);
        if (d.error!=(a<b?75:0) || d.value!=(a<b?0:a-b)) return 3;
        W out[2]={9,7};
        Result r=rank(a,b,out,1);
        if (r.error || r.value!=(a==b) || out[0]!=(a<=b) || out[1]!=7) return 4;
        if (rank(a,b,out,0).error!=34 || out[0]!=(a<=b)) return 5;
        if (marked(a,b)!=(W)(a<b)+(a>UINT64_MAX-b)) return 6;
    }
    return 0;
}
"#;
    for (ranges, search) in [(false, false), (true, false), (true, true)] {
        let options = arm64::Options {
            ranges,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        let image = if search {
            arm64::compile(&module, &options).unwrap()
        } else {
            arm64::compile_without_search(&module, &options).unwrap()
        };
        for name in ["ordering", "distance", "difference"] {
            let f = image.functions.iter().find(|f| f.name == name).unwrap();
            let flag_writes = image.text[f.offset..f.offset + f.size]
                .as_chunks::<4>()
                .0
                .iter()
                .filter(|w| u32::from_le_bytes(**w) & 0xffe0fc00 == 0xeb000000)
                .count();
            let separate_guard = name == "distance" && !ranges;
            assert_eq!(
                flag_writes,
                1 + usize::from(separate_guard),
                "{name}, ranges={ranges}, search={search}"
            );
            support::function(&image, name, separate_guard, &[]);
        }
        support::run(&image, driver);
    }
}
