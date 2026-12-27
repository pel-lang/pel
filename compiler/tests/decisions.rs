pub mod support;

use pel_compiler::{arm64, build};

#[test]
fn branches_keep_observable_writes_and_the_values_at_each_join() {
    let source = r#"
        fn record(log:&mut [u8], i:usize, accept:bool) -> bool {
            log[i] = log[i] + 1;
            return accept;
        }
        fn choose(x:usize,y:usize) -> usize {
            if x<y {return 0;}
            if y<x {return 2;}
            return 1;
        }
        pub fn run(bytes:&[u8], log:&mut [u8], p:usize) -> usize {
            let mut sum = 0;
            let mut last = p;
            for i in 0..bytes.len() {
                let x = bytes[i];
                let low = x < last;
                let ok = low || (last < x && record(log,i,x < p));
                if ok && (low || record(log,i,x != last)) {
                    sum = sum + choose(x,last);
                } else {
                    if !ok && last == x {
                        sum = sum + 5;
                    } else {
                        sum = sum + 9;
                    }
                }
                if low { last = p; } else { last = x; }
            }
            return sum;
        }
        pub fn skip(a:usize,b:usize,x:&[u8]) -> (usize,error) {
            if a == b || (b < a && x[0] == 42) { return (1,0); }
            return (0,0);
        }
    "#;
    let module = build(source).unwrap();
    for ranges in [false, true] {
        let obj = arm64::compile(
            &module,
            &arm64::Options {
                linux: cfg!(target_os = "linux"),
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        support::run(
            &obj,
            r#"
#include <string.h>
typedef struct { W value,error; } Result;
W run(const uint8_t*,W,uint8_t*,W,W);
Result skip(W,W,const uint8_t*,W);
int main(void) {
    uint8_t input[7], log[7], wanted[7];
    W levels[]={0,1,2,127,255,UINT64_MAX};
    for (W code=0;code<16384;code++) {
        for(W i=0;i<7;i++) input[i]=(code>>(2*i))&3;
        for(W j=0;j<6;j++) {
            W p=levels[j], last=p, sum=0;
            memset(log,0,sizeof log);
            for (W i=0;i<7;i++) {
                W x=input[i];
                wanted[i]=(last<x)+(last<x && x<p);
                sum+=x<last ? 0 : (x==last ? 5 : (x<p ? 2 : 9));
                last=x<last ? p : x;
            }
            if(run(input,7,log,7,p)!=sum || memcmp(log,wanted,7)) return 1;
        }
    }
    for(W i=0;i<6;i++) for(W j=0;j<6;j++) {
        Result r=skip(levels[i],levels[j],NULL,0);
        if(i>j ? r.error!=34 : (r.error!=0 || r.value!=(i==j))) return 2;
    }
    return 0;
}
"#,
        );
    }
}

#[test]
fn select_register_values_and_leave_guarded_reads_on_their_path() {
    let source = r#"
        pub fn min_word(x:usize,y:usize) -> usize {
            if x<y { return x; }
            return y;
        }
        pub fn max_word(x:usize,y:usize) -> usize {
            let mut best=x;
            if y>x { best=y; }
            return best;
        }
        pub fn distance(x:usize,y:usize) -> usize {
            if x>y { return x-y; }
            return y-x;
        }
        pub fn remaining(x:usize,y:usize) -> usize {
            if y>x { return 0; }
            return x-y;
        }
        pub fn step(x:usize,y:usize) -> usize {
            if x<y { return x+1; }
            return y;
        }
        pub fn offset(x:usize,y:usize) -> usize {
            let mut n=x;
            if n>=y { n=n-y; }
            return n.wrapping_add(1);
        }
        pub fn change(x:usize,y:usize,limit:usize) -> usize {
            if x < limit { return x.wrapping_sub(y); }
            return y.wrapping_sub(x);
        }
        pub fn first(data:&[u8], otherwise:usize) -> usize {
            if data.len()==0 { return otherwise; }
            return data[0];
        }
    "#;
    let module = build(source).unwrap();
    for ranges in [true, false] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        if ranges {
            for name in ["min_word", "max_word", "distance", "remaining"] {
                support::function(&image, name, false, &[]);
                let f = image.functions.iter().find(|f| f.name == name).unwrap();
                assert_eq!(f.size, 12, "{name}");
            }
        }
        support::run(
            &image,
            r#"
W min_word(W,W), max_word(W,W), distance(W,W), remaining(W,W), step(W,W), offset(W,W);
W change(W,W,W), first(const uint8_t*,W,W);
static int test(W a,W b,W limit) {
    if (min_word(a,b)!=(a<b?a:b) || max_word(a,b)!=(a>b?a:b)) return 1;
    if (distance(a,b)!=(a>b?a-b:b-a)) return 2;
    if (remaining(a,b)!=(b>a?0:a-b)) return 3;
    if (step(a,b)!=(a<b?a+1:b)) return 4;
    if (offset(a,b)!=(a>=b?a-b:a)+1) return 5;
    if (change(a,b,limit)!=(a<limit?a-b:b-a)) return 6;
    return 0;
}
int main(void) {
    W edges[]={0,1,2,255,4095,4096,UINT32_MAX,INT64_MAX,UINT64_C(1)<<63,UINT64_MAX-1,UINT64_MAX};
    W count=sizeof edges / sizeof *edges;
    uint8_t data[]={255};
    for (W i=0;i<count;i++) {
        if (first(NULL,0,edges[i])!=edges[i] || first(data,1,edges[i])!=255) return 7;
        for (W j=0;j<count;j++) for (W k=0;k<count;k++) {
            int err=test(edges[i],edges[j],edges[k]);
            if (err) return err;
        }
    }
    W x=407;
    for (W i=0;i<100000;i++) {
        W y=x*UINT64_C(6364136223846793005)+1;
        int err=test(x,y,x^y);
        if (err) return err;
        x=y;
    }
    return 0;
}
"#,
        );
    }
}
