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
