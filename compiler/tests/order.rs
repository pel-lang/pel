mod support;

use pel_compiler::{arm64, build, ir::Op, range};

#[test]
fn loop_bounds_and_index_checks_survive_joins() {
    let module = build(
        r#"
        pub fn copy_prefix(src:&[u8], dst:&mut [u8], change:usize, next:usize) -> (usize,error) {
            let mut end=src.len();
            if dst.len()<end { end=dst.len(); }
            let mut i=0;
            while i<end {
                let byte=src[i];
                dst[i]=byte;
                i=i+1;
                if i==change {
                    end=next;
                    if end>src.len() { end=src.len(); }
                }
            }
            return (i,0);
        }

        pub fn record(src:&[u8], dst:&mut [u8], index:usize, fallback:usize) -> (usize,error) {
            let mut pos=index;
            if pos>=src.len() {
                pos=fallback;
                if pos>src.len() { return (0,0); }
            }
            dst[0]=0x5a;
            let byte=src[pos];
            dst[1]=byte;
            return (byte,0);
        }
    "#,
    )
    .unwrap();
    let g = &module.graphs[module.find("copy_prefix").unwrap()];
    let removed = range::plan(g).removable();
    let mut accesses = [0, 0];
    for step in g.blocks.iter().flat_map(|b| &b.steps) {
        if let Op::Locate(_, _, access) = step.op {
            accesses[usize::from(access.write)] += 1;
            assert_eq!(removed.contains(&step.error.unwrap()), !access.write);
        }
    }
    assert_eq!(accesses, [1, 1]);

    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        support::function(&image, "copy_prefix", false, &[]);
        support::function(&image, "record", false, &[]);
        support::run(
            &image,
            r#"
#include <stdio.h>
#include <string.h>
typedef struct { W value, error; } Result;
Result copy_prefix(const uint8_t *, W, uint8_t *, W, W, W);
Result record(const uint8_t *, W, uint8_t *, W, W, W);

static int check(W n, W m, W x, W y) {
    static const uint8_t src[] = {0,255,36,99,128,17,8,40,164};
    uint8_t dst[10], want[10];
    memset(dst, 0xdb, sizeof dst);
    memcpy(want, dst, sizeof dst);
    W first = n<m ? n : m;
    W stop = first;
    if (x && x<=first) {
        stop = y<n ? y : n;
        if (stop<x) stop=x;
    }
    memcpy(want+1, src, stop<m ? stop : m);
    Result r = copy_prefix(src,n,dst+1,m,x,y);
    if (r.error!=(stop>m ? 34 : 0) || r.value!=(stop>m ? 0 : stop) ||
        memcmp(dst,want,sizeof dst)) return 1;

    memset(dst, 0xdb, sizeof dst);
    memcpy(want, dst, sizeof dst);
    W pos = x<n ? x : y;
    W error = pos<=n && (pos==n || m<2) ? 34 : 0;
    if (pos<=n && m) want[1]=0x5a;
    if (pos<n && m>=2) want[2]=src[pos];
    r = record(src,n,dst+1,m,x,y);
    if (r.error!=error || r.value!=(pos<n && m>=2 ? src[pos] : 0) ||
        memcmp(dst,want,sizeof dst)) return 2;
    return 0;
}

int main(void) {
    for (int n=0; n<=8; ++n)
        for (int m=0; m<=8; ++m)
            for (int x=-1; x<=9; ++x)
                for (int y=-1; y<=9; ++y) {
                    int failure=check(n,m,(W)x,(W)y);
                    if (failure) {
                        fprintf(stderr,"case %d, n=%d m=%d x=%d y=%d\n",failure,n,m,x,y);
                        return failure;
                    }
                }
    return 0;
}
"#,
        );
    }
}
