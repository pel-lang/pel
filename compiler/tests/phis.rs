pub mod support;

use pel_compiler::{arm64, build, object::Object};

fn code<'a>(image: &'a Object, name: &str) -> &'a [u8] {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    &image.text[f.offset..f.offset + f.size]
}

#[test]
fn equal_inputs_fold_but_swaps_and_nested_counters_stay_live() {
    let module = build(
        r#"
        pub fn redundant(n:usize,x:usize)->usize {
            let mut a=x;
            let mut b=x;
            for i in 0..n {
                let temp=a;
                a=b;
                b=temp;
            }
            return a.wrapping_mul(13).wrapping_add(b);
        }
        pub fn swap(n:usize,x:usize,y:usize)->usize {
            let mut a=x;
            let mut b=y;
            for i in 0..n {
                let temp=a;
                a=b;
                b=temp;
            }
            return a.wrapping_mul(13).wrapping_add(b);
        }
        pub fn nested(rows:usize,cols:usize,x:usize,y:usize)->usize {
            let mut a=x;
            let mut b=y;
            let mut total=0;
            for i in 0..rows {
                let mut left=a;
                let mut right=a;
                for j in 0..cols {
                    let t=left;
                    left=right;
                    right=t;
                    if ((i^j)&1)==0 {
                        let old=a;
                        a=b;
                        b=old;
                    } else {
                        b=b.wrapping_add(j);
                    }
                    total=total.wrapping_mul(31).wrapping_add(left^b);
                }
                total=total.wrapping_add(i^right);
            }
            return total^a.wrapping_mul(13)^b;
        }
    "#,
    )
    .unwrap();
    let options = arm64::Options {
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let plain = arm64::compile_without_search(&module, &options).unwrap();
    let selected = arm64::compile(&module, &options).unwrap();
    for name in ["redundant", "nested"] {
        assert!(code(&selected, name).len() < code(&plain, name).len());
    }
    assert_eq!(code(&plain, "swap"), code(&selected, "swap"));
    for image in [selected, plain] {
        support::run(
            &image,
            r#"
W redundant(W,W), swap(W,W,W), nested(W,W,W,W);
static W expected(W rows,W cols,W a,W b) {
    W total=0;
    for(W i=0;i<rows;i++) {
        W start=a;
        for(W j=0;j<cols;j++) {
            if ((i+j)%2) b+=j;
            else {W temp=a; a=b; b=temp;}
            total=total*31+(start^b);
        }
        total+=i^start;
    }
    return total^(a*13)^b;
}
int main(void) {
    W words[]={0,1,2,3,64,UINT64_C(1)<<63,UINT64_MAX};
    for(W x=0;x<7;x++) for(W y=0;y<7;y++) for(W i=0;i<21;i++) {
        W a=words[x],b=words[y];
        if (redundant(i,a)!=a*14) return 1;
        if (swap(i,a,b)!=(i%2?b*13+a:a*13+b)) return 2;
        for(W j=0;j<13;j++) if(nested(i,j,a,b)!=expected(i,j,a,b)) return 3;
    }
    return 0;
}
"#,
        );
    }
}
