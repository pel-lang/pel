pub mod support;

use pel_compiler::{arm64, build, object::Object};

fn flagged(image: &Object, name: &str, top: u32) -> bool {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|bytes| u32::from_le_bytes(*bytes))
        .any(|word| word >> 24 == top && word & 31 != 31)
}

#[test]
fn checked_paths_preserve_the_first_error_writes_and_cleanup() {
    let m = build(
        r#"
        pub fn adjust(n:usize)->(usize,error) { return (n+4096,0); }
        pub fn edit(out:&mut [usize],a:usize,b:usize,c:usize,scale:usize,divisor:usize)->(usize,error) with alloc {
            let first=allocate[u8](11)?;
            let sum=a+b;
            out[0]=sum;
            let second=allocate[u8](17)?;
            let delta=sum-c;
            out[1]=delta;
            let value=(delta*scale)/divisor;
            if value==1 { return (sum,49); }
            return (value,0);
        }
        "#,
    )
    .unwrap();
    let options = arm64::Options {
        ranges: true,
        hooks: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let selected = arm64::compile(&m, &options).unwrap();
    let plain = arm64::compile_without_search(&m, &options).unwrap();
    for (name, top) in [("edit", 0xab), ("edit", 0xeb), ("adjust", 0xb1)] {
        assert!(flagged(&selected, name, top), "{name} {top:x}");
        assert!(!flagged(&plain, name, top));
    }
    for image in [selected, plain] {
        support::run(
            &image,
            concat!(
                include_str!("host.h"),
                r#"
typedef struct { W value,error; } Reply;
Reply adjust(W), edit(W*, W, W, W, W, W, W);
static Reply expected(W *out,W len,W a,W b,W c,W scale,W divisor,W fault,W *owners) {
    if (fault==1) return (Reply){0,ENOMEM};
    *owners=1;
    if (a>UINT64_MAX-b) return (Reply){0,75};
    W sum=a+b;
    if (!len) return (Reply){0,34};
    out[0]=sum;
    if (fault==2) return (Reply){0,ENOMEM};
    *owners=2;
    if (sum<c) return (Reply){0,75};
    W delta=sum-c;
    if (len<2) return (Reply){0,34};
    out[1]=delta;
    if (scale && delta>UINT64_MAX/scale) return (Reply){0,75};
    if (!divisor) return (Reply){0,33};
    W value=(delta*scale)/divisor;
    return value==1 ? (Reply){sum,49} : (Reply){value,0};
}
int main(void) {
    W values[]={0,1,2,4096,UINT64_MAX-4096,UINT64_MAX-4095,UINT64_MAX-1,UINT64_MAX};
    W n=sizeof values/sizeof *values;
    for (W i=0;i<n;i++) {
        W a=values[i];
        Reply adjusted=adjust(a);
        int overflow=a>UINT64_MAX-4096;
        require(adjusted.error==(overflow?75:0) && adjusted.value==(overflow?0:a+4096));
        for (W j=0;j<n;j++) for (W k=0;k<n;k++) for (W len=0;len<=2;len++)
        for (W fault=0;fault<=2;fault++) for (W mode=0;mode<3;mode++) {
            W b=values[j], c=values[k], scale=mode==1?2:1, divisor=mode==2;
            W got[2]={9,8}, want[2]={9,8}, owners=0;
            Reply e=expected(want,len,a,b,c,scale,divisor,fault,&owners);
            reset(fault);
            Reply r=edit(got,len,a,b,c,scale,divisor);
            require(r.value==e.value && r.error==e.error && memcmp(got,want,sizeof got)==0);
            require(attempts==owners+(e.error==ENOMEM) && releases==owners);
            if (owners) require(release_order[owners-1]==11);
            if (owners==2) require(release_order[0]==17);
            clean();
        }
    }
    return 0;
}
"#
            ),
        );
    }
}

#[test]
fn paired_bounds_preserve_error_order_and_partial_writes() {
    let m = build(
        r#"
        pub fn window(data:&[u8],lo:usize,hi:usize)->(usize,error) {
            return (data[lo..hi].len(),0);
        }
        pub fn unpack(data:&[u8],i:usize)->(usize,error) {
            return (data[i: le u64],0);
        }
        pub fn fixed(data:&[u8])->(usize,error) {
            return (data[8: le u64],0);
        }
        pub fn patch(out:&mut [u8],i:usize,j:usize,x:usize)->(usize,error) with alloc {
            let first=allocate[u8](11)?;
            out[i: le u64]=x;
            let second=allocate[u8](13)?;
            let y=x+1;
            out[j: be u64]=y;
            return (out[i: le u64],0);
        }
        "#,
    )
    .unwrap();
    let options = arm64::Options {
        ranges: true,
        hooks: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let selected = arm64::compile(&m, &options).unwrap();
    let plain = arm64::compile_without_search(&m, &options).unwrap();
    for name in ["window", "unpack", "patch"] {
        assert!(flagged(&selected, name, 0xfa));
        assert!(!flagged(&plain, name, 0xfa));
    }
    assert!(!flagged(&selected, "fixed", 0xfa));
    for image in [selected, plain] {
        support::run(
            &image,
            concat!(
                include_str!("host.h"),
                r#"
typedef struct { W value,error; } Reply;
Reply window(const uint8_t*,W,W,W), unpack(const uint8_t*,W,W), fixed(const uint8_t*,W);
Reply patch(uint8_t*,W,W,W,W);
static Reply get(const uint8_t *p,W n,W i) {
    if (i>n || n-i<8) return (Reply){0,34};
    W x=0;
    for (W k=0;k<8;k++) x|=(W)p[i+k]<<(8*k);
    return (Reply){x,0};
}
static Reply put(uint8_t *p,W n,W i,W j,W x,W fault,W *owners) {
    if (fault==1) return (Reply){0,ENOMEM};
    *owners=1;
    if (i>n || n-i<8) return (Reply){0,34};
    for (W k=0;k<8;k++) p[i+k]=x>>(8*k);
    if (fault==2) return (Reply){0,ENOMEM};
    *owners=2;
    if (x==UINT64_MAX) return (Reply){0,75};
    if (j>n || n-j<8) return (Reply){0,34};
    for (W k=0;k<8;k++) p[j+7-k]=(x+1)>>(8*k);
    return get(p,n,i);
}
static void check(Reply got,Reply wanted) {
    require(got.value==wanted.value && got.error==wanted.error);
}
int main(void) {
    W offsets[]={0,1,7,8,9,15,16,17,23,24,25,UINT64_MAX-7,UINT64_MAX-1,UINT64_MAX};
    W count=sizeof offsets/sizeof *offsets;
    uint8_t v[24];
    for (W i=0;i<sizeof v;i++) v[i]=(uint8_t)(5*i+1);
    for (W n=0;n<=sizeof v;n++) {
        check(fixed(v,n),get(v,n,8));
        for (W a=0;a<count;a++) {
            W i=offsets[a];
            check(unpack(v,n,i),get(v,n,i));
            for (W b=0;b<count;b++) {
                W j=offsets[b];
                check(window(v,n,i,j),i>j || j>n?(Reply){0,34}:(Reply){j-i,0});
                for (W fault=0;fault<3;fault++) for (W mode=0;mode<2;mode++) {
                    uint8_t got[24],want[24];
                    memcpy(got,v,sizeof v);
                    memcpy(want,v,sizeof v);
                    W x=mode?UINT64_MAX:0x123456789abcdef0ull,owners=0;
                    Reply expected=put(want,n,i,j,x,fault,&owners);
                    reset(fault);
                    check(patch(got,n,i,j,x),expected);
                    require(memcmp(got,want,sizeof got)==0);
                    require(attempts==owners+(expected.error==ENOMEM) && releases==owners);
                    if (owners) require(release_order[owners-1]==11);
                    if (owners==2) require(release_order[0]==13);
                    clean();
                }
            }
        }
    }
    return 0;
}
"#
            ),
        );
    }
}
