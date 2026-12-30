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

fn active(image: &Object, name: &str) -> bool {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .any(|x| u32::from_le_bytes(*x) == 0x4e31be10)
}

#[test]
fn every_lane_subset_and_comparison_preserves_hit_order() {
    let mut source = String::new();
    let mut declarations = String::new();
    let mut checks = String::new();
    let mut names = Vec::new();
    for (k, op) in ["==", "!=", "<", "<=", ">", ">="].iter().enumerate() {
        let name = format!("digest_{k}");
        let test = if k % 2 == 0 {
            format!("p[i]{op}x")
        } else {
            format!("x{op}p[i]")
        };
        writeln!(
            source,
            r#"
        fn next_{k}(p:&[u8],from:usize,x:usize)->usize {{
            for i in from..p.len() {{
                if {test} {{return i;}}
            }}
            return p.len();
        }}
        pub fn {name}(p:&[u8],x:usize)->usize {{
            let mut at=0;
            let mut value=0;
            while at<p.len() {{
                let index=next_{k}(p,at,x);
                if index==p.len() {{break;}}
                at=index+1;
                value=value.wrapping_mul(31).wrapping_add(at);
            }}
            return value;
        }}
        "#
        )
        .unwrap();
        writeln!(declarations, "W {name}(const uint8_t*,W,W);").unwrap();
        writeln!(
            checks,
            r#"
        {{
            W expected=0;
            for(W i=0;i<n;i++) if({test}) expected=expected*31+i+1;
            if({name}(p,n,x)!=expected) return {};
        }}
        "#,
            k + 1
        )
        .unwrap();
        names.push(name);
    }
    let driver = format!(
        r#"
    {declarations}
    static int check(const uint8_t *p,W n,W x) {{
        {checks}
        return 0;
    }}
    int main(void) {{
        uint8_t data[272];
        for(W mask=0;mask<65536;mask++) {{
            for(W i=0;i<16;i++) {{
                uint8_t bit=(mask>>i)&1;
                data[i]=bit;
                data[16+((i+5)%16)]=bit;
                data[32+(i^3)]=1-bit;
                data[63-i]=bit;
            }}
            if (check(data,16,1) || check(data,16,0)) return 1;
            if (check(data,64,1) || check(data,64,0)) return 3;
        }}
        W keys[]={{0,1,63,128,254,255,256,UINT64_MAX}};
        for(W i=0;i<sizeof data;i++) data[i]=(i*59+i/7)%256;
        for(W n=0;n<=256;n++) for(W z=0;z<8;z++) {{
            if (check(data+n%16,n,keys[z])) return 2;
        }}
        return 0;
    }}
    "#
    );
    let module = build(&source).unwrap();
    let selected = arm64::compile(&module, &options()).unwrap();
    let plain = arm64::compile_without_search(&module, &options()).unwrap();
    for name in names {
        assert!(active(&selected, &name), "{name}");
        assert!(!active(&plain, &name), "{name}");
    }
    for image in [selected, plain] {
        support::run(&image, &driver);
    }
}

#[test]
fn retain_source_cursor_first_error_and_unterminated_suffix() {
    let module = build(
        r#"
        fn separator(p:&[u8],at:usize)->usize {
            for i in at..p.len() {
                if p[i]==44 {return i;}
            }
            return p.len();
        }
        pub fn fields(p:&[u8],initial:usize,limit:usize,sum:usize)->(usize,error) {
            let mut at=initial;
            let mut code=sum;
            while at<p.len() {
                let first=at;
                let pos=separator(p,at);
                if pos==p.len() {break;}
                at=pos+1;
                let n=pos-first;
                if n>limit {return (first,91);}
                code=code+n;
            }
            if at<p.len() {
                let n=p.len()-at;
                if n>limit {return (at,92);}
                code=code+n;
            }
            return (code,0);
        }
    "#,
    )
    .unwrap();
    let selected = arm64::compile(&module, &options()).unwrap();
    assert!(active(&selected, "fields"));
    let driver = r#"
typedef struct {W value,error;} Reply;
Reply fields(const uint8_t*,W,W,W,W);
static Reply oracle(const uint8_t *p,W n,W i,W limit,W sum) {
    while (i<n) {
        W j=i;
        while (j<n && p[j]!=44) ++j;
        W width=j-i;
        if (width>limit) return (Reply){i,j==n?92:91};
        if (width>UINT64_MAX-sum) return (Reply){0,75};
        sum+=width;
        i=j+1;
    }
    return (Reply){sum,0};
}
int main(void) {
    uint8_t data[256];
    for (W i=0;i<sizeof data;i++) data[i]=i%17<5 || i%23==0?44:255;
    W starts[]={0,1,13,16,19,65,UINT64_MAX};
    W limits[]={0,3,8,11,12,25};
    for (W n=0;n<=sizeof data;n++) for (W x=0;x<7;x++) for (W y=0;y<6;y++) {
        for (W z=0;z<2;z++) {
            W sum=z?UINT64_MAX-29:23;
            Reply got=fields(data,n,starts[x],limits[y],sum);
            Reply want=oracle(data,n,starts[x],limits[y],sum);
            if (got.value!=want.value || got.error!=want.error) return 1;
        }
    }
    return 0;
}
"#;
    for image in [
        selected,
        arm64::compile_without_search(&module, &options()).unwrap(),
    ] {
        support::run(&image, driver);
    }
}

#[test]
fn collect_into_local_state_until_first_failure() {
    let module = build(
        r#"
        struct Totals { count:usize, sum:usize }
        fn position(p:&[u8],i:usize)->usize {
            for k in i..p.len() {
                if p[k]==210 {return k;}
            }
            return p.len();
        }
        fn add(t:&mut Totals,n:usize)->error {
            t.count=t.count+1;
            t.sum=t.sum+n;
            return 0;
        }
        pub fn totals(p:&[u8],sum:usize)->(usize,error) {
            let mut t=Totals {count:0,sum:sum};
            let mut at=0;
            while at<p.len() {
                let k=position(p,at);
                if k==p.len() {break;}
                at=k+1;
                add(t,k)?;
            }
            return (t.sum^t.count,0);
        }
    "#,
    )
    .unwrap();
    let selected = arm64::compile(&module, &options()).unwrap();
    assert!(active(&selected, "totals"));
    let driver = r#"
typedef struct {W value,error;} Reply;
Reply totals(const uint8_t*,W,W);
int main(void) {
    uint8_t data[256];
    W count=0, sum=0;
    for (W i=0;i<sizeof data;i++) {
        data[i]=i%9==0 || i%16==15 ? 210 : 48;
        if (data[i]==210) {count++; sum+=i;}
        Reply a=totals(data,i+1,0), b=totals(data,i+1,UINT64_MAX-18);
        if (a.value!=(sum^count) || a.error) return 1;
        if (sum<=18 ? b.value!=((sum+UINT64_MAX-18)^count) || b.error : b.value || b.error!=75) return 2;
    }
    return 0;
}
"#;
    for image in [
        selected,
        arm64::compile_without_search(&module, &options()).unwrap(),
    ] {
        support::run(&image, driver);
    }
}

#[test]
fn changes_to_input_key_or_recurrence_cannot_consume_stale_lanes() {
    let module = build(
        r#"
        fn mark(p:&[u8],start:usize,key:usize)->usize {
            for i in start..p.len() {
                if p[i]==key {return i;}
            }
            return p.len();
        }
        pub fn adjacent(p:&mut [u8])->usize {
            let mut at=0;
            while at<p.len() {
                let pos=mark(p,at,1);
                if pos==p.len() {break;}
                at=pos+1;
                if at<p.len() {p[at]=1;}
            }
            return at;
        }
        pub fn changing(p:&[u8])->usize {
            let mut at=0;
            let mut key=1;
            while at<p.len() {
                let pos=mark(p,at,key);
                if pos==p.len() {break;}
                at=pos+1;
                key=key^1;
            }
            return at;
        }
        pub fn pairs(p:&[u8])->usize {
            let mut at=0;
            while at<p.len() {
                let pos=mark(p,at,1);
                if pos==p.len() {break;}
                at=pos+2;
            }
            return at;
        }
        pub fn audit(p:&[u8],out:&mut [usize])->(usize,error) {
            let mut at=0;
            let mut n=0;
            while at<p.len() {
                let pos=mark(p,at,1);
                if pos==p.len() {break;}
                at=pos+1;
                out[n]=pos;
                n=n+1;
            }
            return (n,0);
        }
        pub fn stop(i:usize)->bool {return i==4;}
        pub fn callbacks(p:&[u8])->usize {
            let mut at=0;
            while at<p.len() {
                let pos=mark(p,at,1);
                if pos==p.len() {break;}
                at=pos+1;
                if stop(pos) {break;}
            }
            return at;
        }
    "#,
    )
    .unwrap();
    let selected = arm64::compile(&module, &options()).unwrap();
    for name in ["adjacent", "changing", "pairs", "audit", "callbacks"] {
        assert!(!active(&selected, name), "{name}");
    }
    let driver = r#"
typedef struct {W value,error;} Reply;
W adjacent(uint8_t*,W), changing(const uint8_t*,W), pairs(const uint8_t*,W), callbacks(const uint8_t*,W);
Reply audit(const uint8_t*,W,W*,W);
int main(void) {
    uint8_t data[96]={1,1,0,1,1};
    W out[4]={42,42,42,42};
    if (changing(data,96)!=6 || pairs(data,96)!=5 || callbacks(data,96)!=5) return 1;
    Reply r=audit(data,96,out,3);
    if (r.error!=34 || r.value || out[0] || out[1]!=1 || out[2]!=3 || out[3]!=42) return 2;
    if (adjacent(data,96)!=96) return 3;
    for (W i=0;i<96;i++) if (data[i]!=1) return 4;
    return 0;
}
"#;
    for image in [
        selected,
        arm64::compile_without_search(&module, &options()).unwrap(),
    ] {
        support::run(&image, driver);
    }
}
