pub mod support;

use pel_compiler::{arm64, build, object::Object};
use std::fmt::Write;

const TALLY: u32 = 0x4e31ba10;
const BITMAP: u32 = 0x4e31be10;

fn has(image: &Object, name: &str, word: u32) -> bool {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .any(|x| u32::from_le_bytes(*x) == word)
}

fn both(source: &str) -> [Object; 2] {
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    let module = build(source).unwrap();
    let fast = arm64::compile(&module, &options).unwrap();
    let plain = arm64::compile_without_search(&module, &options).unwrap();
    for f in &plain.functions {
        assert!(!has(&plain, &f.name, TALLY));
        assert!(!has(&plain, &f.name, BITMAP));
    }
    [fast, plain]
}

#[test]
fn checked_and_wrapping_counts_keep_first_error_and_every_lane() {
    let mut pel = String::new();
    let mut declarations = String::from("typedef struct {W value,error;} Reply;\n");
    let mut calls = String::new();
    for (k, op) in ["==", "!=", "<", ">", "<=", ">="].iter().enumerate() {
        let test = if k % 2 == 0 {
            format!("p[i]{op}x")
        } else {
            format!("x{op}p[i]")
        };
        writeln!(
            pel,
            r#"
        pub fn total_{k}(p:&[u8],x:usize,end:usize,start:usize)->(usize,error) {{
            let mut n=start;
            for i in 0..end {{ if {test} {{n=n+1;}} }}
            return (n,0);
        }}
        "#
        )
        .unwrap();
        writeln!(declarations, "Reply total_{k}(const uint8_t *,W,W,W,W);").unwrap();
        writeln!(
            calls,
            r#"
        {{
            W n=start,error=0;
            for(W i=0;i<end;i++) {{
                if (i>=size) {{error=34;break;}}
                if ({test} && !++n) {{error=75;break;}}
            }}
            Reply got=total_{k}(p,size,x,end,start);
            if(got.error!=error || got.value!=(error?0:n))return {};
        }}
        "#,
            k + 1
        )
        .unwrap();
    }
    pel.push_str(
        r#"
    pub fn wrapping(p:&[u8],start:usize)->usize {
        let mut n=start;
        for i in 0..p.len() { if p[i]==211 {n=n.wrapping_add(1);} }
        return n;
    }
    "#,
    );
    let images = both(&pel);
    for k in 0..6 {
        assert!(has(&images[0], &format!("total_{k}"), TALLY));
    }
    assert!(has(&images[0], "wrapping", TALLY));
    let driver = format!(
        r#"
    {declarations}
    W wrapping(const uint8_t*,W,W);
    int main(void) {{
        uint8_t data[288];
        W keys[]={{0,1,128,211,255,256,UINT64_MAX}};
        for(W i=0;i<288;i++) data[i]=(i%7<3)?211:(uint8_t)(i*31);
        for(W size=0;size<=256;size++) for(W j=0;j<7;j++) {{
            const uint8_t *p=data+size%16;
            W x=keys[j];
            for(W t=0;t<6;t++) {{
                W end=size+t%2, start=t<2?4:t<4?UINT64_MAX:UINT64_MAX-16;
                {calls}
                W n=start;
                for(W i=0;i<size;i++)n+=p[i]==211;
                if (wrapping(p,size,start)!=n)return 7;
            }}
        }}
        return 0;
    }}
    "#
    );
    for image in images {
        support::run(&image, &driver);
    }
}

#[test]
fn ordered_stores_breaks_tail_and_partial_failures() {
    let images = both(
        r#"
        pub fn collect(p:&[u8],out:&mut [usize],lo:usize,hi:usize,stop:usize)->(usize,error) {
            let mut n=0;
            for i in lo..hi {
                if p[i]!=177 {continue;}
                if i>=stop {break;}
                out[n]=i;
                n=n+1;
            }
            return (n,0);
        }
        pub fn spread(p:&[u8],out:&mut [u8],delta:usize)->(usize,error) {
            let mut n=0;
            for i in 0..p.len() {
                if p[i]==1 {
                    out[i+delta]=1;
                    n=n+1;
                }
            }
            return (n,0);
        }
    "#,
    );
    for name in ["collect", "spread"] {
        assert!(has(&images[0], name, BITMAP), "{name}");
    }
    let driver = r#"
    #include <string.h>
    typedef struct {W value,error;} Reply;
    Reply collect(const uint8_t *,W,W *,W,W,W,W);
    Reply spread(const uint8_t *,W,uint8_t *,W,W);
    int main(void) {
        uint8_t data[536];
        W observed[256],want[256];
        W starts[]={0,1,7,15,31,64,67,UINT64_MAX};
        for(W i=0;i<256;i++)data[i]=i%9<4 || i%16==15?177:0;
        for(W n=0;n<=256;n++)for(W a=0;a<8;a++)for(W k=0;k<6;k++){
            W lo=starts[a],hi=n+k%2,stop=k<2?UINT64_MAX:n/2,cap=k<4?n:2;
            W count=0,error=0;
            memset(observed,0x71,sizeof observed);
            memset(want,0x71,sizeof want);
            for(W i=lo;i<hi;i++) {
                if(i>=n){error=34;break;}
                if(data[i]!=177)continue;
                if(i>=stop)break;
                if(count>=cap){error=34;break;}
                want[count++]=i;
            }
            Reply got=collect(data,n,observed,cap,lo,hi,stop);
            if(got.value!=(error?0:count) || got.error!=error || memcmp(observed,want,sizeof want))return 1;
        }
        for(W d=0;d<=4;d++) {
            memset(data,0,sizeof data);
            uint8_t *p=data+4;
            p[0]=1;
            Reply got=spread(p,256,p+1-d,256+d,d);
            if(got.error || got.value!=256)return 2;
            for(W j=0;j<=256;j++)if(p[j]!=1)return 3;
        }
        memset(data,0,sizeof data);
        data[0]=1;
        Reply a=spread(data,256,data+256,256,0);
        if(a.error || a.value!=1 || data[256]!=1)return 4;
        return 0;
    }
    "#;
    for image in images {
        support::run(&image, driver);
    }
}

#[test]
fn first_only_changing_keys_and_calls_keep_original_scan() {
    let images = both(
        r#"
        pub fn first(p:&[u8],x:usize)->usize {
            for i in 0..p.len() { if p[i]==x {return i;} }
            return p.len();
        }
        pub fn changing(p:&[u8])->usize {
            let mut key=0;
            let mut count=0;
            for i in 0..p.len() {
                if p[i]==key {key=key^1;count=count+1;}
            }
            return count;
        }
        pub fn choose(i:usize)->usize {return i^7;}
        pub fn callbacks(p:&[u8])->usize {
            let mut sum=0;
            for i in 0..p.len() {
                if p[i]==1 {sum=sum+choose(i);}
            }
            return sum;
        }
    "#,
    );
    for name in ["first", "changing", "callbacks"] {
        assert!(!has(&images[0], name, TALLY));
        assert!(!has(&images[0], name, BITMAP));
    }
    assert!(has(&images[0], "first", 0x0f0c8610));
    let driver = r#"
    W first(const uint8_t*,W,W), changing(const uint8_t*,W), callbacks(const uint8_t*,W);
    int main(void) {
        uint8_t data[128];
        W sum=0;
        for(W i=0;i<128;i++){data[i]=i&1;if(data[i])sum+=i^7;}
        if(first(data,128,1)!=1 || first(data,128,7)!=128)return 1;
        if(changing(data,128)!=128 || callbacks(data,128)!=sum)return 2;
        return 0;
    }
    "#;
    for image in images {
        support::run(&image, driver);
    }
}
