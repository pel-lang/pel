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
fn read_only_scans_use_the_slice_limit_and_keep_uncertain_guards() {
    let images = both(
        r#"
        pub fn high(p:&[u8],key:u8)->usize {
            let mut count=0x8000000000000000;
            for i in 0..p.len() {if p[i]>key {count=count+1;}}
            return count;
        }
        pub fn selected(p:&[u8],key:usize,lo:usize,end:usize,seed:usize)->(usize,error) {
            let mut count=1;
            if seed!=0 {count=seed;}
            for i in lo..end {if p[i]!=key {count=count+1;}}
            return (count,0);
        }
        "#,
    );
    let guards = |name: &str| {
        let image = &images[0];
        assert!(has(image, name, TALLY));
        let f = image.functions.iter().find(|f| f.name == name).unwrap();
        image.text[f.offset..f.offset + f.size]
            .as_chunks::<4>()
            .0
            .iter()
            .map(|w| u32::from_le_bytes(*w))
            .take_while(|w| w & 0xffc00000 != 0xad400000)
            .filter(|w| w & 0xff000010 == 0x54000000 || w & 0x7c000000 == 0x34000000)
            .count()
    };
    assert_eq!(guards("high"), 1);
    assert!(guards("selected") > 1);
    let driver = r#"
    typedef struct {W value,error;} Reply;
    W high(const uint8_t *,W,W);
    Reply selected(const uint8_t *,W,W,W,W,W);
    int main(void) {
        uint8_t data[272];
        for(W i=0;i<272;i++) data[i]=(uint8_t)(i*37);
        W keys[]={0,17,255,256,UINT64_MAX};
        W starts[]={0,1,31,UINT64_MAX};
        for(W size=0;size<=256;size++)for(W k=0;k<5;k++){
            const uint8_t *p=data+size%16;
            W key=keys[k], count=UINT64_C(1)<<63;
            for(W i=0;i<size;i++)count+=p[i]>(uint8_t)key;
            if(high(p,size,key|(UINT64_C(1)<<47))!=count)return 1;
            for(W s=0;s<4;s++)for(W j=0;j<6;j++){
                W lo=starts[s], end=size+j%2, seed=j<2?0:j<4?UINT64_MAX:UINT64_MAX-16;
                W n=seed?seed:1, error=0;
                for(W i=lo;i<end;i++){
                    if(i>=size){error=34;break;}
                    if(p[i]!=key && !++n){error=75;break;}
                }
                Reply r=selected(p,size,key,lo,end,seed);
                if(r.error!=error || r.value!=(error?0:n))return 2;
            }
        }
        return 0;
    }
    "#;
    for image in images {
        support::run(&image, driver);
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

#[test]
fn local_names_do_not_change_what_a_count_observes() {
    let images = both(
        r#"
        pub fn checked(p:&[u8],limit:usize,start:usize)->(usize,error) {
            let mut n=start;
            for i in 0..limit {
                if p[i]!=9 {continue;}
                let previous=n;
                let unit=1;
                let saved=previous;
                n=unit+saved;
            }
            return (n,0);
        }
        pub fn wrapping(p:&[u8],start:usize)->usize {
            let mut n=start;
            for i in 0..p.len() {
                if p[i]==9 {let old=n; let one=1; n=old.wrapping_add(one);}
            }
            return n;
        }
        pub fn observed(p:&[u8],initial:usize)->usize {
            let mut previous=initial;
            let mut n=0;
            for i in 0..p.len() {
                if p[i]==9 {previous=n; let one=1; n=previous+one;}
            }
            return previous;
        }
        pub fn stopped(p:&[u8],limit:usize)->usize {
            let mut n=0;
            for i in 0..p.len() {
                if p[i]==9 {
                    let previous=n;
                    n=previous+1;
                    if i>=limit {return previous;}
                }
            }
            return n;
        }
        pub fn external(p:&[u8],amount:usize)->(usize,error) {
            let mut n=0;
            for i in 0..p.len() {
                if p[i]==9 {let old=n; let unit=amount; n=old+unit;}
            }
            return (n,0);
        }
        pub fn guarded(p:&[u8],d:usize)->(usize,error) {
            let mut n=0;
            for i in 0..p.len() {
                if p[i]==9 {let saved=n; let unit=1; let other=1/d; n=saved+unit;}
            }
            return (n,0);
        }
    "#,
    );
    for name in ["checked", "wrapping"] {
        assert!(has(&images[0], name, TALLY), "{name}");
        assert!(!has(&images[0], name, BITMAP), "{name}");
    }
    for name in ["observed", "stopped", "external", "guarded"] {
        assert!(!has(&images[0], name, TALLY), "{name}");
    }
    let driver = r#"
    typedef struct {W value,error;} Reply;
    Reply checked(const uint8_t*,W,W,W), external(const uint8_t*,W,W), guarded(const uint8_t*,W,W);
    W wrapping(const uint8_t*,W,W), observed(const uint8_t*,W,W), stopped(const uint8_t*,W,W);
    int main(void) {
        uint8_t data[272];
        for(W i=0;i<272;i++)data[i]=i%5<3?9:0;
        W seeds[]={0,1,UINT64_MAX-32,UINT64_MAX};
        for(W size=0;size<=256;size++){
            const uint8_t *p=data+size%16;
            W count=0,through=0;
            for(W i=0;i<size;i++){
                count+=p[i]==9;
                through+=p[i]==9 && i<size/2;
            }
            if(stopped(p,size,size/2)!=through)return 1;
            if(observed(p,size,987)!=(count?count-1:987))return 2;
            for(W j=0;j<4;j++){
                W seed=seeds[j];
                if(wrapping(p,size,seed)!=seed+count)return 3;
                Reply r=external(p,size,j);
                if(r.error || r.value!=count*j)return 4;
                r=guarded(p,size,j);
                W err=(!j && count)?33:0;
                if(r.error!=err || r.value!=(err?0:count))return 5;
                for(W limit=size;limit<=size+1;limit++){
                    r=checked(p,size,limit,seed);
                    err=seed+count<seed?75:limit>size?34:0;
                    if(r.error!=err || r.value!=(err?0:seed+count))return 6;
                }
            }
        }
        return 0;
    }
    "#;
    for image in images {
        support::run(&image, driver);
    }
}

#[test]
fn compound_counts_observe_the_original_range_and_error_order() {
    let [fast, plain] = both(
        r#"
        pub fn hex(a:&[u8], low:usize, high:usize, start:usize)->(usize,error) {
            let mut n=start;
            for i in low..high {
                let x=a[i];
                let digit=48<=x && x<=57;
                if digit || (70>=x && x>=65) || (97<=x && x<=102) { n=1+n; }
            }
            return (n,0);
        }
        pub fn keep(a:&[u8], low:usize, high:usize, start:usize)->(usize,error) {
            let mut n=start;
            for i in low..high {
                if a[i]==34 || a[i]==92 {continue;}
                n=n.wrapping_add(1);
            }
            return (n,0);
        }
        pub fn next(a:&[u8])->usize {
            let mut n=0;
            for i in 0..a.len() {
                if a[i]==0 || (a[i]==10 && a[i+1]==13) {n=n+1;}
            }
            return n;
        }
        "#,
    );
    for name in ["hex", "keep"] {
        assert!(has(&fast, name, TALLY), "{name}");
    }
    assert!(!has(&fast, "next", TALLY));
    for image in [fast, plain] {
        support::run(
            &image,
            r#"
typedef struct {W value,error;} Reply;
Reply hex(const uint8_t *,W,W,W,W);
Reply keep(const uint8_t *,W,W,W,W);
int main(void) {
    uint8_t a[256];
    for(W i=0;i<256;i++) a[i]=(uint8_t)(i*137);
    for(W end=0;end<=257;end++) {
        for(W lo=0;lo<4;lo++) {
            for(W s=0;s<6;s++) {
                W seed=s?UINT64_MAX-(s-1):0;
                W n=seed,raw=seed,err=0,last=0;
                for(W i=lo;i<end;i++) {
                    if(i==256) {last=34;if(!err)err=34;break;}
                    W x=a[i];
                    if(x!=34 && x!=92)raw++;
                    if(!err && ((48<=x && x<=57)||(65<=x && x<=70)||(97<=x && x<=102)) && !++n)err=75;
                }
                Reply r=hex(a,256,lo,end,seed);
                if(r.error!=err || r.value!=(err?0:n))return 1;
                r=keep(a,256,lo,end,seed);
                if(r.error!=last || r.value!=(last?0:raw))return 2;
            }
        }
    }
    return 0;
}
"#,
        );
    }
}

#[test]
fn weighted_byte_loops_keep_checked_addition_and_the_first_exit() {
    const SUM: u32 = 0x6e303a94;
    let [fast, plain] = both(
        r#"
        pub fn cost(p:&[u8],lo:usize,hi:usize,start:usize)->(usize,error) {
            let mut n=start;
            for i in lo..hi {
                let x=p[i];
                if x>199 || (x>=80 && x<=85) { n=n+1; }
                else if x>200 || x==93 { n=n+172; }
                else if x<12 { n=255+n; }
            }
            return (n,0);
        }
        pub fn rate(p:&[u8])->usize {
            let mut n=p.len();
            for i in 0..p.len() {
                let x=p[i];
                if x==158 || x==160 || x==172 || x==180 || x==183 { n=2+n; }
                else if x>=151 && x<186 { n=n+63; }
                else if x==20 { n=1+n; }
            }
            return n;
        }
        pub fn flat(p:&[u8])->usize {
            let mut n=0;
            for i in 0..p.len() { if p[i] == 71 { n=n+64; } }
            return n;
        }
        "#,
    );
    for name in ["cost", "rate", "flat"] {
        assert!(has(&fast, name, SUM), "{name}");
        assert!(!has(&plain, name, SUM), "{name}");
    }
    let driver = r#"
    typedef struct {W value,error;} Reply;
    Reply cost(const uint8_t*,W,W,W,W);
    W rate(const uint8_t*,W);
    W flat(const uint8_t*,W);
    int main(void) {
        uint8_t a[324];
        for (W j=0;j<257;j++) {
            for (W i=0;i<324;i++) a[i]=j==256?(uint8_t)(73*i):(uint8_t)j;
            const uint8_t *p=a+j%16;
            for (W size=0;size<291;size+=size<81?1:13) {
                W r=size, f=0;
                for(W i=0;i<size;i++) {
                    W x=p[i];
                    r+=(x==158 || x==160 || x==172 || x==180 || x==183)?2:x>=151 && x<186?63:x==20;
                    f+=64*(x==71);
                }
                if (rate(p,size)!=r || flat(p,size)!=f) return 1;
                for(W t=0;t<12;t++) {
                    W lo=t<6?0:15,hi=size+t%2,start=t%6<2?5:t%6<4?UINT64_MAX:UINT64_MAX-64*255;
                    W n=start,error=0;
                    for(W i=lo;i<hi;i++) {
                        if(i>=size) { error=34;break; }
                        W x=p[i];
                        W d=x>199 || (x>=80 && x<=85)?1:x==93?172:x<12?255:0;
                        if(n>UINT64_MAX-d) { error=75;break; }
                        n+=d;
                    }
                    Reply got=cost(p,size,lo,hi,start);
                    if (got.error!=error || got.value!=(error?0:n)) return 2;
                }
            }
        }
        return 0;
    }
    "#;
    for image in [fast, plain] {
        support::run(&image, driver);
    }
}
