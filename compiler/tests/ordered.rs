pub mod support;

use pel_compiler::{arm64, build, object::Object};

fn images(source: &str) -> [Object; 2] {
    let m = build(source).unwrap();
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    let plain = arm64::compile_without_search(&m, &options).unwrap();
    let chosen = arm64::compile(&m, &options).unwrap();
    [plain, chosen]
}

#[test]
fn optional_validation_and_checks_on_misses_keep_the_original_scan() {
    let m = build(
        r#"
        pub fn optional(s:&[u64],k:usize,verify:bool)->(usize,error)
            ensures result<=s.len()
        {
            if verify {
                for i in 1..s.len() {
                    if s[i]<s[i-1] {return (i,1);}
                }
            }
            for i in 0..s.len() {
                if s[i]==k {return (i,0);}
            }
            return (s.len(),2);
        }
        pub fn checked(s:&[u64],guard:&[u64],k:usize)->(usize,error) {
            for i in 1..s.len() {
                if s[i]<s[i-1] {return (i,1);}
            }
            for i in 0..s.len() {
                let unused=guard[i];
                if s[i]==k {return (i,0);}
            }
            return (s.len(),2);
        }
    "#,
    )
    .unwrap();
    let image = arm64::compile(
        &m,
        &arm64::Options {
            linux: cfg!(target_os = "linux"),
            ranges: true,
            ..Default::default()
        },
    )
    .unwrap();
    support::run(
        &image,
        r#"
typedef struct {W value,error;} Reply;
Reply optional(const W*,W,W,W);
Reply checked(const W*,W,const W*,W,W);
int main(void) {
    W s[80];
    for (W i=0;i<80;i++) s[i]=i;
    Reply r=checked(s,80,s,8,73);
    if (r.error!=34 || r.value) return 1;
    r=checked(s,80,s,74,73);
    if (r.error || r.value!=73) return 2;
    s[2]=73;
    r=optional(s,80,73,0);
    if (r.error || r.value!=2) return 3;
    r=optional(s,80,73,1);
    return r.error!=1 || r.value!=3;
}
"#,
    );
}

#[test]
fn batch_returns_the_first_duplicate_and_the_first_error() {
    let source = r#"
        pub fn catalog(keys:&[u64], rows:&[u64], wanted:&[u64])->(usize,error) {
            if rows.len()!=keys.len() {return (0,1);}
            for i in 1..keys.len() {
                if keys[i]<keys[i-1] {return (i,2);}
            }
            let mut total=0;
            for j in 0..wanted.len() {
                let key=wanted[j];
                let mut at=keys.len();
                for i in 0..keys.len() {
                    if keys[i]==key {at=i; break;}
                }
                if at==keys.len() {return (j,3);}
                total=total.wrapping_add(rows[at]);
            }
            return (total,0);
        }
    "#;
    for image in images(source) {
        support::run(
            &image,
            r#"
typedef struct {W value,error;} Reply;
Reply catalog(const W*,W,const W*,W,const W*,W);
int main(void) {
    W keys[]={0,0,5,5,5,8,UINT64_MAX}, rows[]={2,3,7,11,13,17,UINT64_MAX};
    W query[]={UINT64_MAX,0,5,5,8,4};
    Reply r=catalog(keys,7,rows,7,query,5);
    if (r.error || r.value!=32) return 1;
    r=catalog(keys,7,rows,7,query,6);
    if (r.error!=3 || r.value!=5) return 2;
    keys[4]=4;
    r=catalog(keys,7,rows,7,query,0);
    if (r.error!=2 || r.value!=4) return 3;
    r=catalog(keys,7,rows,6,query,5);
    if (r.error!=1 || r.value) return 4;
    r=catalog(keys,0,rows,0,query,1);
    if (r.error!=3 || r.value) return 5;
    r=catalog(keys,0,rows,0,query,0);
    if (r.error || r.value) return 6;
    W index[96], payload[96], batch[32], sum=0;
    for (W i=0;i<96;i++) {
        index[i]=i/3;
        payload[i]=i+10;
    }
    for (W i=0;i<32;i++) {
        batch[i]=(i*13)%32;
        sum+=payload[3*batch[i]];
    }
    r=catalog(index,96,payload,96,batch,32);
    if (r.error || r.value!=sum) return 7;
    batch[17]=99;
    r=catalog(index,96,payload,96,batch,32);
    return r.error!=3 || r.value!=17;
}
"#,
        );
    }
}

#[test]
fn variable_ranges_keep_early_returns_before_out_of_bounds() {
    let cases = [
        ("equal", 8, "<", "=="),
        ("lower", 16, "<", ">="),
        ("upper", 32, "<", ">"),
        ("reversed", 64, ">", "=="),
        ("last_limit", 16, ">", "<="),
        ("next_limit", 32, ">", "<"),
    ];
    let mut source = String::new();
    let mut driver = String::from("typedef struct {W value,error;} Reply;\n");
    let mut main = String::from("int main(void) {\n");
    for (name, bits, invalid, cmp) in cases {
        source.push_str(&format!(
            r#"
            pub fn {name}(s:&[u{bits}],k:usize,lo:usize,hi:usize)->(usize,error) {{
                for t in 1..s.len() {{
                    if s[t]{invalid}s[t-1] {{return (t,1);}}
                }}
                for i in lo..hi {{
                    if s[i]{cmp}k {{return (i,0);}}
                }}
                return (hi,2);
            }}
        "#
        ));
        let at = if invalid == "<" { "i" } else { "n-i-1" };
        driver.push_str(&format!(
            r#"
Reply {name}(const uint{bits}_t*,W,W,W,W);
static int check_{name}(void) {{
    uint{bits}_t s[65];
    for (W n=0;n<=65;n++) {{
        for (W i=0;i<n;i++) s[{at}]=i+1==n ? UINT{bits}_MAX : i/3;
        W limits[]={{0,n/3,n,n+1,UINT64_MAX}};
        W keys[]={{0,1,3,19,UINT{bits}_MAX,UINT64_MAX}};
        for (W x=0;x<5;x++) for (W y=0;y<5;y++) for (W z=0;z<6;z++) {{
            W lo=limits[x],hi=limits[y],k=keys[z];
            Reply expected={{hi,2}};
            for (W i=lo;i<hi;i++) {{
                if (i>=n) {{expected=(Reply){{0,34}}; break;}}
                if (s[i]{cmp}k) {{expected=(Reply){{i,0}}; break;}}
            }}
            Reply got={name}(s,n,k,lo,hi);
            if (got.error!=expected.error || got.value!=expected.value) return 1;
        }}
    }}
    return 0;
}}
"#
        ));
        main.push_str(&format!("if (check_{name}()) return 1;\n"));
    }
    driver.push_str(&main);
    driver.push_str("return 0;\n}\n");
    for image in images(&source) {
        support::run(&image, &driver);
    }
}

#[test]
fn rank_queries_use_the_same_order_for_each_width_direction_and_tail() {
    use std::fmt::Write;

    let mut source = String::new();
    let mut interfaces = String::new();
    let mut checks = String::new();
    let mut names = Vec::new();
    for (n, (width, order, active)) in [
        (8, "<=", "=="),
        (16, "<=", ">"),
        (32, "<=", ">="),
        (64, ">=", "=="),
        (8, ">=", "<="),
        (16, ">=", "<"),
    ]
    .into_iter()
    .enumerate()
    {
        let name = format!("ranks_{n}");
        let wrong = if order == "<=" { "<" } else { ">" };
        writeln!(
            source,
            r#"
            fn position_{n}(k:usize, x:&[u{width}]) -> usize
                requires forall j in 1..x.len(): x[j-1]{order}x[j]
            {{
                for p in 0..x.len() {{
                    if x[p]{active}k {{return p;}}
                }}
                return x.len();
            }}
            pub fn {name}(x:&[u{width}], q:&[u8], lo:usize, hi:usize, out:&mut [usize]) -> error {{
                for j in 1..x.len() {{
                    if x[j]{wrong}x[j-1] {{return 23;}}
                }}
                for j in lo..hi {{
                    let k=q[8*j: le u64];
                    if k==333 {{continue;}}
                    if k==444 {{return 9;}}
                    out[j]=position_{n}(k,x);
                }}
                return 0;
            }}
        "#
        )
        .unwrap();
        writeln!(
            interfaces,
            "W {name}(const uint{width}_t*,W,const uint8_t*,W,W,W,W*,W);"
        )
        .unwrap();
        let value = if order == "<=" {
            "i / group"
        } else {
            "(n - i - 1) / group"
        };
        writeln!(
            checks,
            r#"{{
            uint{width}_t x[4097];
            for (W i=0; i<n; i++) x[i]={value};
            for (W j=0; j<slots; j++) {{
                expected[j]=777;
                actual[j]=777;
            }}
            W code=0;
            for (W j=lo; j<hi; j++) {{
                if (j>=limit) {{code=34;break;}}
                W k=keys[j];
                if (k==333) continue;
                if (k==444) {{code=9;break;}}
                W p=0;
                while (p<n && !(x[p]{active}k)) p++;
                if (j>=space) {{code=34;break;}}
                expected[j]=p;
            }}
            W status={name}(x,n,packed+1,bytes,lo,hi,actual,space);
            if (status!=code || memcmp(expected,actual,sizeof expected)) return {fail};
        }}"#,
            fail = n + 1
        )
        .unwrap();
        names.push(name);
    }
    let driver = format!(
        r#"
#include <string.h>
{interfaces}
static int check(W n,const W *keys,W bytes,W lo,W hi,W space) {{
    W limit=bytes/8, slots=(space>hi?space:hi)+17, group=n>768?23:3;
    W expected[slots],actual[slots];
    uint8_t packed[bytes+1];
    memcpy(packed+1,keys,bytes);
    {checks}
    return 0;
}}
int main(void) {{
    W keys[]={{0,1,2,UINT64_MAX,333,11,7,6,5,111,5,99,255,256,1,0,3,4,444,2,1,0,9,31}};
    W sizes[]={{0,1,19,20,21,22,23,31,32,33,61,64,65,127,128,191,372}};
    for (W it=0;it<sizeof sizes/sizeof sizes[0];it++) {{
        W n=sizes[it];
        for (W lo=0;lo<6;lo++) for (W j0=0;j0<25;j0++) {{
            W hi=lo+j0;
            for (W limit=0;limit<=24;limit+=3) {{
                W bytes=limit*8+((limit==24)?0:(hi+lo)%8);
                W space=(hi%3==0)?13:32;
                int result=check(n,keys,bytes,lo,hi,space);
                if (result) return result;
            }}
        }}
    }}
    W dense[4117];
    for (W i=0;i<4117;i++) dense[i]=(i*43+2)%207;
    dense[3]=37;
    dense[14]=333;
    dense[17]=UINT64_MAX;
    for (W n=2047;n<=2049;n++) {{
        for (W count=15;count<=33;count++) {{
            int result=check(n,dense,8*(count+3),3,count+3,count+3);
            if (result) return result;
        }}
    }}
    for (W capacity=4095;capacity<=4096;capacity++) {{
        int result=check(4096,dense,8*(3+capacity)+7,3,4117,4117);
        if (result) return result;
    }}
    int result=check(4097,dense,sizeof dense,3,4117,28);
    if (result) return result;
    dense[29]=444;
    return check(4097,dense,sizeof dense,3,4117,4117);
}}
"#
    );
    let [ordinary, chosen] = images(&source);
    for name in names {
        support::function(&chosen, &name, false, &[]);
        let f = chosen.functions.iter().find(|f| f.name == name).unwrap();
        let halves = chosen.text[f.offset..f.offset + f.size]
            .as_chunks::<4>()
            .0
            .iter()
            .filter(|word| u32::from_le_bytes(**word) & 0xfffffc00 == 0xd341fc00)
            .count();
        assert!(
            halves >= 2,
            "{name} did not schedule grouped and tail searches"
        );
    }
    for image in [ordinary, chosen] {
        support::run(&image, &driver);
    }
}

#[test]
fn rank_windows_cover_duplicates_outliers_and_the_original_failure_prefix() {
    let [plain, chosen] = images(
        r#"
        pub fn below(a:&[usize], x:usize) -> usize
            requires forall i in 1..a.len(): a[i-1]>=a[i]
        {
            for i in 0..a.len() { if a[i]<x {return i;} }
            return a.len();
        }
        pub fn descending(a:&[usize], q:&[usize], out:&mut [usize]) -> error {
            for p in 1..a.len() { if a[p]>a[p-1] {return 23;} }
            for i in 0..q.len() {out[i]=below(a,q[i]);}
            return 0;
        }
        pub fn ascending(a:&[usize], q:&[usize], out:&mut [usize]) -> error {
            for p in 1..a.len() { if a[p]<a[p-1] {return 23;} }
            for i in 0..q.len() {
                let x=q[i];
                let mut found=a.len();
                for j in 0..a.len() {
                    if a[j]==x {found=j; break;}
                }
                out[i]=found;
            }
            return 0;
        }
        "#,
    );
    for name in ["ascending", "descending"] {
        support::function(&chosen, name, false, &[]);
    }
    support::function(&plain, "descending", false, &["below"]);
    support::function(&chosen, "below", true, &[]);
    support::run(&chosen, include_str!("rank_windows.c"));
}

#[test]
fn complete_partitions_and_observable_exits_keep_the_original_answers() {
    let source = r#"
        pub fn upper(v:&[u32], key:usize) -> usize
            requires forall k in 1..v.len(): v[k-1]<=v[k]
        {
            for i in 0..v.len() { if v[i]>key {return i;} }
            return v.len();
        }
        pub fn threshold(v:&[u32]) -> usize {
            for k in 1..v.len() { if v[k]<v[k-1] {return 800;} }
            for i in 0..v.len() { if 15<=v[i] {return i;} }
            return v.len();
        }
        pub fn marked(v:&[u32], key:usize, events:&mut [usize]) -> usize
            requires forall k in 1..v.len(): v[k-1]<=v[k]
        {
            for i in 0..v.len() {
                if key<v[i] {events[0]=i; return i;}
            }
            events[1]=key;
            return v.len();
        }
        pub fn observed(v:&[u32], key:usize, witness:&[u8]) -> usize
            requires forall k in 1..v.len(): v[k-1]<=v[k]
        {
            for i in 0..v.len() {
                if v[i]>key {let seen=witness[i]; return i;}
            }
            return v.len();
        }
    "#;
    for image in images(source) {
        support::run(
            &image,
            r#"
W upper(const uint32_t*,W,W);
W threshold(const uint32_t*,W);
W marked(const uint32_t*,W,W,W*,W);
W observed(const uint32_t*,W,W,const uint8_t*,W);
int main(void) {
    uint32_t v[257];
    W keys[]={0,1,14,15,16,17,UINT32_MAX,UINT64_MAX};
    for(W n=0;n<=257;n++) {
        if(n) v[n-1]=1+(n-1)/3;
        W first=0;
        while(first<n && v[first]<15) first++;
        if(threshold(v,n)!=first) return 1;
        for(W q=0;q<sizeof keys/sizeof keys[0];q++) {
            W i=0,events[]={500,501};
            while(i<n && v[i]<=keys[q]) i++;
            if(upper(v,n,keys[q])!=i) return 2;
            if(marked(v,n,keys[q],events,2)!=i) return 3;
            if(events[0]!=(i<n?i:500) || events[1]!=(i<n?501:keys[q])) return 4;
        }
    }
    if(observed(v,257,UINT64_MAX,NULL,0)!=257) return 5;
    v[256]=0;
    if(threshold(v,257)!=800) return 6;
    v[256]=100;
    signal(SIGTRAP,trapped);
    observed(v,257,14,NULL,0);
    return 7;
}
"#,
        );
    }
}
