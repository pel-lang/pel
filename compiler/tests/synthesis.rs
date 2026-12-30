pub mod support;

use pel_compiler::{arm64, build, object::Object};

fn options() -> arm64::Options<'static> {
    arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    }
}

fn pair(source: &str) -> (Object, Object) {
    let m = build(source).unwrap();
    let ordinary = arm64::compile_without_search(&m, &options()).unwrap();
    let searched = arm64::compile(&m, &options()).unwrap();
    (ordinary, searched)
}

fn code<'a>(o: &'a Object, name: &str) -> &'a [u8] {
    let f = o.functions.iter().find(|f| f.name == name).unwrap();
    &o.text[f.offset..f.offset + f.size]
}

#[test]
fn names_and_calls_are_ordinary_but_statements_require_implementations() {
    assert!(build("pub fn f(x:usize)->usize ensures result==x {choose;}").is_err());
    let src = "pub fn choose(x:usize)->usize {return x;}
               pub fn call_it(y:usize)->usize {return choose(y);}";
    let (_, image) = pair(src);
    support::function(&image, "call_it", false, &["choose"]);
}

#[test]
fn checked_paths_yield_smaller_code_without_contracts() {
    let src = r#"
        pub fn greater(a:usize,b:usize)->usize {
            if a<=b {let d=b-a; return a+d;}
            return a;
        }
        pub fn clip(xs:&[u16],n:usize)->usize {
            if n<=xs.len() {let spare=xs.len()-n; return xs.len()-spare;}
            return xs.len();
        }
        pub fn endpoint(start:usize,end:usize)->usize requires start<=end {
            return start+(end-start);
        }
        pub fn first_zero(x:usize,cap:usize)->usize {
            if x==0 {return x;}
            if cap<x {return cap;}
            return x;
        }
    "#;
    let (base, image) = pair(src);
    for name in ["greater", "clip", "endpoint"] {
        assert!(code(&image, name).len() < code(&base, name).len(), "{name}");
    }
    assert_eq!(code(&image, "first_zero"), code(&base, "first_zero"));
    support::function(&image, "endpoint", true, &[]);
    support::function(&image, "greater", false, &[]);
    let driver = r#"
W greater(W,W), clip(const uint16_t *,W,W), endpoint(W,W), first_zero(W,W);
int main(void) {
    W ns[]={0,1,2,255,UINT32_MAX,INT64_MAX,UINT64_C(1)<<63,UINT64_MAX-1,UINT64_MAX};
    for (W i=0;i<9;i++) for (W j=0;j<9;j++) {
        W a=ns[i], b=ns[j];
        if (greater(a,b)!=(a>b?a:b) || first_zero(a,b)!=(a<b?a:b)) return 1;
        if (a<=b && endpoint(a,b)!=b) return 2;
        uint16_t xs[9]={0};
        if (clip(xs,i,b)!=(i<b?i:b)) return 3;
    }
    signal(SIGTRAP,trapped);
    endpoint(1,0);
    return 4;
}
"#;
    for o in [&base, &image] {
        support::run(o, driver);
    }
}

#[test]
fn checked_constraints_recover_aliases_and_predicates_without_hints() {
    let src = r#"
        pub fn remaining(room:usize,used:usize,cap:usize)->usize
            requires used<=cap,room==cap-used
            ensures result==room
        {return cap-used;}
        pub fn by_rank(a:usize,b:usize,x:usize,y:usize)->usize
            requires a>0,b>0
            ensures a<=b ==> result==x,a>b ==> result==y
        {
            if a-1<=b-1 {return x;}
            return y;
        }
    "#;
    let (base, image) = pair(src);
    let stripped = src
        .lines()
        .filter(|l| !l.contains("ensures"))
        .collect::<Vec<_>>()
        .join("\n");
    let (_, unhinted) = pair(&stripped);
    for name in ["remaining", "by_rank"] {
        assert!(code(&image, name).len() < code(&base, name).len(), "{name}");
        assert_eq!(code(&unhinted, name), code(&image, name));
        support::function(&image, name, true, &[]);
    }
    support::run(
        &image,
        r#"
W remaining(W,W,W), by_rank(W,W,W,W);
int main(void) {
    if (remaining(UINT64_MAX,0,UINT64_MAX)!=UINT64_MAX) return 1;
    if (remaining(0,UINT64_MAX,UINT64_MAX)) return 2;
    if (by_rank(2,2,10,20)!=10 || by_rank(UINT64_MAX,1,10,20)!=20) return 3;
    signal(SIGTRAP,trapped);
    remaining(1,7,9);
    return 4;
}
"#,
    );
    let edited = src
        .replace(",room==cap-used", "")
        .replace("a-1<=b-1", "a-1<b-1");
    let (authored, rejected) = pair(&edited);
    assert_eq!(code(&authored, "remaining"), code(&rejected, "remaining"));
    assert_ne!(code(&rejected, "by_rank"), code(&image, "by_rank"));
    support::run(
        &rejected,
        r#"
W remaining(W,W,W), by_rank(W,W,W,W);
int main(void) {
    return remaining(1,7,9)!=2 || by_rank(2,2,10,20)!=20;
}
"#,
    );
}

#[test]
fn checked_affine_paths_supply_replacements_and_simpler_tests() {
    let source = r#"
        pub fn payload(header:usize, start:usize, end:usize, free:usize)->usize
            requires start<=end, header<=end-start, free==end-start-header
        {
            let offset=start+header;
            return end-offset;
        }
        pub fn room(width:usize, whole:usize, gap:usize, n:usize)->usize
            requires width<=whole, gap==whole-width, n>=gap
        {return n-(whole-width);}
        pub fn ordered(x:usize,y:usize,bias:usize,lo:usize,hi:usize)->usize
            requires x<=100000000, y<=100000000, bias<=4096
        {
            if x*3+bias<=y*3+bias {return lo;}
            return hi;
        }
        pub fn by_rank(i:usize,j:usize,lo:usize,hi:usize)->usize
            requires i<=10000000, j<=10000000
        {
            if i*13<j*13 {return lo;}
            return hi;
        }
        pub fn overflow(i:usize,j:usize)->usize {
            if i*13<j*13 {return i;}
            return j;
        }
    "#;
    let (ordinary, searched) = pair(source);
    for name in ["payload", "room", "ordered", "by_rank"] {
        assert!(
            code(&searched, name).len() < code(&ordinary, name).len(),
            "{name}"
        );
    }
    for image in [&ordinary, &searched] {
        support::function(image, "overflow", true, &[]);
        let words = code(image, "overflow").as_chunks::<4>().0;
        let count = |mask: u32, opcode: u32| {
            words
                .iter()
                .filter(|w| u32::from_le_bytes(**w) & mask == opcode)
                .count()
        };
        assert_eq!(count(0xffe0fc00, 0x9b007c00), 2);
        assert_eq!(count(0xffe0fc00, 0x9bc07c00), 2);
        assert_eq!(count(0xff000000, 0xb5000000), 2);
    }
    support::run(
        &searched,
        r#"
W payload(W,W,W,W),room(W,W,W,W),ordered(W,W,W,W,W),by_rank(W,W,W,W),overflow(W,W);
int main(void) {
    W values[]={0,1,2,13,4095,4096,9999999,10000000};
    for (unsigned i=0;i<8;i++) for (unsigned j=0;j<8;j++) {
        W a=values[i],b=values[j];
        if (ordered(a,b,4096,5,6)!=(a<=b?5:6)) return 1;
        if (by_rank(a,b,5,6)!=(a<b?5:6)) return 2;
        if (payload(a,b,UINT64_MAX,UINT64_MAX-b-a)!=UINT64_MAX-b-a) return 3;
        if (room(a,UINT64_MAX,UINT64_MAX-a,UINT64_MAX)!=a) return 4;
        if (overflow(a,b)!=(a<b?a:b)) return 5;
    }
    W limit=UINT64_MAX/13;
    if (overflow(limit,limit-1)!=limit-1 || overflow(limit-1,limit)!=limit-1) return 6;
    signal(SIGTRAP,trapped);
    overflow(UINT64_MAX,0);
    return 7;
}
"#,
    );
    support::run(
        &searched,
        r#"
W overflow(W,W);
int main(void) {
    signal(SIGTRAP,trapped);
    overflow(0,UINT64_MAX/13+1);
    return 1;
}
"#,
    );
}

#[test]
fn nonunique_false_and_unsupported_goals_preserve_the_written_result() {
    let (base, image) = pair(
        r#"
        pub fn reserve(start:usize,count:usize,end:usize)->usize
            requires start<=end,count<=end-start
            ensures start<=result,result+count<=end
        {return end-count;}
        pub fn folded(n:usize)->usize requires n>0 ensures result==n%2
        {return n-1+1;}
    "#,
    );
    assert_eq!(code(&base, "reserve"), code(&image, "reserve"));
    assert!(code(&image, "folded").len() < code(&base, "folded").len());
    support::run(
        &image,
        r#"
W reserve(W,W,W), folded(W);
int main(void) {
    if (reserve(3,2,20)!=18 || reserve(0,0,UINT64_MAX)!=UINT64_MAX) return 1;
    if (folded(2)!=2 || folded(UINT64_MAX)!=UINT64_MAX) return 2;
    signal(SIGTRAP,trapped);
    folded(0);
    return 3;
}
"#,
    );
}

#[test]
fn discarded_checks_effects_and_error_returns_survive() {
    let (base, image) = pair(
        r#"
        pub fn discarded(x:usize,n:usize)->usize ensures result==x {
            if n<2 {let ignored=x+1; return x;}
            return x;
        }
        pub fn handled(x:usize)->(usize,error) {return (x+1-1,0);}
        pub fn written(xs:&mut [usize],v:usize)->usize ensures result==v {
            xs[0]=v;
            return v;
        }
        pub fn unchecked_sub(x:usize)->usize ensures result==x {return x-1+1;}
        pub fn guarded(x:usize)->usize requires x+1>0 {return x+1-1;}
    "#,
    );
    for name in ["discarded", "written"] {
        assert_eq!(code(&base, name), code(&image, name), "{name}");
    }
    for name in ["handled", "unchecked_sub"] {
        assert!(code(&image, name).len() < code(&base, name).len(), "{name}");
    }
    for name in ["discarded", "unchecked_sub", "guarded"] {
        support::function(&image, name, true, &[]);
    }
    support::run(
        &image,
        r#"
typedef struct {W value,error;} Result;
Result handled(W);
W discarded(W,W), written(W*,W,W), unchecked_sub(W);
int main(void) {
    W a[]={1,2};
    if (unchecked_sub(1)!=1 || unchecked_sub(UINT64_MAX)!=UINT64_MAX) return 4;
    if (written(a,2,7)!=7 || a[0]!=7 || a[1]!=2) return 1;
    Result ok=handled(UINT64_MAX-1), failed=handled(UINT64_MAX);
    if (ok.error || ok.value!=UINT64_MAX-1 || failed.value || failed.error!=75) return 2;
    if (discarded(UINT64_MAX,2)!=UINT64_MAX) return 5;
    signal(SIGTRAP,trapped);
    discarded(UINT64_MAX,1);
    return 3;
}
"#,
    );
    for call in ["unchecked_sub(0)", "guarded(UINT64_MAX)"] {
        support::run(
            &image,
            &format!(
                r#"
W unchecked_sub(W),guarded(W);
int main(void) {{
    signal(SIGTRAP,trapped);
    {call};
    return 1;
}}
"#
            ),
        );
    }
}

#[test]
fn shared_values_in_tests_and_results_need_word_bounds() {
    let source = r#"
        pub fn fits(width:usize, done:usize, proposed:usize)->usize
            requires done<=width
            ensures proposed<=width-done ==> result==proposed,
                proposed>width-done ==> result==width-done
        {
            if proposed<=width-done {return proposed;}
            return width-done;
        }
        pub fn bounded(x:usize,y:usize,a:usize,b:usize)->usize
            ensures x+1<=y ==> result==a, y<x+1 ==> result==b
        {
            if x==y {return b;}
            if x>y {return b;}
            return a;
        }
        pub fn higher(x:usize,y:usize,a:usize,b:usize)->usize
            ensures x>=y ==> result==a, x<y ==> result==b
        {
            if x==y {return a;}
            if x>y {return a;}
            return b;
        }
    "#;
    let (base, image) = pair(source);
    for name in ["fits", "higher"] {
        assert!(code(&image, name).len() < code(&base, name).len(), "{name}");
    }
    support::run(
        &image,
        r#"
W fits(W,W,W), bounded(W,W,W,W), higher(W,W,W,W);
int main(void) {
    W values[] = {0, 1, 2, 65535, 65536, UINT64_MAX-1, UINT64_MAX};
    for (unsigned i=0; i<7; i++) for (unsigned j=0; j<7; j++) {
        W n=values[i], m=values[j];
        if (bounded(n,m,11,12) != (n<m ? 11 : 12)) return 1;
        if (higher(n,m,11,12) != (n>=m ? 11 : 12)) return 2;
        if (n>=m) for (unsigned k=0; k<7; k++) {
            W x=values[k];
            if (fits(n,m,x)!=(x<=n-m ? x : n-m)) return 3;
        }
    }
    signal(SIGTRAP,trapped);
    fits(0,1,0);
    return 4;
}
"#,
    );
}

#[test]
fn word_identities_preserve_guards_partial_writes_and_error_exits() {
    let (ordinary, searched) = pair(
        r#"
        pub fn record(data:&mut [usize], start:usize, used:usize, end:usize)->usize
            requires data.len()>=2, used<=end, start==end-used
        {
            data[0]=start;
            let done=start+used;
            data[1]=done;
            return done;
        }
        pub fn slide(n:usize, a:usize, b:usize)->usize {
            return n.wrapping_add(a).wrapping_add(b).wrapping_sub(a);
        }
        pub fn append(out:&mut [usize], p:usize, n:usize)->(usize,error) {
            out[0]=p;
            let end=p+n;
            out[1]=end;
            return (end-n,0);
        }
        pub fn reread(data:&mut [usize], n:usize)->(usize,error) {
            let before=data[0];
            data[0]=n;
            return (data[0].wrapping_sub(before),0);
        }
        pub fn keep(a:usize,b:usize,c:usize)->usize {
            if a.wrapping_add(b)==c {return c.wrapping_sub(b);}
            return c;
        }
    "#,
    );
    for name in ["record", "slide"] {
        assert!(
            code(&searched, name).len() < code(&ordinary, name).len(),
            "{name}"
        );
    }
    let driver = r#"
typedef struct {W value,error;} Result;
W record(W*,W,W,W,W),slide(W,W,W),keep(W,W,W);
Result append(W*,W,W,W),reread(W*,W,W);
int main(void) {
    W values[]={0,1,2,4095,UINT32_MAX,INT64_MAX,UINT64_MAX-1,UINT64_MAX};
    for (unsigned i=0;i<8;i++) for (unsigned j=0;j<8;j++) {
        W a=values[i],b=values[j],xs[3]={13,14,15};
        if (record(xs,2,a,UINT64_MAX-a,UINT64_MAX)!=UINT64_MAX) return 1;
        if (xs[0]!=a || xs[1]!=UINT64_MAX || xs[2]!=15) return 2;
        for (unsigned k=0;k<8;k++) {
            W c=values[k];
            if (slide(a,b,c)!=a+c || keep(a,b,c)!=(a+b==c?a:c)) return 3;
        }
        Result z=reread(xs,1,b);
        if (z.error || z.value!=b-a || xs[0]!=b) return 4;
        for (W length=0;length<=2;length++) {
            xs[0]=13;xs[1]=14;
            W e=!length?34:b>UINT64_MAX-a?75:length==1?34:0;
            Result r=append(xs,length,a,b);
            if (r.error!=e || r.value!=(e?0:a)) return 5;
            if (xs[0]!=(length?a:13) || xs[1]!=(e?14:a+b) || xs[2]!=15) return 6;
        }
    }
    W out[2]={5,15};
    signal(SIGTRAP,trapped);
    record(out,2,3,5,9);
    return 7;
}
"#;
    for image in [&ordinary, &searched] {
        support::run(image, driver);
    }
}

#[test]
fn cached_word_substitutions_follow_guards_and_pipeline() {
    let source = r#"
        pub fn record(data:&mut [usize], start:usize, used:usize, end:usize)->usize
            requires data.len()>=2, used<=end, start==end-used
        {
            data[0]=start;
            let done=start+used;
            data[1]=done;
            return done;
        }
    "#;
    for linux in [true, false] {
        let mut cache = arm64::Cache::default();
        let mut options = arm64::Options { linux, ..options() };
        let module = build(source).unwrap();
        let first = cache.emit(&module, &options).unwrap().object;
        for text in [
            source.replace("start==", "start<="),
            source.replace("==end-used", "==used"),
            source.replace("return done;", "return used;"),
        ] {
            let edited = build(&text).unwrap();
            let object = cache.emit(&edited, &options).unwrap().object;
            assert_ne!(first, object);
            assert_eq!(object, arm64::emit(&edited, &options).unwrap());
        }
        for flag in [true, false, true] {
            options.ranges = flag;
            let bytes = cache.emit(&module, &options).unwrap().object;
            assert_eq!(bytes, arm64::emit(&module, &options).unwrap());
            if flag {
                assert_eq!(first, bytes);
            }
        }
    }
}

#[test]
fn decisions_are_total_over_guarded_and_unrestricted_words() {
    let (ordinary, searched) = pair(
        r#"
        pub fn kind(x:usize) -> usize
            requires x >= 10, x <= 127
            ensures result <= 9
        {
            if x < 8 {return 9;}
            if x >= 8 && x <= 22 {return 3;}
            if x >= 20 && x < 40 {return 3;}
            return 0;
        }
        pub fn letter(data:&[u8], at:usize)->usize {
            if at>=data.len() {return 0;}
            let x=data[at];
            if x>=97 && x<=122 || x>=65 && x<=90 {return 1;}
            return 0;
        }
        pub fn group(x:usize)->usize ensures result == 2 {
            if x==10 || x==11 || x==14 || x==15 {return 2;}
            if x>=18446744073709551614 {return 8;}
            return 7;
        }
        pub fn mark(xs:&mut [u8], x:usize)->error {
            xs[0]=7;
            if x<48 || x>57 {fail 22;}
            xs[1]=x-48;
            return 0;
        }
    "#,
    );
    for name in ["kind", "letter", "group"] {
        assert!(
            code(&searched, name).len() < code(&ordinary, name).len(),
            "{name}"
        );
    }
    let driver = r#"
W kind(W),letter(uint8_t*,W,W),group(W),mark(uint8_t*,W,W);
int main(void) {
    for (W x=0;x<256;x++) {
        if (x>=10 && x<=127 && kind(x)!=(x<40?3:0)) return 1;
        uint8_t bytes[2]={x,11};
        if (letter(bytes,1,0)!=((x>=97 && x<=122)||(x>=65 && x<=90))) return 2;
        if (letter(bytes,0,0) || letter(bytes,1,UINT64_MAX)) return 3;
        if (group(x)!=(x==10||x==11||x==14||x==15?2:7)) return 4;
        if (group(UINT64_MAX-x)!=(x<=1?8:7)) return 5;
        int digit = x>=48 && x<=57;
        for (W n=0;n<=2;n++) {
            bytes[0]=x;
            bytes[1]=11;
            if (mark(bytes,n,x)!=(!n?34:!digit?22:n==1?34:0)) return 6;
            if (bytes[0]!=(n?7:x) || bytes[1]!=(digit&&n==2?x-48:11)) return 7;
        }
    }
    signal(SIGTRAP,trapped);
    kind(9);
    return 8;
}
"#;
    for image in [&ordinary, &searched] {
        support::run(image, driver);
    }
}
