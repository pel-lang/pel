pub mod support;
use pel_compiler::{arm64, build, object::Object};

const HELPERS: &str = r#"
    fn reduce(k: usize, span: usize) -> usize { return k % span; }
    fn next(x: usize, y: usize, n: usize) -> usize { return (x + y) % n; }
    fn maybe(k: usize, span: usize) -> (usize,error) { return (k % span,0); }
    fn fetch(data: &[u8], p: usize) -> usize { return data[p]; }

    pub fn forwarded(p: usize, d: usize, n: usize) -> usize
        requires p < n, d <= n, n <= 9223372036854775808
    { return next(d, p, n); }

    pub fn composed(p: usize, d: usize, n: usize) -> usize
        requires p < n, d <= n, n <= 9223372036854775808
    { return reduce(p+d, n); }

    pub fn bounded(x: usize, y: usize) -> usize requires x < y { return reduce(x,y); }
    pub fn guarded(x: usize,y: usize) -> usize {
        if x >= y { return 0; }
        return reduce(x,y);
    }
    pub fn mixed(x: usize,y: usize) -> usize requires y > 0 {
        if x < y { return reduce(x,y); }
        return reduce(x,y);
    }
    pub fn arbitrary(x: usize,y: usize) -> usize requires y > 0 { return reduce(x,y); }
    pub fn promised(x: usize,y: usize) -> usize requires y > 0 ensures x < y { return reduce(x,y); }
    pub fn overwritten(x: usize,y: usize) -> usize requires y > 0 {
        let mut k = x;
        if k < y { k = 97; }
        return reduce(k,y);
    }
    pub fn replaced(x: usize,y: usize) -> usize requires x < y {
        let mut k = x;
        k = 101;
        return reduce(k,y);
    }
    pub fn unsafe_width(x: usize,y: usize) -> (usize,error) { return (maybe(x,y)?,0); }
    pub fn outside(x: usize,y: usize) -> usize { return reduce(x,y); }
    pub fn sum(x: usize, y: usize, n: usize) -> usize requires x < n, y <= n {
        return next(x,y,n);
    }
    pub fn lookup(data: &[u8], p: usize) -> usize {
        if p < data.len() { return fetch(data,p); }
        return 0;
    }
    pub fn loose(data: &[u8], p: usize) -> usize {
        if p <= data.len() { return fetch(data,p); }
        return 0;
    }
"#;

fn divisions(image: &Object, name: &str) -> usize {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .filter(|word| u32::from_le_bytes(**word) & 0xffe0fc00 == 0x9ac00800)
        .count()
}

#[test]
fn only_the_selected_call_inherits_the_bounds() {
    let module = build(HELPERS).unwrap();
    for ranges in [false, true] {
        let options = arm64::Options {
            linux: cfg!(target_os = "linux"),
            ranges,
            ..Default::default()
        };
        let image = arm64::compile(&module, &options).unwrap();
        for name in ["forwarded", "composed", "bounded", "guarded"] {
            assert_eq!(divisions(&image, name), usize::from(!ranges), "{name}");
        }
        assert_eq!(divisions(&image, "mixed"), if ranges { 1 } else { 2 });
        for name in [
            "arbitrary",
            "promised",
            "overwritten",
            "replaced",
            "unsafe_width",
            "outside",
        ] {
            assert_eq!(divisions(&image, name), 1, "{name}");
        }
        support::function(&image, "loose", true, &[]);
        support::function(&image, "outside", true, &[]);
        support::run(
            &image,
            r#"
#include <assert.h>
typedef struct { W value,error; } Pair;
W forwarded(W,W,W);
W composed(W,W,W);
W bounded(W,W);
W guarded(W,W);
W mixed(W,W);
W arbitrary(W,W);
W promised(W,W);
W overwritten(W,W);
W replaced(W,W);
Pair unsafe_width(W,W);
W lookup(const uint8_t*,W,W);
W loose(const uint8_t*,W,W);
int main(void) {
    uint8_t a[] = {3,2,7,9,3,1};
    for (W i=0;i<sizeof a+2;i++) {
        assert(lookup(a,sizeof a,i)==(i<sizeof a?a[i]:0));
        if(i!=sizeof a) assert(loose(a,sizeof a,i)==(i<sizeof a?a[i]:0));
    }
    for (W n=1;n<=64;n++) {
        for (W x=0;x<n;x++) {
            for(W y=0;y<=n;y++) {
                assert(composed(x,y,n)==(x+y)%n);
                assert(forwarded(x,y,n)==(x+y)%n);
            }
            assert(bounded(x,n)==x && overwritten(x,n)==97%n && replaced(x,n)==101%n);
        }
        for(W k=0;k<4*n;k++) {
            assert(mixed(k,n)==k%n && arbitrary(k,n)==k%n && promised(k,n)==k%n);
            assert(guarded(k,n)==(k<n?k:0));
            Pair p=unsafe_width(k,n);
            assert(!p.error && p.value==k%n);
        }
        assert(unsafe_width(n,0).error);
    }
    W half=UINT64_C(1)<<63;
    assert(composed(half-1,half,half)==half-1);
    assert(forwarded(half-1,half,half)==half-1);
    assert(mixed(UINT64_MAX,5)==0 && promised(UINT64_MAX,7)==1);
    return 0;
}
"#,
        );
        for call in [
            "outside(7,0)",
            "sum(UINT64_MAX-1,2,UINT64_MAX)",
            "bounded(7,7)",
            "loose(0,0,0)",
        ] {
            support::run(
                &image,
                &format!(
                    r#"
W outside(W,W);
W sum(W,W,W);
W bounded(W,W);
W loose(const uint8_t*,W,W);
int main(void) {{
    signal(SIGTRAP,trapped);
    {call};
    return 2;
}}
"#
                ),
            );
        }
    }
}

#[test]
fn changing_a_site_recomputes_the_embedded_body() {
    let original = build(HELPERS).unwrap();
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    let mut cache = arm64::Cache::default();
    let first = cache.emit(&original, &options).unwrap();
    for edit in [
        HELPERS.replace(
            "requires x < y { return reduce(x,y); }",
            "requires y > 0 { return reduce(x,y); }",
        ),
        HELPERS.replace("return reduce(x,y);", "return reduce(y,x);"),
        HELPERS.replace("return k % span;", "return k / span;"),
        HELPERS.replace("if x < y { return reduce", "if x <= y { return reduce"),
    ] {
        let module = build(&edit).unwrap();
        let changed = cache.emit(&module, &options).unwrap();
        assert_ne!(changed.object, first.object);
        assert_eq!(changed.object, arm64::emit(&module, &options).unwrap());
        assert_eq!(
            cache.emit(&original, &options).unwrap().object,
            first.object
        );
    }
}

const LIMITS: &str = r#"
    fn clip(n:usize,cap:usize) -> usize
        requires cap>0
        ensures result<cap
    {
        if n<cap {return n;}
        return 0;
    }
    fn indirect(cap:usize,n:usize) -> usize
        requires cap>0
        ensures result<cap
    { return clip(n,cap); }
    fn claim(n:usize,cap:usize) -> usize
        requires cap>0
        ensures result<cap
    {
        if n<cap { return 0; }
        return n;
    }
    fn minimum(a:usize,b:usize) -> usize
        ensures a<=b ==> result==a, a>b ==> result==b
    {
        if a<=b { return a; }
        return b;
    }
    fn prefix(data:&[u8],n:usize) -> &[u8]
        ensures n<data.len() ==> result.len()==n,
            n>=data.len() ==> result.len()==data.len()
    {
        if n<data.len() {return data[..n];}
        return data;
    }
    fn incorrect(data:&[u8],n:usize) -> &[u8]
        ensures result.len()<=n
    {
        if n<data.len() { return data; }
        return data[..0];
    }
    pub fn clamp(n:usize,cap:usize) -> usize requires cap>0 {
        return indirect(cap,n)%cap;
    }
    pub fn free_bytes(a:usize,b:usize) -> usize {return b-minimum(a,b);}
    pub fn wrapped(a:usize,b:usize) -> usize requires b>0 {return minimum(a,b)%b;}
    pub fn trailing(data:&[u8],n:usize) -> usize {
        let part=prefix(data,n);
        return data.len()-part.len();
    }
    pub fn missing(data:&[u8],n:usize) -> usize {
        let part=prefix(data,n);
        return n-part.len();
    }
    pub fn offer(n:usize,cap:usize) -> usize requires cap>0 {
        return claim(n,cap)%cap;
    }
    pub fn leak(data:&[u8],n:usize) -> usize requires n>0 {
        let part=incorrect(data,n);
        return part.len()%n;
    }
    pub fn update(a:usize,b:usize) -> usize requires a>0,b>0 {
        let mut n=a;
        let x=clip(23,n);
        n=b;
        return x%n;
    }
"#;

#[test]
fn a_bound_must_hold_on_every_normal_return() {
    let module = build(LIMITS).unwrap();
    for ranges in [false, true] {
        let options = arm64::Options {
            linux: cfg!(target_os = "linux"),
            ranges,
            ..Default::default()
        };
        let image = arm64::compile(&module, &options).unwrap();
        for name in ["clamp", "wrapped"] {
            assert_eq!(divisions(&image, name), usize::from(!ranges), "{name}");
        }
        for name in ["offer", "leak", "update"] {
            assert_eq!(divisions(&image, name), 1, "{name}");
        }
        for name in ["free_bytes", "trailing", "missing"] {
            support::function(&image, name, !ranges, &[]);
        }
        support::run(
            &image,
            r#"
#include <assert.h>
W clamp(W,W);
W free_bytes(W,W);
W wrapped(W,W);
W offer(W,W);
W update(W,W);
W trailing(const uint8_t*,W,W);
W missing(const uint8_t*,W,W);
W leak(const uint8_t*,W,W);
int main(void) {
    uint8_t data[65]={0};
    for (W n=0;n<=64;n++) {
        for(W cap=0;cap<=65;cap++) {
            W take=n<cap?n:cap;
            assert(free_bytes(n,cap)==cap-take);
            assert(trailing(data,n,cap)==n-take);
            assert(missing(data,n,cap)==cap-take);
            if (!cap) continue;
            assert(wrapped(n,cap)==take%cap);
            assert(clamp(n,cap)==(n<cap?n:0));
            assert(offer(n,cap)==(n<cap?0:n%cap));
            assert(leak(data,n,cap)==(n<=cap?0:n%cap));
            if (n) assert(update(n,cap)==(n<=23?0:23%cap));
        }
    }
    assert(free_bytes(UINT64_MAX,0)==0);
    assert(missing(data,1,UINT64_MAX)==UINT64_MAX-1);
    return 0;
}
"#,
        );
    }
}
