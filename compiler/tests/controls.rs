mod support;

use pel_compiler::{arm64, build};

fn rejected(source: &str, message: &str) {
    let e = build(source).expect_err(source);
    assert!(
        e.contains(message),
        "expected {message} for {source}, found {e}"
    );
}

fn example(s: &str) -> String {
    format!(
        "pub fn probe(x:usize) -> (usize,error) with alloc {{
        let mut a=allocate[u8](16)?;
        {s}
    }}"
    )
}

#[test]
fn permissions_follow_values() {
    for bad in [
        "let v=a[..];resize(a,32)?;return (v.len(),0);",
        "let v=a[..];a[0]=3;return (v[1],0);",
        "let mut v=a[..];let z=a[1];return (v[0]+z,0);",
        "let v=a[..];let mut w=v[1..];return (w.len(),0);",
        "let v=a[1..];if x==0 {resize(a,1)?;}return (v[0],0);",
        "let v=a[1..];for i in 0..x {let z=v[i];resize(a,i)?;}return (x,0);",
        "let v=a[1..];drop(a);return (v[0],0);",
        "let v=a[1..];let m=move(a);return (v[0],0);",
        "let mut v=a[1..];let mut w=v[..];v[0]=1;return (w[0],0);",
        "let mut v=a[1..];let w=v[..];v[0]=1;return (w[0],0);",
    ] {
        assert!(build(&example(bad)).is_err(), "{bad}");
    }
    for good in [
        "let v=a[..];let z=v[1];resize(a,32)?;return (z,0);",
        "let mut v=a[..];v[0]=4;let z=v[0];a[2]=3;return (z,0);",
        "let mut v=a[..];let mut w=v[1..];w[0]=4;return (v[1],0);",
        "for i in 0..x {let v=a[..];let z=v[i];resize(a,i)?;}return (x,0);",
        "let m=move(a);return (m.len(),0);",
        "let v=a[1..];if x==0 {return (v.len(),0);}resize(a,x)?;return (x,0);",
        "let mut v=a[1..];let w=v[..];let z=w[0];v[0]=1;return (z,0);",
    ] {
        build(&example(good)).unwrap_or_else(|e| panic!("{good} {e}"));
    }
}

#[test]
fn owners_move_once() {
    for bad in [
        "drop(a);return (a.len(),0);",
        "drop(a);drop(a);return (0,0);",
        "let b=move(a);return (a[0],0);",
        "let b=move(a);resize(a,32)?;return (b[0],0);",
        "let b=move(a);let c=move(a);return (b[0]+c[1],0);",
    ] {
        rejected(&example(bad), "moved or released");
    }
    for good in [
        "if x==0 {drop(a);}return (x,0);",
        "while x==1 {let b=move(a); break;}return (x,0);",
        "if x==0 {let b=move(a);} else {a[0]=7;}return (x,0);",
        "while x==1 {if x==2{drop(a);break;}continue;}return (x,0);",
    ] {
        build(&example(good)).unwrap_or_else(|e| panic!("{good} {e}"));
    }
    for bad in [
        "if x==0 {drop(a);}return (a.len(),0);",
        "if x==0 {drop(a);}drop(a);return (0,0);",
        "if x==0 {drop(a);}let b=move(a);return (b.len(),0);",
        "if x==0 {let b=move(a);}resize(a,3)?;return (0,0);",
        "if x==0 {let b=move(a);}else{a[0]=6;}return (a[0],0);",
        "while x==1 {let b=move(a);}return (x,0);",
        "while x==1 {if x==2 {drop(a);continue;}}return (x,0);",
        "while x==1 {drop(a);break;}return (a.len(),0);",
    ] {
        rejected(&example(bad), "moved or released");
    }
    build(&example(
        "if x==0 {drop(a);return (0,0);}let b=move(a);return (b[0],0);",
    ))
    .unwrap();
}

#[test]
fn pending_expression_views_remain_live() {
    let helpers = "fn split(a:&mut Buffer[u8],v:&[u8])->usize{return v.len();}
        fn change(a:&mut Buffer[u8])->(usize,error) with alloc {resize(a,42)?;return (1,0);}
        fn consume(v:&[u8],x:usize)->usize{return v.len()+x;}
        fn pair(x:&mut [u8],y:&mut [u8])->usize{return x.len()+y.len();}
        fn twice(x:&mut Buffer[u8],y:&mut Buffer[u8])->usize{return x.len()+y.len();}";
    for s in [
        "return (split(a,a[..]),0);",
        "return (twice(a,a),0);",
        "return (pair(a,a),0);",
        "return (consume(a,change(a)?),0);",
        "a[0]=change(a)?;return (x,0);",
        "return (a[change(a)?],0);",
        "return (a[..change(a)?].len(),0);",
    ] {
        rejected(&format!("{helpers}{}", example(s)), "conflict");
    }
    build(&format!(
        "{helpers}{}",
        example("let y=change(a)?;return (consume(a,y),0);")
    ))
    .unwrap();
}

#[test]
fn contracts_are_pure_and_scoped() {
    for source in [
        "pub fn f(x:usize)->usize ensures missing==x{return x;}",
        "pub fn f(x:usize)->usize ensures old(result)==x{return x;}",
        "pub fn f(x:usize)->usize ensures x+1{return x;}",
        "pub fn f(x:usize)->usize ensures old(old(x))==x{return x;}",
        "pub fn f(x:usize)->usize requires old(x)==x{return x;}",
        "pub fn f(x:usize)->usize ensures forall x in 0..x: x<x{return x;}",
        "pub fn f(x:usize)->usize ensures forall j in 0..x: j+1{return x;}",
        "pub fn f(x:usize)->usize ensures forall j in 0..x: j<x, j<x{return x;}",
        "pub fn f(x:usize)->usize requires result==x{return x;}",
        "pub fn f(x:&mut [u8])->error with io requires read(0,x)?==0{return 0;}",
        "pub fn f(x:&mut [u8])->error with io ensures write(1,x)?==0{return 0;}",
        "pub fn f(x:usize)->usize ensures error==0{return x;}",
    ] {
        assert!(build(source).is_err(), "{source}");
    }
    build(include_str!("../programs/access.pel")).unwrap();
}

#[test]
fn internal_checks_are_retained() {
    let graph = build(
        "pub fn get(x:usize)->usize requires x<3 {return x;}
        pub fn proxy(x:usize)->usize{return get(x);}
        pub fn other(x:usize)->usize requires x>0{return x;}",
    )
    .unwrap();
    let checked = arm64::compile(&graph, &Default::default()).unwrap();
    support::function(&checked, "other", true, &[]);
    let image = arm64::compile(
        &graph,
        &arm64::Options {
            assume_inputs: true,
            ..Default::default()
        },
    )
    .unwrap();
    support::function(&image, "get", true, &[]);
    support::function(&image, "proxy", false, &["get"]);
    support::function(&image, "other", false, &[]);
    support::run(
        &image,
        r#"
W proxy(W);
W other(W);
int main(void) {
    if (proxy(2) != 2 || other(7) != 7) return 1;
    signal(SIGTRAP, trapped);
    proxy(3);
    return 2;
}
"#,
    );
}

#[test]
fn postconditions_cannot_supply_optimization_facts() {
    let text = "pub fn f(x:usize)->usize ensures result==0{return x;}";
    let a = build(text).unwrap();
    let b = build(&text.replace("ensures result==0", "")).unwrap();
    let options = arm64::Options {
        assume_inputs: true,
        ..Default::default()
    };
    assert_eq!(
        arm64::emit(&a, &options).unwrap(),
        arm64::emit(&b, &options).unwrap()
    );
}

#[test]
fn inlined_edges_preserve_cycles_and_faults() {
    let m = build(
        r#"
        fn spiral(a:usize, b:usize, c:usize, count:usize) -> usize {
            let mut x = a;
            let mut y = b;
            let mut z = c;
            for i in 0..count {
                if i == 4 { continue; }
                let old = x;
                x = y;
                y = z;
                z = old;
            }
            return x ^ (y >> 1) ^ (z >> 2);
        }
        fn next(n:usize) -> (usize,error) { return (n+1,0); }
        pub fn entry(n:usize) -> (usize,error) {
            let count = next(n)?;
            return (spiral(n,101,17,count),0);
        }
    "#,
    )
    .unwrap();
    let image = arm64::compile(&m, &Default::default()).unwrap();
    assert_eq!(image.functions.len(), 1);
    support::run(
        &image,
        r#"
typedef struct { W value, error; } Result;
Result entry(W);
int main(void) {
    for (W i=0; i<300; ++i) {
        Result r=entry(i);
        W v[]={i,101,17};
        W k=(i+1-(i>=4))%3;
        if (r.error || r.value!=(v[k]^(v[(k+1)%3]>>1)^(v[(k+2)%3]>>2))) return 1;
    }
    if (entry(UINT64_MAX).error!=75) return 2;
    return 0;
}
"#,
    );
}

#[test]
fn partial_slice_checks_reject_each_unproved_bound() {
    let m = build(
        r#"
        pub fn len_from(data:&[u8], offset:usize, n:usize) -> (usize,error) {
            return (data[offset..offset+n].len(),0);
        }
        pub fn len_to(data:&[u8], offset:usize) -> (usize,error) {
            return (data[offset..data.len()].len(),0);
        }
    "#,
    )
    .unwrap();
    let image = arm64::compile(
        &m,
        &arm64::Options {
            ranges: true,
            ..Default::default()
        },
    )
    .unwrap();
    support::run(
        &image,
        r#"
typedef struct { W value, error; } Result;
Result len_from(const uint8_t *, W, W, W);
Result len_to(const uint8_t *, W, W);
int main(void) {
    uint8_t data[37]={0};
    for (W i=0; i<64; ++i) {
        Result x=len_to(data,37,i);
        if (i>37 ? x.error!=34 : (x.error || x.value!=37-i)) return 1;
        for (W n=0; n<64; ++n) {
            Result y=len_from(data,37,i,n);
            if (i+n>37 ? y.error!=34 : (y.error || y.value!=n)) return 2;
        }
    }
    return len_from(data,37,1,UINT64_MAX).error!=75;
}
"#,
    );
}
