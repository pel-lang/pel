pub mod support;
use pel_compiler::{arm64, build, object::Object, range};

const ARITHMETIC: &str = r#"
    pub fn wrap(pos:usize,step:usize,width:usize) -> usize
        requires pos<width, step<=width, width<=9223372036854775808
        ensures result==(pos+step)%width
    { return (pos+step)%width; }

    pub fn count(pos:usize,step:usize,width:usize) -> usize
        requires pos<width, step<=width, width<=9223372036854775808
    { return (pos+step)/width; }

    pub fn slot(n:usize,d:usize) -> usize
        requires d>0, 4*d<=n, n<6*d
    { return n%d; }

    pub fn page(n:usize,d:usize) -> usize
        requires d>0, 4*d<=n, n<6*d
    { return n/d; }

    pub fn pieces(n:usize,d:usize)->usize requires d>0, 3*d<=n, n<4*d {return n/d;}
    pub fn partial(n:usize,d:usize)->usize requires n<d {return n%d;}
    pub fn local_count(n:usize,d:usize)->usize {
        if d<=n { return 7; }
        return n/d;
    }

    pub fn byte_at(data:&[u8], n:usize)->usize requires data.len()>0 {
        return data[n%data.len()];
    }

    pub fn outside(n:usize,d:usize)->(usize,error) {
        return (n%d,0);
    }
    pub fn promised(n:usize,d:usize)->usize requires d>0 ensures n<d {return n%d;}
    pub fn optional(n:usize,d:usize)->usize requires d>0, n<d || n==99 {return n%d;}
    pub fn branch(n:usize,d:usize)->usize requires d>0 {
        let mut x=n;
        if n<d {x=99;}
        return x%d;
    }
"#;

fn divides(image: &Object, name: &str) -> bool {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .any(|x| u32::from_le_bytes(*x) & 0xffe0fc00 == 0x9ac00800)
}

#[test]
fn the_quotient_is_a_consequence_of_successful_checks() {
    let module = build(ARITHMETIC).unwrap();
    for (name, interval) in [
        ("wrap", "0..=1"),
        ("page", "4..=5"),
        ("pieces", "3..=3"),
        ("partial", "0..=0"),
    ] {
        let g = &module.graphs[module.find(name).unwrap()];
        let report = range::plan(g).report(g);
        assert!(
            report.contains(&format!("quotient in {interval}")),
            "{report}"
        );
    }
    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                linux: cfg!(target_os = "linux"),
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        for name in [
            "wrap",
            "count",
            "slot",
            "page",
            "pieces",
            "partial",
            "local_count",
        ] {
            assert_eq!(divides(&image, name), !ranges, "{name}");
        }
        for name in ["byte_at", "promised", "optional", "branch", "outside"] {
            assert!(divides(&image, name), "{name}");
        }
        support::run(
            &image,
            r#"
#include <assert.h>
typedef struct {W value,error;} Pair;
W wrap(W,W,W);
W count(W,W,W);
W page(W,W);
W slot(W,W);
W pieces(W,W);
W partial(W,W);
W local_count(W,W);
W byte_at(const uint8_t *,W,W);
Pair outside(W,W);
W promised(W,W);
W optional(W,W);
W branch(W,W);
int main(void) {
    uint8_t data[]={2,3,4,5,6};
    for (W d=1;d<=64;d++) {
        for(W n=0;n<d;n++) {
            for(W k=0;k<=d;k++) {
                assert(wrap(n,k,d)==(n+k)%d);
                assert(count(n,k,d)==(n+k)/d);
            }
            assert(pieces(3*d+n,d)==3 && partial(n,d)==n);
            assert(local_count(n,d)==0 && local_count(d,n)==7);
            assert(branch(n,d)==99%d);
        }
        for(W n=4*d;n<6*d;n++) {
            assert(slot(n,d)==n%d && page(n,d)==n/d);
            assert(byte_at(data,5,n)==data[n%5]);
            assert(branch(n,d)==n%d);
        }
        assert(optional(99,d)==99%d && promised(99,d)==99%d);
    }
    W half=UINT64_C(1)<<63;
    assert(wrap(half-1,half,half)==half-1 && count(half-1,half,half)==1);
    assert(wrap(half-1,1,half)==0 && wrap(0,0,half)==0);
    Pair fault=outside(UINT64_MAX,0);
    assert(fault.error!=0);
    assert(outside(UINT64_MAX,1).value==0);
    assert(partial(UINT64_MAX-1,UINT64_MAX)==UINT64_MAX-1);
    return 0;
}
"#,
        );
    }
}

#[test]
fn remainders_carry_the_bound_but_still_need_a_divisor() {
    let m = build("pub fn pick(s:&[u8], x:usize) -> (usize,error) { return (s[x%s.len()],0); }")
        .unwrap();
    let graph = &m.graphs[m.find("pick").unwrap()];
    let plan = range::plan(graph);
    assert_eq!(plan.decisions.len(), 2);
    assert!(!plan.decisions[0].justified());
    assert!(plan.decisions[1].justified());
}

const STRIDES: &str = r#"
    pub fn row(q:usize,d:usize,r:usize)->usize
        requires q<=4294967295, d<=4294967295, r<d
        ensures result == (q*d+r)/d
    {
        let start=d*q;
        let offset=r+start;
        return offset/d;
    }

    pub fn column(q:usize,d:usize,r:usize)->usize
        requires r<d, d<=4294967295, q<=4294967295
        ensures result == (q*d+r)%d
    {return (q*d+r)%d;}

    pub fn shift(q:usize,d:usize,r:usize,step:usize)->usize
        requires q<4294967295, d<=4294967295, r<d, step<=d
    {return (q*d+r+step)%d;}

    pub fn line(q:usize,d:usize,r:usize,step:usize)->usize
        requires q<4294967295, d<=4294967295, r<d, step<=d
    {return (d*q+(r+step))/d;}

    pub fn start(q:usize,d:usize)->(usize,error) requires d>0 {return ((q*d)%d,0);}

    pub fn unbounded(q:usize,d:usize,r:usize)->(usize,error)
        requires r<d
    {return ((d*q+r)/d,0);}

    pub fn different(q:usize,d:usize,r:usize,b:usize)->(usize,error)
        requires r<d, b>0
    {return ((q*d+r)/b,0);}

    pub fn uncertain(q:usize,d:usize,r:usize)->(usize,error)
        requires d>0
    {return ((q*d+r)%d,0);}

    pub fn replaced(q:usize,d:usize,r:usize,b:usize)->(usize,error)
        requires d>0, r<d
    {
        let mut n=q*d;
        if b>0 { n=b; }
        return ((n+r)/d,0);
    }
"#;

#[test]
fn product_witnesses_observe_checked_success_and_control_flow() {
    let module = build(STRIDES).unwrap();
    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                linux: cfg!(target_os = "linux"),
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        for name in ["row", "column", "shift", "line", "unbounded", "start"] {
            assert_eq!(divides(&image, name), !ranges, "{name}");
        }
        for name in ["different", "uncertain", "replaced"] {
            assert!(divides(&image, name), "{name}");
        }
        support::run(
            &image,
            r#"
#include <assert.h>
typedef struct { W value,error; } Pair;
W row(W,W,W);
W column(W,W,W);
W shift(W,W,W,W);
W line(W,W,W,W);
Pair start(W,W);
Pair unbounded(W,W,W);
Pair different(W,W,W,W);
Pair uncertain(W,W,W);
Pair replaced(W,W,W,W);
int main(void) {
    W operands[] = {1,2,3,9,123,65536,UINT32_MAX-1,UINT32_MAX};
    for(size_t i=0;i<sizeof operands/sizeof *operands;i++) {
        W d=operands[i];
        for(size_t j=0;j<sizeof operands/sizeof *operands;j++) {
            W q=operands[j];
            W r=q%d;
            assert(row(q,d,r)==q && column(q,d,r)==r);
            assert(uncertain(q,d,q).value==(d*q+q)%d);
            assert(different(q,d,r,q).value==(q*d+r)/q);
            assert(replaced(q,d,r,0).value==q);
            assert(replaced(q,d,r,q).value==(q+r)/d);
            W steps[]={0,1,d-r,d};
            for(size_t k=0;k<4;k++) {
                W x=(q-1)*d+r+steps[k];
                assert(shift(q-1,d,r,steps[k])==x%d);
                assert(line(q-1,d,r,steps[k])==x/d);
            }
        }
    }
    assert(unbounded(UINT64_MAX,1,0).value==UINT64_MAX);
    assert(unbounded(UINT64_MAX,2,1).error!=0);
    assert(unbounded(1,UINT64_MAX,1).error!=0);
    assert(start(UINT64_MAX,2).error!=0);
    Pair p=start(UINT64_MAX,1);
    assert(!p.error && !p.value);
    return 0;
}
"#,
        );
    }
}
