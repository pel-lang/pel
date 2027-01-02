pub mod support;

use pel_compiler::{arm64, build};

const PROGRAM: &str = r#"
struct Sample { mark: u8, n: u16, delta:i32, live:bool, tail:usize }
struct Cursor { count:&mut usize, seen:&mut bool, data:&mut Buffer[u8] }

fn increment(x:&mut u16)->error {
    x=x+1;
    if x==19 {fail 45;}
    return 0;
}

fn adjust(n:&mut i32, live:&mut bool)->error {
    n=n-2;
    live=!live;
    return 0;
}

fn edit(row:&mut Sample)->error {
    adjust(row.delta,row.live)?;
    return increment(row.n);
}

fn apply[T, step:fn(&mut T)->error](target:&mut T)->error {
    return step(target);
}

fn discard[T](v:&mut T)->T with alloc {
    return take(v);
}

fn run[T](action:fn(&mut T)->error, state:&mut T)->error {
    return action(state);
}

fn produce(c:&mut Cursor)->error with alloc {
    resize(c.data,c.count+1)?;
    c.data[c.count]=c.count;
    c.seen=true;
    c.count=c.count+1;
    return 0;
}

fn fill(out:&mut Buffer[u8])->error with alloc {
    resize(out,3)?;
    out[1]=13;
    return 0;
}

fn length[T](x:&T)->usize {return x.len();}

pub fn exercise(n:usize)->(usize,error) with alloc {
    let mut row=Sample{mark:209,n:n,delta:-3,live:false,tail:1919};
    match try apply[fn edit](row) {
        ok {if n==18 {fail 1;}}
        error(e) {if n!=18 || e!=45 {fail 2;}}
    }
    if row.n!=n+1 || row.delta!=-5 || !row.live || row.mark!=209 || row.tail!=1919 {fail 3;}
    let op:fn(&mut u16)->error=fn increment;
    match try run(op,row.n) {
        ok {if n==17 {fail 4;}}
        error(e) {if n!=17 || e!=45 {fail 5;}}
    }
    if row.n!=n+2 || row.mark!=209 || row.delta!=-5 {fail 6;}
    let mut rows=allocate[Sample](3)?;
    rows[1]=row;
    adjust(rows[1].delta,rows[1].live)?;
    if rows[1].delta!=-7 || rows[1].live || rows[1].tail!=1919 || rows[1].n!=n+2 {fail 7;}
    if rows[0].tail!=0 || rows[2].n!=0 {fail 8;}
    let mut bytes=allocate[u8](0)?;
    let mut count=0;
    let mut flag=false;
    for i in 0..n {produce(Cursor{seen:flag,data:bytes,count:count})?;}
    if length(bytes)!=n || count!=n || flag!=(n!=0) {fail 9;}
    let old=discard(bytes);
    if bytes.len()!=0 || old.len()!=n {fail 10;}
    for i in 0..n {if old[i]!=i {fail 11;}}
    apply_alloc[fn fill](bytes)?;
    if bytes.len()!=3 || bytes[1]!=13 {fail 13;}
    return (row.n,0);
}

fn apply_alloc[T, step:fn(&mut T)->error with alloc](target:&mut T)->error with alloc {
    return step(target);
}
"#;

#[test]
fn typed_places_survive_calls_propagation_and_reallocation() {
    let module = build(PROGRAM).unwrap();
    for abi in [arm64::Abi::Fields, arm64::Abi::Mixed, arm64::Abi::Indirect] {
        let options = arm64::Options {
            abi,
            ranges: true,
            hooks: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for machine in [
            arm64::compile(&module, &options).unwrap(),
            arm64::compile_without_search(&module, &options).unwrap(),
        ] {
            support::run(
                &machine,
                concat!(
                    include_str!("host.h"),
                    r#"
typedef struct { W value, code; } Result;
extern Result exercise(W);
int main(void) {
    for(W n=0;n<65;n++) {
        reset(0);
        Result out=exercise(n);
        clean();
        require(!out.code && out.value==n+2);
    }
    for(W f=1;f<=9;f++) {
        reset(f);
        Result out=exercise(12);
        clean();
        require(out.code==12);
    }
    return 0;
}
"#
                ),
            );
        }
    }
}

fn rejected(body: &str, reason: &str) {
    let why = build(body).expect_err(body);
    assert!(why.contains(reason), "{why}\n{body}");
}

#[test]
fn mutable_arguments_require_the_exact_live_place() {
    let set = "fn set(x:&mut u16)->error {x=21;return 0;}";
    for (source, reason) in [
        ("fn f(x:u16)->error {return set(x);}", "editable place"),
        (
            "fn f(x:&mut u8)->error {return set(x);}",
            "expected &mut u16",
        ),
        ("fn f()->error {return set(2);}", "editable place"),
        (
            "fn f(x:&mut [u8])->error {return set(x[0: be u16]);}",
            "encoded byte field",
        ),
        ("fn f(x:&[u16])->error {return set(x[0]);}", "shared slice"),
        (
            "fn f(x:&mut [i16])->error {return set(x[0]);}",
            "different borrowed element type",
        ),
        ("fn f(x:&u16)->error {return set(x);}", "editable place"),
        ("fn f(x:&mut u16)->&mut u16{return x;}", "indexed element"),
        ("pub fn f(x:&mut usize)->usize{return x;}", "public ABI"),
        (
            "fn f(x:&mut u16)->error with alloc{return parallel(set(x),set(x));}",
            "conflicting arguments",
        ),
        (
            "fn f(x:&mut [u16])->error with alloc{return parallel(set(x[0]),set(x[0]));}",
            "conflicting arguments",
        ),
    ] {
        rejected(&format!("{set}{source}"), reason);
    }
    rejected(
        "struct Row{x:usize} fn edit(r:&mut Row,x:&mut usize)->error {return 0;}
        fn test(r:&mut Row)->error{return edit(r,r.x);}",
        "conflicting arguments",
    );
    rejected(
        "fn edit(x:&mut u8,b:&mut Buffer[u8])->error {return 0;}
        fn test(b:&mut Buffer[u8])->error{return edit(b[0],b);}",
        "conflicting arguments",
    );
    rejected(
        "fn edit(x:&mut u8)->error {x=1;return 0;}
        fn test(b:&mut Buffer[u8])->error {let old=b[..]; edit(b[0])?; return old.len();}",
        "live view",
    );
}

#[test]
fn independent_workers_can_share_source_and_reuse_outputs_after_join() {
    let source = r#"
        struct Part { data:&[u8], total:&mut usize, output:&mut Buffer[u8] }
        fn transform(p:&mut Part)->error with alloc {
            resize(p.output,p.data.len())?;
            for i in 0..p.data.len() {
                p.total=p.total+p.data[i];
                p.output[i]=p.data[i]^1;
            }
            return 0;
        }
        fn extend(b:&mut Buffer[u8],n:&mut usize)->error with alloc {
            resize(b,b.len()+1)?;
            n=n+b.len();
            return 0;
        }
        pub fn pair(data:&[u8])->(usize,error) with alloc {
            let mut a=0;
            let mut b=7;
            let mut left=allocate[u8](0)?;
            let mut right=allocate[u8](0)?;
            parallel(transform(Part{data:data,total:a,output:left}),
                     transform(Part{data:data,total:b,output:right}))?;
            parallel(extend(left,b),extend(right,a))?;
            if b!=a+7 || left.len()!=data.len()+1 || right.len()!=left.len() {fail 1;}
            for i in 0..data.len() {
                if left[i]!=right[i] || left[i]!=(data[i]^1) {fail 2;}
            }
            return (a+b,0);
        }
    "#;
    let module = build(source).unwrap();
    for (from, to) in [
        ("total:b", "total:a"),
        ("output:right", "output:left"),
        ("extend(right,a)", "extend(left,a)"),
    ] {
        rejected(&source.replace(from, to), "conflicting arguments");
    }
    for abi in [arm64::Abi::Fields, arm64::Abi::Mixed, arm64::Abi::Indirect] {
        let opt = arm64::Options {
            abi,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        };
        for make in [arm64::compile, arm64::compile_without_search] {
            let image = make(&module, &opt).unwrap();
            support::run(
                &image,
                r#"
typedef struct { W value, code; } Result;
extern Result pair(const uint8_t *,W);
int main(void) {
    uint8_t data[257];
    W sum=0;
    for(W n=0;n<=256;n+=8) {
        for(W i=n?n-8:0;i<n;i++) {data[i]=(i*9)&255;sum+=data[i];}
        Result out=pair(data,n);
        if(out.code || out.value!=2*(sum+n+1)+7) return 1;
    }
    return 0;
}
"#,
            );
        }
    }
}
