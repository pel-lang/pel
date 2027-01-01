pub mod support;

use pel_compiler::{arm64, build, range};

fn allocations(obj: &pel_compiler::object::Object, name: &str) -> usize {
    let f = obj.functions.iter().find(|s| s.name == name).unwrap();
    obj.relocations
        .iter()
        .filter(|r| r.name == "pel.allocate" && (f.offset..f.offset + f.size).contains(&r.offset))
        .count()
}

fn removed(text: &str, name: &str) -> (usize, usize) {
    let m = build(text).unwrap();
    let graph = &m.graphs[m.find(name).unwrap()];
    let plan = range::plan(graph);
    (plan.removable().len(), plan.decisions.len())
}

#[test]
fn model_source_of_checked_bounds() {
    let source = include_str!("../programs/reverse_positions.pel");
    assert_eq!(removed(source, "reverse_positions"), (4, 4));
    let unbound = source.replace("requires lines.len() <= out.len()", "");
    assert_eq!(removed(&unbound, "reverse_positions"), (3, 4));
    let wrong = source.replace(
        "requires lines.len() <= out.len()",
        "requires lines.len() >= out.len()",
    );
    assert_eq!(removed(&wrong, "reverse_positions"), (3, 4));
    let less = source.replace("out[i] =", "out[i+1] =");
    let (a, n) = removed(&less, "reverse_positions");
    assert_eq!(a + 1, n);
    let extra = source.replace("lines.len() - i - 1];", "lines.len() - i];");
    let (a, n) = removed(&extra, "reverse_positions");
    assert_eq!(a + 1, n);
}

#[test]
fn preconditions_do_not_discharge_their_own_faults() {
    let src = "pub fn inspect(s:&[u8],i:usize)->usize requires s[i]>0, i<s.len() {return s[i];}";
    let m = build(src).unwrap();
    let options = arm64::Options {
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    assert_eq!(removed(src, "inspect"), (1, 2));
    for (image, expected) in [
        (arm64::compile_without_search(&m, &options).unwrap(), 3),
        (arm64::compile(&m, &options).unwrap(), 2),
    ] {
        let traps = image
            .text
            .as_chunks::<4>()
            .0
            .iter()
            .filter(|w| **w == 0xd4200000u32.to_le_bytes())
            .count();
        assert_eq!(traps, expected);
        for args in ["NULL,0,0", "data,2,1"] {
            support::run(
                &image,
                &format!(
                    r#"
W inspect(const uint8_t*, W, W);
int main(void) {{
    uint8_t data[] = {{17,0}};
    if (inspect(data,2,0) != 17) return 1;
    signal(SIGTRAP, trapped);
    inspect({args});
    return 2;
}}
"#,
                ),
            );
        }
    }
    let open = "pub fn get(s:&[u8],i:usize)->usize ensures i<s.len() {return s[i];}";
    assert_eq!(removed(open, "get"), (0, 1));
    let bad = "pub fn get(s:&[u8],i:usize)->usize requires i<s.len() || i==0 {return s[i];}";
    assert_eq!(removed(bad, "get"), (0, 1));
}

#[test]
fn relocation_discards_old_extent() {
    let src = "fn reset(s:&mut Buffer[u8])->error with alloc {resize(s,0)?;return 0;}
        pub fn read_now(n:usize)->(usize,error) with alloc {
            let mut s=allocate[u8](n)?;
            if n>1 {reset(s)?;return (s[1],0);}
            return (0,0);
        }";
    assert_eq!(removed(src, "read_now"), (0, 1));
    assert_eq!(removed(&src.replace("reset(s)?;", ""), "read_now"), (1, 1));
    assert_eq!(
        removed(&src.replace("reset(s)?;", "resize(s,0)?;"), "read_now"),
        (0, 1)
    );
    let scalar = "struct Box {i:usize}
      fn bump(x:&mut Box)->usize {x.i=99;return 0;}
      pub fn get(s:&[u8])->usize {
        let mut index=Box{i:0};
        if 0<s.len() {let y=bump(index);return s[index.i];}
        return 0;
      }";
    assert_eq!(removed(scalar, "get"), (0, 1));
}

#[test]
fn checks_follow_paths_and_lifetimes() {
    let body = "pub fn read_now(s:&[u8],x:usize)->(usize,error){
        if x>=s.len() {return (1,0);}
        let a=s[x];
        return (a,0);}";
    assert_eq!(removed(body, "read_now"), (1, 1));
    let join = "pub fn read_now(s:&[u8],x:usize)->(usize,error){
        let mut i=0;
        if x<s.len(){i=x;}
        return (s[i],0);}";
    assert_eq!(removed(join, "read_now"), (0, 1));
    let step = "pub fn read_now(s:&[u8],x:usize)->(usize,error){
        let mut i=0;
        while i<x {let b=s[i];i=i+1;}
        return (0,0);}";
    assert_eq!(removed(step, "read_now"), (1, 2));
}

#[test]
fn trap_and_arithmetic_boundaries() {
    for (expr, k) in [
        ("x+1", 0),
        ("x+0", 1),
        ("x-0", 1),
        ("x-1", 0),
        ("x*0", 1),
        ("x*1", 1),
        ("x*2", 0),
        ("x/3", 1),
        ("x/0", 0),
        ("x%0", 0),
        ("x<<1", 0),
        ("x<<0", 1),
        ("x>>64", 0),
        ("x>>63", 1),
    ] {
        assert_eq!(
            removed(
                &format!("pub fn f(x:usize)->(usize,error){{return ({expr},0);}}"),
                "f"
            ),
            (k, 1),
            "{expr}"
        );
    }
    let src = "pub fn mul(x:usize)->usize requires x<=9223372036854775807 {return x*2;}";
    assert_eq!(removed(src, "mul"), (1, 1));
    assert_eq!(removed(&src.replace("5807", "5808"), "mul"), (0, 1));
    let src="pub fn cut(s:&[u8],a:usize,b:usize)->usize requires a<=b && b<=s.len(){return s[a..b].len();}";
    assert_eq!(removed(src, "cut"), (1, 1));
    assert_eq!(removed(&src.replace("a<=b && ", ""), "cut"), (0, 1));
}
#[test]
fn entry_checks_rely_only_on_earlier_dominating_conditions() {
    let ordered =
        "pub fn at(x:&[u8],i:usize)->usize requires i<=x.len(),x.len()-i>=8 {return x[i: le u64];}";
    assert_eq!(removed(ordered, "at"), (2, 2));
    let reversed = ordered.replace("i<=x.len(),x.len()-i>=8", "x.len()-i>=8,i<=x.len()");
    assert_eq!(removed(&reversed, "at"), (1, 2));
    let read="pub fn at(x:&[u8],i:usize)->usize requires x[i: le u64]>0,i<=x.len(),x.len()-i>=8 {return x[i: le u64];}";
    assert_eq!(removed(read, "at"), (2, 3));
    let guarded = read.replace(
        "x[i: le u64]>0,i<=x.len(),x.len()-i>=8",
        "i<=x.len(),x.len()-i>=8,x[i: le u64]>0",
    );
    assert_eq!(removed(&guarded, "at"), (3, 3));
    let insufficient = guarded.replace(">=8", ">=7");
    assert_eq!(removed(&insufficient, "at"), (1, 3));
}

#[test]
fn fresh_storage_must_still_be_empty_when_resized() {
    let programs = [
        ("let mut x=allocate[u8](0)?;resize(x,n)?;", 2),
        ("let mut x=allocate[u8](n)?;resize(x,n)?;", 1),
        ("let mut x=allocate[u8](n)?;resize(x,0)?;resize(x,n)?;", 2),
        ("let y=allocate[u8](0)?;let mut x=move(y);resize(x,n)?;", 2),
        ("let mut x=allocate[u8](0)?;edit(x)?;resize(x,n)?;", 1),
        (
            "let mut x=allocate[u8](0)?;if n>3 { edit(x)?; } resize(x,n)?;",
            1,
        ),
        (
            "let mut x=allocate[u8](0)?;for i in 0..n {resize(x,i)?;}",
            1,
        ),
        ("let mut x=out(n)?;resize(x,n)?;", 0),
        ("let mut x=allocate[Node](0)?;resize(x,n)?;resize(x,n)?;", 2),
        ("let mut x=allocate[Node](1)?;resize(x[0].data,n)?;", 1),
    ];
    for (body, expected) in programs {
        let src = format!(
            "struct Node{{data:Buffer[u8]}}
        fn edit(x:&mut Buffer[u8])->error with alloc{{resize(x,10)?;return 0;}}
        fn out(n:usize)->(Buffer[u8],error) with alloc{{return (allocate[u8](n)?,0);}}
        pub fn entry(n:usize)->(usize,error) with alloc{{{body} return (x.len(),0);}}"
        );
        let m = build(&src).unwrap();
        let graph = &m.graphs[m.find("entry").unwrap()];
        let plan = range::plan(graph);
        assert_eq!(plan.fresh.len(), expected, "{body}");
        let image = arm64::compile(
            &m,
            &arm64::Options {
                ranges: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(allocations(&image, "entry"), expected, "{body}");
    }
}

#[test]
fn fresh_representations_need_support_from_every_call_path() {
    let body = "fn resize_twice(x:&mut Buffer[u8])->error with alloc {
            resize(x,4)?;
            resize(x,6)?;
            return 0;
        }";
    let forward = "fn relay(b:&mut Buffer[u8])->error with alloc {resize_twice(b)?;return 0;}";
    let use_case = |helper: &str, text: &str| {
        let src = format!(
            "{body}\n{helper}\npub fn client(n:usize)->error with alloc{{
            let mut p=allocate[u8](0)?;
            {text}
            return 0;
        }}"
        );
        let module = build(&src).unwrap();
        let image = arm64::compile(
            &module,
            &arm64::Options {
                ranges: true,
                ..Default::default()
            },
        )
        .unwrap();
        allocations(&image, "pel_local.resize_twice")
    };
    assert_eq!(use_case(forward, "relay(p)?;"), 1);
    assert_eq!(use_case(forward, "relay(p)?;relay(p)?;"), 0);
    assert_eq!(use_case(forward, "if n>0 {resize(p,17)?;}relay(p)?;"), 0);
    assert_eq!(use_case(forward, "for i in 0..n {relay(p)?;}"), 0);
    assert_eq!(
        use_case(
            "fn relay(b:&mut Buffer[u8],n:usize)->error with alloc{
            if n>0 { relay(b,n-1)?; } else { resize_twice(b)?; }
            return 0;
        }",
            "relay(p,n)?;"
        ),
        0
    );
    assert_eq!(
        use_case(
            "fn relay(b:&mut Buffer[u8])->error with alloc{
            resize(b,11)?;
            resize_twice(b)?;
            return 0;
        }",
            "relay(p)?;"
        ),
        0
    );
}

fn retained_accesses(text: &str, name: &str) -> usize {
    let m = build(text).unwrap();
    let g = &m.graphs[m.find(name).unwrap()];
    let plan = range::plan(g);
    let removed = plan.removable();
    g.blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter(|s| {
            matches!(s.op, pel_compiler::ir::Op::Locate(..)) && !removed.contains(&s.error.unwrap())
        })
        .count()
}

#[test]
fn joins_keep_bounds_valid_on_every_path() {
    let source = r#"
        pub fn prefix(a:&[u8], b:&[u8]) -> (usize,error) {
            let mut limit=a.len();
            if b.len()<limit { limit=b.len(); }
            let mut count=0;
            let mut i=0;
            while i<limit {
                if a[i]==b[i] { count=count+1; }
                i=i+1;
            }
            return (count,0);
        }
    "#;
    let remaining = |text: &str| retained_accesses(text, "prefix");
    assert_eq!(remaining(source), 0);
    assert_eq!(
        remaining(&source.replace("b.len()<limit", "b.len()>limit")),
        2
    );
    assert_eq!(
        remaining(&source.replace("i=i+1;", "i=i+1; limit=a.len();")),
        1
    );
    let unsafe_change = source.replace("if a[i]", "limit=b.len(); if a[i]");
    assert_eq!(remaining(&unsafe_change), 1);
}

const WINDOWS: &str = r#"
    fn trim_to(data:&mut Buffer[u8], n:usize) -> error with alloc {
        resize(data,n)?;
        return 0;
    }
    pub fn reduce_prefix(data:&[u8], count:usize) -> (usize,error) {
        let prefix=data[..count];
        let mut bits=0;
        for i in 0..count { bits=bits | data[i]; }
        return (bits,0);
    }
    pub fn owned_bytes(n:usize) -> (usize,error) with alloc {
        let mut data=allocate[u8](n)?;
        let mut bits=0;
        for i in 0..n { bits=bits | data[i]; }
        return (bits,0);
    }
    pub fn edit_bytes(n:usize, at:usize, size:usize, helper:bool) -> error with alloc {
        let mut data=allocate[u8](n)?;
        for i in 0..data.len() {
            if i==at {
                if helper {
                    trim_to(data,size)?;
                } else {
                    resize(data,size)?;
                }
            }
            data[i]=1;
        }
        return 0;
    }
    pub fn changed_limit(data:&[u8], start:usize, second:usize) -> (usize,error) {
        let mut count=start;
        let mut bits=0;
        for i in 0..count {
            if i==0 {count=second;}
            if count<=data.len() {bits=bits | data[i];}
        }
        return (bits,0);
    }
"#;

#[test]
fn successful_views_and_allocations_cover_their_original_ranges() {
    assert_eq!(retained_accesses(WINDOWS, "reduce_prefix"), 0);
    assert_eq!(retained_accesses(WINDOWS, "owned_bytes"), 0);
    assert_eq!(retained_accesses(WINDOWS, "edit_bytes"), 1);
    assert_eq!(retained_accesses(WINDOWS, "changed_limit"), 1);
    let later = WINDOWS.replace("0..count { bits", "0..count+1 { bits");
    assert_eq!(retained_accesses(&later, "reduce_prefix"), 1);
    let missing = WINDOWS.replace(
        "let prefix=data[..count];",
        "if count==0 {let prefix=data[..count];}",
    );
    assert_eq!(retained_accesses(&missing, "reduce_prefix"), 1);
}

#[test]
fn edited_lengths_preserve_the_first_error_and_release_each_owner_once() {
    let module = build(WINDOWS).unwrap();
    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                linux: cfg!(target_os = "linux"),
                hooks: true,
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        support::run(
            &image,
            r#"
#include <assert.h>
typedef struct { W value, error; } Result;
Result reduce_prefix(const uint8_t *, W, W);
Result changed_limit(const uint8_t *, W, W, W);
Result owned_bytes(W);
W edit_bytes(W, W, W, W);

static void *live;
static W fail, attempts;
void *pel_realloc(void *p, size_t n) {
    assert(p==live);
    if (++attempts==fail) return NULL;
    void *next=realloc(p,n);
    assert(next);
    live=next;
    return live;
}
void pel_free(void *p) {
    assert(!p || p==live);
    if (p) live=NULL;
    free(p);
}
int main(void) {
    uint8_t bytes[]={1,2,4,8,16,32};
    for (W n=0;n<=6;n++) {
        for (W limit=0;limit<=7;limit++) {
            Result r=reduce_prefix(bytes,n,limit);
            assert(r.error==(limit>n ? 34 : 0));
            if (!r.error) assert(r.value==((W)1<<limit)-1);
            Result s=changed_limit(bytes,n,limit,0);
            assert(s.error==(limit>n ? 34 : 0));
            if (!s.error) assert(s.value==((W)1<<limit)-1);
        }
        Result b=owned_bytes(n);
        assert(!b.value && !b.error && !live);
        for (W at=0;at<=n;at++) for (W size=0;size<=7;size++) for (W helper=0;helper<2;helper++) {
            attempts=0;
            W code=edit_bytes(n,at,size,helper);
            assert(code==(at<n && size<n ? 34 : 0));
            assert(!live);
            W calls=attempts;
            for (fail=1;fail<=calls;fail++) {
                attempts=0;
                assert(edit_bytes(n,at,size,helper)==12);
                assert(!live && attempts==fail);
            }
            fail=0;
        }
    }
    assert(reduce_prefix(bytes,6,UINT64_MAX).error==34);
    return 0;
}
"#,
        );
    }
}

const PICK: &str = r#"
    pub fn pick(data:&[u8], i:usize, j:usize, side:usize) -> usize
        requires i < data.len(), j < data.len()
        ensures side == 0 ==> result == data[i], side != 0 ==> result == data[j]
    {
        let mut index=i;
        if side!=0 {index=j;}
        return data[index];
    }
"#;

#[test]
fn both_contract_bounds_must_hold_for_the_selected_index() {
    let checks = |pre: &str| {
        retained_accesses(
            &PICK.replace("requires i < data.len(), j < data.len()", pre),
            "pick",
        )
    };
    for pre in [
        "requires i < data.len(), j < data.len()",
        "requires j < data.len() && i < data.len()",
        "requires i <= j, j < data.len()",
        "requires i + 1 <= data.len(), data.len() > j",
        "requires data.len() - i >= 1, j < data.len()",
    ] {
        assert_eq!(checks(pre), 0, "{pre}");
    }
    for pre in [
        "",
        "requires i < data.len()",
        "requires i < data.len() || j < data.len()",
        "requires i < data.len(), j <= data.len()",
        "requires i < data.len(), j < data.len() + 1",
        "requires i < data.len(), j > data.len()",
        "requires i < data.len(), j < i + data.len()",
    ] {
        assert_eq!(checks(pre), 1, "{pre}");
    }
    let replaced = PICK.replace("index=j;", "index=side;");
    assert_eq!(retained_accesses(&replaced, "pick"), 1);
}

#[test]
fn selecting_an_authorized_index_keeps_the_entry_checks() {
    let open = PICK
        .replace("j < data.len()", "j <= data.len()")
        .replace("fn pick(", "fn weaker(")
        .replace("-> usize", "-> (usize,error)")
        .replace("return data[index];", "return (data[index],0);")
        .replace(
            "ensures side == 0 ==> result == data[i], side != 0 ==> result == data[j]",
            "",
        );
    let m = build(&format!("{PICK}\n{open}")).unwrap();
    for ranges in [false, true] {
        let image = arm64::compile(
            &m,
            &arm64::Options {
                ranges,
                linux: cfg!(target_os = "linux"),
                ..Default::default()
            },
        )
        .unwrap();
        support::function(&image, "pick", true, &[]);
        support::run(
            &image,
            r#"
#include <assert.h>
typedef struct { W value, error; } Result;
W pick(const uint8_t *, W, W, W, W);
Result weaker(const uint8_t *, W, W, W, W);
int main(void) {
    uint8_t bytes[]={91,2,45,88};
    W choices[]={0,1,UINT64_MAX};
    for(W i=0;i<4;i++) for(W j=0;j<4;j++) for(W k=0;k<3;k++) {
        W n=choices[k];
        assert(pick(bytes,4,i,j,n)==bytes[n?j:i]);
    }
    assert(weaker(bytes,4,2,4,0).value==45);
    assert(weaker(bytes,4,2,4,1).error==34);
    signal(SIGTRAP,trapped);
    pick(bytes,4,1,4,0);
    return 1;
}
"#,
        );
    }
}
