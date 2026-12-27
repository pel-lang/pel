use pel_compiler::ir::Op;
use pel_compiler::{build, contracts, range};

const VECTOR: &str = include_str!("../programs/vector.pel");
const SOURCE: &str = include_str!("records.pel");

#[test]
fn nested_layout_respects_natural_field_and_tail_padding() {
    let m = build(&format!("{VECTOR}{SOURCE}")).unwrap();
    let rows = &m.memory;
    let row = |name: &str| rows.layout(name).unwrap();
    let a = row("Span");
    let c = row("Code");
    let t = row("Ticket");
    assert_eq!(
        (a.stride, a.align, c.stride, c.align, t.stride, t.align),
        (16, 8, 12, 4, 32, 8)
    );
    assert_eq!(t.field("who").unwrap().0, 4);
    assert_eq!(t.field("status").unwrap().0, 24);
    let f = &m.graphs[m.find("update").unwrap()];
    assert!(contracts::page(f, 0).is_err());
    let calls = m
        .graphs
        .iter()
        .filter(|g| g.symbol().starts_with("pel_local.append."))
        .count();
    assert_eq!(calls, 2);
}

#[test]
fn whole_elements_share_a_single_index_obligation() {
    let src = "
        struct V { x:u8,y:u16,z:u32 }
        pub fn copy(src:&[V],dst:&mut [V],i:usize)->(usize,error)
            requires i<src.len(), i<dst.len()
        {dst[i]=src[i];return(i,0);}";
    let m = build(src).unwrap();
    let f = &m.graphs[m.find("copy").unwrap()];
    let plan = range::plan(f);
    assert_eq!((plan.decisions.len(), plan.removable().len()), (2, 2));
    let mut loc = 0;
    let mut access = 0;
    for s in f.blocks.iter().flat_map(|b| &b.steps) {
        match s.op {
            Op::Locate(..) => {
                assert!(s.error.is_some());
                loc += 1;
            }
            Op::Read(..) | Op::Write(..) => {
                assert!(s.error.is_none());
                access += 1;
            }
            _ => {}
        }
    }
    assert_eq!((loc, access), (2, 6));
}

#[test]
fn references_are_not_plain_data() {
    for field in ["&[u8]", "&mut [u64]", "&[bool]", "Buffer[B]", "&[A]", "B"] {
        let src = format!(
            "struct B {{payload:&[u8]}} struct A {{x:{field}}}
            pub fn get(n:usize)->(usize,error) with alloc {{
                let data=allocate[A](n)?;
                return (data.len(),0);
            }}"
        );
        let msg = build(&src).unwrap_err();
        assert!(
            msg.contains("stored records") || msg.contains("invalid element type"),
            "{msg}"
        );
    }
    for src in [
        "struct A {x:A}",
        "struct B[T] {value:T} struct A {x:B[A]}",
        "struct A {x:B} struct B {y:A}",
        "struct A {x:A} pub fn take(v:&[A])->usize {return v.len();}",
    ] {
        assert!(build(src).is_err(), "{src}");
    }
}

#[test]
fn fields_do_not_bypass_loans_or_nominal_typing() {
    let src = "struct P{x:u32} struct Q{x:u32}
        fn grow(a:&mut Buffer[P])->(usize,error) with alloc {resize(a,1)?;return(0,0);}
        pub fn run(n:usize)->(usize,error) with alloc {
        let mut a=allocate[P](n)?;";
    for code in [
        "let b=a[..];resize(a,2)?;return(b[0].x,0);",
        "let b=a[..];a[0].x=8;return(b[0].x,0);",
        "let b=a[..];b[0].x=8;return(0,0);",
        "let b=a[..];drop(a);return(b[0].x,0);",
        "let x=a[grow(a)?].x;return (x,0);",
        "a[0].x=grow(a)?;return(0,0);",
        "a[0]=Q{x:1};return(0,0);",
        "a[0].other=1;return (0,0);",
        "let x:Q=a[0];return(0,0);",
        "let x:&[Q]=a[..];return(x.len(),0);",
        "let m=move(a);return(a[0].x,0);",
    ] {
        assert!(build(&format!("{src}{code}}}")).is_err(), "{code}");
    }
    build(&format!(
        "{src}let b=a[..];let v=b[0];resize(a,4)?;return(v.x,0);}}"
    ))
    .unwrap();
}
