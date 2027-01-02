use super::Cc;

fn selected(src: &str) -> Option<(Cc, bool, bool)> {
    let m = crate::build(src).unwrap_or_else(|e| panic!("{src}\n{e}"));
    let g = &m.graphs[m.find("probe").unwrap()];
    let scans = crate::range::scan::collect(g);
    crate::range::sequence::lookups(g, &scans)
        .into_values()
        .next()
        .map(|p| (p.skip, p.exact, p.full))
}

const CHECK: &str = "for j in 1..x.len() {if x[j]<x[j-1] {return (j,1);}}";
const FIND: &str = "for i in 0..x.len() {if x[i]==k {return (i,0);}}";

fn source(check: &str, find: &str) -> String {
    format!(
        "pub fn probe(x:&[u64],k:usize,z:&[u64])->(usize,error) {{
        {check}
        {find}
        return (x.len(),2);
    }}"
    )
}

#[test]
fn only_the_selected_search_halves_the_remaining_range() {
    use crate::arm64::{compile, compile_without_search, Options};
    let halves = |text: &[u8]| {
        text.as_chunks::<4>()
            .0
            .iter()
            .any(|&word| u32::from_le_bytes(word) & !1023 == 0xd341fc00)
    };
    let options = Options {
        ranges: true,
        ..Default::default()
    };
    for (check, expected) in [
        (CHECK.to_owned(), true),
        (format!("if k>0 {{{CHECK}}}"), false),
    ] {
        let m = crate::build(&source(&check, FIND)).unwrap();
        assert!(!halves(&compile_without_search(&m, &options).unwrap().text));
        assert_eq!(halves(&compile(&m, &options).unwrap().text), expected);
    }
}

#[test]
fn first_matching_key_and_both_partition_edges() {
    for (order, target, skip, exact) in [
        ("x[j]<x[j-1]", "x[i]==k", Cc::Lo, true),
        ("x[j-1]>=x[j]", "k==x[i]", Cc::Lo, true),
        ("x[j-1]>x[j]", "k<=x[i]", Cc::Lo, false),
        ("x[j]<=x[j-1]", "x[i]>5", Cc::Ls, false),
        ("x[j]>x[j-1]", "k==x[i]", Cc::Hi, true),
        ("x[j-1]<x[j]", "x[i]<=k", Cc::Hi, false),
        ("x[j-1]<=x[j]", "k>x[i]", Cc::Hs, false),
    ] {
        let src = source(
            &CHECK.replace("x[j]<x[j-1]", order),
            &FIND.replace("x[i]==k", target),
        );
        assert_eq!(selected(&src), Some((skip, exact, true)), "{src}");
    }
    let find = "for i in 2..z.len() {if x[i]<k {continue;} return (i,0);}";
    assert_eq!(selected(&source(CHECK, find)), Some((Cc::Lo, false, false)));
}

#[test]
fn only_a_complete_check_of_the_same_immutable_input_is_evidence() {
    for check in [
        String::new(),
        CHECK.replace("1..", "2.."),
        CHECK.replace("x.len()", "z.len()"),
        CHECK.replace('x', "z"),
        CHECK.replace("x[j-1]", "z[j-1]"),
        CHECK.replace("x[j-1]", "x[j]"),
        CHECK.replace('<', "!="),
        CHECK.replace("return (j,1);", "break;"),
        CHECK.replace("if x", "if k==j {continue;} if x"),
        format!("if k==0 {{{CHECK}}}"),
    ] {
        let src = source(&check, FIND);
        assert_eq!(selected(&src), None, "{src}");
    }
    let edited = source(CHECK, FIND).replace("x:&[u64]", "x:&mut [u64]");
    assert_eq!(selected(&edited), None);
    let other_write = source(CHECK, FIND)
        .replace("z:&[u64]", "z:&mut [u64]")
        .replace(FIND, &format!("z[0]=0;{FIND}"));
    assert_eq!(selected(&other_write), Some((Cc::Lo, true, true)));
    let call = format!(
        "fn plain()->usize {{return 4;}} {}",
        source(CHECK, &format!("let unused=plain();{FIND}"))
    );
    assert_eq!(selected(&call), None);
}

#[test]
fn no_prefix_error_or_observation_may_be_skipped() {
    for find in [
        FIND.replace("x[i]", "x[i+1]"),
        FIND.replace("x[i]", "x[0]"),
        FIND.replace("x[i]", "z[i]"),
        FIND.replace("==k", "==i"),
        FIND.replace("==k", "!=k"),
        FIND.replace("==k", "<k"),
        FIND.replace("==k", "==k+1"),
        FIND.replace("if x", "let unused=z[i]; if x"),
        FIND.replace("if x", "if i==2 {return (0,4);} if x"),
        FIND.replace("return (i,0);}", "return (i,0);} let unused=z[i];"),
        "let mut t=k; for i in 0..x.len() {if x[i]==t {return (i,0);} t=t+1;}".into(),
    ] {
        let src = source(CHECK, &find);
        assert_eq!(selected(&src), None, "{src}");
    }
}

#[test]
fn direct_result_needs_the_original_index_and_the_entire_input_length() {
    let source = "pub fn cut(a:&[u16], key:usize, b:&[usize], out:&mut [usize]) -> usize
        requires forall t in 1..a.len(): a[t]>=a[t-1]
    {
        for p in 0..a.len() { if key<=a[p] {return p;} }
        return a.len();
    }";
    let yields = |text: &str| {
        let m = crate::build(text).unwrap();
        let g = &m.graphs[m.find("cut").unwrap()];
        let scans = crate::range::scan::collect(g);
        crate::range::sequence::lookups(g, &scans)
            .values()
            .any(|op| op.returns_index)
    };
    assert!(yields(source));
    assert!(yields(&source.replace("key<=a[p]", "a[p]>17")));
    for altered in [
        source.replace("return p;", "return key;"),
        source.replace("return p;", "out[0]=p; return p;"),
        source.replace("return p;", "let seen=b[p]; return p;"),
        source.replace("return a.len();", "return b.len();"),
        source.replace("return a.len();", "out[0]=key; return a.len();"),
        source.replace("return a.len();", "return 0;"),
        source.replace("0..a.len()", "1..a.len()"),
        source.replace("0..a.len()", "0..b.len()"),
        source.replace("requires", "ensures"),
        source.replace("a:&[u16]", "a:&mut [u16]"),
    ] {
        assert!(!yields(&altered), "{altered}");
    }
}

#[test]
fn the_checked_worker_probes_only_a_nonempty_slice_before_partitioning() {
    use crate::arm64::{
        machine::{Exit, Expr, Inst, Num, Test},
        Encoding, Options,
    };
    let source = "pub fn boundary(v:&[u32], key:usize)->usize
        requires forall t in 1..v.len(): v[t-1]>=v[t]
    {
        for i in 0..v.len() { if v[i]<key {return i;} }
        return v.len();
    }
    fn main()->error {
        let mut raw=local_array[u32](5);
        let v=raw[..];
        for i in 1..v.len() {if v[i] > v[i-1] {return 7;}}
        if boundary(v,1)!=0 {return 8;}
        return 0;
    }";
    let m = crate::build(source).unwrap();
    let opts = Options {
        ranges: true,
        entry: Some("main"),
        keep_calls: &["boundary".to_owned()],
        ..Default::default()
    };
    let mut loads = None;
    Encoding::new(&m, &opts)
        .unwrap()
        .group(
            &m,
            &opts,
            0..m.graphs.len(),
            true,
            None,
            |image, body, pipeline| {
                if body.name == "pel_body_boundary" {
                    let empty = Exit::Return(vec![Num(0)]);
                    let (done, first) = body
                        .order()
                        .into_iter()
                        .find_map(|i| match body.blocks[i].end {
                            Exit::If(Test(Cc::Eq, _, Num(0)), done, first) => Some((done, first)),
                            _ => None,
                        })
                        .unwrap();
                    assert_eq!(body.blocks[done].end, empty);
                    let probe = &body.blocks[first];
                    assert!(matches!(
                        probe.end,
                        Exit::If(Test(Cc::Hs, ..), _, found) if found == done
                    ));
                    assert!(probe
                        .ops
                        .iter()
                        .any(|op| matches!(op, Inst::Set(_, Expr::Load(..)))));
                    loads = Some(
                        body.order()
                            .into_iter()
                            .flat_map(|i| &body.blocks[i].ops)
                            .filter(|op| matches!(op, Inst::Set(_, Expr::Load(..))))
                            .count(),
                    );
                }
                crate::arm64::generate(image, body, pipeline)
            },
        )
        .unwrap();
    assert_eq!(loads, Some(2));
}
