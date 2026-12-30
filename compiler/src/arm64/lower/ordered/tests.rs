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
