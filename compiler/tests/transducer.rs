pub mod support;

use pel_compiler::{arm64, build, contracts};

const PROGRAM: &str = include_str!("transducer.pel");

fn filter(body: &str) -> String {
    format!(
        "pub fn project(data: &mut [u8]) -> usize {{
            let mut n = 0;
            for i in 0..data.len() {{
                let b = data[i];
                {body}
            }}
            return n;
        }}"
    )
}

fn project(source: &str, name: &str) -> Result<String, String> {
    let module = build(source).unwrap_or_else(|e| panic!("{source}: {e}"));
    let id = module.find(name).unwrap();
    let page = contracts::program_page(&module, id, 0)?;
    assert_eq!(page, contracts::entry(&module, id, name, true)?);
    assert_eq!(page, contracts::exact_result(&module.graphs[id], 0)?);
    Ok(page)
}

#[test]
fn equivalent_checked_expressions_share_the_same_rank_and_original_byte() {
    let page = project(PROGRAM, "untag").unwrap();
    assert_eq!(
        page,
        "spec fn kept(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else {
        kept(s, n - 1) + if s[n - 1] >= 160 { 1 } else { 0 }
    }
}
fn untag(data: &mut [u8]) -> usize
    stack 0
    ensures result == old(kept(data, data.len())),
        forall i in 0..data.len(): old(data[i]) >= 160 ==> data[old(kept(data, i))] == old(data[i]) - 160,
        forall j in result..data.len(): data[j] == old(data[j]);
"
    );
    for body in [
        "if 160<=b {data[n]=b-160; n=1+n;}",
        "if 159>=b {continue;} let x=b-157; let y=x-3; data[n]=y; n=n+1;",
        "let lower=b>159; if lower {data[n]=(b*3-480)/3; n=n+1;}",
        "if b<160 {continue;} data[n]=data[i]-offset; n=n+1;",
    ] {
        let source = filter(body).replace("project", "untag").replace(
            "for i in 0..data.len()",
            "let offset=160; let end=data.len(); for i in 0..end",
        );
        assert_eq!(project(&source, "untag").unwrap(), page);
    }
    let printed = project(PROGRAM, "printable").unwrap();
    assert!(printed.contains("if s[n - 1] <= 94 { 1 } else { 0 }"));
    assert!(
        printed.contains("old(data[i]) <= 94 ==> data[old(kept(data, i))] == old(data[i]) + 32")
    );
    assert!(!printed.contains("requires"));
    let folded = project(PROGRAM, "casefold").unwrap();
    assert!(folded
        .contains("((s[n - 1] >= 65 && s[n - 1] <= 90) || (s[n - 1] >= 97 && s[n - 1] <= 122))"));
    assert!(folded.contains("data[old(kept(data, i))] == (old(data[i]) | 32)"));
}

#[test]
fn the_selected_domain_determines_the_guard_and_the_stored_value() {
    for (predicate, stored, guard, value) in [
        ("0==b", "255+b", "== 0", "old(data[i]) + 255"),
        ("b==255", "b-255", "== 255", "old(data[i]) - 255"),
        ("173==b", "b-90", "== 173", "old(data[i]) - 90"),
        ("b<255", "b+1", "<= 254", "old(data[i]) + 1"),
        ("b>0", "b-1", ">= 1", "old(data[i]) - 1"),
        ("255>=b", "255-b", "<= 255", "255 - old(data[i])"),
        ("b>=256", "b+1", "> 255", "old(data[i])"),
        ("b<=203", "21", "<= 203", "21"),
        ("b<=127", "b*2+1", "<= 127", "old(data[i]) * 2 + 1"),
        ("b<=127", "255-(b<<1)", "<= 127", "255 - old(data[i]) * 2"),
        ("b<=203", "b & 127", "<= 203", "(old(data[i]) & 127)"),
        ("b<=203", "b ^ 17", "<= 203", "(old(data[i]) ^ 17)"),
    ] {
        let source = filter(&format!("if {predicate} {{data[n]={stored}; n=n+1;}}"));
        let page = project(&source, "project").unwrap();
        assert!(page.contains(&format!("if s[n - 1] {guard} ")), "{page}");
        assert!(
            page.contains(&format!(
                "old(data[i]) {guard} ==> data[old(kept(data, i))] == {value},"
            )),
            "{page}"
        );
    }
}

#[test]
fn simple_bit_masks_can_represent_many_disjoint_runs() {
    for op in ["==", "!="] {
        let source = filter(&format!("if b&37{op}5 {{data[n]=b^16; n=n+1;}}"));
        let page = project(&source, "project").unwrap();
        assert!(
            page.contains(&format!("if (s[n - 1] & 37) {op} 5 ")),
            "{page}"
        );
        assert!(
            page.contains(&format!(
                "(old(data[i]) & 37) {op} 5 ==> data[old(kept(data, i))] == (old(data[i]) ^ 16)"
            )),
            "{page}"
        );
    }
    let nonlinear = filter("if b%3==1 {data[n]=b^16; n=n+1;}");
    assert!(project(&nonlinear, "project").is_err());
    let irregular = filter("if b<121 {data[n]=b*b%256; n=n+1;}");
    assert!(project(&irregular, "project").is_err());
}

#[test]
fn authored_goals_remain_and_cannot_justify_a_checked_failure() {
    let source = filter("if b>=160 {data[n]=b-160; n=n+1;}")
        .replace("project", "kept")
        .replace("usize {", "usize ensures result == 0 {");
    let page = project(&source, "kept").unwrap();
    assert!(page.contains("spec fn kept_("));
    assert!(page.contains("ensures result == 0, result == old(kept_(data, data.len()))"));
    assert!(project(&source.replace("b>=160", "b>=159"), "kept").is_err());
    assert!(project(PROGRAM, "unsafe_adjust").is_err());
    for body in [
        "let offset=b-1; if b>0 {data[n]=offset+1; n=n+1;}",
        "if b<=224 {data[n]=32+b; n=n+1;}",
        "if b>=160 {data[n]=b-160; n=n+1; let tail=data[i];}",
        "if b>=160 {data[n]=b-160; n=n+1; break;}",
        "if b>=160 {data[n]=b-160; data[n]=b; n=n+1;}",
        "if b>=160 {data[n]=b-160; n=n+1; let check=1/(b-160);}",
        "if b>=160 {data[n]=b-160; n=n+1;} else {n=n+1;}",
    ] {
        assert!(project(&filter(body), "project").is_err(), "{body}");
    }
}

#[test]
fn the_entire_buffer_and_the_first_failed_conversion_survive_compilation() {
    let m = build(PROGRAM).unwrap();
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    let selected = arm64::compile(&m, &options).unwrap();
    let ordinary = arm64::compile_without_search(&m, &options).unwrap();
    for image in [selected, ordinary] {
        support::run(&image, include_str!("transducer.c"));
    }
}
