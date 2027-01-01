use super::*;

fn source(guard: &str, edit: &str) -> String {
    format!(
        "pub fn adjust(data: &mut [u8]) -> usize
           {guard}
           {{ for i in 0..data.len() {{ {edit} }} return data.len(); }}"
    )
}

fn graph(src: &str) -> Graph {
    crate::build(src)
        .unwrap_or_else(|e| panic!("{src}: {e}"))
        .graphs
        .remove(0)
}

fn check(src: &str, expected: impl Fn(u8) -> Option<u8>) {
    let table = mapping(&graph(src)).unwrap_or_else(|| panic!("{src}"));
    for byte in 0..=u8::MAX {
        assert_eq!(
            table[usize::from(byte)],
            expected(byte),
            "{src}, byte {byte}"
        );
    }
}

const LOWER: &str = "requires forall j in 0..data.len(): data[j] >= 160";
const SUB: &str = "data[i]=data[i]-160;";

#[test]
fn all_input_checks_and_all_traps_restrict_the_result() {
    check(&source(LOWER, SUB), |x| x.checked_sub(160));
    check(&source(&LOWER.replace("160", "171"), SUB), |x| {
        (x >= 171).then(|| x - 160)
    });
    check(&source("", SUB), |x| x.checked_sub(160));
    check(
        &source(
            "requires forall j in 0..data.len(): data[j] <= 9",
            "data[i]=data[i]+48;",
        ),
        |x| (x <= 9).then(|| x + 48),
    );
    check(&source("", "data[i]=data[i]+48;"), |x| x.checked_add(48));
    let both = "requires forall j in 0..data.len(): 7 < data[j],
                         forall k in 0..data.len(): 81 >= data[k]";
    check(&source(both, "let b=data[i]; data[i]=b*4;"), |x| {
        (8..=63).contains(&x).then(|| x * 4)
    });
    check(
        &source("requires forall j in 0..data.len(): data[j] > 255", SUB),
        |_| None,
    );
}

#[test]
fn only_operations_on_the_taken_path_can_trap() {
    check(&source("", "data[i]=1 << data[i];"), |x| {
        1u8.checked_shl(x.into())
    });
    check(&source("", "data[i]=255 / data[i];"), |x| {
        255u8.checked_div(x)
    });
    check(&source("", "let b: u8=data[i]+3; data[i]=b-3;"), |x| {
        (x <= 252).then_some(x)
    });
    check(&source("", "data[i]=77;"), |_| Some(77));
    let branch = source(
        "",
        "let b=data[i]; if b>=128 {data[i]=b-128;} else {data[i]=b^127;}",
    )
    .replace("for i in 0..data.len()", "let n=data.len(); for i in 0..n")
    .replace("return data.len()", "return n");
    check(&branch, |x| Some(if x >= 128 { x - 128 } else { x ^ 127 }));
    check(
        &source(
            "",
            "let b=data[i]; if b==0 {data[i]=0;} else {data[i]=255/b;}",
        ),
        |x| Some(255u8.checked_div(x).unwrap_or(0)),
    );
}

#[test]
fn the_contract_and_both_loops_must_cover_the_whole_slice() {
    let src = source(LOWER, SUB);
    for (from, to) in [
        (LOWER, "requires data.len() != 0"),
        (
            LOWER,
            "requires data.len() < 100, forall j in 0..data.len(): data[j]>=160",
        ),
        ("0..data.len():", "1..data.len():"),
        ("0..data.len():", "0..7:"),
        ("data[j]", "data[0]"),
        ("data[j]", "data[j+1]"),
        ("i in 0..", "i in 1.."),
        ("0..data.len() {", "0..16 {"),
        ("return data.len();", "return 0;"),
        ("return data.len();", "return data.len()+1;"),
        ("return data.len();", "data[0]=1; return data.len();"),
        ("for i in", "data[0]=0; for i in"),
        ("for i in", "let mut prior=0; for i in"),
        ("&mut [u8]", "&mut [u16]"),
        ("&mut [u8]", "&mut [u8], extra: usize"),
    ] {
        let changed = src.replace(from, to);
        assert_ne!(changed, src);
        assert_eq!(mapping(&graph(&changed)), None, "{changed}");
    }
}

#[test]
fn the_result_cannot_depend_on_another_iteration_or_effect() {
    for edit in [
        "data[i]=data[0];",
        "data[i]=data[i+1];",
        "data[0]=data[i];",
        "data[i]=i;",
        "data[i]=data.len();",
        "data[i]=data[i]; data[i]=1;",
        "data[i]=data[i]; let later=data[i];",
        "if data[i]==171 {continue;} data[i]=data[i];",
        "if data[i]==171 {break;} data[i]=data[i];",
        "if data[i]==171 {return i;} data[i]=data[i];",
        "let b=data[i];",
    ] {
        assert_eq!(mapping(&graph(&source(LOWER, edit))), None, "{edit}");
    }
    let carried = source("", "let b=data[i]; data[i]=prior; prior=b;")
        .replace("for i", "let mut prior=0; for i");
    assert_eq!(mapping(&graph(&carried)), None);
    let call = format!(
        "{} fn f(n:usize)->usize {{return n;}}",
        source("", "data[i]=f(data[i]);")
    );
    assert_eq!(mapping(&graph(&call)), None);
    let no_store = source(
        "requires forall j in 0..data.len(): data[j] > 255",
        "let b=data[i];",
    );
    assert_eq!(mapping(&graph(&no_store)), None);
}

#[test]
fn malformed_input_checks_or_accesses_invalidate_the_summary() {
    for edit in 0..20 {
        let mut g = graph(&source(LOWER, SUB));
        let it = g.iterations[0];
        let check = g.input_checks[&0];
        match edit {
            0 => g.blocks[0].end = End::Jump(it.enter),
            1 => g.input_checks.get_mut(&0).unwrap().exit = it.next,
            2 => g.input_checks.get_mut(&0).unwrap().clause = 1,
            3 => g.blocks[check.iteration.next].steps[0].op = Op::Constant(2),
            4 => g.blocks[check.iteration.enter].steps[0].op = Op::Constant(1),
            5 => g.blocks[it.next].steps[0].op = Op::Constant(2),
            6 => g.places[it.cursor].home = Some((0, 0)),
            7 => g.sig.by_address[0] = true,
            8 => g.blocks[it.first].unwind = Some(0),
            9 => g.blocks[it.first].steps.insert(
                0,
                Step {
                    line: 1,
                    value: None,
                    error: None,
                    op: Op::Output(it.low, it.high),
                },
            ),
            16 => g.data = StaticData::Callee,
            17 => g.sig.result = ResultType::Fallible(WORD),
            18 => g.contract.pre.clear(),
            _ => {
                for b in &mut g.blocks {
                    for s in &mut b.steps {
                        match &mut s.op {
                            Op::Binary(crate::tree::Binary::Ge, ..) if edit == 10 => {
                                s.op = Op::Constant(1)
                            }
                            Op::Guard(v) if edit == 11 => *v = it.low,
                            Op::Locate(_, _, access) if edit == 12 => access.extent = 2,
                            Op::Read(_, lane) if edit == 13 => lane.offset = 1,
                            Op::Write(_, lane, _) if edit == 14 => lane.offset = 1,
                            Op::Fits(_) if edit == 15 => s.error = None,
                            Op::Constant(160) if edit == 19 => s.op = Op::Constant(161),
                            _ => {}
                        }
                    }
                }
            }
        }
        assert_eq!(mapping(&g), None, "edit {edit}");
    }
}
