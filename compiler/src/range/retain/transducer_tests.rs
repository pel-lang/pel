use super::*;

fn source(body: &str) -> String {
    format!(
        "pub fn transform(data: &mut [u8]) -> usize {{
        let mut n = 0;
        for i in 0..data.len() {{ {body} }}
        return n;
    }}"
    )
}

fn graph(body: &str) -> Graph {
    crate::build(&source(body))
        .unwrap_or_else(|e| panic!("{body}: {e}"))
        .graphs
        .remove(0)
}

fn check(body: &str, expected: impl Fn(u8) -> Option<u8>) {
    let g = graph(body);
    let map = transducer(&g).unwrap_or_else(|| panic!("{body}"));
    for byte in 0..=u8::MAX {
        assert_eq!(
            map[usize::from(byte)],
            expected(byte),
            "{body}, byte {byte}"
        );
    }
    if (0..=u8::MAX).any(|x| expected(x).is_some_and(|y| x != y)) {
        assert_eq!(leaf(&g), None);
        assert_eq!(analyze(&g, g.iterations[0]), None);
    }
}

#[test]
fn both_orientations_and_all_adjustments_preserve_the_exact_kept_bytes() {
    for k in 0..=u8::MAX {
        check(
            &format!("let b=data[i]; if b >= {k} {{data[n]=b-{k}; n=n+1;}}"),
            |x| x.checked_sub(k),
        );
        let hi = 255 - k;
        check(
            &format!(
                "if {hi}<data[i] {{continue;}} let shifted={k}+data[i]; data[n]=shifted; n=1+n;"
            ),
            |x| x.checked_add(k),
        );
    }
}

#[test]
fn decisions_and_intermediates_are_evaluated_on_the_selected_paths() {
    check(
        "let b=data[i]; let letter=(65<=b && b<=90) || (97<=b && b<=122);
           if letter {data[n]=b|32; n=n+1;}",
        |x| x.is_ascii_alphabetic().then(|| x.to_ascii_lowercase()),
    );
    check(
        "let b=data[i]; if !(b < 16 || 240 <= b) {continue;}
           let doubled = b * 2; let reduced = doubled / 2; data[n]=reduced ^ 255; n=1+n;",
        |x| (!(16..240).contains(&x)).then_some(!x),
    );
    check(
        "let b=data[i]; if b==255 {data[n]=0; n=n+1;} else if b==0 {data[n]=255; n=n+1;}",
        |x| matches!(x, 0 | 255).then_some(255 - x),
    );
    check("let b=data[i]; if b==256 {data[n]=b+1; n=n+1;}", |_| None);
    check(
        "let b=data[i]; if b<18446744073709551615 {data[n]=255-b; n=n+1;}",
        |x| Some(255 - x),
    );
    check(
        "let b=data[i]; if b==0 || 100/b>1 {data[n]=b*2; n=n+1;}",
        |x| (x <= 50).then(|| x * 2),
    );
    check(
        "let mut b=data[i]; if b>=160 {b=b-160; b=b+9; data[n]=b; n=n+1;}",
        |x| x.checked_sub(160).map(|b| b + 9),
    );
    check(
        "let b=data[i]; if b%3==1 {let h: u16=b << 8; data[n]=(h >> 8) & 15; n=n+1;}",
        |x| (x % 3 == 1).then_some(x & 15),
    );
}

#[test]
fn a_single_bad_input_invalidates_the_entire_map() {
    for body in [
        "let b=data[i]; if b>=159 {data[n]=b-160; n=n+1;}",
        "let b=data[i]; if b<=224 {data[n]=32+b; n=n+1;}",
        "let b=data[i]; if b<=224 {let x: u8=b+32; data[n]=x-32; n=n+1;}",
        "let b=data[i]; let x=b-1; if b>0 {data[n]=x+1; n=n+1;}",
        "let b=data[i]; let x=b+18446744073709551361; data[n]=x-18446744073709551361; n=n+1;",
        "let b=data[i]; let x=b*72340172838076674; data[n]=x/72340172838076674; n=n+1;",
        "let b=data[i]; let x=b << 57; data[n]=x >> 57; n=n+1;",
        "let b=data[i]; let x=0 << b; data[n]=x; n=n+1;",
        "let b=data[i]; let x=0 >> b; data[n]=x; n=n+1;",
        "let b=data[i]; if b==0 && 1/b==0 {data[n]=b; n=n+1;}",
        "let b=data[i]; if b!=0 || 1%b==0 {data[n]=b; n=n+1;}",
        "let b=data[i]; data[n]=b; n=n+1; let bad=1/b;",
    ] {
        assert_eq!(transducer(&graph(body)), None, "{body}");
    }
}

const ACTION: &str = "let b=data[i]; if b>=160 {data[n]=b-160; n=n+1;}";

#[test]
fn only_the_current_input_and_single_prefix_store_can_determine_the_result() {
    for (old, replacement) in [
        ("data[i]", "data[n]"),
        ("data[i]", "data[0]"),
        ("b>=160", "b>=160 && b!=i"),
        ("b>=160", "b>=160 && n==0"),
        ("data[n]", "data[i]"),
        ("data[n]", "data[n+1]"),
        ("b-160", "data[n]-160"),
        ("b-160;", "b-160; let after=data[i];"),
        ("b-160;", "b-160; data[n]=b;"),
        ("n=n+1;", "n=n+1; data[i]=0;"),
        ("n=n+1;", "n=n+1; return n;"),
        ("n=n+1;", "n=n+1; break;"),
        ("n=n+1;", "n=n+1; n=n+1;"),
        ("n=n+1;", "n=n+2;"),
        ("n=n+1;", "n=i+1;"),
        ("n=n+1;", "n=n.wrapping_add(1);"),
        ("n=n+1;", ""),
        ("data[n]=b-160;", ""),
        ("data[n]=b-160; n=n+1;", "n=n+1; data[n]=b-160;"),
    ] {
        let body = ACTION.replace(old, replacement);
        assert_eq!(transducer(&graph(&body)), None, "{body}");
    }
}

#[test]
fn the_whole_function_must_have_one_unconditional_full_length_loop() {
    let text = source(ACTION);
    for (old, replacement) in [
        ("0..data.len()", "1..data.len()"),
        ("0..data.len()", "0..10"),
        ("0..data.len()", "0..data.len()+1"),
        ("let mut n = 0;", "let mut n = 1;"),
        ("for i", "let mut carry=0; for i"),
        ("for i", "data[0]=0; for i"),
        ("return n;", "let tail=data[n]; return n;"),
        ("return n;", "data[n]=0; return n;"),
        ("return n;", "return data.len();"),
        ("return n;", "return n+1;"),
        ("&mut [u8]", "&mut [u16]"),
        ("&mut [u8]", "&mut [u8], extra: usize"),
        ("usize {", "usize requires data.len()>0 {"),
        (
            "usize {",
            "usize requires forall j in 0..data.len(): data[j]>=160 {",
        ),
    ] {
        let modified = text.replace(old, replacement);
        let g = crate::build(&modified).unwrap_or_else(|e| panic!("{modified}: {e}"));
        assert_eq!(transducer(&g.graphs[0]), None, "{modified}");
    }
}

#[test]
fn aliasing_malformed_cells_and_altered_checks_are_not_safe() {
    for change in 0..14 {
        let mut g = graph(ACTION);
        let it = g.iterations[0];
        match change {
            0 => g.sig.by_address[0] = true,
            1 => g.places[it.cursor].parent = Some(0),
            2 => g.places[0].address = Some((0, 0)),
            3 => g.places[0].home = Some((it.cursor, 0)),
            4 => g.places[0].reborrow = Some(0),
            5 => g.blocks[it.next].steps[0].op = Op::Constant(2),
            6 => g.blocks[it.first].unwind = Some(0),
            _ => {
                for block in &mut g.blocks {
                    if change == 7 && matches!(block.end, End::Fail(_)) {
                        block.end = End::Return(Some(it.low), None);
                    }
                    for s in &mut block.steps {
                        match &mut s.op {
                            Op::Locate(_, _, access) if change == 8 => access.extent = 2,
                            Op::Read(_, lane) if change == 9 => lane.offset = 1,
                            Op::Write(_, lane, _) if change == 10 => lane.offset = 1,
                            Op::Write(cell, _, _) if change == 11 => *cell = it.low,
                            Op::Fits(_) if change == 12 => s.error = None,
                            Op::Binary(crate::tree::Binary::Sub, ..) if change == 13 => {
                                s.error = None
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        assert_eq!(transducer(&g), None, "mutation {change}");
    }
}

#[test]
fn effects_and_cross_iteration_state_are_outside_the_byte_domain() {
    let source = source(ACTION);
    let carried = source
        .replace("for i", "let mut previous=0; for i")
        .replace("b-160;", "previous; previous=b;");
    let m = crate::build(&carried).unwrap();
    assert_eq!(transducer(&m.graphs[0]), None);
    let mut g = graph(ACTION);
    let it = g.iterations[0];
    for op in [
        Op::Guard(it.low),
        Op::Assert(it.low),
        Op::Input(it.low, it.high),
        Op::Output(it.low, it.high),
        Op::Call(0, vec![]),
        Op::Foreign(vec![]),
    ] {
        g.blocks[it.first].steps.insert(
            0,
            Step {
                line: 1,
                value: None,
                error: None,
                op,
            },
        );
        assert_eq!(transducer(&g), None);
        g.blocks[it.first].steps.remove(0);
    }
    assert!(transducer(&g).is_some());
}
