mod support;

use pel_compiler::{arm64, build, build_with, contracts, ir::Op, tree::Unit};

fn project(source: &str) -> Result<String, String> {
    let m = build(source).unwrap();
    let text = contracts::exact_result(&m.graphs[m.find("f").unwrap()], 512)?;
    build_with("", &[&text]).unwrap();
    Ok(text)
}

fn handled(read: &str) -> String {
    format!(
        "pub fn f(a:&[u8],i:usize)->usize {{
             match try a[{read}] {{ok(v) {{return v;}} error(e) {{return e;}}}}
         }}"
    )
}

#[test]
fn the_error_precedes_every_byte_of_the_ordered_read() {
    for width in [1, 2, 4, 8] {
        for order in ["le", "be"] {
            let source = handled(&format!("i: {order} u{}", width * 8));
            let page = project(&source).unwrap();
            assert!(!page.contains("requires"));
            if width == 1 {
                assert!(page.contains("i >= a.len() ==> result == 34"));
                assert!(page.contains("i < a.len() ==> result == a[i];"));
                continue;
            }
            let sum = (0..width)
                .map(|i| {
                    let digit = if order == "le" { i } else { width - i - 1 };
                    format!("a[i + {i}] * {}", 256u64.pow(digit))
                })
                .collect::<Vec<_>>()
                .join(" + ");
            let expected = format!(
                "i > a.len() ==> result == 34,\n        \
                 i <= a.len() && a.len() - i < {width} ==> result == 34,\n        \
                 i <= a.len() && a.len() - i >= {width} ==> result == {sum};\n"
            );
            assert_eq!(page.split_once("ensures ").unwrap().1, expected);
        }
    }
}

#[test]
fn only_representable_fixed_ends_collapse_to_one_threshold() {
    let fixed = project(&handled("8: le u64")).unwrap();
    assert!(fixed.contains("a.len() < 16 ==> result == 34"));
    assert!(fixed.contains("a.len() >= 16 ==> result == a[8 + 0] * 1"));
    let edge = project(&handled("18446744073709551615: be u16")).unwrap();
    assert!(edge.contains("18446744073709551615 > a.len() ==> result == 34"));
    assert!(edge.contains("a.len() - 18446744073709551615 < 2 ==> result == 34"));
    assert!(!edge.contains("a.len() >= 1 ==>"));
}

#[test]
fn checked_offsets_and_both_arm_bodies_preserve_their_failures() {
    let page = project(
        "pub fn f(a:&[u8],i:usize,n:usize,d:usize)->usize {
            match try a[1+i*n/d: be u16] {
                ok(v) {let x:u8=v; return x;}
                error(e) {return e.wrapping_add(1);}
            }
        }",
    )
    .unwrap();
    for goal in [
        "i.mul_high(n) != 0 ==> result == 75.wrapping_add(1)",
        "i.mul_high(n) == 0 && d <= 0 ==> result == 33.wrapping_add(1)",
        "d > 0 && 1.add_high(i * n / d) != 0 ==> result == 75.wrapping_add(1)",
        "1 + i * n / d > a.len() ==> result == 34.wrapping_add(1)",
        "a.len() - (1 + i * n / d) < 2 ==> result == 34.wrapping_add(1)",
        "a[1 + i * n / d + 1] * 1 <= 255",
    ] {
        assert!(page.contains(goal), "{page}");
    }
    assert!(!page.contains("requires"));
}

#[test]
fn trapping_bounds_remain_obligations_for_discarded_reads() {
    let page = project("pub fn f(a:&[u8])->usize {return a[0: be u16];}").unwrap();
    assert!(page.contains("a.len() >= 2, result == a[0 + 0] * 256 + a[0 + 1] * 1"));
    let byte = project("pub fn f(a:&[u8])->usize {return a[0: le u8];}").unwrap();
    assert!(byte.contains("0 < a.len(), result == a[0]"));
    let text = "pub fn f(a:&[u8],i:usize)->usize {
        if i==0 {return 10;}
        let unused=a[i: le u32];
        return 11;
    }";
    let page = project(text).unwrap();
    assert!(!page.contains("requires") && !page.contains("result == 34"));
    for goal in ["i <= a.len()", "a.len() - i >= 4", "result == 11"] {
        assert!(page.contains(&format!("i != 0 ==> {goal}")));
    }
}

#[test]
fn reject_unsupported_handlers_and_mismatched_projections() {
    let source = handled("i: le u64");
    let calls = source.replace("return e;", "return g(e);");
    assert!(project(&format!("fn g(k:usize)->usize {{return k;}} {calls}")).is_err());
    assert!(project(&source.replace("a[i:", "a[1..][i:")).is_err());
    for change in 0..4 {
        let mut m = build(&source).unwrap();
        let g = &mut m.graphs[0];
        for step in g.blocks.iter_mut().flat_map(|b| &mut b.steps) {
            match &mut step.op {
                Op::Read(_, lane) if change == 0 => lane.order = None,
                Op::Read(_, lane) if change == 1 => lane.offset = 1,
                Op::Read(_, lane) if change == 2 => lane.unit = Unit::INT,
                Op::Locate(_, _, access) if change == 3 => access.extent = 4,
                _ => {}
            }
        }
        assert!(contracts::exact_result(g, 512).is_err());
    }
}

#[test]
fn the_handler_must_receive_the_status_of_this_check() {
    let mut m = build(&handled("i: be u16")).unwrap();
    let g = &mut m.graphs[0];
    let (index, status) = g
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .find_map(|s| match s.op {
            Op::Locate(_, index, _) => Some((index, s.error.unwrap())),
            _ => None,
        })
        .unwrap();
    for step in g.blocks.iter_mut().flat_map(|b| &mut b.steps) {
        if let Op::Bind(_, v) = &mut step.op {
            if *v == status {
                *v = index;
            }
        }
    }
    assert!(contracts::exact_result(g, 512).is_err());
}

#[test]
fn caught_status_and_trapping_checks_differ_on_the_native_boundary() {
    let source = format!(
        "{} pub fn direct(a:&[u8],i:usize)->usize {{return a[i: be u16];}}",
        handled("i: be u16")
    );
    let m = build(&source).unwrap();
    let options = arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    };
    for image in [
        arm64::compile_without_search(&m, &options).unwrap(),
        arm64::compile(&m, &options).unwrap(),
    ] {
        support::function(&image, "f", false, &[]);
        support::function(&image, "direct", true, &[]);
        support::run(
            &image,
            r#"
extern W f(const unsigned char *, W, W);
extern W direct(const unsigned char *, W, W);
int main(void) {
    const unsigned char data[] = {0, 254, 17};
    if (f(data, 3, 1) != 0xfe11 || direct(data, 3, 1) != 0xfe11) return 1;
    if (f(data, 2, 1) != 34 || f(data, 3, UINT64_MAX) != 34) return 2;
    signal(SIGTRAP, trapped);
    direct(data, 2, 1);
    return 3;
}
"#,
        );
    }
}
