use crate::Bound;

fn expand(code: &mut Vec<Ins>, read: u16, write: u16, keep: u16) -> bool {
    super::super::maps::expand(code, read, write, keep, &[])
}
use super::{parse, read, render, run_memory, Ins};

fn kernel(body: &str) -> Vec<Ins> {
    let mut code = parse(&format!("Movz 5 0; Cmp 5 1; Bhs 4; Ldrb 6 0 5; {body}; Strb 10 2 5; Addi 5 5 1; Branch 0; Mov 0 1; Ret"));
    let end = code.len() - 2;
    code[2].to = Some(end);
    code[end - 1].to = Some(1);
    code
}

fn interval(lo: u64, hi: u64, op: &str) -> Vec<Ins> {
    kernel(&format!("{op}; Movz 11 {lo}; Cmp 6 11; Ext (Csel 1 0 0 10 10 6 2); Movz 11 {hi}; Cmp 11 6; Ext (Csel 1 0 0 10 10 6 2)"))
}

fn compare(before: &[Ins]) {
    compare_bound(before, &[]);
}

fn compare_bound(before: &[Ins], bounds: &[Bound]) {
    compare_homes(before, bounds, 0x2f, 32);
}

fn compare_homes(before: &[Ins], bounds: &[Bound], keep: u16, stride: u64) {
    let mut after = before.to_owned();
    assert!(super::super::maps::expand(&mut after, 1, 4, keep, bounds));
    let printed = render(&after, false);
    assert_eq!(render(&read(&printed).unwrap(), false), printed);
    assert_eq!(
        printed
            .iter()
            .filter(|x| x.starts_with("Vstore 16 "))
            .count(),
        stride as usize / 16
    );
    assert_eq!(
        printed
            .iter()
            .filter(|x| x.starts_with("Vstore 8 "))
            .count(),
        1
    );
    for n in (0..=65).chain([127, 128, 129, 256, 271]) {
        for start in [0x1003, u64::MAX - n] {
            for salt in [0, 1, 9, 51, 77, 238, 254, 255] {
                let mut r = [u64::MAX; 16];
                r[0] = start;
                r[1] = n;
                r[2] = 0x4131;
                r[3] = n + 3;
                r[4] = salt;
                let load = |addr: u64| {
                    assert!((start..start + n).contains(&addr));
                    ((addr - start) * 47 + salt) as u8
                };
                let a = run_memory(before, r, 0, load);
                let b = run_memory(&after, r, 0, load);
                assert_eq!((a.ret, b.ret), (n, n));
                assert_eq!(a.visits.len(), 2 * n as usize);
                for write in [false, true] {
                    let trace = |events: Vec<(u64, Option<u64>)>| {
                        events
                            .into_iter()
                            .filter(|(_, x)| x.is_some() == write)
                            .collect::<Vec<_>>()
                    };
                    let mut expected = trace(a.visits.clone());
                    let width = if n >= stride {
                        stride
                    } else if n >= 8 {
                        8
                    } else {
                        1
                    };
                    if n % width != 0 {
                        let end = expected.len();
                        expected.truncate(end - end % width as usize);
                        expected
                            .extend_from_slice(&trace(a.visits.clone())[end - width as usize..]);
                    }
                    assert_eq!(expected, trace(b.visits.clone()));
                }
            }
        }
    }
}

#[test]
fn intervals_and_byte_wrap() {
    for (lo, hi) in [
        (0, 0),
        (0, 255),
        (10, 160),
        (150, 157),
        (96, 255),
        (255, 255),
    ] {
        for op in ["Addi 10 6 13", "Subi 10 6 244", "Addi 10 6 4095"] {
            compare(&interval(lo, hi, op));
        }
    }
}

#[test]
fn equality_and_substitution() {
    for (c, v) in [(0, 1), (1, 255), (70, 25), (180, 180), (255, 0)] {
        compare(&kernel(&format!(
            "Movz 11 {c}; Movz 10 {v}; Cmp 6 11; Ext (Csel 1 0 0 10 10 6 0)"
        )));
    }
}

#[test]
fn rejects_aliases_wrong_limits_and_live_scratch() {
    let src = interval(20, 100, "Addi 10 6 15");
    for (read, write, keep) in [
        (0, 4, 0),
        (1, 0, 0),
        (1, 5, 0),
        (4, 1, 0),
        (1, 4, 0xff),
        (1, 4, 0xffff),
    ] {
        assert!(!expand(&mut src.clone(), read, write, keep));
    }
    for (pc, arg, value) in [
        (1, 1, 3),
        (3, 1, 2),
        (3, 2, 4),
        (4, 1, 5),
        (5, 0, 6),
        (7, 3, 0),
        (11, 2, 4),
        (12, 2, 2),
        (14, 1, 6),
    ] {
        let mut code = src.clone();
        code[pc].a[arg] = value;
        assert!(!expand(&mut code, 1, 4, 0x2f), "{pc} {arg} {value}");
    }
    let mut code = src.clone();
    code[2].to = Some(6);
    assert!(!expand(&mut code, 1, 4, 0x2f));
}

#[test]
fn vector_operands_are_bounded() {
    for bad in [
        "Vdup8 1 31",
        "Vdup8 8 0",
        "Vdup8 1 1 2",
        "Vimm8 2 32 0",
        "Vimm8 5 1 8",
        "Vimm8 16 1 0",
        "Vstore 8 2 5",
        "Vstore 4 0 2 5",
        "Vstore 8 8 2 5",
        "Vstore 16 4 31 5",
        "Vector (Vldr 7 5 2 3)",
        "Vstore 3 31 1",
        "Vadd8 2 8 1",
        "Vge8 3 1",
        "Vge8 6 0 1 2",
    ] {
        assert!(read(&[bad.into()]).is_none(), "{bad}");
    }
}

#[test]
fn require_proved_byte_parameter() {
    for cmp in [
        "Cmp 4 6; Ext (Csel 1 0 0 10 6 4 2)",
        "Cmp 6 4; Ext (Csel 1 0 0 10 4 6 2)",
    ] {
        let code = kernel(cmp);
        let b = Bound {
            register: 4,
            min: 0,
            max: 255,
            below: 0,
        };
        compare_bound(&code, &[b]);
        let allowed =
            |c: &[Ins], bs: &[Bound]| super::super::maps::expand(&mut c.to_owned(), 1, 4, 0x3f, bs);
        assert!(!allowed(&code, &[]));
        assert!(!allowed(&code, &[Bound { max: 256, ..b }]));
        assert!(!allowed(&code, &[Bound { register: 3, ..b }]));
        let mut overwritten = code;
        overwritten[0].a[0] = 4;
        assert!(!allowed(&overwritten, &[b]));
    }
}

#[test]
fn independent_addresses_use_only_free_scratch_registers() {
    let code = interval(11, 33, "Addi 10 6 77");
    compare_homes(&code, &[], 0xe02f, 16);
    compare_homes(&code, &[], 0xc02f, 32);
}

#[test]
fn singleton_intervals_use_equality_masks() {
    for (key, value) in [(1, 0), (0, 255), (255, 1), (2, 7), (117, 43)] {
        let mut code = kernel(&format!(
            "Movz 11 {key}; Movz 10 {value}; Cmp 6 11; Ext (Csel 1 0 0 10 10 6 0)"
        ));
        assert!(expand(&mut code, 1, 4, 0x2f));
        let count = |name| code.iter().filter(|ins| ins.op == name).count();
        assert_eq!(count("Vceq"), 3);
        assert_eq!(count("Vge8"), 0);
        assert_eq!(
            count("Vmin"),
            if (value + 256 - key) % 256 == 255 {
                0
            } else {
                3
            }
        );
    }
}
