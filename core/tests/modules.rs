use pel_core::{declaration, model, module::Program, parse};

const LEAF: &str = include_str!("../examples/copy_bytes.pel");
const FIT: &str = include_str!("../examples/copy_if_fits/main.pel");
const VALUE: &str = include_str!("../examples/copy_value/main.pel");
const COMMON: &str = include_str!("../examples/common.pel");
const EQUAL: &str = include_str!("../examples/equal/main.pel");

#[test]
fn preserves_the_frame_across_two_calls() {
    let p = Program::parse(LEAF, &[FIT, VALUE]).unwrap();
    for n in [0, 1, 2, 7, 128, 254, 255, 256, 257] {
        for m in [0, 1, 9, 128, 254, 255, 256, 257] {
            let mut memory: Vec<u8> = (0..600).map(|i| (i * 13) as u8).collect();
            let mut want = memory.clone();
            let count = if n <= m && n <= 255 { n } else { 0 };
            want.copy_within(300..300 + count, 10);
            assert_eq!(
                p.evaluate_in(&mut memory, &[10..10 + m, 300..300 + n], &[])
                    .unwrap(),
                count as u64
            );
            assert_eq!(want, memory);
        }
    }
}

#[test]
fn passes_shared_views_unchanged() {
    let program = Program::parse(COMMON, &[EQUAL]).unwrap();
    for i in 0..=5 {
        for j in 0..=5 {
            for k in 0..=5 - j {
                let mut data = [0, 1, 0, 1, 2];
                let equal = data[..i] == data[k..k + j];
                let answer = program
                    .evaluate_in(&mut data, &[0..i, k..k + j], &[])
                    .unwrap();
                assert_eq!(answer, u64::from(equal));
                assert_eq!(data, [0, 1, 0, 1, 2]);
            }
        }
    }
}

#[test]
fn checks_caller_obligations_before_committing_updates() {
    let bad = FIT.replace("to.len() < from.len()", "to.len() > from.len()");
    let p = Program::parse(LEAF, &[&bad]).unwrap();
    let mut bytes = [42, 21, 19];
    let err = p.evaluate_in(&mut bytes, &[0..1, 1..3], &[]).unwrap_err();
    assert!(err.contains("Precondition"), "{err}");
    let wrong = VALUE.replace("to[i] == from[i]", "to[i] != from[i]");
    let p = Program::parse(LEAF, &[FIT, &wrong]).unwrap();
    let err = p.evaluate_in(&mut bytes, &[0..1, 1..2], &[]).unwrap_err();
    assert!(err.contains("Postcondition"), "{err}");
    assert_eq!(bytes, [42, 21, 19]);
}

#[test]
fn checks_entry_reads_at_the_call_site() {
    let name="fn load(bytes:&[u8], n:usize) -> usize requires n<bytes.len(), bytes[n]+1<200 ensures result==bytes[n] {return bytes[n];}";
    let src="fn wrapper(a:&[u8], i:usize) -> usize {\n if i>=a.len() {return 0;}\n return load(a, i);\n}";
    let spec = declaration(&format!("{};", name.split('{').next().unwrap())).unwrap();
    let m = model::using(&parse::parse(src).unwrap(), Some(&spec)).unwrap();
    for reason in [
        model::Reason::Access,
        model::Reason::Addition,
        model::Reason::Precondition,
    ] {
        assert!(m.checks.iter().any(|c| c.line == 3 && c.why == reason));
    }
    let p = Program::parse(name, &[src]).unwrap();
    let mut data = [11, 212];
    let range = 0..data.len();
    let view = std::slice::from_ref(&range);
    assert_eq!(p.evaluate_in(&mut data, view, &[0]).unwrap(), 11);
    assert!(p.evaluate_in(&mut data, view, &[1]).is_err());
    assert_eq!(p.evaluate_in(&mut data, view, &[2]).unwrap(), 0);
}

#[test]
fn rejects_unbound_calls_and_mismatched_borrows() {
    for bad in [
        FIT.replace("copy_bytes", "copy_if_fits"),
        FIT.replace("copy_bytes(to, from)", "copy_bytes(from,to)"),
        FIT.replace("copy_bytes(to, from)", "copy_bytes(to)"),
        FIT.replace("copy_bytes(to, from)", "copy_bytes(to,to)"),
        FIT.replace("&mut", "&"),
        FIT.replace("return copy_bytes", "to[0]=0; return copy_bytes"),
        FIT.replace("-> usize", "-> u8"),
    ] {
        assert!(Program::parse(LEAF, &[&bad]).is_err(), "{bad}");
    }
    assert!(Program::parse(FIT, &[]).is_err());
    assert!(Program::parse(LEAF, &[FIT, VALUE, FIT]).is_err());
    assert!(Program::parse(LEAF, &[FIT; 9]).is_err());
}

#[test]
fn booleans_are_distinct_from_bytes() {
    let choose = "fn choose(enabled:bool, n:usize)->bool {return enabled && n>0;}";
    let p = pel_core::reference(choose).unwrap();
    for active in 0..=1 {
        for n in [0, 1, u64::MAX] {
            assert_eq!(
                p.evaluate(&mut [], &[active, n]).unwrap(),
                u64::from(active == 1 && n > 0)
            );
        }
    }
    assert!(p.evaluate(&mut [], &[2, 0]).is_err());
    for bad in [
        "fn bad()->bool {return 1;}",
        "fn bad()->u8 {return false;}",
        "fn bad(v:bool)->usize {return v+1;}",
        "fn bad(n:usize)->bool {if n {return true;} return false;}",
        "fn bad(v:bool)->bool {return v<true;}",
        "fn bad(a:&[u8], n:bool)->usize {return a[n];}",
        "fn bad()->bool {return false == 0;}",
        "fn bad(v:bool)->bool {return v!=0;}",
    ] {
        assert!(pel_core::reference(bad).is_err(), "{bad}");
    }
}

#[test]
fn slice_equality_uses_contents_and_length() {
    let src = "fn test(a:&[u8], b:&[u8], value:bool)->bool ensures result==(a==b) {return value;}";
    let m = model::elaborate(&parse::plain(src).unwrap()).unwrap();
    for (a, b, expected) in [
        (0..0, 4..4, 1),
        (0..2, 2..4, 1),
        (0..2, 0..4, 0),
        (0..2, 1..3, 0),
        (1..3, 1..3, 1),
    ] {
        let pair = [a, b];
        assert_eq!(
            m.evaluate_in(&mut [2, 3, 2, 3], &pair, &[expected])
                .unwrap(),
            expected
        );
        assert!(m
            .evaluate_in(&mut [2, 3, 2, 3], &pair, &[1 - expected])
            .is_err());
    }
    let src="fn keep(a:&mut [u8], x:u8)->usize requires 0<a.len() ensures a==old(a) { a[0]=x; return 1; }";
    let m = model::elaborate(&parse::plain(src).unwrap()).unwrap();
    let mut value = [7, 2, 4];
    assert_eq!(m.evaluate(&mut value, &[7]).unwrap(), 1);
    assert!(m.evaluate(&mut value, &[8]).is_err());
    assert_eq!(value, [7, 2, 4]);
}

#[test]
fn the_interpreter_keeps_the_call_result_separate_from_the_return_value() {
    let p = Program::parse(
        "fn pick(x:usize)->usize {return x;}",
        &["fn classify(x:usize)->bool ensures result==(x==0) { let y=pick(x); return y==0; }"],
    )
    .unwrap();
    for x in [0, 1, u64::MAX] {
        assert_eq!(
            p.evaluate_in(&mut [], &[], &[x]).unwrap(),
            u64::from(x == 0)
        );
    }
    let reverse = EQUAL.replace("return n == a.len();", "return n != a.len();");
    let wrong = Program::parse(COMMON, &[&reverse]).unwrap();
    assert!(wrong.evaluate_in(&mut [3, 3], &[0..1, 1..2], &[]).is_err());
}

#[test]
fn first_field_uses_the_declared_delimiter_and_window() {
    let short = include_str!("../examples/field_is/main.pel");
    let explicit = include_str!("../examples/field_is/loop.pel");
    for source in [short, explicit] {
        let program = Program::parse(COMMON, &[EQUAL, source]).unwrap();
        program.compile().unwrap();
        let input = b"\0begin \nxx\xff begin";
        let mut memory = input.to_vec();
        for n in 0..=input.len() {
            for sep in [0, 10, 32, 120, 255, 256, u64::MAX] {
                let stop = input[..n]
                    .iter()
                    .position(|&x| u64::from(x) == sep)
                    .unwrap_or(n);
                for offset in 0..=input.len() {
                    for len in [0, stop, stop + 1, n]
                        .into_iter()
                        .filter(|&k| offset + k <= input.len())
                    {
                        let view = offset..offset + len;
                        let expected = input[..stop] == input[view.clone()];
                        assert_eq!(
                            program
                                .evaluate_in(&mut memory, &[0..n, view], &[sep])
                                .unwrap(),
                            u64::from(expected)
                        );
                    }
                }
            }
        }
        assert_eq!(&memory, input);
    }
}

#[test]
fn an_early_call_can_skip_the_local_traversal() {
    let choose = "fn choose(s:&[u8],key:&[u8],sep:usize,whole:usize)->bool {
        if whole == 1 { return equal(s, key); }
        return equal(s[0..s.find(sep)], key);
    }";
    let program = Program::parse(COMMON, &[EQUAL, choose]).unwrap();
    let mut bytes = b"key=value".to_vec();
    for whole in [0, 1] {
        for width in 0..=bytes.len() {
            let result = program
                .evaluate_in(&mut bytes, &[0..9, 0..width], &[61, whole])
                .unwrap();
            assert_eq!(result, u64::from(width == if whole == 1 { 9 } else { 3 }));
        }
    }
}

#[test]
fn prefers_system_calls_to_private_names() {
    let system = "system fn open(n: usize) -> (usize, usize) with io = macos 5(n);\n";
    let format = "fn open(n: usize) -> usize { return n; }\npub fn begin(n: usize) -> usize { return open(n); }\n";
    let main = "use system;\nuse format;\npub fn run(n: usize) -> usize with io { let a = begin(n); let (b, e) = open(a); if e != 0 { return 0; } return b; }\n";
    let chosen = parse::module::select(main, "run", &[system, format]).unwrap();
    assert!(chosen.contains("fn open_in_format(n: usize)"), "{chosen}");
    assert!(chosen.contains("return open_in_format(n);"), "{chosen}");
    assert!(chosen.contains("let (b, e) = open_in_system(a);"), "{chosen}");
    let other = format.replace("fn open", "pub fn open");
    let error = parse::module::select(main, "run", &[system, &other]).unwrap_err();
    assert!(
        error.contains("'open' is in both 'system' and 'format'"),
        "{error}"
    );
}

#[test]
fn a_variant_or_field_is_no_use_of_a_type() {
    let hash = "enum Long { Ok, Long }\nconst size: usize = 9;\npub fn hash(n: usize) -> Long { if n > size { return Long::Long; } return Long::Ok; }\n";
    let sign = "use hash;\nenum Sign { Ok, Long }\nstruct Room { size: usize }\npub fn sign(n: usize) -> Sign { let r = Room { size: n }; if r.size > 5 { return Sign::Long; } return Sign::Ok; }\n";
    let main = "use hash;\nuse sign;\npub fn run(n: usize) -> Sign { return sign(n); }\npub fn both(n: usize) -> Sign { if hash(n) == Long::Long { return Sign::Long; } return sign(n); }\n";
    for name in ["run", "both"] {
        let chosen = parse::module::select(main, name, &[hash, sign]).unwrap();
        assert!(chosen.contains("enum Sign { Ok, Long }"), "{chosen}");
        assert!(chosen.contains("return Sign::Long;"), "{chosen}");
        assert!(chosen.contains("struct Room { size: usize }"), "{chosen}");
        assert!(!chosen.contains("Long_in"), "{chosen}");
    }
}
