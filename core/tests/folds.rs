use pel_core::{declaration, module::Program, reference};

const NUMERAL: &str = include_str!("../examples/parse_index/numeral.pel");
const INDEX: &str = include_str!("../examples/parse_index/main.pel");
const FIELD: &str = include_str!("../examples/field_index/main.pel");
const LOOP: &str = include_str!("../examples/field_index/loop.pel");
const OPERAND: &str = include_str!("../examples/operand/main.pel");
const BACK: &str = include_str!("../examples/refers_back/main.pel");
const WORD: &str = include_str!("../examples/read_be32/word.pel");
const NUMBER: &str = include_str!("../examples/read_be32/main.pel");
const SIZE: &str = include_str!("../examples/read_size/main.pel");

const INVALID: u64 = 1 << 63;

fn with(rule: &str, text: &str) -> String {
    format!("{rule}\n{text}")
}

#[test]
fn evaluates_the_first_field() {
    let leaf = with(NUMERAL, INDEX);
    for source in [FIELD, LOOP] {
        let outer = with(NUMERAL, source);
        let program = Program::parse(&leaf, &[&outer]).unwrap();
        for (line, want) in [
            ("", INVALID),
            (" 12", INVALID),
            ("12 13", 12),
            ("007", 7),
            ("1x 2", INVALID),
            ("9223372036854775807 1", INVALID - 1),
            ("9223372036854775808 1", INVALID),
            ("99999999999999999999999999999999999999999999 1", INVALID),
        ] {
            let mut bytes = line.as_bytes().to_vec();
            let all = 0..bytes.len();
            let answer = program.evaluate_in(&mut bytes, &[all], &[32]).unwrap();
            assert_eq!(answer, want, "{line}");
        }
    }
}

#[test]
fn evaluates_a_named_value() {
    let texts = [INDEX, OPERAND, BACK].map(|text| with(NUMERAL, text));
    let evaluate = |outer: &str| {
        let program = Program::parse(&texts[0], &[&texts[1], outer]).unwrap();
        let mut results = Vec::new();
        for line in ["12 7 x 9223372036854775807", "", " "] {
            let mut bytes = line.as_bytes().to_vec();
            for at in 0..=bytes.len() {
                let field = line[at..].split(' ').next().unwrap();
                let value = field.parse().ok().filter(|&n| n < INVALID);
                for step in [0, 7, 8, 12, 13, INVALID, INVALID + 1, u64::MAX] {
                    let all = 0..bytes.len();
                    let args = [at as u64, step];
                    let answer = program.evaluate_in(&mut bytes, &[all], &args);
                    let want = value.unwrap_or(INVALID) < step;
                    results.push(answer.map(|answer| assert_eq!(answer, want.into())));
                }
            }
        }
        results
    };
    assert!(evaluate(&texts[2]).iter().all(Result::is_ok));
    let wrong = texts[2].replace("return n < step", "return n <= step");
    let results = evaluate(&wrong);
    assert!(results.iter().any(Result::is_err) && results.iter().any(Result::is_ok));
}

#[test]
fn a_named_value_comes_from_a_bound_call() {
    let head = "fn f(s: &[u8], k: usize) -> bool ensures let n = numeral(s), result == (n < k)";
    let parse = |text: &str| Program::parse(&with(NUMERAL, INDEX), &[&with(NUMERAL, text)]);
    let good = format!("{head} {{ let v = parse_index(s); return v < k; }}");
    assert!(parse(&good).is_ok());
    for (from, to, cause) in [
        (
            "{ let v",
            "{ if k == 0 { return false; } let v",
            "must come from a call",
        ),
        ("let n =", "let k =", "repeated binding 'k'"),
        ("numeral(s)", "s.len()", "expected a fold"),
    ] {
        let text = good.replacen(from, to, 1);
        assert_ne!(text, good);
        let err = parse(&text).err().unwrap();
        assert!(err.contains(cause), "{err}");
    }
}

#[test]
fn a_parenthesized_operand_does_not_start_a_fold() {
    let text = "fn opposite(x: i64) -> i64
        ensures -(x) <= 9223372036854775807 ==> result == -(x),
                -(x) > 9223372036854775807 ==> result == 0;";
    let policy = |text: &str| pel_core::page(text, None).unwrap().0;
    assert_eq!(policy(text), policy(&text.replace("-(x)", "-x")));
    assert_ne!(policy(text), policy(&text.replace("result == -(x)", "result == x")));
    for (from, to, reason) in [
        ("x: i64", "x: u64", "needs a signed number"),
        ("-(x)", "unknown(x)", "unknown fold 'unknown'"),
        ("ensures", "ensures let n =", "expected a fold"),
    ] {
        let error = pel_core::page(&text.replace(from, to), None).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
}

#[test]
fn evaluates_a_window() {
    let (leaf, outer) = (with(WORD, NUMBER), with(WORD, SIZE));
    let program = Program::parse(&leaf, &[&outer]).unwrap();
    let mut data = [9, 0, 0, 1, 2, 255, 255, 255, 255];
    for at in 0..=5 {
        let want = u32::from_be_bytes(data[at..at + 4].try_into().unwrap());
        let range = 0..data.len();
        let answer = program.evaluate_in(&mut data, &[range], &[at as u64]);
        assert_eq!(answer.unwrap(), u64::from(want));
    }
}

#[test]
fn evaluation_checks_the_declared_result() {
    let wrong = with(NUMERAL, &INDEX.replace("(c - b'0')", "(c - b'0') + 1"));
    let program = reference(&wrong).unwrap();
    let err = program.evaluate(&mut b"41".to_vec(), &[]).unwrap_err();
    assert!(err.contains("does not satisfy fold 'numeral'"), "{err}");
    let zero = "fn f(s: &[u8]) -> usize ensures numeral(s, result) { return 0; }";
    let program = reference(&with(NUMERAL, zero)).unwrap();
    assert_eq!(program.evaluate(&mut b"0".to_vec(), &[]).unwrap(), 0);
    for bytes in [b"".as_slice(), b"1", b"x"] {
        assert!(program.evaluate(&mut bytes.to_vec(), &[]).is_err());
    }
}

#[test]
fn evaluation_rejects_an_unsolved_relation() {
    let source = "fn f(s: &[u8]) -> usize ensures any(s, result) { return 0; }";
    let loose = "fold any(v: usize, b: u8, w: usize) initial 0 empty 0 invalid 9 { w <= v + b }";
    let program = reference(&with(loose, source)).unwrap();
    let err = program.evaluate(&mut [1], &[]).unwrap_err();
    assert!(err.contains("requires an equation for 'w'"), "{err}");
    let square = "fold any(v: usize, b: u8, w: usize) initial 2 empty 0 invalid 9 { w == v * v }";
    let program = reference(&with(square, source)).unwrap();
    let err = program.evaluate(&mut [1; 8], &[]).unwrap_err();
    assert!(err.contains("exceeds 128 bits"), "{err}");
}

#[test]
fn a_difference_requires_a_nonnegative_result() {
    let rule = "fold down(v: usize, b: u8, w: usize) initial 5 empty 5 invalid 9 { v - b == w }";
    let source = "fn f(s: &[u8], x: usize) -> usize ensures down(s, result) { return x; }";
    let program = reference(&with(rule, source)).unwrap();
    assert_eq!(program.evaluate(&mut [2, 3], &[0]).unwrap(), 0);
    assert_eq!(program.evaluate(&mut [2, 4], &[9]).unwrap(), 9);
    assert!(program.evaluate(&mut [2, 4], &[0]).is_err());
}

#[test]
fn an_unused_fold_leaves_the_interface_alone() {
    let text = "fn f(s: &[u8]) -> usize ensures numeral(s, result);";
    let policy = |source: &str| declaration(source).unwrap().interface(false).unwrap().0;
    let one = policy(&with(NUMERAL, text));
    assert_eq!(one, policy(&with(WORD, &with(NUMERAL, text))));
}

#[test]
fn bounds_the_expanded_claim() {
    let mut sum = String::from("b");
    for _ in 0..6 {
        sum = format!("({sum} + {sum})");
    }
    let tests = vec![format!("w == {sum}"); 16].join(" && ");
    let rule =
        format!("fold big(v: usize, b: u8, w: usize) initial 0 empty 0 invalid 9 {{ {tests} }}");
    let text = with(&rule, "fn f(s: &[u8]) -> usize ensures big(s, result);");
    let err = declaration(&text).unwrap_err();
    assert!(err.contains("proof budget"), "{err}");
}
