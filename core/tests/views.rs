use pel_core::{model, module::Program, parse};

fn written(src: &str) -> model::Model {
    model::elaborate(&parse::plain(src).unwrap()).unwrap()
}

const COMMON: &str = include_str!("../examples/common.pel");
const EQUAL: &str = include_str!("../examples/equal/main.pel");
const SAME_KEY: &str = include_str!("../examples/same_key/main.pel");

#[test]
fn compares_embedded_keys_and_rejects_incomplete_views() {
    let p = Program::parse(COMMON, &[EQUAL, SAME_KEY]).unwrap();
    p.compile().unwrap();
    for a in [0u8, 1, 2, 3, 7, 255] {
        for b in [0u8, 1, 2, 3, 7, 255] {
            for n in [0, 1, 2, 3, 4, 6, 260] {
                for m in [0, 2, 3, 5, 9, 258] {
                    let mut input = [0u8; 520];
                    input[1] = a;
                    input[261] = b;
                    let result = p
                        .evaluate_in(&mut input, &[0..n, 260..260 + m], &[])
                        .unwrap();
                    let expected = a == b && n >= 3 + a as usize && m >= 3 + b as usize;
                    assert_eq!(result, u64::from(expected));
                }
            }
        }
    }
    let mut record = [2, 2, 0, 9, 7, 1, 2, 1, 9, 6, 7];
    let same = [0..5, 0..5];
    assert_eq!(p.evaluate_in(&mut record, &same, &[]).unwrap(), 1);
    let pair = [0..5, 5..11];
    assert_eq!(p.evaluate_in(&mut record, &pair, &[]).unwrap(), 0);
    record[9] = 7;
    assert_eq!(p.evaluate_in(&mut record, &pair, &[]).unwrap(), 1);
}

#[test]
fn slices_are_checked_even_when_empty() {
    let m = written("fn suffix(a:&[u8], lo:usize, end:usize) -> bool ensures (a[lo..end] == a[lo..end]) == result { return true; }");
    for (lo, end, valid) in [
        (0, 0, true),
        (3, 3, true),
        (1, 3, true),
        (4, 4, false),
        (3, 2, false),
        (3, 4, false),
    ] {
        assert_eq!(m.evaluate(&mut [1, 2, 3], &[lo, end]).is_ok(), valid);
    }
}

#[test]
fn snapshots_keep_their_original_bytes() {
    let m = written("fn edit(a:&mut [u8], v:u8) -> usize requires 2 <= a.len() ensures old(a[1..a.len()]) == a[1..a.len()] { a[0]=v; return 0; }");
    let mut a = [4, 5, 6];
    assert_eq!(m.evaluate(&mut a, &[7]).unwrap(), 0);
    assert_eq!(a, [7, 5, 6]);
}

#[test]
fn a_precondition_cannot_read_outside_the_selected_range() {
    let m =
        written("fn check(a:&[u8], n:usize) -> bool requires a[0..n] == a[0..n] { return true; }");
    let mut memory = [7; 4];
    for n in [2, 4, u64::MAX] {
        assert!(m
            .evaluate_in(&mut memory, std::slice::from_ref(&(0..1)), &[n])
            .is_err());
    }
}

#[test]
fn a_mutable_borrow_preserves_both_sides() {
    let leaf = include_str!("../examples/copy_bytes.pel");
    let at = include_str!("../examples/copy_at/main.pel");
    let p = Program::parse(leaf, &[at]).unwrap();
    p.compile().unwrap();
    for pos in 0..=9usize {
        for n in 0..=9usize {
            let mut bytes = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
            let mut expected = bytes;
            let r = p.evaluate_in(&mut bytes, &[1..9, 9..9 + n], &[pos as u64]);
            if pos + n <= 8 {
                expected.copy_within(9..9 + n, 1 + pos);
                assert_eq!(r.unwrap(), n as u64);
            } else {
                assert!(r.is_err());
            }
            assert_eq!(bytes, expected);
        }
    }
}

#[test]
fn a_callee_reads_relative_to_the_new_base() {
    let leaf="fn first(x:&[u8])->usize requires 0<x.len(), x[0]<100 ensures result==x[0] { return x[0]; }";
    let caller = "fn second(x:&[u8])->usize { return first(x[1..2]); }";
    let p = Program::parse(leaf, &[caller]).unwrap();
    let range = 1..3;
    let args = std::slice::from_ref(&range);
    assert_eq!(p.evaluate_in(&mut [0, 234, 12], args, &[]).unwrap(), 12);
    assert!(p.evaluate_in(&mut [0, 12, 234], args, &[]).is_err());
}
