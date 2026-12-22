use pel_core::reference;

const COMMON: &str = include_str!("../examples/common.pel");
const TRANSFER: &str = include_str!("../examples/transfer.pel");

#[test]
fn shared_slices_allow_overlap() {
    let f = reference(COMMON).unwrap();
    let input = *b"ababaab";
    let mut data = input;
    for a in 0..=data.len() {
        for b in a..=data.len() {
            for c in 0..=data.len() {
                for d in c..=data.len() {
                    let n = input[a..b]
                        .iter()
                        .zip(&input[c..d])
                        .take_while(|(x, y)| x == y)
                        .count();
                    assert_eq!(
                        f.evaluate_in(&mut data, &[a..b, c..d], &[]).unwrap(),
                        n as u64
                    );
                    assert_eq!(input, data);
                }
            }
        }
    }
}

#[test]
fn disjoint_transfer_preserves_other_bytes() {
    let f = reference(TRANSFER).unwrap();
    let input = *b"abcdef";
    for a in 0..=input.len() {
        for b in a..=input.len() {
            for c in 0..=input.len() {
                for d in c..=input.len() {
                    let mut data = input;
                    let result = f.evaluate_in(&mut data, &[a..b, c..d], &[0, 0]);
                    if a == b || c == d || a.max(c) < b.min(d) {
                        assert!(result.is_err());
                        assert_eq!(data, input);
                    } else {
                        assert_eq!(result.unwrap(), input[a] as u64);
                        let mut expected = input;
                        expected[a] = input[c];
                        assert_eq!(data, expected);
                    }
                }
            }
        }
    }
}

#[test]
fn empty_exclusive_ranges_own_no_bytes() {
    let f = reference("fn sizes(a:&mut [u8],x:usize,b:&[u8])->usize {return b.len();}").unwrap();
    let mut data = [0; 7];
    assert_eq!(f.evaluate_in(&mut data, &[3..3, 0..7], &[9]), Ok(7));
    assert_eq!(f.evaluate_in(&mut data, &[0..7, 2..2], &[9]), Ok(0));
    assert!(f
        .evaluate_in(&mut data, &[3..5, 4..7], &[9])
        .unwrap_err()
        .contains("overlapping"));
    assert!(f.evaluate_in(&mut data, &[4..4, 0..8], &[9]).is_err());
}

#[test]
fn every_argument_uses_fresh_slots() {
    for src in [
        "fn f(a:&[u8],a:&[u8])->usize{return 0;}",
        "fn f(a:usize,a:&[u8])->usize{return 0;}",
        "fn f(result:&[u8])->usize{return 0;}",
        "fn f(a:&[u8],b:&[u8],c:&[u8],d:&[u8],e:u8)->usize{return 0;}",
        "fn f(a:&mut [u8],b:&[u8])->usize{b[0]=1;return a.len();}",
    ] {
        assert!(reference(src).is_err());
    }
}

const COPY: &str = include_str!("../examples/copy_bytes.pel");
const FILL: &str = include_str!("../examples/fill.pel");
const REPLACE: &str = include_str!("../examples/replace.pel");

#[test]
fn copy_accounts_for_the_rest_of_the_slice() {
    let copy = reference(COPY).unwrap();
    let input = *b"hello world";
    for i in 0..=input.len() {
        for j in i..=input.len() {
            for n in 0..=input.len() - j {
                let mut mem = input;
                let result = copy.evaluate_in(&mut mem, &[i..j, j..j + n], &[]);
                let mut check = input;
                if n > j - i {
                    assert!(result.is_err());
                } else {
                    check[i..i + n].copy_from_slice(&input[j..j + n]);
                    assert_eq!(result, Ok(n as u64));
                }
                assert_eq!(mem, check);
            }
        }
    }
}

#[test]
fn updates_read_the_selected_snapshot() {
    let fill = reference(FILL).unwrap();
    let replace = reference(REPLACE).unwrap();
    for i in 0..256 {
        let input: [u8; 8] = std::array::from_fn(|j| ((i >> j) & 1) as u8);
        for n in 0..=input.len() {
            let mut data = input;
            let mut expected = input;
            let hits = expected[..n].iter().filter(|&&x| x == 1).count();
            assert_eq!(replace.evaluate(&mut data[..n], &[1, 255]), Ok(hits as u64));
            for x in &mut expected[..n] {
                if *x == 1 {
                    *x = 255;
                }
            }
            assert_eq!(data, expected);
            assert_eq!(fill.evaluate(&mut data[..n], &[2]), Ok(n as u64));
            expected[..n].fill(2);
            assert_eq!(data, expected);
        }
    }
}

#[test]
fn quantified_guards_scope_their_accesses() {
    let src = "fn first(a:&[u8])->usize
        ensures forall j in 0..5: j<a.len() && old(a[j])==0 ==> a[j]==0
        {return 0;}";
    let ok = reference(src).unwrap();
    let bad = reference(&src.replace("a[j]==0", "a[j]==1")).unwrap();
    assert_eq!(ok.evaluate(&mut [0, 2], &[]), Ok(0));
    assert_eq!(bad.evaluate(&mut [1], &[]), Ok(0));
    assert!(bad.evaluate(&mut [2, 0], &[]).is_err());
    assert!(reference(&src.replace("old(a[j])", "old(result)")).is_err());
    assert!(reference(&src.replace("old(a[j])", "old(old(j))")).is_err());
}
