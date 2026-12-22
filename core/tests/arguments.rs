use pel_core::module::Program;

const FIND: &str = include_str!("../examples/find_from.pel");
const LINE: &str = include_str!("../examples/next_line/main.pel");
const FIELD: &str = include_str!("../examples/field_end/main.pel");
const COMMON: &str = include_str!("../examples/common.pel");
const SAME: &str = include_str!("../examples/equal/main.pel");
const TOKEN: &str = include_str!("../examples/token_is/main.pel");

#[test]
fn computed_inputs_use_the_entry_state() {
    let leaf = "fn pick(a: usize, b: usize, c: usize) -> usize { return a+b+c; }";
    let p = Program::parse(
        leaf,
        &["fn sum(a: usize, b: usize) -> usize { return pick(b,a,b+1); }"],
    )
    .unwrap();
    for a in 0..8 {
        for b in 0..8 {
            assert_eq!(p.evaluate_in(&mut [], &[], &[a, b]).unwrap(), a + 2 * b + 1);
        }
    }
    assert!(p.evaluate_in(&mut [], &[], &[1, u64::MAX]).is_err());
    p.compile().unwrap();
}

#[test]
fn byte_arguments_are_checked_before_entry() {
    let leaf = "fn take(x:u8)->usize { return 1; }";
    let p = Program::parse(leaf, &["fn consume(x:usize)->usize { return take(x); }"]).unwrap();
    assert_eq!(p.evaluate_in(&mut [], &[], &[255]).unwrap(), 1);
    assert!(p
        .evaluate_in(&mut [], &[], &[256])
        .unwrap_err()
        .contains("Byte"));
    assert!(Program::parse(leaf, &["fn wrong()->usize {return take(true);}"]).is_err());
    let flag = "fn flag(b:bool)->bool {return b;}";
    assert!(Program::parse(flag, &["fn wrong()->bool {return flag(0);}"]).is_err());
    let yes = Program::parse(flag, &["fn yes()->bool {let r=flag(true);return r;}"]).unwrap();
    assert_eq!(yes.evaluate_in(&mut [], &[], &[]).unwrap(), 1);
}

#[test]
fn the_original_operand_survives_a_swap() {
    let leaf = "fn select(a:usize,b:usize)->usize {if a<b {return a;} return b;}";
    let caller = "fn ordered(a:usize,b:usize)->bool {let v=select(b,a); return v==a;}";
    let p = Program::parse(leaf, &[caller]).unwrap();
    p.compile().unwrap();
    for x in [0, 1, 3, u64::MAX] {
        for y in [0, 1, 3, u64::MAX] {
            assert_eq!(
                p.evaluate_in(&mut [], &[], &[x, y]).unwrap(),
                u64::from(x <= y)
            );
        }
    }
}

#[test]
fn entry_reads_follow_the_selected_window() {
    let leaf="fn pick(a:&[u8], b:&[u8], i:usize)->usize requires i<a.len(),i<b.len(),a[i]<b[i] {return b[i];}";
    let src="fn use_it(data:&[u8],at:usize)->usize requires data.len()>=6 {return pick(data[3..6],data[0..3],at);}";
    let p = Program::parse(leaf, &[src]).unwrap();
    let mut data = [7, 4, 1, 0, 4, 3];
    let range = 0..data.len();
    let views = std::slice::from_ref(&range);
    assert_eq!(p.evaluate_in(&mut data, views, &[0]).unwrap(), 7);
    for at in [1, 2, 3] {
        assert!(p
            .evaluate_in(&mut data, views, &[at])
            .unwrap_err()
            .contains("Precondition"));
    }
    p.compile().unwrap();
}

#[test]
fn fields_are_local_to_the_requested_interval() {
    let line = Program::parse(FIND, &[LINE]).unwrap();
    let field = Program::parse(FIND, &[FIELD]).unwrap();
    let token = Program::parse(COMMON, &[SAME, TOKEN]).unwrap();
    for p in [&line, &field, &token] {
        p.compile().unwrap();
    }
    let data = b" a b\nc\0d\n e";
    for start in 0..=data.len() {
        let n = data.len();
        let view = 0..n;
        let views = std::slice::from_ref(&view);
        let mut input = *data;
        let end = data[start..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(0, |i| i + start + 1);
        assert_eq!(
            line.evaluate_in(&mut input, views, &[start as u64])
                .unwrap(),
            end as u64
        );
        for limit in start..=n {
            let words = [start as u64, limit as u64];
            let stop = data[start..limit]
                .iter()
                .position(|&b| b == b' ')
                .map_or(limit, |i| i + start);
            assert_eq!(
                field.evaluate_in(&mut input, views, &words).unwrap(),
                stop as u64
            );
            let exact = [0..n, start..limit];
            assert_eq!(token.evaluate_in(&mut input, &exact, &words).unwrap(), 1);
            assert_eq!(input, *data);
        }
    }
}
