use pel_core::{arm::compile, model::Reason, prefix::Rule, reference};

#[test]
fn every_cut_of_a_record_stream() {
    let model = reference(include_str!("../examples/recover.pel")).unwrap();
    let mut log = vec![];
    let mut boundaries = vec![0];
    for (op, n, m) in [(1u8, 1u8, 2u8), (1, 255, 255), (0, 0, 0), (0, 255, 0)] {
        log.extend([op, n, m]);
        log.resize(log.len() + usize::from(n) + usize::from(m), 0xff);
        boundaries.push(log.len());
    }
    let saved = log.clone();
    for end in 0..=log.len() {
        let good = boundaries.iter().rev().find(|&&n| n <= end).unwrap();
        assert_eq!(model.evaluate(&mut log[..end], &[]).unwrap(), *good as u64);
    }
    for suffix in [[0, 0, 1, 42], [2, 0, 0, 0], [1, 1, 1, 0]] {
        let mut invalid = log.clone();
        invalid.extend(suffix);
        assert_eq!(model.evaluate(&mut invalid, &[]).unwrap(), log.len() as u64);
    }
    assert_eq!(saved, log);
}

#[test]
fn values_survive_loop_edges_and_continue() {
    let words = reference(include_str!("../examples/words.pel")).unwrap();
    let count = reference(include_str!("../examples/count.pel")).unwrap();
    for code in 0..3usize.pow(7) {
        let mut data = std::array::from_fn::<_, 7, _>(|j| b"a \t"[code / 3usize.pow(j as u32) % 3]);
        let expected = data.split(|b| *b != b'a').filter(|x| !x.is_empty()).count();
        let hits = data.iter().filter(|&&b| b == b'a').count();
        assert_eq!(words.evaluate(&mut data, &[]).unwrap(), expected as u64);
        assert_eq!(count.evaluate(&mut data, &[97]).unwrap(), hits as u64);
    }
}

#[test]
fn carried_values_have_simultaneous_updates() {
    let src = "fn rotate(data:&[u8],x:usize,y:usize,z:usize)->usize{
        let mut a=x; let mut b=y; let mut c=z;
        for i in 0..data.len(){let saved=a; a=b; b=c; c=saved;}
        return a;
    }";
    let model = reference(src).unwrap();
    compile(&model).unwrap();
    for n in 0..12 {
        let mut input = vec![0; n];
        assert_eq!(
            model.evaluate(&mut input, &[7, 11, 13]).unwrap(),
            [7, 11, 13][n % 3]
        );
    }
}

#[test]
fn induction_facts_are_usable_and_checked() {
    let count = include_str!("../examples/count.pel");
    let guarded = count.replace("if bytes[i]", "if hits > i {return 0;} if bytes[i]");
    let model = reference(&guarded).unwrap();
    assert!(model.checks.iter().any(|c| c.why == Reason::Invariant));
    assert_eq!(
        compile(&model).unwrap(),
        compile(&reference(count).unwrap()).unwrap()
    );
    let invalid = count.replace("hits + 1", "hits + 2");
    let model = reference(&invalid).unwrap();
    assert!(model.evaluate(&mut [42], &[42]).is_err());
}

#[test]
fn checked_relations_are_local_to_each_segment() {
    let src = include_str!("../examples/recover/record.pel");
    let policy = Rule::parse(src).unwrap().policy();
    assert!(policy.contains("(i + 2) < k"));
    for bad in [
        src.replace("log[start]", "other[start]"),
        src.replace("start: usize", "end: usize"),
        src.replace("log[start]", "old(log[start])"),
        src.replace("end ==", "missing =="),
        src.replace(
            "&&",
            "&& (start == 0 || start != 0 || end == 0 || end != 0) &&",
        ),
    ] {
        assert!(Rule::parse(&bad).is_err());
    }
}

#[test]
fn quantified_postconditions_apply_at_early_returns() {
    let src = include_str!("../examples/decimal.pel");
    let input = b"123x";
    assert_eq!(
        reference(src)
            .unwrap()
            .evaluate(&mut input.to_vec(), &[])
            .unwrap(),
        3
    );
    let wrong = src.replace("s[j] <= b'9'", "s[j] <= b'2'");
    assert!(reference(&wrong)
        .unwrap()
        .evaluate(&mut input.to_vec(), &[])
        .is_err());
}
