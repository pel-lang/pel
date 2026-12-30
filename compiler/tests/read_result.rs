use pel_compiler::{build, contracts, ir::Op};

fn project(source: &str) -> Result<String, String> {
    let m = build(source).unwrap();
    contracts::exact_result(&m.graphs[m.find("f").unwrap()], 0)
}

#[test]
fn scalar_reads_preserve_the_input_and_authored_clauses() {
    for bits in [8, 16, 32, 64] {
        let text = format!(
            "pub fn f(s:&[u{bits}])->usize
             requires s.len()>0
             ensures result<=s[0]
             {{return s[0];}}"
        );
        let decl = project(&text).unwrap();
        assert!(decl.contains(&format!("fn f(s: &[u{bits}]) -> usize")));
        assert!(decl.contains("requires s.len() > 0\n"));
        assert!(decl.contains("ensures result <= s[0], 0 < s.len(), result == s[0];"));
    }
}

#[test]
fn the_first_access_must_be_safe_before_evaluating_a_branch() {
    let source = "pub fn f(data:&[u8], i:usize)->usize {
        if i<data.len() && data[i]!=0 {return data[i]-1;}
        return 0;
    }";
    let safe = project(source).unwrap();
    assert!(!safe.contains("requires"));
    assert!(!safe.contains("ensures i < data.len(),"));
    assert!(!safe.contains("i >= data.len() && i < data.len()"));
    assert!(safe.contains("i >= data.len() ==> result == 0"));
    assert!(safe.contains("i < data.len() && data[i] != 0 ==> 1 <= data[i]"));
    assert!(safe.contains("i < data.len() && data[i] != 0 ==> result == data[i] - 1"));
    let reversed = source.replace("i<data.len() && data[i]!=0", "data[i]!=0 && i<data.len()");
    let eager = project(&reversed).unwrap();
    assert!(!eager.contains("requires"));
    assert!(eager.contains("ensures i < data.len(),"));
}

#[test]
fn contradictory_conditions_do_not_erase_other_checks_or_admit_calls() {
    let source = "pub fn f(data:&[u8], i:usize)->usize {
        if i>=data.len() || data[i]==0 {return 0;}
        return data[i]-1;
    }";
    let decl = project(source).unwrap();
    assert!(decl.contains("i >= data.len() ==> result == 0"));
    assert!(decl.contains("i < data.len() && data[i] != 0 ==> 1 <= data[i]"));
    assert!(!decl.contains("i >= data.len() && i < data.len()"));
    let unsupported = "fn g()->usize {return 0;}
        pub fn f(data:&[u8], i:usize)->usize {
            if i>=data.len() {if i<data.len() {return g();} return 0;}
            return data[i];
        }";
    assert!(project(unsupported).is_err());
}

#[test]
fn read_indices_are_values_at_the_time_of_the_access() {
    let decl = project(
        "pub fn f(data:&[u8], key:&[u32], i:usize)->usize {
            let mut j=i;
            let n=key[j];
            j=j+1;
            return data[n]+key[j];
        }",
    )
    .unwrap();
    assert!(!decl.contains("requires"));
    for goal in [
        "i < key.len()",
        "i + 1 <= 18446744073709551615",
        "key[i] < data.len()",
        "i + 1 < key.len()",
        "data[key[i]] + key[i + 1] <= 18446744073709551615",
        "result == data[key[i]] + key[i + 1]",
    ] {
        assert!(decl.contains(goal), "{decl}");
    }
}

#[test]
fn unused_access_and_arithmetic_keep_their_checked_path() {
    let decl = project(
        "pub fn f(s:&[u8], i:usize)->usize {
            if i==0 {return 0;}
            let unused=s[i+1];
            let n=100/unused;
            let value=unused-2;
            return i;
        }",
    )
    .unwrap();
    assert!(!decl.contains("requires"));
    for goal in [
        "i + 1 <= 18446744073709551615",
        "i + 1 < s.len()",
        "s[i + 1] > 0",
        "2 <= s[i + 1]",
        "result == i",
    ] {
        assert!(decl.contains(&format!("i != 0 ==> {goal}")), "{decl}");
    }
}

#[test]
fn shifting_and_narrowing_need_all_word_and_lane_checks() {
    let decl = project(
        "pub fn f(s:&[u16], amount:usize)->usize {
            if amount==0 {return 0;}
            let n:u8=s[0];
            let ignored=s[1] >> amount;
            return n << amount;
        }",
    )
    .unwrap();
    assert!(!decl.contains("requires"));
    for goal in [
        "0 < s.len()",
        "s[0] <= 255",
        "1 < s.len()",
        "amount < 64",
        "s[0] <= 18446744073709551615 >> amount",
        "result == s[0] << amount",
    ] {
        assert!(decl.contains(&format!("amount != 0 ==> {goal}")), "{decl}");
    }
}

#[test]
fn other_memory_operations_are_outside_the_projection() {
    for text in [
        "pub fn f(s:&mut[u8])->usize {return s[0];}",
        "pub fn f(s:&mut[u8])->usize {s[0]=1; return s[0];}",
        "pub fn f(s:&mut[u8])->usize {return s[0: be u16];}",
        "pub fn f(s:&[u8])->usize {return s[1..][0: le u8];}",
        "pub fn f(s:&[u8])->usize {let x=s[1..];return x[0];}",
        "fn g(s:&[u8])->usize {return s[0];} pub fn f(s:&[u8])->usize {return g(s);}",
    ] {
        assert!(project(text).is_err(), "{text}");
    }
}

#[test]
fn checked_addresses_do_not_authorize_a_different_lane() {
    let mut m = build("pub fn f(s:&[u8])->usize {return s[0];}").unwrap();
    let g = &mut m.graphs[0];
    assert!(contracts::exact_result(g, 0).is_ok());
    for step in g.blocks.iter_mut().flat_map(|b| &mut b.steps) {
        if let Op::Read(_, ref mut lane) = step.op {
            lane.offset = 1;
        }
    }
    assert!(contracts::exact_result(g, 0).is_err());
}
