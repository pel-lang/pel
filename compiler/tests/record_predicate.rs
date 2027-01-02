use pel_compiler::{
    arm64::Abi,
    build,
    contracts::{entry_with_abi, program_page},
};

fn derive(source: &str, abi: Abi) -> Result<String, String> {
    let m = build(source)?;
    let id = m
        .graphs
        .iter()
        .position(|g| g.symbol() == "pel_local.pass")
        .unwrap();
    entry_with_abi(&m, id, "pel_local_pass", true, abi)
}

#[test]
fn only_indirect_arguments_become_views() {
    let source = "
        struct Pair { a:usize, b:usize }
        struct Entry { first: Pair, last:usize }
        fn pass(key:Pair, bounds:&Entry, size:usize)->bool
            requires key.a < size, bounds.last < size {
            return key.a < key.b && key.b <= bounds.first.a && bounds.first.b < bounds.last;
        }";
    let mixed = derive(source, Abi::Mixed).unwrap();
    assert!(
        mixed.contains("key_a: usize, key_b: usize, bounds: &[u64; 3], size: usize"),
        "{mixed}"
    );
    assert!(mixed.contains("requires key_a < size, bounds[2] < size"));
    assert!(mixed.contains("(key_a, key_b, bounds[0], bounds[1], bounds[2])"));
    let flat = derive(source, Abi::Fields).unwrap();
    assert!(!flat.contains("&["));
    assert!(flat.contains("bounds_first_a: usize"));
    let indirect = derive(source, Abi::Indirect).unwrap();
    assert!(indirect.contains("key: &[u64; 2], bounds: &[u64; 3], size: usize"));
    assert!(indirect.contains("requires key[0] < size, bounds[2] < size"));
}

#[test]
fn narrow_arguments_follow_the_entry_and_field_layout() {
    let source = "
        struct Header { kind:u8, serial:u16 }
        fn pass(h:Header, limit:u32)->bool requires limit > 0 {
            return h.kind != 0 && h.serial < limit;
        }";
    for abi in [Abi::Fields, Abi::Mixed] {
        let page = derive(source, abi).unwrap();
        assert!(page.contains("h_kind: usize, h_serial: usize, limit: usize"));
        assert!(page.contains("requires h_kind <= 255, h_serial <= 65535, limit <= 4294967295,"));
        assert!(page.contains("limit > 0"));
    }
    let indirect = derive(source, Abi::Indirect).unwrap();
    assert!(indirect.contains("h: &[u8; 4], limit: usize"));
    assert!(indirect.contains("requires limit <= 4294967295, limit > 0"));
    assert!(indirect.contains("accepts_record(h[0], h[2: le u16], limit)"));

    let m = build("pub fn test(x:u8)->bool {return x != 0;}").unwrap();
    let id = m.find("test").unwrap();
    let public = program_page(&m, id, 0).unwrap();
    assert!(public.contains("test(x: u8)"));
    assert!(!public.contains("requires"));
}

#[test]
fn a_private_scalar_contract_bounds_only_the_unsigned_word() {
    let source = "fn pass(code:u16, delta:i32)->i64
        requires code > 0 ensures result == delta {return delta;}";
    let m = build(source).unwrap();
    for exact in [false, true] {
        let page = entry_with_abi(&m, 0, "pel_local_pass", exact, Abi::Mixed).unwrap();
        assert!(page.contains("code: usize, delta: u32"));
        assert!(page.contains("requires code <= 65535, code > 0"));
        assert!(page.contains("result == (delta as i32)"));
    }
}

#[test]
fn more_than_a_word_comparison() {
    let source = "
        pub fn accepted(tries:u8,price:usize,quantity:usize)->bool {
            if tries==0 {return false;}
            let more=tries+1;
            return quantity!=0 && price/quantity < more;
        }";
    let m = build(source).unwrap();
    let id = m.find("accepted").unwrap();
    let page = program_page(&m, id, 32).unwrap();
    assert!(page.contains("stack 32"));
    assert!(
        page.contains("v_quantity != 0 && v_price / v_quantity < v_tries + 1"),
        "{page}"
    );
    let m = build(&source.replace("quantity!=0 && ", "")).unwrap();
    assert!(program_page(&m, id, 32).unwrap_err().contains("divisor"));
}

#[test]
fn every_helper_return_continues_the_borrowed_record_decision() {
    let source = "
        struct Order { zone: usize, weight: usize, units: usize }
        fn allowance(zone: usize) -> usize {
            if zone == 3 { return 9; }
            if zone < 5 { return 4; }
            return 1;
        }
        fn pass(order: &Order) -> bool {
            if order.units == 0 { return false; }
            let limit = allowance(order.zone);
            return order.weight <= limit && order.units <= limit;
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    assert_eq!(
        page,
        "spec fn accepts_record(v_zone: usize, v_weight: usize, v_units: usize) -> bool {
    if v_units == 0 {
        false
    } else {
        if v_zone == 3 {
            v_weight <= 9 && v_units <= 9
        } else {
            if v_zone < 5 {
                v_weight <= 4 && v_units <= 4
            } else {
                v_weight <= 1 && v_units <= 1
            }
        }
    }
}

fn pel_local_pass(order: &[u64; 3]) -> bool
    stack 0
    ensures result == accepts_record(order[0], order[1], order[2]);
"
    );
}

#[test]
fn helper_guards_apply_to_the_matching_continuation_only() {
    let source = "
        fn positive(n: usize) -> usize ensures result > 0 {
            if n == 0 { return 1; }
            return n;
        }
        fn ratio(n: usize, m: usize) -> usize requires m != 0 {
            return n / m;
        }
        fn pass(x: usize, y: usize) -> bool ensures result == true {
            return ratio(x, positive(y)) > 2;
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    assert!(
        page.contains("if v_y == 0 {\n        v_x / 1 > 2\n    } else {\n        v_x / v_y > 2"),
        "{page}"
    );
    assert!(page.contains("ensures result == true, result == accepts(x, y)"));
    assert!(!page.contains("requires"));
    for bad in ["if n != 0", "if n == 1"] {
        let err = derive(&source.replace("if n == 0", bad), Abi::Mixed).unwrap_err();
        assert!(err.contains("helper precondition"), "{err}");
    }
}

#[test]
fn branching_calls_keep_the_order_of_short_circuit_operands() {
    let source = "
        fn width(n: usize) -> usize requires n != 0 {
            if n == 1 { return 7; }
            return 12 / n;
        }
        fn pass(n: usize, m: usize) -> bool {
            return n != 0 && (m == 0 || width(n) < m);
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    let first = page.find("if v_n != 0").unwrap();
    let second = page.find("if v_m == 0").unwrap();
    let third = page.find("if v_n == 1").unwrap();
    assert!(first < second && second < third, "{page}");
    assert!(page.contains("7 < v_m"));
    assert!(page.contains("12 / v_n < v_m"));
    assert!(page.contains("} else {\n        false\n    }"));
    for change in ["n == 0 &&", "n != 0 ||"] {
        let err = derive(&source.replace("n != 0 &&", change), Abi::Mixed).unwrap_err();
        assert!(err.contains("helper precondition"), "{err}");
    }
    let guarded = source.replace(
        "return n != 0 && (m == 0 || width(n) < m);",
        "if n != 0 && width(n) < m { return m / n > 1; } return false;",
    );
    let page = derive(&guarded, Abi::Mixed).unwrap();
    assert!(page.contains("v_m / v_n > 1"));
    let bad = guarded.replace("&&", "||");
    let error = derive(&bad, Abi::Mixed).unwrap_err();
    assert!(error.contains("helper precondition"), "{error}");
}

#[test]
fn a_returned_zero_can_short_circuit_a_partial_expression() {
    let source = "
        fn divisor(n: usize) -> usize {
            if n < 2 { return 0; }
            return n;
        }
        fn pass(n: usize, m: usize) -> bool {
            let d = divisor(n);
            return d != 0 && m / d >= 3;
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    assert!(page.contains("v_m / v_n >= 3"));
    assert!(!page.contains(" / 0"));
    let bad = source.replace("d != 0", "d == 0");
    let error = derive(&bad, Abi::Mixed).unwrap_err();
    assert!(error.contains("divisor"), "{error}");
}

#[test]
fn branching_helpers_share_the_path_budget_and_must_be_total() {
    let source = "
        fn step(n: usize) -> usize {
            if n == 0 { return 1; }
            return n;
        }
        fn pass(x: usize) -> bool {
            let y = step(x);
            return 10 / y > 0;
        }";
    let bad = source.replace("return n;", "return n + 1;");
    assert!(derive(&bad, Abi::Mixed).unwrap_err().contains("overflow"));
    let bad = source.replace("return 1;", "return 0;");
    assert!(derive(&bad, Abi::Mixed).unwrap_err().contains("divisor"));
    let many = "
        fn step(n: usize) -> usize {
            if n == 0 { return 1; }
            return n;
        }
        fn pass(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize) -> bool {
            return step(a) & step(b) & step(c) & step(d) & step(e) & step(f) > 0;
        }";
    let within = many.replace(" & step(f)", "");
    assert_eq!(
        derive(&within, Abi::Mixed).unwrap().matches("if ").count(),
        31
    );
    let error = derive(many, Abi::Mixed).unwrap_err();
    assert!(error.contains("expression or path budget"), "{error}");
}

#[test]
fn retain_explicit_postconditions_and_disambiguate_the_model_name() {
    let s = "struct Row { a:usize, b:usize, c:usize }
        fn pass(accepts_record:Row)->bool ensures result==true {
            return accepts_record.a < accepts_record.b;
        }";
    let p = derive(s, Abi::Mixed).unwrap();
    assert!(p.contains("spec fn accepts_record_("), "{p}");
    assert!(p.contains("ensures result == true,"), "{p}");
    assert!(
        p.contains("result == accepts_record_(accepts_record[0], accepts_record[1])"),
        "{p}"
    );
}

#[test]
fn preserve_names_guard_order_and_authority() {
    for (source, reason) in [
        (
            "struct Row {x:usize} fn pass(row:&mut Row)->bool{return row.x<1;}",
            "pure scalar",
        ),
        (
            "seal {struct Token{x:usize} fn pass(t:Token)->bool{return t.x>0;}}",
            "sealed",
        ),
        (
            "struct Pair{a:usize,b:usize} fn pass(t:Pair,t_a:usize)->bool{return t.b==t_a;}",
            "ambiguous",
        ),
        ("fn pass(x:i64)->bool{return x<0;}", "pure scalar"),
        ("fn pass(n:usize)->bool{return n+1>n;}", "overflow"),
        (
            "fn pass(a:usize,b:usize)->bool{return a<=b || b-a==1;}",
            "underflow",
        ),
        (
            "fn pass(a:usize,b:usize)->bool{return a==0 && b/a==0;}",
            "divisor",
        ),
        (
            "fn pass(a:usize,b:usize)->bool{return a!=0 || b/a==0;}",
            "divisor",
        ),
        (
            "fn pass(a:usize,b:usize)->bool{while true{if a<b{return true;}}}",
            "expression or path budget",
        ),
    ] {
        let err = derive(source, Abi::Mixed).unwrap_err();
        assert!(err.contains(reason), "{source}: {err}");
    }
}

#[test]
fn record_results_use_the_actual_output_slots() {
    let source = "
        struct Pair { x: usize, y: usize }
        fn pass(output: usize) -> Pair {
            return Pair { x: output >> 5, y: output & 31 };
        }";
    for abi in [Abi::Mixed, Abi::Fields] {
        let page = derive(source, abi).unwrap();
        assert!(page.contains("output_x: &mut [u64; 1], output_y: &mut [u64; 1]"));
        assert!(page.contains("output_x[0] == output >> 5"));
        assert!(page.contains("output_y[0] == output & 31"));
    }
    let page = derive(source, Abi::Indirect).unwrap();
    assert!(page.contains("output_: &mut [u64; 2]"));
    assert!(page.contains("output_[0] == output >> 5"));
    assert!(page.contains("output_[1] == output & 31"));
}

#[test]
fn nested_records_keep_fields_padding_and_arithmetic_guards() {
    let source = "
        struct Address { kind:u8, region:u16 }
        struct Stat { at:Address, start:usize, stop:usize }
        fn pass(data:&[u8], base:usize)->Stat requires data.len() >= 7 {
            let at=Address {kind:data[0],region:data[1: le u16]};
            let start=data[3: le u16];
            return Stat {at:at,start:start,stop:base+start};
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    assert!(page.contains("output: &mut [u8; 24]"));
    assert!(page.contains("output[2: le u16] == data[1: le u16]"));
    assert!(page.contains("output[16: le u64] == base + data[3: le u16]"));
    assert!(page.contains("base + data[3: le u16] <= 18446744073709551615"));
    assert!(!page.contains("data.len() >= 5"));
    for n in [1, 4, 5, 6, 7] {
        assert!(page.contains(&format!("output[{n}] == old(output[{n}])")));
    }
    let short = derive(&source.replace(">= 7", ">= 4"), Abi::Mixed).unwrap();
    assert!(short.contains("data.len() >= 5"));
    let flat = derive(source, Abi::Fields).unwrap();
    assert!(flat.contains("output_at_kind: &mut [u8; 1]"));
    assert!(flat.contains("output_at_region: &mut [u16; 1]"));
    assert!(!flat.contains("old("));
}

#[test]
fn record_inputs_follow_their_layout_on_numeric_returns() {
    let source = "
        struct Cost { base:usize, count:usize, limit:usize }
        fn pass(c:&Cost)->usize requires c.base <= c.limit {
            if c.count == 0 {return 0;}
            return c.limit - c.base;
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    assert!(page.contains("c: &[u64; 3]"));
    assert!(page.contains("requires c[0] <= c[2]"));
    assert!(page.contains("c[1] == 0 ==> result == 0"));
    assert!(page.contains("c[1] != 0 ==> result == c[2] - c[0]"));
    let flat = derive(source, Abi::Fields).unwrap();
    assert!(flat.contains("c_limit - c_base"));
}

#[test]
fn mutable_inputs_separate_entry_and_return_state() {
    let source = "
        struct Ticket { limit: usize, used: usize }
        fn pass(t:&mut Ticket, count:usize)->usize
            requires t.used <= t.limit
            ensures result == old(t.used), t.used == count
        {
            let prev = t.used;
            t.used = count;
            return prev;
        }";
    for abi in [Abi::Mixed, Abi::Indirect] {
        let page = derive(source, abi).unwrap();
        assert!(page.contains("t: &mut [u64; 2]"));
        assert!(page.contains("requires t[1] <= t[0]"));
        assert!(page.contains("result == old(t[1])"));
        assert!(page.contains("t[0] == old(t[0])"));
        assert!(page.contains("t[1] == count"));
        assert!(!page.contains("old(old("));
    }
    let flat = derive(source, Abi::Fields).unwrap();
    assert!(flat.contains("t_limit: &mut [u64; 1], t_used: &mut [u64; 1]"));
    assert!(flat.contains("result == old(t_used[0])"));
    assert!(flat.contains("t_limit[0] == old(t_limit[0])"));
}

#[test]
fn writable_layout_tracks_padding_and_narrow_cells() {
    let source = "
        struct Header { kind: u8, size: u16 }
        fn pass(h:&mut Header, code:&mut u8)->error {
            let old_kind = h.kind;
            h.kind = code;
            code = old_kind;
            return 0;
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    assert!(page.contains("h: &mut [u8; 4], code: &mut [u8; 1]"));
    assert!(page.contains("h[0] == old(code[0])"));
    assert!(page.contains("code[0] == old(h[0])"));
    assert!(page.contains("h[2: le u16] == old(h[2: le u16])"));
    assert!(page.contains("h[1] == old(h[1])"));
    let fields = derive(source, Abi::Fields).unwrap();
    assert!(fields.contains("h_kind: &mut [u8; 1], h_size: &mut [u16; 1]"));
    assert!(fields.contains("h_size[0] == old(h_size[0])"));
}

#[test]
fn an_error_returns_the_effects_of_finished_writes() {
    let source = "
        fn debit(units:&mut usize, cost:usize)->error {
            let before = units;
            units = 0;
            if before < cost {fail 3;}
            units = before - cost;
            return 0;
        }
        fn pass(units:&mut usize, total:&mut usize, cost:usize)->error {
            debit(units, cost)?;
            total = total + cost;
            return 0;
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    assert!(
        page.contains(
            "old(units[0]) < cost ==> result == 3 && units[0] == 0 && total[0] == old(total[0])"
        ),
        "{page}"
    );
    assert!(page
        .contains("result == 75 && units[0] == old(units[0]) - cost && total[0] == old(total[0])"));
    assert!(page.contains(
        "result == 0 && units[0] == old(units[0]) - cost && total[0] == old(total[0]) + cost"
    ));
}

#[test]
fn borrowed_scalars_and_unchanged_fields_survive_a_call() {
    let source = "
        struct Mark { at:usize, size:usize }
        fn update(mark:&mut Mark, pos:&usize)->usize {
            let before = mark.at;
            mark.at = pos;
            return before;
        }
        fn pass(mark:&mut Mark, pos:usize)->usize {
            return update(mark, pos);
        }";
    let page = derive(source, Abi::Mixed).unwrap();
    assert!(
        page.contains("result == old(mark[0]) && mark[0] == pos && mark[1] == old(mark[1])"),
        "{page}"
    );
}

#[test]
fn opaque_or_dynamic_storage_cannot_be_relabelled_as_a_word() {
    for source in [
        "seal {struct Cap{x:usize} fn pass(c:&mut Cap)->usize {c.x=0;return 0;}}",
        "fn pass(x:&mut bool)->error{x=true;return 0;}",
        "fn pass(x:&mut i64)->error{x=0;return 0;}",
        "struct Out{n:usize} fn pass(x:&mut usize)->Out {x=1;return Out{n:x};}",
        "fn pass(x:&mut usize,a:&mut [u8])->usize {x=a.len();return x;}",
    ] {
        let m = build(source).unwrap_or_else(|e| panic!("{source}: {e}"));
        let g = m
            .graphs
            .iter()
            .position(|g| g.symbol() == "pel_local.pass")
            .unwrap();
        assert!(
            entry_with_abi(&m, g, "pel_local_pass", true, Abi::Mixed).is_err(),
            "{source}"
        );
    }
}

#[test]
fn record_outputs_need_the_complete_interface() {
    for source in [
        "seal { struct Hidden { v: usize } fn pass(x:usize)->Hidden{return Hidden{v:x};} }",
        "struct R { n:usize } fn pass(x:&mut R)->R {x.n=1;return R{n:2};}",
        "struct R { n:usize } fn pass(x:usize)->(R,error) {return (R{n:x},0);}",
        "struct R { data:Buffer[u8] } fn pass(x:Buffer[u8])->R with alloc {return R{data:move(x)};}",
        "struct R {x:usize,y:usize,z:usize} fn pass(a:&[u8],b:&[u8],c:&[u8],d:&[u8])->R {return R{x:a.len(), y:b.len(), z:c.len()};}",
    ]{
        let m=build(source).unwrap_or_else(|e| panic!("{source}: {e}"));
        let g = m.graphs.iter().position(|g|g.symbol()=="pel_local.pass").unwrap();
        assert!(entry_with_abi(&m,g,"pel_local_pass",true,Abi::Mixed).is_err(),"{source}");
    }
}
