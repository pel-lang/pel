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
fn caller_contracts_keep_slice_equality_and_search_bounds() {
    use pel_core::module::{caller, contract};

    let leaf = include_str!("../examples/common/interface.peli");
    let inner = caller(1, EQUAL, leaf, "16", false).unwrap();
    let saved = inner.saved.to_string();
    assert_eq!(contract(1, &inner.interface, &saved).unwrap(), inner.policy);
    let outer = include_str!("../examples/field_is/interface.peli");
    let policy = contract(2, outer, "18").unwrap();
    for source in [
        include_str!("../examples/field_is/main.pel"),
        include_str!("../examples/field_is/loop.pel"),
    ] {
        let layer = caller(2, source, &inner.interface, &saved, true).unwrap();
        assert_eq!(layer.policy, policy);
    }
    for changed in [
        outer.replace("find(delimiter)", "find(32)"),
        outer.replace("== key", "!= key"),
    ] {
        assert_ne!(contract(2, &changed, "18").unwrap(), policy);
    }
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
    assert!(
        chosen.contains("let (b, e) = open_in_system(a);"),
        "{chosen}"
    );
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

#[test]
fn a_name_does_not_depend_on_the_chosen_function() {
    let store = "fn seat(n: usize) -> usize { return n; }\npub fn place(n: usize) -> usize { return seat(n); }\n";
    let sorts = "fn seat(n: usize) -> usize { return n; }\npub fn sorted(n: usize) -> usize { return seat(n); }\n";
    let main = "use store;\nuse sorts;\npub fn one(n: usize) -> usize { return place(n); }\npub fn both(n: usize) -> usize { let m = place(n); return sorted(m); }\n";
    for name in ["one", "both"] {
        let chosen = parse::module::select(main, name, &[store, sorts]).unwrap();
        assert!(chosen.contains("return seat_in_store(n);"), "{chosen}");
    }
}

#[test]
fn two_long_names_stay_apart() {
    let first =
        "const A: usize = 1;\npub fn low(n: usize) -> usize requires n < 9 { return n + A; }\n";
    let second = "const A_in_b: usize = 2;\npub fn high(n: usize) -> usize requires n < 9 { return n + A_in_b; }\n";
    let main = "use b_in_c;\nuse c;\nconst A: usize = 3;\nconst A_in_b: usize = 4;\npub fn run(n: usize) -> usize requires n < 2 { let m = low(n); let k = high(m); return k + A + A_in_b; }\n";
    let chosen = parse::module::select(main, "run", &[first, second]).unwrap();
    assert!(chosen.contains("const A_in_b_in_c: usize = 1;"), "{chosen}");
    assert!(
        chosen.contains("const A_in_b_in_c_: usize = 2;"),
        "{chosen}"
    );
    parse::parse(&chosen).unwrap();
}

#[test]
fn unused_names_still_reserve_their_spelling() {
    let data = "const offset: usize = 7;\npub fn plus() -> usize { return offset; }\n";
    let main = "use data;
fn idle(offset_in_data: usize) -> usize {
    return offset_in_data;
}
pub fn run(offset: usize) -> usize { let a = plus(); return a + offset; }
";
    let chosen = parse::module::select(main, "run", &[data]).unwrap();
    assert_eq!(
        chosen,
        "//= 1 data\nconst offset_in_data_: usize = 7;\nfn plus() -> usize { return offset_in_data_; }\n\n//= 1 .\n\n\n\n\nfn run(offset: usize) -> usize { let a = plus(); return a + offset; }\n"
    );
    parse::parse(&chosen).unwrap();
}

#[test]
fn snapshot_bindings_do_not_import_constants() {
    let main = "use config;
pub fn keep(a: &[u8]) -> usize {
    inline for i in 0..2 {
        snapshot before = a;
        assert before.len() == a.len();
    }
    return a.len();
}";
    let chosen = parse::module::select(main, "keep", &["const snapshot: usize = 7;"]).unwrap();
    assert!(!chosen.contains("const snapshot"));
    parse::parse(&chosen).unwrap();
}

#[test]
fn shadowed_names_keep_the_first_free_suffix_across_helpers() {
    let source = "fn first(x: usize) -> usize { let x = x; return x; }
fn second(x: usize) -> usize { let x = x; return x; }
fn run(x_2: usize, x_4: usize, x_2_2: usize) -> usize {
    let x_2 = x_2;
    return x_2;
}";
    let parsed = parse::parse(source).unwrap();
    assert_eq!(parsed.helpers.len(), 2);
    let functions = parsed.helpers.iter().chain([&parsed]);
    for (f, expected) in functions.zip(["x_3", "x_5", "x_2_3"]) {
        let parse::Stmt::Let(bound, ..) = &f.body[0].1 else {
            panic!("expected a binding");
        };
        let parse::Stmt::Return(parse::Expr::Name(used)) = &f.body[1].1 else {
            panic!("expected a name");
        };
        assert_eq!(bound, expected);
        assert_eq!(used, expected);
    }
}

#[test]
fn a_resident_selection_resolves_names_again_on_each_edit() {
    let used = [
        "fn value() -> usize { return 1; }",
        "fn value() -> usize { return 2; }",
    ];
    let index = parse::module::Imports::new(&used);
    let body = "pub fn run() -> usize { return value(); }";
    for header in [
        "use a; use b: value;",
        "use b; use a: value;",
        "use a: value; use b;",
        "use a: absent; use b;",
        "use a; use b;",
        "use a;",
        "use a; use b: value;",
    ] {
        let source = format!("{header}\n{body}");
        assert_eq!(
            index.focus(&source, "run"),
            parse::module::select(&source, "run", &used),
            "{header}"
        );
    }
    let source = format!("use a; use b: value;\n{body}");
    let broken = format!("{source}\nfn broken() -> usize {{ return ; }}");
    let selected = index.focus(&broken, "run").unwrap();
    assert!(selected.contains("return 2;"));
    assert!(!selected.contains("broken"));
    assert!(parse::module::select(&broken, "run", &used).is_err());
    let broken = ["fn wrong( {"];
    let index = parse::module::Imports::new(&broken);
    for name in ["first", "second"] {
        let source = format!("use {name};\n{body}");
        let problem = index.focus(&source, "run").unwrap_err();
        assert!(problem.contains(&format!("{name}.pel")));
        assert_eq!(
            problem,
            parse::module::select(&source, "run", &broken).unwrap_err()
        );
    }
}

#[test]
fn changed_imports_reserve_names_and_keep_the_current_origin() {
    let data = "const offset: usize = 7;\npub fn plus() -> usize { return offset; }\n";
    let idle = "fn idle() -> usize { return 0; }\n";
    let index = parse::module::Imports::new(&[data, idle]);
    for extra in [
        idle,
        "fn idle(offset_in_data: usize) -> usize { return offset_in_data; }",
        "pub fn unfinished(",
        idle,
    ] {
        let changes = [(1, extra.to_string())].into_iter().collect();
        let files = index.updated(&changes).unwrap();
        for name in ["data", "other", "data"] {
            let src = format!("use {name}; use unused;\npub fn run(offset: usize) -> usize {{ let a = plus(); return a + offset; }}");
            let selected = files.focus(&src, "run");
            assert_eq!(selected, parse::module::select(&src, "run", &[data, extra]));
            if extra.contains("offset_in_data") && name == "data" {
                assert!(selected.unwrap().contains("const offset_in_data_:"));
            }
        }
    }
    let changes = [(2, idle.to_string())].into_iter().collect();
    assert!(index.updated(&changes).is_err());
}

#[test]
fn the_other_functions_still_have_to_be_readable() {
    let main = "pub fn run(n: usize) -> usize { return n; }\n";
    let broken = format!("{main}fn broken() -> usize {{ return ; }}");
    let error = parse::module::select(&broken, "run", &[]).unwrap_err();
    assert_eq!(error, "line 2: expected a name, found ';'");
    let indirect = format!("use middle;\n{main}fn idle() -> usize {{ return plus(); }}");
    let used = ["use data;", "pub fn plus() -> usize { return 7; }"];
    let message = "line 3: 'plus' is in 'data': add 'use data;'";
    assert_eq!(
        parse::module::select(&indirect, "run", &used).unwrap_err(),
        message
    );
    assert_eq!(
        parse::module::lemmas(&indirect, &used).unwrap_err(),
        message
    );
}

#[test]
fn each_helper_keeps_the_declarations_in_scope_at_its_definition() {
    let source = "enum Early { Small, Big }
spec fn before(x: usize) -> usize { x }
lemma first(x: usize) ensures before(x) == x {}
fn one(x: usize) -> usize ensures result == before(x) { first(x); return x; }
enum Late { Third, Fourth }
spec fn after(x: usize) -> usize { before(x) }
lemma second(x: usize) ensures after(x) == x { first(x); }
fn two(x: usize) -> usize ensures result == after(x) { second(x); return one(x); }
fn run(x: usize) -> usize { return two(x); }";
    let parsed = parse::parse(source).unwrap();
    let declarations = |f: &parse::Function| (f.enums.len(), f.specs.len(), f.lemmas.len());
    assert_eq!(declarations(&parsed.helpers[0]), (1, 1, 1));
    assert_eq!(declarations(&parsed.helpers[1]), (2, 2, 2));
    assert_eq!(declarations(&parsed), (2, 2, 2));
    let main = source.replace("fn run", "pub fn run");
    let chosen = parse::module::select(&main, "run", &[]).unwrap();
    let chosen = parse::parse(&chosen).unwrap();
    assert_eq!(declarations(&chosen.helpers[0]), (0, 1, 1));
    assert_eq!(declarations(&chosen.helpers[1]), (0, 2, 2));
}

#[test]
fn a_late_helper_preserves_the_first_error() {
    let source = "fn start(x: usize) -> usize { return x; }
fn middle(x: usize) -> usize { return start(x); }
fn next(x: usize, ghost k: usize) -> usize ensures k == x ==> result == k { return x; }
fn run(x: usize) -> usize { return next(x); }";
    let error = parse::parse(source).err().unwrap();
    assert!(
        error.ends_with("'next' has ghost parameters, so only C can call it yet"),
        "{error}"
    );
    let duplicate = source.replace("fn run", "fn start");
    let error = parse::parse(&duplicate).err().unwrap();
    assert!(error.ends_with("duplicate function 'start'"), "{error}");
}

#[test]
fn lemma_selection_checks_calls_and_follows_transitive_uses() {
    let source = "lemma first(n: usize) ensures n == n {}
lemma second(n: usize) ensures n == n { first(n); }
lemma spare(n: usize) ensures n == n {}
pub fn run(n: usize) -> usize { second(n); return n; }
";
    let (text, idle) = parse::module::lemmas(source, &[]).unwrap();
    assert_eq!(idle, ["spare"]);
    assert!(text.starts_with(source.split_once("pub fn").unwrap().0));
    assert!(!text.contains("fn run"));
    let broken = "fn pass[T](n: T) -> T { return n; }
fn wrong(n: usize) -> usize { return pass[Typo](n); }";
    let error = parse::module::lemmas(broken, &[]).unwrap_err();
    assert_eq!(error, "line 2: unknown type argument 'Typo'");
    let cycle = "fn a(n: usize) -> usize { return b(n); }
fn b(n: usize) -> usize { return a(n); }";
    let error = parse::module::lemmas(cycle, &[]).unwrap_err();
    assert_eq!(error, "line 1: 'a' and 'b' call each other");
}

#[test]
fn slice_equality_has_its_own_definitions() {
    let contract = |name: &str, answer: &str| {
        let text = format!(
            "spec fn {name}(a: &[u8], b: &[u8]) -> bool {{ {answer} }}
             fn read(s: &[u8]) -> usize ensures {name}(s, s) == true;"
        );
        pel_core::page(&text, None).map(|pair| pair.0)
    };
    let yes = contract("equal_parts", "true").unwrap();
    let no = contract("equal_parts", "false").unwrap();
    assert_ne!(yes, no);
    for name in ["first_difference", "equal_slices", "first_difference_place"] {
        for value in ["true", "false"] {
            let error = contract(name, value).unwrap_err();
            assert!(error.contains("reserved for '=='"), "{error}");
        }
    }
    let text = "fn same(a: &[u8], b: &[u8]) -> bool ensures result == (a == b);";
    assert!(pel_core::page(text, None).unwrap().0.contains("same_bytes"));
}

#[test]
fn names_in_the_byte_comparison_proof_cannot_be_redefined() {
    for item in [
        "const equal_slices: [u8; 1] = [1];",
        "lemma first_difference_place(x: usize) ensures x == x {}",
        "spec fn holds(x: usize) -> bool {
            rule first_difference_place(x: usize) ensures holds(x) == true;
        }",
        "spec fn first_difference(x: usize) -> usize { x }",
    ] {
        let src = format!("{item} fn read() -> usize {{ return 0; }}");
        for parsed in [parse::plain(&src), parse::parse(&src)] {
            let message = parsed.err().expect("accepted a reserved name");
            assert!(message.contains("reserved for '=='"), "{message}");
        }
    }
}

#[test]
fn byte_comparison_names_are_reserved_before_module_qualification() {
    let caller = "use one; use two; pub fn read() -> usize {
        let a = left();
        let b = right();
        return a + b;
    }";
    let select = |name: &str| {
        let library = |f: &str| {
            format!(
                "spec fn {name}(x: usize) -> bool {{ x == 0 }}
                 fn {f}() -> usize ensures {name}(result) {{ return 0; }}"
            )
        };
        parse::module::select(caller, "read", &[&library("left"), &library("right")])
    };
    let valid = select("is_zero").unwrap();
    assert!(valid.contains("is_zero_in_one") && valid.contains("is_zero_in_two"));
    let error = select("equal_slices").unwrap_err();
    assert!(error.contains("reserved for '=='"), "{error}");
}

#[test]
fn linked_groups_preserve_nested_positions_and_shared_views() {
    let leaf = "
        struct Column { data: &[u8], index: usize }
        fn pick(a: Column, b: Column) -> usize
            requires a.index < a.data.len(), b.index < b.data.len()
            ensures result == a.data[a.index] * 256 + b.data[b.index]
        {
            return a.data[a.index] * 256 + b.data[b.index];
        }";
    let caller = "
        struct Column { data: &[u8], index: usize }
        struct Table { left: Column, right: Column }
        fn read(t: Table) -> usize
            requires t.left.index < t.left.data.len(), t.right.index < t.right.data.len()
            ensures result == t.left.data[t.left.index] * 256 + t.right.data[t.right.index]
        {
            return pick(t.left, Column { index: t.right.index, data: t.right.data });
        }";
    let flat = caller.replace(
        "t.left, Column { index: t.right.index, data: t.right.data }",
        "t.left.data, t.left.index, t.right.data, t.right.index",
    );
    let grouped = Program::parse(leaf, &[caller]).unwrap();
    let explicit = Program::parse(leaf, &[&flat]).unwrap();
    assert_eq!(grouped.compile().unwrap(), explicit.compile().unwrap());
    let mut data = [0, 13, 255, 7, 92];
    for i in 0..4 {
        for j in 0..4 {
            let expected = u64::from(data[i]) * 256 + u64::from(data[j + 1]);
            let result = grouped
                .evaluate_in(&mut data, &[0..4, 1..5], &[i as u64, j as u64])
                .unwrap();
            assert_eq!(result, expected);
        }
    }
    let wrong = caller.replace("data: &[u8], index: usize", "index: usize, data: &[u8]");
    assert!(Program::parse(leaf, &[&wrong]).is_err());
}

#[test]
fn a_private_entry_has_its_own_body_and_imports() {
    let lib = "fn word(n: usize) -> usize { return n / 2; }\npub fn half(n: usize) -> usize { return word(n); }\n";
    let main = "use lib;\nfn word(n: usize) -> usize { return half(n) % 2; }\nfn spare(n: usize) -> usize { return 3; }\npub fn call(n: usize) -> usize { return word(n); }\n";
    let body = parse::module::project(main, "word", &[lib]).unwrap();
    assert!(body.contains("fn word_in_lib("), "{body}");
    assert!(body.contains("fn half("));
    assert!(body.contains("fn word("));
    assert!(!body.contains("spare") && !body.contains("fn call") && !body.contains("_alone"));
    let exported = main.replace("fn word(", "pub fn word(");
    let expected = parse::module::select(&exported, "word", &[lib]).unwrap();
    assert_eq!(
        parse::define(&expected).unwrap().interface,
        parse::define(&body).unwrap().interface
    );
    assert!(parse::module::project(main, "half", &[lib]).is_err());
    assert!(parse::module::project(main, "word", &[]).is_err());
}

#[test]
fn only_concrete_functions_have_an_entry() {
    for kind in ["inline", "system"] {
        let src = format!("{kind} fn word(n: usize) -> usize {{ return n; }}\n");
        assert!(parse::module::project(&src, "word", &[]).is_err());
    }
    let generic = "fn word[T](n: T) -> T { return n; }\n";
    assert!(parse::module::project(generic, "word", &[]).is_err());
}

#[test]
fn entry_projections_are_independent_of_order_and_failed_selections() {
    let lib = "fn word(n: usize) -> usize { return n / 2; }\npub fn half(n: usize) -> usize { return word(n); }\n";
    let main = "use lib;\nfn word(n: usize) -> usize { return half(n) % 2; }\nfn spare(n: usize) -> usize { return n; }\npub fn outer(n: usize) -> usize { return word(n); }\n";
    let chosen = parse::module::select(main, "outer", &[lib]).unwrap();
    let entries = parse::module::Entries::new(&chosen, &[]).unwrap();
    for name in ["word", "word_in_lib", "spare", "half", "word", "outer"] {
        let one = parse::module::project(&chosen, name, &[]);
        assert_eq!(entries.body(name), one);
        assert_eq!(one.is_ok(), name != "spare");
    }
}
