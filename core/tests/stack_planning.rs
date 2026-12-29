use pel_core::arm::{bytes, Insn};
use pel_core::parse::{module, parse};
use pel_core::stack::{infer, Plan};
use pel_core::{route, Goal, Route};

fn planned(src: &str) -> Plan {
    assert!(route(src, Goal::Image).is_err());
    let plan = infer(src).unwrap();
    assert!(plan.inferred);
    assert!(plan.bytes > 0 && plan.bytes.is_multiple_of(16));
    assert_eq!(
        parse(&plan.selected).unwrap().signature.stack,
        Some(plan.bytes)
    );
    let selected = module::select(&plan.library, &plan.name, &[]).unwrap();
    assert_eq!(selected, plan.selected);
    let Route::Graph(ordinary) = route(&selected, Goal::Image).unwrap() else {
        panic!()
    };
    assert_eq!(ordinary.image, plan.image);
    let stated = infer(&selected).unwrap();
    assert!(!stated.inferred);
    assert_eq!(stated.selected, selected);
    assert_eq!(stated.bytes, plan.bytes);
    assert_eq!(stated.image, plan.image);
    plan
}

fn refuses(src: &str, reason: &str) {
    let err = infer(src).err().expect("the planner accepted this source");
    assert!(err.contains(reason), "{err}");
}

#[test]
fn the_original_head_and_lines_survive_export() {
    let used = "fn local(n: usize) -> usize
        ensures result == n
        { let mut data: [u64; 3]; data[2] = n; return data[2]; }";
    let main = "use words;
        fn read(n: usize) -> (usize, usize) with io
            requires n < 100
            ensures result.0 == n
        { let k = local(n); return (k, n); }";
    let src = module::project(main, "read", &[used]).unwrap();
    let plan = planned(&src);
    assert_eq!(
        plan.selected,
        src.replace("with io", &format!("with io stack {}", plan.bytes))
    );
    assert_eq!(
        plan.library,
        plan.selected.replace("fn read(", "pub fn read(")
    );
    assert!(plan.bytes >= 32);
    let smaller = plan.selected.replace(
        &format!("stack {}", plan.bytes),
        &format!("stack {}", plan.bytes - 16),
    );
    refuses(&smaller, "bytes of stack");
}

#[test]
fn arrays_round_up_individually_and_large_frames_split_the_adjustment() {
    let src = "fn via(n: usize) -> usize {
        let mut a: [u8; 17];
        let mut b: [u64; 768];
        a[16] = n & 255;
        b[767] = a[16];
        return b[767];
    }";
    let plan = planned(src);
    assert_eq!(plan.bytes, 32 + 8 * 768);
    let prologue = bytes(&[Insn::Lower(4080), Insn::Lower(2096)]);
    assert!(plan.image.starts_with(&prologue));
    refuses(&src.replace("768", "4097"), "32768");
}

#[test]
fn a_frame_is_added_to_the_largest_declared_callee() {
    let src = "fn one(x: usize) -> usize stack 128 { return x; }
        fn two(x: usize) -> usize stack 256 { return x; }
        fn last(n: usize) -> usize {
            let mut local: [u8; 16];
            local[0] = n & 255;
            let k = one(local[0]);
            let j = two(k);
            return one(j);
        }";
    let plan = planned(src);
    let own = plan.bytes - 256;
    assert!((16..128).contains(&own));
    assert!(plan.image.starts_with(&bytes(&[Insn::Lower(own as u16)])));
    assert_eq!(plan.selected.matches("stack ").count(), 3);
    refuses(&src.replace("stack 256", "stack 1048576"), "1048576");
}

#[test]
fn spills_are_counted_even_without_an_array() {
    let source = include_str!("frame/pressure.pel");
    let src = source.replace("    stack 2048\n", "");
    let plan = planned(&src);
    assert!(plan.bytes < 2048);
    let fixed = infer(source).unwrap();
    assert_eq!(fixed.bytes, 2048);
    assert_eq!(fixed.image, plan.image);
    let tighter = source.replace("stack 2048", &format!("stack {}", plan.bytes - 16));
    let alternate = infer(&tighter).unwrap();
    assert!(!alternate.inferred);
    assert_eq!(alternate.bytes, plan.bytes - 16);
    assert_ne!(alternate.image, plan.image);
    refuses(&source.replace("stack 2048", "stack 16"), "bytes of stack");
}

#[test]
fn caller_words_above_the_stack_pointer_are_not_workspace() {
    let src = "fn many(a: usize, b: usize, c: usize, d: usize, e: usize,
            f: usize, g: usize, h: usize, ninth: usize) -> usize {
            let mut values: [u64; 1];
            values[0] = ninth;
            return values[0];
        }";
    let plan = planned(src);
    assert_eq!(plan.bytes, 16);
    let signature = parse(&plan.selected).unwrap().signature;
    assert_eq!(signature.stacked(), 1);
    let src = "fn small(n: u8) -> usize {
        let mut values: [u8; 16];
        values[0] = n;
        return values[0];
    }";
    assert_eq!(planned(src).bytes, 16);
}

#[test]
fn omitted_and_stated_allowances_keep_their_existing_meaning() {
    let src = "fn id(x: usize) -> usize { return x; }";
    let plan = infer(src).unwrap();
    assert_eq!(plan.selected, src);
    assert_eq!(plan.bytes, 0);
    assert!(!plan.inferred);
    let src = "fn id(x: usize) -> usize stack 128 cleared { return x; }";
    let plan = infer(src).unwrap();
    assert_eq!(plan.selected, src);
    assert_eq!(plan.bytes, 128);
    assert!(!plan.inferred);
    refuses(&src.replace("128", "0"), "stack 0");
    refuses(&src.replace("128", "31"), "multiple of 16");
    let src = "fn bound(n: usize) -> usize stack 16 {
        let mut a: [u8; 17]; a[0] = n & 255; return a[0];
    }";
    refuses(src, "bytes of stack");
    let helper = format!("{src}\nfn last(n: usize) -> usize {{ return bound(n); }}");
    refuses(&helper, "bytes of stack");
}

#[test]
fn recursive_depth_needs_the_authors_bound() {
    let tree = include_str!("frame/tree.pel");
    let plan = infer(tree).unwrap();
    assert!(!plan.inferred);
    assert_eq!(plan.bytes, 4096);
    let missing = tree.replace("    stack 4096\n", "");
    refuses(&missing, "acyclic");
    refuses(&missing.replace("at, 40)", "at, at)"), "acyclic");
    refuses(&tree.replace("4096", "1024"), "bytes of stack");
}

#[test]
fn a_wide_private_call_counts_the_outgoing_words_but_keeps_proof_limits() {
    let join =
        |show: fn(usize) -> String, sep: &str| (0..25).map(show).collect::<Vec<_>>().join(sep);
    let params = join(|i| format!("a{i}: usize"), ", ");
    let args = join(|i| format!("x ^ {i}"), ", ");
    let sum = join(|i| format!("a{i}"), " ^ ");
    let src = format!(
        "fn wide({params}) -> usize {{ return {sum}; }}
         fn call(x: usize) -> usize {{ return wide({args}); }}"
    );
    let plan = planned(&src);
    assert!(plan.bytes >= 48);
    let error = route(&plan.selected, Goal::Proof).err().unwrap();
    assert!(error.contains("extended call frames"), "{error}");
}
