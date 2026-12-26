use pel_core::parse::{module, parse};
use pel_core::{arm, route, Goal, Route};

fn image(src: &str) -> Vec<u8> {
    match route(src, Goal::Image).unwrap() {
        Route::Tree(model) => arm::bytes(&arm::compile(&model).unwrap()),
        Route::Graph(unit) => unit.image,
    }
}

const FETCH: &str = "
fn at[T](s: &[T], i: usize) -> T
    requires i < s.len()
    ensures result == s[i]
{
    return s[i];
}
";

const READER: &str = "
pub fn read(a: &[u8], b: &[u32]) -> usize
    requires a.len() >= 2, b.len() >= 1
    ensures result == a[0] + a[1] + b[0]
{
    let x = at[u8](a, 0);
    let y = at[u8](a, 1);
    let z = at[u32](b, 0);
    return x + y + z;
}
";

#[test]
fn imports_only_the_instances_it_calls() {
    let src = format!("use list;\n{READER}");
    let chosen = module::select(&src, "read", &[FETCH]).unwrap();
    assert_eq!(chosen.matches("fn at_u8(").count(), 1);
    assert_eq!(chosen.matches("fn at_u32(").count(), 1);
    assert_eq!(chosen.matches("at_u8(").count(), 3);
    assert!(!chosen.contains("[T]"));
    parse(&chosen).unwrap();
    route(&chosen, Goal::Image).unwrap();
    let plain = format!("{FETCH}{}", READER.replace("pub ", ""));
    parse(&plain).unwrap();
    assert_eq!(
        module::exports(&format!("{FETCH}{READER}")).unwrap(),
        ["read"]
    );
    assert!(!module::names(&plain).unwrap().contains("\"at\""));
}

#[test]
fn names_cannot_capture_an_existing_function() {
    let src = format!(
        "{FETCH}
fn at_u8(x: usize) -> usize ensures result == x {{ return x; }}
pub fn test(a: &[u8]) -> usize
    requires a.len() > 0
    ensures result == a[0]
{{
    let x = at[u8](a, 0);
    return at_u8(x);
}}"
    );
    let chosen = module::select(&src, "test", &[]).unwrap();
    assert!(chosen.contains("at_u8_1(a, 0)"));
    assert!(chosen.contains("at_u8(x)"));
    parse(&chosen).unwrap();
    route(&chosen, Goal::Image).unwrap();
}

#[test]
fn nested_types_and_specs_follow_the_caller() {
    let library = format!(
        "{FETCH}
spec fn first[T](s: &[T]) -> usize {{ s[0] }}
fn both[A, B](s: &[A], t: &[B]) -> usize
    requires s.len() > 0, t.len() > 0
    ensures result == first[A](s) + first[B](t)
{{
    let x = at[A](s, 0);
    let y = at[B](t, 0);
    return x + y;
}}"
    );
    let caller = "
use pairs;
pub fn sum(a: &[u8], b: &[u16]) -> usize
    requires a.len() > 0, b.len() > 0
    ensures result == first[u8](a) + first[u16](b)
{
    return both[u8, u16](a, b);
}";
    let chosen = module::select(caller, "sum", &[&library]).unwrap();
    assert_eq!(chosen.matches("spec fn first_").count(), 2);
    assert_eq!(chosen.matches("fn at_").count(), 2);
    parse(&chosen).unwrap();
    route(&chosen, Goal::Image).unwrap();
    let contract = module::told(caller, "sum", &[&library]).unwrap();
    assert!(contract.contains("first_u16"));
    assert!(!contract.contains("[T]"));
}

#[test]
fn a_template_has_no_universal_machine_claim() {
    assert!(module::select(FETCH, "at", &[])
        .unwrap_err()
        .contains("concrete"));
    assert!(module::told(FETCH, "at", &[]).is_err());
    for (text, why) in [
        (FETCH.replace("fn at", "pub fn at"), "helper"),
        (FETCH.replace("at[T]", "at[T, T]"), "duplicate"),
        (FETCH.replace("at[T]", "at[u32]"), "type parameter"),
        (FETCH.replace("at[T]", "at[]"), "empty"),
    ] {
        let error = module::exports(&text).unwrap_err();
        assert!(error.contains(why), "{error}");
    }
}

#[test]
fn a_call_is_checked_at_its_concrete_type() {
    for (call, why) in [
        ("at(a", "needs type arguments"),
        ("at[u8, u16](a", "expects"),
        ("at[unknown](a", "unknown type argument"),
        ("at[](a", "empty"),
    ] {
        let caller = READER.replace("at[u8](a", call);
        let source = format!("{FETCH}{caller}");
        let error = module::select(&source, "read", &[]).unwrap_err();
        assert!(error.contains(why), "{error}");
    }
    let source = format!("{FETCH}{}", READER.replace("at[u8]", "at[u16]"));
    let chosen = module::select(&source, "read", &[]).unwrap();
    let error = route(&chosen, Goal::Image).err().expect("mismatched slice");
    assert!(error.contains("another element type"), "{error}");
}

const SEQUENCE: &str = include_str!("../lib/sequence.pel");

#[test]
fn the_log_can_index_offsets_and_kinds_together() {
    let index = include_str!("../examples/log_index.pel");
    let log = include_str!("../examples/log.pel");
    let text = module::select(index, "log_index", &[log, SEQUENCE]).unwrap();
    route(&text, Goal::Image).unwrap();
}

#[test]
fn removal_and_append_share_the_same_storage() {
    for ty in ["u8", "u16", "u32", "u64"] {
        let call = format!(
            "
use sequence;

pub fn change(items: &mut [{ty}], size: usize, x: {ty}) -> {ty}
    requires size > 0, size < items.len()
    ensures result == x
{{
    let n = push[{ty}](items, size, x);
    let (m, y) = swap_remove[{ty}](items, n, size - 1);
    let (last, z) = pop[{ty}](items, m);
    return z;
}}"
        );
        let text = module::select(&call, "change", &[SEQUENCE]).unwrap();
        route(&text, Goal::Image).unwrap();
    }
}

#[test]
fn imported_helpers_can_take_types_from_the_caller() {
    let library = "fn id[T](x: T) -> T { return x; }";
    let caller = "
use values;
struct Pair { left: usize, right: usize }
enum State { Stopped, Started }
pub fn read(p: Pair, s: State) -> usize {
    let q = id[Pair](p);
    let a = id[State](s);
    if a == State::Stopped { return q.left; }
    return q.right;
}";
    let chosen = module::select(caller, "read", &[library]).unwrap();
    assert!(chosen.find("struct Pair").unwrap() < chosen.find("fn id_Pair").unwrap());
    route(&chosen, Goal::Image).unwrap();
}

#[test]
fn specialization_has_the_same_image_as_a_concrete_helper() {
    let typed = "
pub fn read(a: &[T]) -> T
    requires a.len() > 0
    ensures result == a[0]
{
    return at[T](a, 0);
}";
    for ty in ["u8", "u16", "u32", "u64"] {
        let caller = typed.replace('T', ty);
        let generic = format!("{FETCH}{caller}");
        let concrete = format!("{FETCH}{typed}")
            .replace("at[T]", "at")
            .replace('T', ty);
        let a = module::select(&generic, "read", &[]).unwrap();
        let b = module::select(&concrete, "read", &[]).unwrap();
        assert_eq!(image(&a), image(&b), "{ty}");
    }
}

#[test]
fn each_import_binds_its_own_template() {
    let first = format!("{FETCH}\nfn left(x: &[u8]) -> u8 {{ return at[u8](x, 0); }}");
    let last = format!("{FETCH}\nfn right(x: &[u8]) -> u8 {{ return at[u8](x, 1); }}");
    let caller = "
use one;
use two;
pub fn both(x: &[u8]) -> usize requires x.len() > 1 {
    let a = left(x);
    let b = right(x);
    return a + b;
}";
    let text = module::select(caller, "both", &[&first, &last]).unwrap();
    assert!(text.contains("fn at_in_one_u8("));
    assert!(text.contains("fn at_in_two_u8("));
    image(&text);
    let ambiguous = caller.replace("left(x)", "at[u8](x, 0)");
    assert!(module::select(&ambiguous, "both", &[&first, &last])
        .unwrap_err()
        .contains("in both"));
    let pinned = ambiguous.replace("use two;", "use two: at;");
    let t = module::select(&pinned, "both", &[&first, &last]).unwrap();
    assert!(!t.contains("fn at_in_one"));
    assert_eq!(t.matches("fn at_in_two_u8(").count(), 1);
    image(&t);
}

#[test]
fn a_template_cannot_capture_the_name_of_a_value() {
    let src = "
const T: usize = 5;
fn ask[T](x: T) -> usize { return T; }
pub fn test(x: usize) -> usize { return ask[usize](x); }";
    let err = module::select(src, "test", &[]).unwrap_err();
    assert!(err.contains("type parameter"), "{err}");
}

#[test]
fn recursion_does_not_expand_forever() {
    let src = "
fn a[T](x: T) -> T { return b[T](x); }
fn b[U](x: U) -> U { return a[U](x); }
pub fn read(x: usize) -> usize { return a[usize](x); }";
    let err = module::select(src, "read", &[]).unwrap_err();
    assert!(err.contains("call each other"), "{err}");
    let src = "
fn a[T](x: T) -> T { return a[u32](x); }
pub fn read(x: usize) -> usize { return a[usize](x); }";
    let err = module::select(src, "read", &[]).unwrap_err();
    assert!(err.contains("same type arguments"), "{err}");
}

#[test]
fn an_inline_template_can_call_an_ordinary_one() {
    let src = format!(
        "{FETCH}
inline fn first[Element](s: &[Element]) -> Element {{
    return at[Element](s, 0);
}}
pub fn start(a: &[u16]) -> u16 requires a.len() > 0 {{
    return first[u16](a);
}}"
    );
    let text = module::select(&src, "start", &[]).unwrap();
    assert!(text.contains("inline fn first_u16("));
    image(&text);
}

#[test]
fn a_diagnostic_in_a_specialization_names_the_definition() {
    let source = format!("use data;\n{READER}");
    let broken = FETCH.replace("return s[i]", "return missing");
    let text = module::select(&source, "read", &[&broken]).unwrap();
    let error = route(&text, Goal::Image).err().unwrap();
    let error = pel_core::parse::place::Places::of(&text).told(&error);
    assert!(error.contains("6 of data.pel"), "{error}");
}

#[test]
fn an_instance_can_bind_a_stack_array_and_a_sized_slice() {
    let src = "
fn through[T](s: &[T; 2]) -> T
    stack 64
    ensures result == s[1]
{
    let mut a: [T; 2];
    a[0] = s[1];
    return a[0];
}
pub fn test(s: &[u16; 2]) -> u16
    stack 128
    ensures result == s[1]
{
    return through[u16](s);
}";
    let chosen = module::select(src, "test", &[]).unwrap();
    image(&chosen);
}

#[test]
fn two_instances_can_pass_the_same_argument_on_to_one_callee() {
    let src = format!("{FETCH}
fn first[A, B](x: &[A], y: B) -> A {{
    return at[A](x, 0);
}}
pub fn mix(x: &[u16], a: u8, b: u32) -> usize
    requires x.len() > 0
{{
    let p = first[u16, u8](x, a);
    let q = first[u16, u32](x, b);
    return p + q;
}}");
    let chosen = module::select(&src, "mix", &[]).unwrap();
    assert_eq!(chosen.matches("fn at_u16(").count(), 1);
    assert_eq!(chosen.matches("fn first_").count(), 2);
    image(&chosen);
}
