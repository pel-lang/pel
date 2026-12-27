use pel_core::parse::module;
use pel_core::{arm, route, Goal, Route};

fn compile(src: &str) -> Result<Vec<u8>, String> {
    let text = module::select(src, "read", &[])?;
    match route(&text, Goal::Image)? {
        Route::Tree(model) => Ok(arm::bytes(&arm::compile(&model)?)),
        Route::Graph(unit) => Ok(unit.image),
    }
}

fn refuses(src: &str, why: &str) {
    let message = compile(src).expect_err("invalid loan");
    assert!(message.contains(why), "expected {why}, got {message}");
}

const CUT: &str = "
fn cut[T](s: &[T], first: usize, last: usize) -> &[T]
    requires first <= last, last <= s.len()
    ensures result is s[first..last]
{
    return s[first..last];
}";

const READ: &str = "
pub fn read(s: &[u16], i: usize, n: usize) -> u16
    requires i < n, n <= s.len()
    ensures result == s[i]
{
    let a = cut[u16](s, i, n);
    return a[0];
}";

#[test]
fn passing_a_view_costs_the_same_as_passing_offsets() {
    let by_hand = "
fn cut(s: &[u16], first: usize, last: usize) -> (usize, usize)
    requires first <= last, last <= s.len()
    ensures result.0 == first, result.1 == last, result.0 <= result.1, result.1 <= s.len()
{
    return (first, last);
}

pub fn read(s: &[u16], i: usize, n: usize) -> u16
    requires i < n, n <= s.len()
    ensures result == s[i]
{
    let (lo, hi) = cut(s, i, n);
    return s[lo];
}";
    assert_eq!(
        compile(&format!("{CUT}{READ}")).unwrap(),
        compile(by_hand).unwrap()
    );
}

#[test]
fn no_address_escapes_the_source() {
    let text = "
fn choose(a: &[u16], b: &[u16]) -> &[u16] from b
    ensures result is b
{
    return b;
}
pub fn read(x: &[u16], y: &[u16]) -> usize {
    let part = choose(x, y);
    return part.len();
}";
    compile(text).unwrap();
    refuses(&text.replace(" from b", ""), "name the source");
    refuses(
        &text.replace("from b", "from missing"),
        "cannot lend a slice",
    );
    refuses(&text.replace("result is b", "result is a"), "borrow from");
    refuses(&text.replace("return b;", "return a;"), "declared input");
    refuses(
        &text.replace("-> &[u16]", "-> &[u8]"),
        "cannot lend a slice",
    );
    refuses(
        &text.replace("-> &[u16]", "-> &mut [u16]"),
        "cannot lend a slice",
    );
}

#[test]
fn a_shared_view_does_not_confer_write_access() {
    let text = format!("{CUT}{READ}");
    refuses(
        &text.replace("return a[0];", "a[0] = 0; return a[0];"),
        "not a writable range",
    );
    refuses(
        &text.replace("let a =", "let mut a ="),
        "not a writable range",
    );
    refuses(
        &text.replace("let a =", "let (a, b) ="),
        "one borrowed slice",
    );
    let write = "
fn change(x: &mut [u16]) -> u16 {
    x[0] = 3;
    return 0;
}
pub fn read(x: &mut [u16]) -> u16 {
    return change(cut[u16](x, 0, 1));
}";
    refuses(&format!("{CUT}{write}"), "not a writable range");
}

#[test]
fn nested_ranges_keep_element_units() {
    let src = "
fn tail[T](s: &[T]) -> &[T]
    requires s.len() > 0
    ensures result is s[1..]
{
    return s[1..];
}
fn first[T](s: &[T]) -> T
    requires s.len() > 0
    ensures result == s[0]
{
    return s[0];
}
pub fn read(s: &[u32]) -> u32
    requires s.len() >= 5
    ensures result == s[4]
{
    let left = s[..5];
    let right = tail[u32](left[2..]);
    return first[u32](tail[u32](right));
}";
    compile(src).unwrap();
}

#[test]
fn a_local_array_cannot_be_lent_to_the_caller() {
    let text = "
fn wrong(s: &[u8]) -> &[u8] stack 256 {
    let mut local: [u8; 4];
    return local[..];
}
pub fn read(s: &[u8]) -> usize stack 512 {
    let v = wrong(s);
    return v.len();
}";
    refuses(text, "declared input");
}

#[test]
fn returned_bounds_must_be_checked_by_a_caller() {
    let src = "
pub fn read(s: &[u8]) -> &[u8] {
    return s;
}";
    refuses(src, "concrete caller");
    refuses(&src.replace("s: &[u8]", "s: &mut [u8]"), "concrete caller");
    refuses(&src.replace("s: &[u8]", "n: usize"), "needs an input");
    refuses(
        &src.replace("-> &[u8]", "-> &mut [u8]"),
        "sufficient access",
    );
}

#[test]
fn a_write_excludes_conflicts_until_the_last_use() {
    let source = "
pub fn read(s: &mut [u8; 8]) -> u8 {
    let mut a = s[2..5];
    let mut b = s[5..8];
    b[0] = 2;
    s[1] = 3;
    a[0] = 4;
    s[2] = 5;
    return s[2];
}";
    compile(source).unwrap();
    for other in [
        "s[2] = 3;",
        "s.write_u32_le(0, 1);",
        "let v = s[3];",
        "let alias = s[4..6];",
        "let mut alias = s[0..3];",
    ] {
        refuses(
            &source.replace("s[1] = 3;", other),
            "overlaps the live borrow",
        );
    }
    refuses(
        &source.replace("s[5..8]", "s[4..8]"),
        "overlaps the live borrow",
    );
}

#[test]
fn shared_children_can_alias_but_do_not_allow_a_write() {
    let source = "
pub fn read(s: &mut [u8; 8]) -> u8 {
    let mut outer = s[1..7];
    let a = outer[1..4];
    let b = outer[2..4];
    let x = a[1];
    let y = b[0];
    outer[2] = x;
    return y;
}";
    compile(source).unwrap();
    for change in ["outer[2] = 4;", "s[3] = 4;"] {
        refuses(
            &source.replace("let x =", &format!("{change} let x =")),
            "overlaps the live borrow",
        );
    }
    refuses(
        &source.replace("let a =", "let mut a ="),
        "overlaps the live borrow",
    );
    refuses(
        &source.replace("let x =", "let mut bad = a[..]; let x ="),
        "not a writable range",
    );
}

#[test]
fn writes_in_a_callee_respect_live_views() {
    let src = "
fn clear(t: &mut [u8]) -> usize {
    t[0] = 0;
    return 1;
}
pub fn read(s: &mut [u8; 8]) -> u8 {
    let part = s[..4];
    clear(s[4..]);
    return part[1];
}";
    for source in [src.to_string(), src.replace("fn clear", "inline fn clear")] {
        compile(&source).unwrap();
        refuses(
            &source.replace("s[4..]", "s[1..]"),
            "overlaps the live borrow",
        );
        refuses(
            &source.replace("clear(s[4..])", "clear(part)"),
            "not a writable range",
        );
    }
}

#[test]
fn the_return_type_caps_the_rights_of_a_view() {
    let src = "
fn peek(s: &mut [u8]) -> &[u8] { return s; }
fn left(s: &mut [u8]) -> &mut [u8] { return s[..1]; }
pub fn read(s: &mut [u8; 8]) -> u8 {
    let mut part = left(s);
    part[0] = 1;
    return s[0];
}";
    compile(src).unwrap();
    refuses(
        &src.replace("part = left(s)", "part = peek(s)"),
        "not a writable range",
    );
    refuses(
        &src.replace("return s[..1]", "let a = s[..1]; return a"),
        "not a writable range",
    );
    refuses(
        &src.replace("part = left(s)", "part = left(peek(s))"),
        "not a writable range",
    );
}

#[test]
fn an_inline_parameter_has_its_own_access_rights() {
    let src = "
inline fn write(s: &mut [u8]) -> usize {
    s[0] = 7;
    return 0;
}
pub fn read(b: &mut [u8]) -> usize
    requires b.len() >= 2
    ensures b[0] == 7
{
    let r = write(b);
    return r + 1;
}";
    compile(src).unwrap();
    for body in [src.to_string(), src.replace("inline ", "")] {
        let shared = body.replace("s: &mut", "s: &");
        refuses(&shared, "not a writable range");
    }
    let nested = src
        .replace(
            "pub fn read",
            "inline fn pass(t: &[u8]) -> usize { let y = write(t); return y; }
pub fn read",
        )
        .replace("write(b)", "pass(b[0..1])");
    refuses(&nested, "not a writable range");
    compile(&nested.replace("t: &[", "t: &mut [")).unwrap();
}

#[test]
fn an_inline_call_observes_fixed_extents() {
    let text = "
inline fn get(v: &[u32; 2]) -> u32 { return v[0]; }
pub fn read(b: &[u32; 4]) -> u32 {
    let saved = get(b[1..3]);
    return saved;
}";
    for body in [text.to_string(), text.replace("inline ", "")] {
        compile(&body).unwrap();
        refuses(&body.replace("1..3", "1..2"), "slice of 2 elements");
    }
}

#[test]
fn a_known_branch_needs_comparable_operands() {
    let text = "
inline fn zero() -> usize { return 0; }
pub fn read(s: &[u16; 4]) -> usize {
    let v = s[2..4];
    let x = zero();
    if v.len() == 2 { return 6; }
    return x;
}";
    compile(text).unwrap();
    for source in [text.to_string(), text.replace("inline ", "")] {
        refuses(
            &source.replace("v.len()", "v"),
            "expected a scalar in scope",
        );
        refuses(
            &source.replace("v.len() == 2", "x == false"),
            "incompatible types in comparison",
        );
    }
}

const PAIR: &str = "
fn part(a: &mut [u16], n: usize) -> (&mut [u16], error) {
    if n > a.len() { return (a[..0], 1); }
    return (a[..n], 0);
}

fn piece(a: &mut [u16], b: &mut [u16], n: usize) -> (&mut [u16] from a, error) {
    return part(a, n);
}

pub fn read(s: &mut [u16], t: &mut [u16], n: usize) -> (usize, error) {
    let mut view = piece(s, t, n)?;
    if view.len() != 0 { view[0] = 3; }
    return (view.len(), 0);
}";

#[test]
fn a_forwarded_result_retains_its_source_and_access() {
    compile(PAIR).unwrap();
    compile(&PAIR.replace(
        "return part(a, n);",
        "let mut p = part(a, n)?; return (p, 0);",
    ))
    .unwrap();
    refuses(&PAIR.replace("part(a, n)", "part(b, n)"), "declared input");
    refuses(
        &PAIR.replace("(&mut [u16], error)", "(&[u16], error)"),
        "not a writable range",
    );
    refuses(
        &PAIR.replace("(&mut [u16] from a, error)", "(&[u16] from a, error)"),
        "not a writable range",
    );
    refuses(
        &PAIR.replace("return (a[..n], 0);", "return (n, 0);"),
        "slice",
    );
}

#[test]
fn a_view_cannot_be_forged_from_numbers() {
    let prefix = "fn counts(n: usize) -> (usize, usize, error) { return (0, n, 0); }";
    let body = PAIR.replace("return part(a, n);", "return counts(n);");
    refuses(&format!("{prefix}{body}"), "returns another type");
    let prefix = "fn counts(n: usize) -> (usize, error) { return (n, 0); }";
    refuses(&format!("{prefix}{body}"), "returns another type");
    let body = PAIR.replace("return part(a, n);", "return (part(a, n), 0);");
    assert!(compile(&body).is_err());
    refuses(
        &PAIR.replace("from a, error)", "from a, &mut [u16] from b, error)"),
        "returns another type",
    );
    refuses(
        &PAIR.replace("from a, error)", "from a, error) ensures result.1 is a"),
        "not the borrowed slice",
    );
}

const PARTS: &str = "
fn split(s: &mut [u8], at: usize) -> (&mut [u8], &mut [u8])
    requires at <= s.len()
    ensures result.0 is s[..at], result.1 is s[at..]
{
    return (s[..at], s[at..]);
}

pub fn read(s: &mut [u8], at: usize) -> usize
    stack 512
    requires at > 0, at < s.len()
    ensures s[0] == 35, s[at] == 41, result == 76
{
    let (mut left, mut right) = split(s, at);
    left[0] = 35;
    right[0] = 41;
    return left[0] + right[0];
}";

#[test]
fn lends_independent_ranges_of_one_buffer() {
    compile(PARTS).unwrap();
    let same = "
fn chunks(s: &mut [u8]) -> (&mut [u8], &mut [u8])
    requires s.len() >= 1
{
    return (s[0..1], s[0..1]);
}
pub fn read(s: &mut [u8]) -> usize
    requires s.len() >= 1
{
    let (left, right) = chunks(s);
    return left.len() + right.len();
}";
    refuses(same, "two returned slices overlap");
    let mixed = same.replace("(&mut [u8], &mut [u8])", "(&[u8], &mut [u8])");
    refuses(&mixed, "overlap");
    compile(&same.replace("&mut [u8]", "&[u8]")).unwrap();
    let empty = same.replace("s[0..1], s[0..1]", "s[1..1], s[..]");
    compile(&empty).unwrap();
}

#[test]
fn two_loans_with_values_and_an_error() {
    let source = "
fn validate(n: usize) -> error { if n == 0 { return 1; } return 0; }
fn select(a: &[u16], b: &mut [u16], n: usize) -> (usize, &[u16] from a, usize, &mut [u16] from b, error) {
    validate(n)?;
    return (4, a[..n], 12, b[..n], 0);
}
fn pass(a: &[u16], b: &mut [u16], n: usize) -> (usize, &[u16] from a, usize, &mut [u16] from b, error) {
    return select(a, b, n);
}
pub fn read(s: &[u16], t: &mut [u16], n: usize) -> (usize, error) {
    let (first, from_s, other, mut to_t) = pass(s, t, n)?;
    if n > 0 { to_t[0] = from_s[0]; }
    return (first + other + from_s.len() + to_t.len(), 0);
}";
    compile(source).unwrap();
    refuses(&source.replace("4, a[..n]", "4, b[..n]"), "declared input");
    refuses(
        &source.replace("other, mut to_t", "other, to_t"),
        "writable",
    );
    refuses(&source.replace("from a", "from b"), "declared input");
}
