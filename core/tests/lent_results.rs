use pel_core::parse::module;
use pel_core::{arm, route, Goal, Route};

fn image(source: &str, name: &str) -> Result<Vec<u8>, String> {
    let code = module::select(source, name, &[])?;
    match route(&code, Goal::Image)? {
        Route::Tree(model) => Ok(arm::bytes(&arm::compile(&model)?)),
        Route::Graph(unit) => Ok(unit.image),
    }
}

fn reject(source: &str, name: &str, why: &str) {
    let error = image(source, name).expect_err("invalid result");
    assert!(error.contains(why), "expected {why}, got {error}");
}

const MEASURE: &str = include_str!("borrowed_token.pel");
const MARK: &str = include_str!("borrowed_split.pel");

#[test]
fn only_the_success_path_receives_a_token_and_its_views() {
    let manual = image(MEASURE, "measure").unwrap();
    let auto = MEASURE.replace(
        "let (t, m, code) = forward(s, at);\n    if code != 0 { return (0, code); }",
        "let (t, m) = forward(s, at)?;",
    );
    assert_eq!(manual, image(&auto, "measure").unwrap());
    for source in [MEASURE, &auto] {
        for (from, to, why) in [
            ("defer release(t)?;", "", "still owned"),
            ("defer release(t)?;", "release(t)?;", "already moved"),
            ("let (t, m", "let (mut t, m", "immutable"),
        ] {
            reject(&source.replace(from, to), "measure", why);
        }
    }
    for (from, to, why) in [
        ("if code != 0", "if code == 0", "check the error"),
        ("if code != 0", "if at != 0", "leave on error"),
        (
            "if code != 0",
            "let n = at; if code != 0",
            "check the error",
        ),
        ("return (0, code);", "", "leave on error"),
        ("(t, m, code)", "(t, m, _)", "leave on error"),
    ] {
        reject(&MEASURE.replace(from, to), "measure", why);
    }
}

const DATA: &str = "
struct Prefix { first: &[u8], used: usize }
struct Pair { prefix: Prefix, rest: &[u8] }

fn select(a: &[u8], b: &[u8], at: usize) -> Pair from (rest: b, prefix.first: a)
    requires at <= a.len(), at <= b.len()
    ensures result.prefix.first is a[..at], result.rest is b[at..], result.prefix.used == at
{
    let x = Prefix { first: a[..at], used: at };
    return Pair { prefix: x, rest: b[at..] };
}

pub fn run(a: &[u8], b: &[u8], at: usize) -> usize
    requires at > 0, at < a.len(), at < b.len()
{
    let left = select(a, b, at).prefix;
    return left.used + left.first[0] + select(a, b, at).rest[0];
}";

#[test]
fn declared_paths_are_independent_of_field_order() {
    let plain = image(DATA, "run").unwrap();
    let typed = DATA.replace("let left =", "let left: Prefix =");
    assert_eq!(plain, image(&typed, "run").unwrap());
    let direct = DATA.replace("left.first[0]", "select(a, b, at).prefix.first.len()");
    image(&direct, "run").unwrap();
    for (from, to, why) in [
        ("rest: b, prefix.first: a", "rest: b", "name the source"),
        (
            "prefix.first: a",
            "prefix.used: a, prefix.first: a",
            "not a returned slice",
        ),
        (
            "prefix.first: a",
            "rest: b, prefix.first: a",
            "repeated source",
        ),
        ("first: a[..at]", "first: b[..at]", "declared input"),
        ("is a[..at]", "is b[..at]", "borrow from 'a'"),
        ("at).rest[0]", "at).last[0]", "no field 'last'"),
    ] {
        reject(&DATA.replace(from, to), "run", why);
    }
}

#[test]
fn returned_field_permissions_survive_projection() {
    image(MARK, "mark").unwrap();
    let readonly = MARK.replace("left: &mut [u8]", "left: &[u8]");
    reject(&readonly, "mark", "writ");
    let downgrade = MARK.replace(
        "s: &mut [u8], at: usize) -> Halves",
        "s: &[u8], at: usize) -> Halves",
    );
    reject(&downgrade, "mark", "access");
    let local = MARK
        .replace("return Halves", "let mut tmp: [u8; 4]; return Halves")
        .replace("left: s[..at]", "left: tmp[..]");
    reject(&local, "mark", "declared input");
}
