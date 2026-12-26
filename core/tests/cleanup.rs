use pel_core::parse::module;
use pel_core::{arm, route, Goal, Route};

fn image(source: &str) -> Result<Vec<u8>, String> {
    let selected = module::select(source, "run", &[])?;
    match route(&selected, Goal::Image)? {
        Route::Graph(unit) => Ok(unit.image),
        Route::Tree(model) => Ok(arm::bytes(&arm::compile(&model)?)),
    }
}

fn rejected(source: &str, why: &str) {
    let message = image(source).expect_err("invalid deferred call");
    assert!(message.contains(why), "expected {why}, got {message}");
}

#[test]
fn deferred_errors_need_an_explicit_destination() {
    let source = "
fn release(n: usize) -> error { return n; }
pub fn run() -> error { defer release(9)?; return 0; }";
    image(source).unwrap();
    rejected(&source.replace(")?;", ");"), "cannot discard");
    rejected(
        &source.replace("run() -> error", "run() -> usize"),
        "needs 'error'",
    );
    rejected(
        &source.replace("n: usize) -> error", "n: usize) -> usize"),
        "has no 'error'",
    );
}

#[test]
fn cleanup_takes_a_call_in_the_current_scope() {
    rejected(
        "pub fn run() -> usize { defer 3; return 0; }",
        "expected a call",
    );
    rejected("pub fn run() -> usize { defer lost(); return 0; }", "lost");
    rejected(
        "
fn clean(x: usize) -> usize { return 0; }
pub fn run() -> usize { defer clean(); return 0; }",
        "takes 1 arguments",
    );
    rejected(
        "
fn clean(s: &mut [u8]) -> usize { s[0] = 0; return 0; }
pub fn run(s: &[u8]) -> usize { defer clean(s); return 0; }",
        "needs a writable slice",
    );
}

#[test]
fn a_cleanup_must_be_reachable() {
    let source = "
fn clean(x: usize) -> usize { return 0; }
pub fn run(x: usize) -> usize { if x == 0 { return 0; } defer clean(x); return x; }";
    image(source).unwrap();
    rejected(
        &source.replace("defer clean(x); return x;", "return x; defer clean(x);"),
        "after unconditional exit",
    );
}

#[test]
fn returning_a_value_before_the_cleanup_has_the_same_code_as_saving_it() {
    let source = "
fn zero(s: &mut [u8]) -> usize { s[0] = 0; return 0; }
pub fn run(s: &mut [u8]) -> u8 { defer zero(s); return s[0]; }";
    let manual = source.replace(
        "defer zero(s); return s[0];",
        "let x = s[0]; zero(s); return x;",
    );
    assert_eq!(image(source).unwrap(), image(&manual).unwrap());
}
