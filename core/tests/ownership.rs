use pel_core::parse::module;
use pel_core::{arm, route, Goal, Route};

fn image(source: &str) -> Result<Vec<u8>, String> {
    let selected = module::select(source, "run", &[])?;
    match route(&selected, Goal::Image)? {
        Route::Graph(unit) => Ok(unit.image),
        Route::Tree(model) => Ok(arm::bytes(&arm::compile(&model)?)),
    }
}

fn reject(source: &str, why: &str) {
    let message = image(source).expect_err("invalid owner");
    assert!(message.contains(why), "expected {why}, got {message}");
}

const PAIR: &str = "
struct Pair { left: usize, right: usize }

fn start(x: usize, y: usize) -> (own Pair, error) {
    return (Pair { left: x, right: y }, 0);
}

fn finish(p: consume Pair) -> error {
    return 0;
}

fn read(p: borrow Pair) -> usize {
    return p.left + p.right;
}

pub fn run(x: usize, y: usize) -> (usize, error) {
    let pair = start(x, y)?;
    defer finish(pair)?;
    return (read(pair), 0);
}";

#[test]
fn an_owner_needs_one_consumer() {
    image(PAIR).unwrap();
    reject(&PAIR.replace("defer finish(pair)?;", ""), "still owned");
    reject(
        &PAIR.replace("defer finish(pair)?;", "finish(pair)?;"),
        "already moved",
    );
    reject(
        &PAIR.replace(
            "defer finish(pair)?;",
            "defer finish(pair)?; defer finish(pair)?;",
        ),
        "already moved",
    );
}

fn body(extra: &str, work: &str) -> String {
    let (declarations, _) = PAIR.split_once("pub fn run").unwrap();
    format!("{declarations}{extra}\npub fn run(x: usize, y: usize) -> (usize, error) {{ let p = start(x, y)?; {work} }}")
}

fn plain(source: &str) -> String {
    source
        .replace("own Pair", "Pair")
        .replace("consume Pair", "Pair")
        .replace("borrow Pair", "Pair")
}

#[test]
fn moves_and_borrows_do_not_change_the_image() {
    let relay = "fn relay(p: own Pair) -> own Pair { return p; }";
    let good = body(
        relay,
        "let next = relay(p); defer finish(next)?; return (read(next), 0);",
    );
    assert_eq!(image(&good).unwrap(), image(&plain(&good)).unwrap());
    reject(&good.replace("read(next)", "read(p)"), "already moved");
    reject(
        &good.replace("p: own Pair", "p: borrow Pair"),
        "cannot move borrowed",
    );
    reject(
        &body("", "let q = p; defer finish(q)?; return (read(p), 0);"),
        "already moved",
    );
    reject(
        &body("", "let mut q = p; defer finish(q)?; return (read(q), 0);"),
        "immutable",
    );
    image(&body("", "let v = p.left; finish(p)?; return (v, 0);")).unwrap();
    let saved = body("", "defer finish(p)?; return (p.left, 0);");
    assert_eq!(image(&saved).unwrap(), image(&plain(&saved)).unwrap());
    reject(
        &body("", "finish(p)?; return (p.left, 0);"),
        "already moved",
    );
}

#[test]
fn branches_agree_on_live_owners() {
    let good = body(
        "",
        "if x == 0 { finish(p)?; return (0, 0); } defer finish(p)?; return (read(p), 0);",
    );
    image(&good).unwrap();
    reject(
        &good
            .replace("finish(p)?; return", "return")
            .replace("defer return", "defer finish(p)?; return"),
        "still owned",
    );
    reject(
        &body("", "if x == 0 { finish(p)?; } finish(p)?; return (0, 0);"),
        "branches disagree",
    );
    let both = body(
        "",
        "if x == 0 { finish(p)?; } else { finish(p)?; } return (0, 0);",
    );
    image(&both).unwrap();
    reject(
        &both.replace("return (0, 0)", "return (read(p), 0)"),
        "already moved",
    );
}

#[test]
fn failed_acquisition_unwinds_only_previous_owners() {
    let good = body(
        "",
        "defer finish(p)?; let q = start(y, x)?; defer finish(q)?; return (read(p), 0);",
    );
    image(&good).unwrap();
    reject(
        &good
            .replace("defer finish(p)?;", " ")
            .replace("defer finish(q)?;", "defer finish(p)?; defer finish(q)?;"),
        "still owned",
    );
    reject(
        &body(
            "",
            "let (_, code) = start(x, y); finish(p)?; return (0, code);",
        ),
        "check the error",
    );
    reject(
        &body("", "finish(p)?; let q = start(x, y)?; return (0, 0);"),
        "still owned",
    );
}

#[test]
fn a_call_cannot_use_an_owner_after_its_transfer() {
    let both = "fn handle(a: own Pair, b: borrow Pair) -> error { return finish(a); }";
    reject(
        &body(both, "handle(p,p)?; return (0, 0);"),
        "move and borrow",
    );
    let two =
        "fn handle(a: own Pair, b: own Pair) -> error { defer finish(b)?; return finish(a); }";
    reject(&body(two, "handle(p,p)?; return (0, 0);"), "twice");
    reject(
        &body(
            "",
            "finish(Pair {left: x, right: y})?; finish(p)?; return (0, 0);",
        ),
        "whole owner",
    );
    reject(
        &body(
            "",
            "let raw = Pair {left: x, right: y}; finish(raw)?; finish(p)?; return (0, 0);",
        ),
        "not owned",
    );
}

#[test]
fn loops_keep_outer_owners_and_consume_inner_ones() {
    let good=body("","defer finish(p)?; for i in 0..x { let q = start(i, y)?; defer finish(q)?; if i == 7 { break; } continue; } return (read(p), 0);");
    image(&good).unwrap();
    reject(&good.replace("defer finish(q)?;", ""), "loop exit");
    reject(
        &good.replace("break;", "finish(p)?; break;"),
        "already moved",
    );
    reject(
        &body(
            "",
            "for i in 0..x { finish(p)?; } finish(p)?; return (0, 0);",
        ),
        "loop iteration",
    );
}

#[test]
fn errors_cannot_hide_a_returned_owner() {
    let relay = "fn relay(p: own Pair, code: usize) -> (own Pair, error) { return (p, code); }";
    reject(
        &body(relay, "let q = relay(p,x)?; finish(q)?; return (0, 0);"),
        "error zero",
    );
}

fn loan(work: &str) -> String {
    body(
        "fn view(room: &mut [u8], p: borrow Pair) -> &mut [u8]
            ensures result is room[..]
        { return room[..]; }",
        &format!("let mut chunk = view(room, p); {work}"),
    )
    .replace("pub fn run(x:", "pub fn run(room: &mut [u8], x:")
}

#[test]
fn an_owner_protects_a_returned_view_and_its_children() {
    let ok = loan("if chunk.len() != 0 { chunk[0] = 7; } finish(p)?; return (0, 0);");
    image(&ok).unwrap();
    reject(
        &loan("finish(p)?; chunk[0] = 7; return (0, 0);"),
        "outlives",
    );
    reject(
        &loan("let mut sub = chunk[..]; finish(p)?; sub[0] = 7; return (0, 0);"),
        "outlives",
    );
    reject(&loan("finish(p)?; return (chunk.len(), 0);"), "outlives");
    reject(
        &loan("let q = p; let x = chunk.len(); finish(q)?; return (x, 0);"),
        "outlives",
    );
}

#[test]
fn same_layout_does_not_allow_an_owner_conversion() {
    let other = "struct Other {left: usize, right: usize}
        fn other_done(handle: consume Other) -> error { return 0; }";
    reject(
        &body(
            other,
            "let q = Other {left: p.left, right: p.right}; other_done(q)?; return (0,0);",
        ),
        "not owned",
    );
}

#[test]
fn only_success_provides_an_owner() {
    let source = PAIR.replace(
        "let pair = start(x, y)?;",
        "let (pair, code) = start(x,y); if code != 0 { return (0, code); }",
    );
    image(&source).unwrap();
    reject(
        &source.replace("(0, code)", "(read(pair), code)"),
        "already moved",
    );
    reject(&source.replace("code != 0", "code == 0"), "check the error");
}

#[test]
fn a_returned_owner_cannot_be_freed_on_the_way_out() {
    let relay = "fn relay(p: own Pair) -> (own Pair, error) { defer finish(p)?; return (p, 0); }";
    reject(
        &body(relay, "let q = relay(p)?; finish(q)?; return (0, 0);"),
        "already moved",
    );
}

#[test]
fn a_live_loan_cannot_cross_a_move_in_the_same_call() {
    let text = loan("close_with(p, chunk)?; return (0, 0);");
    let extra = "fn close_with(p: own Pair, data: &[u8]) -> error { return finish(p); }";
    reject(
        &text.replace("pub fn run", &format!("{extra}\npub fn run")),
        "move and borrow",
    );
}

#[test]
fn passing_a_whole_owner_requires_a_qualified_parameter() {
    let extra = "fn raw(p: Pair) -> usize { return p.left; }";
    reject(
        &body(extra, "let n = raw(p); finish(p)?; return (n,0);"),
        "plain struct",
    );
    reject(&body(extra, "defer raw(p); return (0,0);"), "plain struct");
    let extra = "fn escape(p: borrow Pair) -> Pair { return p; }";
    reject(
        &body(extra, "let q = escape(p); finish(p)?; return (q.left,0);"),
        "plain struct",
    );
}

#[test]
fn moving_an_owner_in_a_condition_obeys_short_circuiting() {
    let done = "if finish(p) != 0 { return (0, 1); } return (1,0);";
    image(&body("", done)).unwrap();
    reject(
        &body("", &done.replace("if finish", "if x != 0 && finish")),
        "conditional",
    );
    reject(
        &body("", &done.replace("if finish", "if x == 0 || finish")),
        "conditional",
    );
}

#[test]
fn a_failed_attempt_inside_a_loop_can_leave_the_iteration() {
    for word in ["break", "continue"] {
        let op = format!("defer finish(p)?; for i in 0..x {{ let (q, code) = start(i, y); if code != 0 {{ {word}; }} finish(q)?; }} return (0,0);");
        image(&body("", &op)).unwrap();
        reject(&body("", &op.replace("finish(q)?;", "")), "remains owned");
    }
}

#[test]
fn changing_the_type_of_a_returned_owner_is_refused() {
    let extra = "struct Other { left: usize, right: usize }
        fn cast(p: own Pair) -> own Other { return Other {left: p.left, right: p.right}; }
        fn end(q: consume Other) -> error { return 0; }";
    reject(
        &body(extra, "let q = cast(p); end(q)?; return (0, 0);"),
        "resource type",
    );
}

#[test]
fn an_owner_cannot_be_placed_in_plain_storage() {
    let mem = body("", "dst[0] = p; finish(p)?; return (0, 0);")
        .replace("pub fn run(x:", "pub fn run(dst: &mut [Pair], x:");
    reject(&mem, "plain struct");
    reject(
        &body(
            "struct Envelope { pair: Pair }",
            "let saved=Envelope {pair: p}; finish(p)?; return (saved.pair.left, 0);",
        ),
        "plain struct",
    );
    reject(
        &body("", "let all = [p; 2]; finish(p)?; return (all[1].left, 0);"),
        "plain struct",
    );
    reject(&body("", "let mut saved = Pair {left: x, right: y}; saved = p; finish(p)?; return (saved.left, 0);"),"plain struct");
}

#[test]
fn borrowed_bindings_cannot_be_copied_into_owners() {
    let extra = "fn escape(p: borrow Pair) -> own Pair { let other = p; return other; }";
    reject(
        &body(
            extra,
            "let q = escape(p); defer finish(q)?; finish(p)?; return (0,0);",
        ),
        "borrowed",
    );
}

#[test]
fn an_owner_in_a_parallel_binding_is_tracked() {
    let source = PAIR.replace(
        "let pair = start(x, y)?;",
        "let (pair, code) = start(x,y); if code != 0 { return (0, code); }",
    );
    let extra = "fn raw(p: Pair) -> usize { return p.left; }";
    reject(
        &source
            .replace("pub fn run", &format!("{extra}\npub fn run"))
            .replace("read(pair)", "raw(pair)"),
        "plain struct",
    );
}

#[test]
fn borrowed_slices_and_owners_have_distinct_return_slots() {
    for (types, results, names) in [
        ("&mut [u8], own Pair", "room[..], p", "mut part, q"),
        ("own Pair, &mut [u8]", "p, room[..]", "q, mut part"),
    ] {
        let extra = format!(
            "fn relay(room: &mut [u8], p: own Pair) -> ({types}) {{ return ({results}); }}"
        );
        let text = body(
            &extra,
            &format!("let ({names}) = relay(room, p); defer finish(q)?; return (part.len(),0);"),
        )
        .replace("pub fn run(x:", "pub fn run(room: &mut [u8], x:");
        image(&text).unwrap();
        reject(&text.replace("defer finish(q)?;", ""), "still owned");
        reject(&text.replace("finish(q)", "finish(p)"), "already moved");
    }
}

#[test]
fn a_loan_cannot_escape_in_the_same_result_as_its_owner() {
    for (types, results) in [
        ("&mut [u8], own Pair", "chunk, p"),
        ("own Pair, &mut [u8]", "p, chunk"),
    ] {
        let source = loan("return (part.len(), 0);");
        let (start, _) = source.split_once("pub fn run").unwrap();
        let text = format!(
            "{start}pub fn run(room: &mut [u8], p: own Pair) -> ({types}) {{
                let mut chunk = view(room, p);
                return ({results});
            }}"
        );
        reject(&text, "loan");
    }
}

#[test]
fn copying_scalar_fields_does_not_move_their_owner() {
    for fields in ["n: usize, m: usize", "left: usize, right: usize"] {
        let (a, b) = if fields.starts_with("left") {
            ("left", "right")
        } else {
            ("n", "m")
        };
        let definition = format!("struct Info {{ {fields} }}");
        let save = format!("let info = Info {{ {a}: p.left, {b}: p.right }};");
        let good = body(
            &definition,
            &format!("{save} finish(p)?; return (info.{a}, 0);"),
        );
        image(&good).unwrap();
        reject(&good.replace("finish(p)?;", ""), "still owned");
    }
    let good = body(
        "",
        "let copy = [p.left, p.right]; finish(p)?; return (copy[1], 0);",
    );
    image(&good).unwrap();
}
