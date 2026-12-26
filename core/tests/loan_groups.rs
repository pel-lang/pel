use pel_core::parse::module;
use pel_core::{arm, route, Goal, Route};

fn compile(source: &str) -> Result<Vec<u8>, String> {
    let text = module::select(source, "run", &[])?;
    match route(&text, Goal::Image)? {
        Route::Tree(model) => Ok(arm::bytes(&arm::compile(&model)?)),
        Route::Graph(unit) => Ok(unit.image),
    }
}

fn reject(source: &str, reason: &str) {
    let error = compile(source).expect_err("invalid borrowed record");
    assert!(error.contains(reason), "expected {reason}, got {error}");
}

const MOVE: &str = "
struct Pair { from: &[u8], to: &mut [u8] }

fn update(pair: Pair, at: usize) -> usize
    requires at < pair.from.len(), at < pair.to.len()
    ensures result == pair.from[at], pair.to[at] == result
{
    pair.to[at] = pair.from[at];
    return pair.to[at];
}

pub fn run(src: &[u8], dst: &mut [u8], at: usize) -> usize
    requires at < src.len(), at < dst.len()
    ensures result == src[at], dst[at] == result
{
    return update(Pair { to: dst, from: src }, at);
}
";

#[test]
fn borrowing_preserves_the_flat_calling_convention() {
    let plain = MOVE
        .replace("pair: Pair", "input: &[u8], output: &mut [u8]")
        .replace("pair.from", "input")
        .replace("pair.to", "output")
        .replace("Pair { to: dst, from: src }", "src, dst");
    assert_eq!(compile(MOVE).unwrap(), compile(&plain).unwrap());
}

#[test]
fn field_identity_survives_forwarding_and_reordering() {
    let nested = MOVE.replace("pub fn run", "
struct Interval { lo: usize, hi: usize }
struct Job { data: Pair, span: Interval, ready: bool }

fn one(job: Job) -> usize {
    if !job.ready { return 0; }
    if job.span.hi > job.data.from.len() || job.span.lo >= job.span.hi { return 0; }
    return update(job.data, job.span.lo);
}

pub fn run")
        .replace("update(Pair { to: dst, from: src }, at)",
            "one(Job { ready: true, data: Pair { from: src, to: dst }, span: Interval { lo: at, hi: src.len() } })");
    compile(&nested).unwrap();
    reject(
        &nested.replace("job.data.from.len()", "job.data.text.len()"),
        "no field 'text'",
    );
    reject(
        &nested.replace("update(job.data,", "update(job,"),
        "expected borrowed struct",
    );
}

#[test]
fn a_record_is_nominal_and_must_be_complete() {
    let other = MOVE
        .replace(
            "pub fn run",
            "
struct Other { from: &[u8], to: &mut [u8] }
pub fn run",
        )
        .replace("update(Pair", "update(Other");
    reject(&other, "expected borrowed struct");
    reject(
        &MOVE.replace("to: dst, from: src", "from: src"),
        "missing field 'to'",
    );
    reject(&MOVE.replace("from: src", "to: dst"), "repeated field 'to'");
    reject(&MOVE.replace("from: src", "input: src"), "no field 'input'");
    reject(
        &MOVE.replace("Pair { to: dst, from: src }", "src, dst"),
        "expected borrowed struct",
    );
}

#[test]
fn one_mutable_loan_excludes_overlapping_arguments() {
    let split = "
struct Duplex { incoming: &[u8], outgoing: &mut [u8] }
fn transfer(b: Duplex) -> usize {
    b.outgoing[0] = b.incoming[0];
    return b.outgoing[0];
}
pub fn run(data: &mut [u8; 8]) -> usize {
    return transfer(Duplex { incoming: data[..4], outgoing: data[4..8] });
}";
    compile(split).unwrap();
    reject(&split.replace("data[4..8]", "data[3..8]"), "overlap");
    reject(&split.replace("data[..4]", "data"), "overlap");
    reject(&split.replace("data: &mut", "data: &"), "writable");
}

#[test]
fn a_returned_loan_names_its_field() {
    let selected = "
struct Parts { head: &[u8], tail: &mut [u8] }
fn rest(p: Parts) -> &mut [u8] from p.tail
    requires p.tail.len() >= 2
    ensures result is p.tail[1..]
{
    return p.tail[1..];
}
pub fn run(a: &[u8], b: &mut [u8]) -> usize
    requires b.len() >= 2
{
    let mut v = rest(Parts { head: a, tail: b });
    v[0] = 17;
    return b[1];
}";
    compile(selected).unwrap();
    reject(
        &selected.replace("from p.tail", "from p.head"),
        "cannot lend",
    );
    reject(
        &selected.replace("v[0] = 17;", "b[1] = 1; v[0] = 17;"),
        "overlaps the live borrow",
    );
}

#[test]
fn write_access_is_checked_at_both_ends() {
    reject(&MOVE.replace("dst: &mut", "dst: &"), "writable");
    reject(&MOVE.replace("to: &mut", "to: &"), "writable");
    reject(&MOVE.replace("from: &[u8]", "from: &[u16]"), "element");
}

#[test]
fn a_local_view_expires_at_its_last_use() {
    let source = "
struct Split { a: &mut [u8], b: &mut [u8] }
pub fn run(data: &mut [u8; 8]) -> usize {
    let both = Split { a: data[..4], b: data[4..] };
    both.a[0] = 2;
    both.b[0] = 3;
    data[0] = 4;
    return data[0] + data[4];
}";
    compile(source).unwrap();
    reject(
        &source.replace("both.a[0] = 2;", "data[0] = 0; both.a[0] = 2;"),
        "overlaps the live borrow",
    );
    reject(
        &source.replace("data[4..]", "data[1..]"),
        "overlaps the live borrow",
    );
    reject(&source.replace("a: data[..4]", "a: 0"), "needs a slice");
    reject(
        &source.replace("a: &mut [u8]", "a: &mut [u16]"),
        "wrong element type",
    );
}

#[test]
fn locals_keep_fields_and_snapshots_scoped() {
    let source = "
struct Window { a: &mut [u8], at: usize }
fn store(w: Window) -> usize {
    snapshot before = w.a;
    w.a[w.at] = 42;
    assert w.a[w.at] == 42;
    return w.a[w.at];
}
pub fn run(data: &mut [u8; 8]) -> usize {
    let at = 2;
    let w: Window = Window { a: data, at };
    let n = store(w);
    return n;
}";
    compile(source).unwrap();
    reject(&source.replace("w.a[w.at] = 42;", "w.at = 0;"), "mutable");
    reject(
        &source.replace("let w: Window", "let mut w: Window"),
        "writable fields",
    );
}

#[test]
fn empty_literals_are_valid_borrowed_fields() {
    let source = r#"
struct View { bytes: &[u8] }
fn size(view: View) -> usize { return view.bytes.len(); }
pub fn run(n: usize) -> usize {
    let a = View { bytes: b"" };
    let x = size(a);
    let y = size(View { bytes: b"hello" });
    return x + y + n;
}"#;
    compile(source).unwrap();
    reject(
        &source.replace("bytes: &[u8]", "bytes: &mut [u8]"),
        "writable",
    );
    let tables = r#"
const T: [u8; 3] = b"xyz";
struct Bytes { part: &[u8] }
pub fn run(data: &[u8]) -> usize ensures result == 121 {
    let view = Bytes { part: T[1..3] };
    let word = view.part[..1];
    return word[0];
}"#;
    compile(tables).unwrap();
    reject(
        &tables.replace("let word =", "view.part[0] = 0; let word ="),
        "writable",
    );
    reject(
        &tables.replace("part: &[u8]", "part: &mut [u8]"),
        "writable",
    );
}

#[test]
fn an_aggregate_cannot_escape_to_untracked_storage() {
    let header = "struct View { bytes: &[u8] }\n";
    reject(
        &format!("{header}pub fn run(s: &[u8]) -> View {{ return View {{ bytes: s }}; }}"),
        "choose a concrete caller",
    );
    reject(
        &format!("{header}pub fn run(s: &[View]) -> usize {{ return s.len(); }}"),
        "unsupported slice element",
    );
}
