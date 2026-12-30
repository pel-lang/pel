use pel_core::flow::{compile, events, prefixes, Goal};

fn ordinary(src: &str) -> String {
    let selected = events(src).unwrap();
    let made = compile(src, Goal::Events).unwrap();
    assert_eq!(made.image, compile(src, Goal::Image).unwrap().image);
    assert_eq!(made.reference, selected.reference);
    assert_eq!(made.demands, selected.demands);
    selected.reference
}

#[test]
fn nested_histories_include_the_read_before_the_helper_writes() {
    let src = r"system fn write(file: usize, text: &[u8]) -> (usize, error) with io
    requires file < 4294967296
    ensures result.0 <= text.len(), result.1 != 0 ==> result.0 == 0
    = linux 64(file, text, text.len());

fn emit(text: &[u8]) -> error with io {
    let (_, sent) = write(1, text);
    return sent;
}

system fn read(file: usize, room: &mut [u8]) -> (usize, error) with io
    ensures result.0 <= room.len(), result.1 != 0 ==> result.0 == 0
    = linux 63(file, room, room.len());

fn relay(room: &mut [u8]) -> error with io {
    let (n, error) = read(0, room);
    if error != 0 { return error; }
    return emit(room[0..n]);
}

fn run(room: &mut [u8]) -> usize with io {
    let code = relay(room);
    if code != 0 { return 1; }
    return 0;
}";
    let rules = ordinary(src);
    assert_eq!(rules.matches("inductive follow").count(), 3);
    assert_eq!(rules.matches("prior prior)").count(), 2);
    for part in [
        "(emitted1 log sent h v0 v1 returned later)",
        "(emitted3 log sent h v0 v1 v2 later)",
        "(follow_2 sent v2 2 v4 0 returned log later)",
        "(follow_4 sent h 5 v0 0 0 v1 log later)",
    ] {
        assert!(rules.contains(part), "{part}");
    }
    for changed in [
        src.replace("write(1, text)", "write(2, text)"),
        src.replace("room[0..n]", "room[0..0]"),
        src.replace("return error;", "return 0;"),
    ] {
        assert_ne!(rules, events(&changed).unwrap().reference);
    }
}

#[test]
fn pure_helpers_use_the_read_status_without_advancing_the_history() {
    let src = r"system fn read(file: usize, room: &mut [u8]) -> (usize, error) with io
    ensures result.0 <= room.len(), result.1 != 0 ==> result.0 == 0
    = linux 63(file, room, room.len());

fn status(error: usize) -> usize {
    if error != 0 { return 1; }
    return 0;
}

fn run(room: &mut [u8]) -> usize with io {
    let (_, checked) = read(0, room);
    if checked != 0 { return status(checked); }
    return status(0);
}";
    let rules = ordinary(src);
    let calls = rules
        .lines()
        .filter(|line| line.contains("(follow_2 sent "))
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 2);
    for line in calls {
        assert!(!line.contains("later"));
        assert!(line.contains("v2 log)"));
    }
    let changed = src.replace("return 1;", "return 2;");
    assert_ne!(rules, events(&changed).unwrap().reference);
}

#[test]
fn inlining_a_pure_helper_preserves_the_system_ordinal_and_journal() {
    let src = r#"const WORDS: [u8; 6] = b"redblu";

inline fn choose(color: usize) -> usize
    ensures result <= 3
{
    if color == 0 { return 0; }
    return 3;
}

system fn write(file: usize, data: &[u8]) -> (usize, error) with io
    requires file < 4294967296
    ensures result.0 <= data.len(), result.1 != 0 ==> result.0 == 0
    = linux 64(file, data, data.len());

fn emit(color: usize) -> usize with io
    ensures result <= 4
{
    let at = choose(color);
    let (n, code) = write(1, WORDS[at..at + 3]);
    if code != 0 { return 4; }
    return n;
}

fn run(args: &[u8], room: &mut [u8]) -> usize with io {
    if room.len() < 2 { return 2; }
    let first = emit(0);
    room[0] = first;
    let second = emit(first);
    room[1] = second;
    if second == 3 { return 0; }
    return 1;
}"#;
    let rules = ordinary(src);
    for part in [
        "conforms_events_data credited waiting",
        "readable_image R p image",
        "untouched W p (p + extent image)",
        "follow_1 sent h",
        "emitted2 log sent h",
        "waiting_2 sent",
        "waiting_3 sent",
        "literal_exit_3",
        "put (put h (r 2)",
    ] {
        assert!(rules.contains(part), "{part}");
    }
    let admitted = rules
        .lines()
        .find(|l| l.starts_with("define admitted "))
        .unwrap();
    assert!(!admitted.contains("table0"));
    let request = prefixes(src, None).unwrap();
    assert!(request
        .reference
        .contains("conforms_events_data monitored waiting"));
    let made = compile(src, Goal::Prefixes(None)).unwrap();
    assert_eq!(made.reference, request.reference);
    assert_eq!(made.demands, request.demands);
    assert_eq!(made.image, compile(src, Goal::Image).unwrap().image);
    for changed in [
        src.replace("redblu", "redtan"),
        src.replace("return 3;", "return 2;"),
        src.replace("write(1,", "write(2,"),
        src.replace("room[1] = second", "room[1] = first"),
    ] {
        assert_ne!(rules, events(&changed).unwrap().reference);
    }
    let wide = src.replace("inline fn choose(", "fn choose(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize, g: usize, h: usize, i: usize, j: usize, k: usize, l: usize, ")
        .replace("choose(color);", "choose(0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, color);");
    assert_ne!(rules, ordinary(&wide));
    let narrow = src
        .replace("inline fn choose(color: usize)", "fn choose(color: u8)")
        .replace("choose(color);", "choose(1);");
    assert_ne!(rules, ordinary(&narrow));
}
