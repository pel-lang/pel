use pel_core::flow::{behavior, compile, events, Goal};

const RELAY: &str = r"system fn read(file: usize, room: &mut [u8]) -> (usize, error) with io
    ensures result.0 <= room.len(), result.1 != 0 ==> result.0 == 0,
        forall j in result.0..room.len(): room[j] == old(room[j])
    = macos 3(file, room, room.len());

system fn write(file: usize, text: &[u8]) -> (usize, error) with io
    requires file < 4294967296
    ensures result.0 <= text.len(), result.1 != 0 ==> result.0 == 0
    = macos 4(file, text, text.len());

fn relay(room: &mut [u8]) -> (usize, error) with io {
    let (n, error) = read(0, room);
    if error != 0 { return (0, error); }
    let (m, sent) = write(1, room[0..n]);
    return (m, sent);
}
";

#[test]
fn short_reads_determine_the_next_request_and_both_results() {
    let linux = RELAY
        .replace("macos 3", "linux 63")
        .replace("macos 4", "linux 64");
    for (src, numbers) in [
        (RELAY, ["r 16 = 3", "r 16 = 4"]),
        (linux.as_str(), ["r 8 = 63", "r 8 = 64"]),
    ] {
        let selected = events(src).unwrap();
        let unit = compile(src, Goal::Events).unwrap();
        assert_eq!(unit.reference, selected.reference);
        assert_eq!(unit.demands, selected.demands);
        assert_eq!(unit.image, compile(src, Goal::Image).unwrap().image);
        for field in numbers {
            assert!(selected.reference.contains(field));
        }
        for term in [
            "emitted1 log sent h v0 v1 v2 later",
            "sent 2 = v0",
            "emitted2 log sent v2",
            "u 0 = v /\\ u 1 = also1",
            "later = Replied log k h v e m",
        ] {
            assert!(selected.reference.contains(term), "{term}");
        }
        for altered in [
            src.replace("read(0,", "read(2,"),
            src.replace("room[0..n]", "room[0..0]"),
            src.replace("return (m, sent)", "return (0, sent)"),
            src.replace("return (0, error)", "return (1, error)"),
        ] {
            assert_ne!(selected.reference, events(&altered).unwrap().reference);
        }
    }
}

#[test]
fn pure_execution_and_event_execution_are_distinct() {
    assert!(behavior(RELAY).is_err());
    assert!(events("fn pure(x: usize) -> usize { return x; }").is_err());
    let stack = RELAY.replace("with io {", "with io stack 128 {");
    assert!(matches!(events(&stack), Err(reason) if reason.contains("stack")));
    let repeated = RELAY.replace(
        "return (m, sent);",
        "for i in 0..m { room[i] = 0; } return (m, sent);",
    );
    assert_ne!(
        events(&repeated).unwrap().reference,
        events(RELAY).unwrap().reference
    );
}

#[test]
fn counted_calls_thread_the_history_without_a_clock_bound() {
    let repeated = r"system fn write(file: usize, text: &[u8]) -> (usize, error) with io
    requires file < 4294967296
    ensures result.0 <= text.len(), result.1 != 0 ==> result.0 == 0
    = linux 64(file, text, text.len());

fn repeat(text: &[u8], count: usize) -> usize with io {
    for i in 0..count {
        let (_, err) = write(1, text);
        if err != 0 { return 0; }
    }
    return 0;
}
";
    let mac = repeated.replace("linux 64", "macos 4");
    for src in [repeated, mac.as_str()] {
        let selected = events(src).unwrap();
        let unit = compile(src, Goal::Events).unwrap();
        assert_eq!(unit.reference, selected.reference);
        assert_eq!(unit.demands, selected.demands);
        assert_eq!(unit.image, compile(src, Goal::Image).unwrap().image);
        let source = selected.reference.split_once("inductive follow").unwrap().1;
        assert!(!source.contains("1000"));
        for term in [
            "emitted1 log sent h v2 v3 returned later",
            "follow r h 4 v1 v2 v3 h later",
            "follow r h 1 (v1 + 1) 0 0 h log",
        ] {
            assert!(source.contains(term), "{term}");
        }
        for changed in [
            src.replace("write(1,", "write(2,"),
            src.replace("if err !=", "if err =="),
        ] {
            assert_ne!(selected.reference, events(&changed).unwrap().reference);
        }
    }
}
