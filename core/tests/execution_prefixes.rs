use pel_core::flow::{compile, events, prefixes, Goal};

const SEND: &str = r"system fn write(file: usize, data: &[u8]) -> (usize, error) with io
    requires file < 4294967296
    ensures result.0 <= data.len(), result.1 != 0 ==> result.0 == 0
    = linux 64(file, data, data.len());

fn send(data: &[u8]) -> usize with io {
    let (_, code) = write(1, data);
    return code;
}

fn run(data: &[u8]) -> usize with io {
    loop {
        let status = send(data);
        if status != 0 { return status; }
    }
}
";

#[test]
fn every_back_edge_to_the_stream_must_observe_a_reply() {
    for control in [
        SEND.replace("let status", "if data.len() == 0 { continue; } let status"),
        SEND.replace(
            "let (_, code)",
            "if data.len() == 0 { return 0; } let (_, code)",
        ),
        SEND.replace(
            "if status != 0",
            "loop { if status == 0 { break; } } if status != 0",
        ),
    ] {
        assert!(matches!(prefixes(&control, None), Err(s) if s.contains("every round")));
    }
}

#[test]
fn pauses_follow_the_source_inside_the_called_function() {
    for src in [SEND.to_owned(), SEND.replace("linux 64", "macos 4")] {
        let request = prefixes(&src, None).unwrap();
        let unit = compile(&src, Goal::Prefixes(None)).unwrap();
        assert!(unit.whole());
        assert_eq!(unit.reference, request.reference);
        assert_eq!(unit.demands, request.demands);
        assert_eq!(unit.image, compile(&src, Goal::Image).unwrap().image);
        assert!(events(&src).is_err());
        for piece in [
            "conforms_events monitored waiting",
            "waiting_2 sent",
            "waiting_1 sent",
            "watch log r h",
            "n < pay r 1000",
            "Mach (UPDATE w 1000 n)",
            "trail = prior",
        ] {
            assert!(request.reference.contains(piece), "{piece}");
        }
        let changed = src.replace("write(1,", "write(2,");
        assert_ne!(
            request.reference,
            prefixes(&changed, None).unwrap().reference
        );
    }
}

#[test]
fn a_terminating_request_never_spends_the_observation_depth() {
    let bounded = SEND
        .replace("loop {", "for k in 0..data.len() {")
        .replace("    }\n}\n", "    }\n    return 0;\n}\n");
    let complete = events(&bounded).unwrap();
    let partial = prefixes(&bounded, None).unwrap();
    assert!(complete
        .reference
        .contains("conforms_events credited waiting"));
    assert_ne!(complete.reference, partial.reference);
    assert_ne!(complete.demands, partial.demands);
    for mode in [Goal::Events, Goal::Prefixes(None)] {
        let unit = compile(&bounded, mode).unwrap();
        assert!(unit.whole());
        assert_eq!(unit.image, compile(&bounded, Goal::Image).unwrap().image);
    }
}

#[test]
fn a_physical_history_cannot_supply_source_preconditions_or_public_ghost_results() {
    let model = format!(
        "system io {{ seen: usize }}\n{}",
        SEND.replace(
            "ensures result.0",
            "ensures io.seen == old(io.seen), result.0"
        )
    );
    let annotated = model.replace(
        "io {\n    let",
        "io ensures io.seen == old(io.seen) {\n    let",
    );
    assert!(prefixes(&annotated, None).is_ok());
    for source in [
        annotated.replace("requires file", "requires io.seen == 0, file"),
        annotated.replace("io ensures", "io requires io.seen == 0 ensures"),
        annotated.replace("io {\n    loop", "io requires io.seen == 0 {\n    loop"),
        annotated.replace(
            "io {\n    loop",
            "io ensures io.seen == old(io.seen) {\n    loop",
        ),
        annotated.replace("loop {", "loop invariant io.seen == old(io.seen) {"),
    ] {
        assert!(matches!(prefixes(&source,None),Err(s) if s.contains("history")));
    }
}

#[test]
fn a_selection_before_an_output_preserves_the_source_join_and_write() {
    let src = r"system fn write(file: usize, data: &[u8]) -> (usize, error) with io
    requires file < 4294967296
    ensures result.0 <= data.len(), result.1 != 0 ==> result.0 == 0
    = linux 64(file, data, data.len());

fn run(data: &mut [u8], flag: usize) -> usize with io {
    let mut tag = 0;
    for i in 0..data.len() {
        let c = data[i];
        if c == 0 { tag = 1; }
        else if flag == 0 { tag = 2; }
        else { tag = 3; }
        data[i] = tag;
    }
    let (n, code) = write(1, data);
    if code != 0 { return 0; }
    return n;
}";
    let check = |src: &str| {
        let image = compile(src, Goal::Image).unwrap().image;
        let full = events(src).unwrap();
        let partial = prefixes(src, None).unwrap();
        for (mode, selected) in [(Goal::Events, full), (Goal::Prefixes(None), partial)] {
            let unit = compile(src, mode).unwrap();
            assert_eq!(unit.image, image);
            assert_eq!(unit.reference, selected.reference);
            assert_eq!(unit.demands, selected.demands);
        }
    };
    check(src);
    let chain = "c == 0 { tag = 1; }
        else if flag == 0";
    for guard in [
        "flag == 0 && c == 9",
        "flag == 0 || c == 9",
        "flag == 0 && i == 0 && c == 9",
    ] {
        check(&src.replace(chain, guard));
    }
    for stale in [
        src.replace("flag == 0", "flag != 0"),
        src.replace("data[i] = tag", "data[i] = 0"),
        src.replace("write(1,", "write(2,"),
    ] {
        assert_ne!(
            prefixes(src, None).unwrap().reference,
            prefixes(&stale, None).unwrap().reference
        );
    }
}
