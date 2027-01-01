use pel_core::reference;

const EXCHANGE: &str = include_str!("../examples/exchange.pel");
const STAGE: &str = include_str!("../examples/stage.pel");
const PREFIX: &str = include_str!("../examples/prefix.pel");

#[test]
fn old_byte_and_frame() {
    let r = reference(EXCHANGE).unwrap();
    let mut page = [77, 32, 99];
    assert_eq!(r.evaluate(&mut page, &[99]).unwrap(), 77);
    assert_eq!(page, [99, 32, 99]);
    assert!(r.evaluate(&mut [], &[11]).is_err());
}

#[test]
fn captures_an_intermediate_version() {
    let mut page = [11, 12, 13, 14];
    assert_eq!(
        reference(STAGE)
            .unwrap()
            .evaluate(&mut page, &[23, 24])
            .unwrap(),
        12
    );
    assert_eq!(page, [23, 24, 13, 14]);
    for mutation in ["page[1]", "old(page[1])"] {
        let bad = reference(&STAGE.replace("staged[1]", mutation)).unwrap();
        assert!(bad
            .evaluate(&mut page, &[25, 26])
            .unwrap_err()
            .contains("Assertion"));
        assert_eq!(page, [23, 24, 13, 14]);
    }
    assert!(reference(&STAGE.replace("return saved", "return staged[1]")).is_err());
    assert!(reference(&STAGE.replace("page[1] = value", "staged[1] = value")).is_err());
    assert!(reference(&STAGE.replace(
        "snapshot staged = page;",
        "if key == 0 { snapshot staged = page; }"
    ))
    .is_err());
}

#[test]
fn snapshot_can_name_a_parameter_or_local_beside_a_ghost_binding() {
    let src = STAGE.replace("page", "snapshot");
    let mut bytes = [11, 12];
    assert_eq!(
        reference(&src)
            .unwrap()
            .evaluate(&mut bytes, &[23, 24])
            .unwrap(),
        12
    );
    assert_eq!(bytes, [23, 24]);
    assert!(reference(&src.replace("return saved", "return staged[1]")).is_err());
    let bare = "fn identity(snapshot: usize) -> usize { snapshot }";
    assert_eq!(reference(bare).unwrap().evaluate(&mut [], &[7]).unwrap(), 7);
    let update = "fn bump(n: usize) -> usize {
        let mut snapshot = n;
        snapshot += 1;
        snapshot
    }";
    assert_eq!(
        reference(update).unwrap().evaluate(&mut [], &[4]).unwrap(),
        5
    );
}

#[test]
fn obligations_precede_elimination() {
    for (line, reason) in [
        ("let unused = page[5];", "Access"),
        ("page[0] = 256;", "Byte"),
        ("let unused = 18446744073709551615 + 1;", "overflow"),
    ] {
        let src = EXCHANGE.replace("page[0] = next;", &format!("{line} page[0] = next;"));
        let mut page = [42];
        assert!(reference(&src)
            .unwrap()
            .evaluate(&mut page, &[0])
            .unwrap_err()
            .contains(reason));
        assert_eq!(page, [42]);
    }
}

#[test]
fn only_entered_paths_require_defined_reads() {
    let p = reference(PREFIX).unwrap();
    for (data, result) in [
        (&[][..], 0),
        (&[2], 2),
        (&[1], 1),
        (&[0, 0, 1], 2),
        (&[0, 0, 0], 3),
        (&[1, 0, 1, 13], 4),
        (&[1, 255, 255], 1),
    ] {
        assert_eq!(p.evaluate(&mut data.to_vec(), &[]).unwrap(), result);
    }
}

#[test]
fn reject_unchecked_tails_and_excessive_expansion() {
    for src in [
        "return 0; assert missing == 2;".to_string(),
        "if 2 == 2 { return 0; } else { return 2; } let z = 8;".to_string(),
        format!("let mut x=v.len(); {} return x;", "x = x + x;".repeat(45)),
        format!("{} return 0;", "v[0] = v[0];".repeat(45)),
    ] {
        let f = format!("fn f(v:&mut [u8])->usize {{ {src} }}");
        let reason = reference(&f).unwrap_err();
        assert!(
            reason.contains("unconditional exit") || reason.contains("expansion"),
            "{reason}"
        );
    }
}
