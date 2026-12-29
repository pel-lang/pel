use pel_core::flow::{fits, sizes, Entry};

fn source(requires: &str) -> String {
    format!(
        "fn copy(space: &mut [u8]) -> usize with io
    requires {requires}
{{ return space.len(); }}"
    )
}

#[test]
fn the_only_slice_has_an_explicit_length_and_starts_zeroed() {
    let exact = source("space.len() == 65537, space[65536] == 0");
    assert_eq!(sizes(&exact).unwrap(), vec![Some(65537)]);
    assert!(fits(&exact, &[65537]).is_ok());
    assert!(fits(&exact, &[65536]).is_err());
    let zero = source("forall i in 0..space.len(): space[i] == 0");
    assert_eq!(sizes(&zero).unwrap(), vec![None]);
    for n in [1, 65535, 65536, 0xffff_ffff] {
        fits(&zero, &[n]).unwrap();
    }
    for shape in [&[][..], &[0], &[1, 1], &[0x1_0000_0000], &[u64::MAX]] {
        assert!(fits(&zero, shape).is_err());
    }
    for claim in [
        "space[0] == 1",
        "space[space.len()] == 0",
        "forall i in 0..space.len(): space[i] != 0",
    ] {
        assert!(fits(&source(claim), &[32]).is_err());
    }
}

#[test]
fn changing_the_entry_layout_rechecks_the_first_parameter() {
    let fixed = source("space.len() == 7");
    let args = fixed.replace("space: &mut", "args: &[u8], space: &mut");
    let unknown = args.replace("space.len()", "args.len()");
    let mut last = None;
    for (text, valid) in [
        (&fixed, true),
        (&args, true),
        (&unknown, false),
        (&fixed, true),
    ] {
        let entry = Entry::parse(text, last).unwrap();
        assert_eq!(entry.fits(&[7]).is_ok(), valid);
        assert!(entry.fits(&[8]).is_err());
        last = Some(entry);
    }
}
