use pel_core::{model::page_body, reference};

fn claim(src: &str) -> String {
    page_body(src, "work")
        .unwrap()
        .contract()
        .unwrap()
        .reference
}

#[test]
fn page_lengths_are_the_original_words() {
    let mapped = "fn work(a: usize, b: usize) -> error with io stack 128 {
        let mut row: [u16] = pages(b)?;
        let mut data: [u8] = pages(3)?;
        let mut last: [u64] = pages(a)?;
        if row.len() == data.len() { return last.len(); }
        return row.len();
    }";
    let plain = "fn local(a: usize, b: usize) -> usize {
        if b == 3 { return a; }
        return b;
    }";
    let policy = claim(mapped);
    assert_eq!(
        policy,
        reference(plain).unwrap().contract().unwrap().reference
    );
    assert_ne!(policy, claim(&mapped.replace("pages(b)", "pages(a)")));
    assert_ne!(policy, claim(&mapped.replace("pages(3)", "pages(4)")));
    assert_ne!(
        policy,
        claim(&mapped.replace("return last.len()", "return 0"))
    );
}

#[test]
fn the_body_keeps_its_checked_arithmetic() {
    let src = "fn work(n: usize) -> error with io {
        let mut row: [u32] = pages(n)?;
        return row.len() + 1;
    }";
    let checked = page_body(src, "work").unwrap().contract().unwrap();
    let plain = reference("fn local(n: usize) -> usize { return n + 1; }")
        .unwrap()
        .contract()
        .unwrap();
    assert_eq!(checked.demands, plain.demands);
    assert_eq!(checked.reference, plain.reference);
}

#[test]
fn one_byte_page_becomes_a_separate_memory_region() {
    let src = "fn work(n: usize) -> error with io {
        let mut row: [u8] = pages(n)?;
        return row.len();
    }";
    let stmt = "return row.len();";
    for mapped in [
        "if n == 0 { return 0; } return row[0];",
        "if n != 0 { row[0] = 42; } return n;",
        "if n == 0 { return 0; } row[n - 1] = 19; return row[n - 1];",
    ] {
        let body = src.replace(stmt, mapped);
        let memory = page_body(&body, "work").unwrap();
        assert!(memory.signature.has_writes());
        let proof = memory.contract().unwrap();
        assert!(proof.reference.contains("ordinary (r 1) (r 0) h"));
        assert!(proof.reference.contains("permits W (r 1) (r 0)"));
        assert!(proof.demands.contains("framed (byte_in (r 1) (r 0))"));
        assert_ne!(proof.reference, claim(src));
    }
    let read = src.replace(stmt, "if n == 0 { return 0; } return row[0];");
    for other in [
        read.replace("[u8]", "[u16]"),
        read.replace("pages(n)?;", "pages(n)?; let mut extra: [u8] = pages(1)?;"),
        src.replace("error with io", "(usize, error) with io")
            .replace(stmt, "return (row.len(), 0);"),
        src.replace("n: usize", "n: usize, buffer: &[u8]"),
        "fn work(n: usize) -> usize { return n; }".to_owned(),
    ] {
        assert!(pel_core::parse::parse(&other).is_ok());
        assert!(page_body(&other, "work").is_err());
    }
}

#[test]
fn a_page_program_has_no_plain_function_proof() {
    let src = "fn work() -> error with io {
        let mut a: [u64] = pages(8)?;
        return a.len();
    }";
    assert!(pel_core::route(src, pel_core::Goal::Proof).is_err());
    let plain = reference("fn local() -> usize { return 8; }").unwrap();
    assert_eq!(claim(src), plain.contract().unwrap().reference);
}
