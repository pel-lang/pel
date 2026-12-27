mod support;

use pel_compiler::ir::Op;
use pel_compiler::{arm64, build_with, proposal};

const READ: &str = "
fn common(a: &[u8], b: &[u8]) -> usize
    ensures result<=a.len(),result<=b.len(),
        result<a.len() && result<b.len() ==> a[result]!=b[result],
        forall k in 0..result: a[k]==b[k];";

const WRITE: &str = "
fn copy(src: &[u8], out: &mut [u8]) -> usize
    stack 0
    requires src.len()<=out.len()
    changes out[0..src.len()]
    ensures result==src.len(),
        forall i in 0..src.len(): out[i]==src[i];";

#[test]
fn foreign_claims_stay_out_of_code_selection() {
    let source = "pub fn compare(a:&[u8])->usize {return common(a,a);}";
    let m = build_with(source, &[READ]).unwrap();
    let external = m.graphs.iter().find(|f| f.interface.is_some()).unwrap();
    assert_eq!(
        external.interface.as_ref().unwrap().policy.as_deref(),
        Some(READ)
    );
    assert_eq!(external.contract.post.len(), 4);
    assert_eq!(
        external
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter(|s| matches!(s.op, Op::Foreign(..)))
            .count(),
        1
    );
    let opts = arm64::Options {
        ranges: true,
        assume_inputs: true,
        ..Default::default()
    };
    let image = arm64::compile(&m, &opts).unwrap();
    assert!(!image.functions.iter().any(|f| f.name == "common"));
    support::function(&image, external.symbol(), false, &["common"]);
    support::function(&image, "compare", false, &[external.symbol()]);
    support::run(
        &image,
        r#"
W compare(const uint8_t *, W);
W common(const uint8_t *a, W n, const uint8_t *b, W m) {
    if (a != b || n != 3 || m != 3 || a[2] != 7) _Exit(1);
    return 18;
}
int main(void) {
    const uint8_t data[] = {8, 9, 7};
    return compare(data, 3) != 18;
}
"#,
    );
    let reversed = READ.replace("a[k]==b[k]", "a[k]!=b[k]");
    let other = build_with(source, &[&reversed]).unwrap();
    assert_eq!(
        arm64::emit(&other, &opts).unwrap(),
        image.encode(opts.linux).unwrap()
    );
    assert!(build_with(source, &[]).is_err());
    assert_ne!(m.obligations(), other.obligations());
    assert!(m.obligations().contains(READ));
}

#[test]
fn imports_respect_access_and_check_inputs_at_the_wrapper() {
    let ok = "pub fn transfer(a:&[u8], b:&mut [u8])->usize {return copy(a,b);}";
    let m = build_with(ok, &[WRITE]).unwrap();
    let image = arm64::compile(
        &m,
        &arm64::Options {
            assume_inputs: true,
            ranges: true,
            ..Default::default()
        },
    )
    .unwrap();
    let inventory = m.obligations();
    assert!(inventory.contains("open body transfer"));
    assert!(inventory.contains("open binding copy"));
    assert!(inventory.contains("argument src shared 1 bytes"));
    assert!(inventory.contains("argument out exclusive 1 bytes"));
    assert!(inventory.contains("open call transfer b0."));
    assert!(inventory.contains("line 1 to copy"));
    assert!(inventory.contains(&format!("policy {}\n{}", WRITE.len(), WRITE)));
    let wrapper = m.graphs.iter().find(|g| g.interface.is_some()).unwrap();
    support::function(&image, wrapper.symbol(), true, &["copy"]);
    support::function(&image, "transfer", false, &[wrapper.symbol()]);
    support::run(
        &image,
        r#"
W transfer(const uint8_t *, W, uint8_t *, W);
W copy(const uint8_t *src, W n, uint8_t *out, W m) {
    static int called;
    if (called++ || n != 2 || m != 3) _Exit(1);
    out[0] = src[0];
    out[1] = src[1];
    return n;
}
int main(void) {
    const uint8_t src[] = {27, 31};
    uint8_t out[] = {0, 0, 99};
    if (transfer(src, 2, out, 3) != 2 || out[0] != 27 || out[1] != 31 || out[2] != 99) return 2;
    signal(SIGTRAP, trapped);
    transfer(src, 2, out, 1);
    return 3;
}
"#,
    );
    assert!(proposal::from_policy(WRITE).unwrap().contains("stack 0"));
    for bad in [
        "pub fn transfer(a:&[u8])->usize {return copy(a,a);}",
        "pub fn transfer(a:&mut [u8])->usize {return copy(a,a);}",
        "pub fn transfer(a:&mut [u8])->usize {let x=a[..];return copy(x,a);}",
        "pub fn transfer(a:&mut [u8])->usize {return copy(a);}",
        "pub fn transfer(a:&[u16],b:&mut [u8])->usize {return copy(a,b);}",
        "fn copy(a:&[u8])->usize {return 0;}",
    ] {
        assert!(build_with(bad, &[WRITE]).is_err(), "{bad}");
    }
}

#[test]
fn reject_unknown_abi_and_effects() {
    let src = "pub fn f()->usize {return 0;}";
    assert!(build_with(src, &[WRITE, WRITE]).is_err());
    for changed in [
        READ.replace("-> usize", "-> u8"),
        READ.replace("-> usize", "-> usize with io"),
        READ.replace("-> usize", "-> (usize,error)"),
        READ.replace("fn common", "fn common[T]"),
        READ.replace("fn common", "fn realloc"),
        READ.replace("fn common", "fn memcmp"),
        READ.replace("a: &[u8]", "a: &mut [u8]"),
        READ.replace("a: &[u8]", "a: Buffer[u8]"),
        READ.replace(";", "{return 0;}"),
        READ.replace("a[k]", "a[z]"),
        WRITE.replace("stack 0", "stack several"),
        WRITE.replace("changes out", "changes src"),
        WRITE.replace("0..src.len()", "1..src.len()"),
        WRITE.replace("stack 0", "stack 0 stack 1"),
        String::from("fn f(a:usize)->usize;"),
        READ.repeat(2),
    ] {
        assert!(build_with(src, &[&changed]).is_err(), "{changed}");
    }
}
