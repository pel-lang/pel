use pel_compiler::ir::Op;
use pel_compiler::{build_with, llvm, proposal};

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
    let opts = llvm::Options {
        ranges: true,
        assume_inputs: true,
        ..Default::default()
    };
    let ir = llvm::emit(&m, &opts).unwrap();
    assert!(ir.contains("declare i64 @common(ptr, i64, ptr, i64)"));
    assert!(ir.contains("call i64 @common("));
    let reversed = READ.replace("a[k]==b[k]", "a[k]!=b[k]");
    let other = build_with(source, &[&reversed]).unwrap();
    assert_eq!(llvm::emit(&other, &opts).unwrap(), ir);
    assert!(build_with(source, &[]).is_err());
    assert_ne!(m.obligations(), other.obligations());
    assert!(m.obligations().contains(READ));
}

#[test]
fn imports_respect_access_and_check_inputs_at_the_wrapper() {
    let ok = "pub fn transfer(a:&[u8], b:&mut [u8])->usize {return copy(a,b);}";
    let m = build_with(ok, &[WRITE]).unwrap();
    let ir = llvm::emit(
        &m,
        &llvm::Options {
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
    assert!(ir.contains(" nobuiltin"));
    assert_eq!(ir.matches("call void @pel.guard(").count(), 1);
    assert_eq!(ir.matches("call void @llvm.assume(").count(), 0);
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
