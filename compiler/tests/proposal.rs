use pel_compiler::{build, llvm, proposal};

const POLICY: &str = "
fn remap(i: &[u64], j: usize, out: &mut [u64]) -> usize
    requires j <= i.len(), j <= out.len()
    changes out[0..j]
    ensures forall k in 0..j: (i[j - (k + 1)] & 255) == out[k],
        j == result;";

const BODY: &str = "
pub fn remap(i: &[u64], j: usize, out: &mut [u64]) -> usize
    requires j <= i.len(), j <= out.len()
    ensures forall x in j..out.len(): old(out[x]) == out[x],
        result == j,
        forall u in 0..j: out[u] == (i[j - (u + 1)] & 255)
{
    return 0;
}";

fn propose(source: &str) -> Result<String, String> {
    let m = build(source)?;
    proposal::synthesize(&m.graphs[0])
}

#[test]
fn graph_and_declaration_choose_the_same_proposal_without_trusting_the_body() {
    let chosen = proposal::from_policy(POLICY).unwrap();
    assert_eq!(propose(BODY).unwrap(), chosen);
    assert!(chosen.contains("out[i_] = i[j - (i_ + 1)] & 255;"));
    assert!(chosen.contains("out[j_] == i[j - (j_ + 1)] & 255"));
    assert!(!chosen.contains("return 0;"));
    let changed = BODY.replace("return 0;", "out[1]=7;return 1;");
    assert_eq!(propose(&changed).unwrap(), chosen);
    let options = llvm::Options {
        ranges: true,
        assume_inputs: true,
        ..Default::default()
    };
    let direct = llvm::emit(&build(BODY).unwrap(), &options).unwrap();
    let other = llvm::emit(&build(&changed).unwrap(), &options).unwrap();
    assert_ne!(direct, other);
    let wrong = BODY.replace("& 255", "& 256");
    assert_eq!(
        llvm::emit(&build(&wrong).unwrap(), &options).unwrap(),
        direct
    );
    assert_ne!(propose(&wrong).unwrap(), chosen);
}

#[test]
fn frame_must_cover_the_same_output_and_extent() {
    for (from, to) in [
        ("changes out[0..j]", ""),
        ("changes out[0..j]", "changes i[0..j]"),
        ("[0..j]", "[1..j]"),
        ("[0..j]", "[0..j+1]"),
        ("[0..j]", "[0..out.len()]"),
        ("[0..j]", "[..j]"),
        ("[0..j]", "[0..result]"),
        ("out[k]", "out[j]"),
        ("out[k]", "out[k+1]"),
        ("j == result", "j >= result"),
        ("j == result", "j == result, result > 0"),
        ("j == result", "old(j) == result"),
        ("j == result", "out[0] == result"),
        ("i[j - (k + 1)]", "out[k]"),
        ("i[j - (k + 1)]", "old(out[k])"),
        ("i[j - (k + 1)]", "result"),
        ("&[u64]", "&mut [u64]"),
        ("-> usize", "-> usize with io"),
        ("-> usize", "-> u32"),
        ("j: usize", "j: usize, j: usize"),
        ("fn remap", "pub fn remap"),
        ("fn remap", "fn remap[T]"),
        (";", "{return j;}"),
    ] {
        let changed = POLICY.replace(from, to);
        assert_ne!(changed, POLICY);
        assert!(proposal::from_policy(&changed).is_err(), "{changed}");
    }
    assert!(proposal::from_policy(&POLICY.repeat(2)).is_err());
    for (from, to) in [
        ("j..out.len()", "j+1..out.len()"),
        ("j..out.len()", "j..i.len()"),
        ("old(out[x])", "old(out[0])"),
        ("old(out[x])", "i[x]"),
        ("forall x in j..out.len(): old(out[x]) == out[x],", ""),
        ("i[j - (u + 1)]", "out[u]"),
        ("result == j", "result == j, result == 1"),
        ("pub fn remap", "fn remap"),
    ] {
        let changed = BODY.replace(from, to);
        assert_ne!(changed, BODY);
        assert!(propose(&changed).is_err(), "{changed}");
    }
}

#[test]
fn address_strategies_apply_only_to_derived_checks() {
    use llvm::Address::*;
    let graph = build(include_str!("../programs/reverse_positions.pel")).unwrap();
    for (address, n) in [
        (Native, 0),
        (Index, 2),
        (LoadIndex, 1),
        (Offset, 2),
        (LoadOffset, 1),
    ] {
        let options = llvm::Options {
            address,
            ranges: true,
            ..Default::default()
        };
        let text = llvm::emit(&graph, &options).unwrap();
        assert_eq!(text.matches("asm \"\"").count(), n);
        let checked = llvm::emit(
            &graph,
            &llvm::Options {
                address,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(checked.matches("asm \"\"").count(), 0);
        assert!(text.contains("call void @pel.guard("));
    }
}
