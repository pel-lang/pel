use pel_core::arm::{bytes, Insn::*};
use pel_core::flow::adopt;
use pel_core::model::Size::Byte;
use pel_core::{route, Goal, Route};

#[test]
fn a_counted_loop_can_have_separate_entries_and_a_shared_return() {
    let source = "fn transfer(a: &[u8], b: &mut [u8]) -> usize
        requires a.len() <= b.len()
        changes b[0..a.len()]
        ensures result == a.len(), forall j in 0..a.len(): b[j] == a[j]
    {
        for i in 0..a.len()
            invariant forall j in 0..i: b[j] == a[j],
                forall j in i..b.len(): b[j] == old(b[j])
        {
            b[i] = a[i];
        }
        return a.len();
    }";
    let test_bits = Plain(0xf27d083f);
    let back_if_empty = Plain(0xb4ffffc1);
    let body = |limit| {
        [
            Movz(8, 0),
            Load(9, 0, 8, Byte),
            Store(9, 2, 8, Byte),
            Addi(8, 8, 1),
            limit,
            RepeatNe(16),
        ]
    };
    let mut code = vec![Cmpi(1, 13), Beq(44), Empty(1, 64), test_bits, Beq(64)];
    code.extend(body(Cmp(1, 8)));
    code.push(Jump(28));
    code.extend(body(Cmpi(8, 13)));
    code.extend([Mov(0, 1), Ret, back_if_empty]);
    code.extend(body(Cmp(1, 8)));
    code.push(Back(36));
    let image = bytes(&code);
    adopt::give(image.clone());
    let proof = adopt::SHAPES.into_iter().find_map(|shape| {
        adopt::turn(shape);
        match route(source, Goal::Proof) {
            Ok(Route::Graph(unit)) if unit.whole() => Some(unit),
            _ => None,
        }
    });
    let proof = proof.expect("a proposal for all three entries");
    assert_eq!(proof.image, image);
    let back = 0_u64.wrapping_sub(8).to_string();
    assert!(proof
        .candidate
        .lines()
        .any(|s| s.contains("apply empty_test") && s.contains(&back)));
}
