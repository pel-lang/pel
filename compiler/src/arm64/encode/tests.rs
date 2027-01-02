use super::*;

fn emit(image: &mut Object) -> Emit<'_> {
    Emit {
        name: "test",
        image,
        state: State::default(),
        search: true,
        jumps: vec![],
        frame: Frame {
            homes: (0..8).map(|i| Some(Home::Cpu(i))).collect(),
            live_after_extend: Default::default(),
            saved: vec![],
            deferred: 0,
            outgoing: 0,
            bytes: 0,
        },
    }
}

#[test]
fn only_the_unchanged_register_can_reuse_a_literal_in_the_same_block() {
    const N: u64 = 0x13579bdf01234567;
    let reloads = |change: fn(&mut Emit<'_>)| {
        let mut image = Object::default();
        let mut out = emit(&mut image);
        out.number(1, N);
        change(&mut out);
        let at = out.image.text.len();
        out.number(1, N);
        (out.image.text.len() - at) / 4
    };
    assert_eq!(reloads(|_| {}), 0);
    assert_eq!(reloads(|e| e.maths(3, Alu::Mul, Var(1), Var(2))), 0);
    assert_eq!(reloads(|e| e.memory(Transfer::Store, 8, 1, 3, 0)), 0);
    assert_eq!(reloads(|e| e.memory(Transfer::Load, 4, 2, 3, 0)), 0);
    assert_eq!(reloads(|e| e.memory(Transfer::Load, 1, 1, 3, 0)), 4);
    assert_eq!(reloads(|e| e.memory(Transfer::Signed, 2, 1, 3, 0)), 4);
    assert_eq!(reloads(|e| e.mov(1, 0)), 4);
    assert_eq!(reloads(|e| e.number(1, N ^ (1 << 48))), 4);
    assert_eq!(reloads(|e| e.state.enter(true, 1, false)), 4);
    assert_eq!(reloads(|e| e.state.enter(false, 2, true)), 4);
    assert_eq!(
        reloads(|e| e.conditional(Test(Cc::Eq, Var(2), Num(0)), 2)),
        4
    );
    assert_eq!(reloads(|e| e.maths(1, Alu::Carry, Var(2), Var(3))), 4);
    assert_eq!(
        reloads(|e| {
            e.subtract_flags(1, Test(Cc::Lo, Var(2), Var(3)));
        }),
        4
    );
    assert_eq!(
        reloads(|e| {
            e.step(&Inst::Call("callee".into(), vec![], vec![], 8, None));
        }),
        4
    );
    for (x, y) in [(1, 2), (2, 1)] {
        let mut image = Object::default();
        let mut out = emit(&mut image);
        out.number(1, N);
        out.sequence(&[
            Inst::Set(x, Expr::Load(Offset(Var(3), 0), 4)),
            Inst::Set(y, Expr::Load(Offset(Var(3), 4), 4)),
        ]);
        out.number(1, N);
        assert_eq!(out.image.text.len(), (4 + 1 + 4) * 4);
    }
}

#[test]
fn number_emission_keeps_the_requested_register_and_the_ordinary_path() {
    for search in [false, true] {
        let mut image = Object::default();
        let mut out = emit(&mut image);
        out.search = search;
        for n in [0, u64::MAX, 0x55aa, 0xffffffffffff5a2b] {
            let at = out.image.text.len();
            out.number(12, n);
            out.number(13, n);
            out.number(13, n);
            assert_eq!(out.image.text.len() - at, if search { 8 } else { 12 });
        }
    }
}

fn needs_compare(change: impl FnOnce(&mut Emit<'_>)) -> bool {
    let mut image = Object::default();
    let mut out = emit(&mut image);
    let test = Test(Cc::Lo, Var(0), Var(1));
    out.expr(2, Expr::Flag(test, 75));
    change(&mut out);
    let start = out.image.text.len();
    out.conditional(Test(Cc::Hs, Var(0), Var(1)), 3);
    let words = out.image.text[start..].as_chunks::<4>().0;
    assert_eq!(words.last(), Some(&0x54000002u32.to_le_bytes()));
    match words.len() {
        1 => false,
        2 => {
            assert_eq!(words[0], 0xeb01001fu32.to_le_bytes());
            true
        }
        _ => panic!("unexpected branch sequence"),
    }
}

#[test]
fn allocated_writes_and_new_flags_invalidate_the_previous_comparison() {
    assert!(!needs_compare(|out| out.maths(3, Alu::Sub, Var(0), Var(1))));
    for op in [Alu::And, Alu::Or, Alu::Xor] {
        assert!(!needs_compare(|out| out.maths(3, op, Var(0), Num(32))));
        assert!(needs_compare(|out| out.maths(1, op, Num(32), Var(0))));
    }
    assert!(needs_compare(|out| out.mov(0, 2)));
    assert!(needs_compare(|out| {
        out.frame.homes[5] = Some(Home::Cpu(1));
        out.step(&Inst::Set(5, Expr::Copy(Num(3))));
    }));
    assert!(needs_compare(|out| out.maths(
        3,
        Alu::Carry,
        Var(0),
        Var(1)
    )));
    assert!(needs_compare(|out| {
        out.subtract_flags(0, Test(Cc::Hs, Var(0), Var(1)));
    }));
    assert!(!needs_compare(|out| {
        out.subtract_flags(3, Test(Cc::Hs, Var(0), Var(1)));
    }));
    assert!(needs_compare(|out| out.step(&Inst::Call(
        "callee".into(),
        vec![],
        vec![],
        8,
        None
    ))));
}

#[test]
fn memory_keeps_stores_and_tracks_both_load_destinations() {
    assert!(!needs_compare(|out| {
        let pos = out.image.text.len();
        out.sequence(&[
            Inst::Store(Offset(Var(3), 0), 8, Var(0)),
            Inst::Store(Offset(Var(3), 8), 8, Var(1)),
        ]);
        assert_eq!(out.image.text.len(), pos + 4);
    }));
    for (x, y) in [(0, 4), (4, 1)] {
        assert!(needs_compare(|out| {
            let pos = out.image.text.len();
            out.sequence(&[
                Inst::Set(x, Expr::Load(Offset(Var(3), 0), 4)),
                Inst::Set(y, Expr::Load(Offset(Var(3), 4), 4)),
            ]);
            assert_eq!(out.image.text.len(), pos + 4);
        }));
    }
    assert!(needs_compare(|out| out.access(
        Index(Var(2), Var(3), 0),
        1,
        1,
        Transfer::Load
    )));
    assert!(!needs_compare(|out| out.access(
        Offset(Var(2), 0),
        8,
        4,
        Transfer::Load
    )));
    let mut image = Object::default();
    let mut out = emit(&mut image);
    out.frame.homes[0] = Some(Home::Spill(0));
    for step in 1..=2 {
        out.subtract_flags(ZERO, Test(Cc::Eq, Var(0), Var(1)));
        assert_eq!(out.image.text.len(), step * 8);
    }
}

#[test]
fn only_unambiguous_fallthrough_preserves_state() {
    for (fallthrough, incoming) in [(true, 1), (true, 2), (false, 1), (true, 0)] {
        let needs = needs_compare(|out| out.state.enter(fallthrough, incoming, false));
        assert_eq!(needs, !fallthrough || incoming != 1);
    }
}

#[test]
fn operand_order_and_shift_are_part_of_the_comparison() {
    let mut image = Object::default();
    let mut out = emit(&mut image);
    use Cc::*;
    for cc in [Eq, Ne, Lo, Hs, Hi, Ls] {
        let forward = out.subtract_flags(ZERO, Test(cc, Var(0), Var(1)));
        let reverse = out.subtract_flags(ZERO, Test(cc, Var(1), Var(0)));
        for (a, b) in [(0, u64::MAX), (3, 3), (1 << 63, 1)] {
            assert_eq!(forward.test(a, b), cc.test(a, b));
            assert_eq!(reverse.test(a, b), cc.test(b, a));
        }
    }
    assert_eq!(out.image.text.len(), 4);
    for n in [1, 4096, 4096, 1] {
        out.subtract_flags(ZERO, Test(Lo, Var(0), Num(n)));
    }
    assert_eq!(out.image.text.len(), 16);
    let large = Test(Lo, Var(0), Num(u32::MAX.into()));
    out.conditional(large, 1);
    out.state.enter(true, 1, true);
    let pos = out.image.text.len();
    out.conditional(large, 2);
    assert_eq!(out.image.text.len(), pos + 4);
}

#[test]
fn spill_facts_require_an_unchanged_stack_and_empty_successor() {
    let mut image = Object::default();
    let mut out = emit(&mut image);
    out.frame.homes[0] = Some(Home::Spill(8));
    let compare = |out: &mut Emit<'_>, empty| {
        out.state.enter(true, 1, empty);
        let start = out.image.text.len();
        out.conditional(Test(Cc::Lo, Var(0), Var(1)), 2);
        (out.image.text.len() - start) / 4
    };
    assert_eq!(compare(&mut out, false), 3);
    assert_eq!(compare(&mut out, true), 1);
    assert_eq!(compare(&mut out, false), 3);
    out.spill(3, 8);
    assert_eq!(compare(&mut out, true), 3);
    out.adjust(SP, SP, 16, true);
    assert_eq!(compare(&mut out, true), 3);
}

#[test]
fn logical_masks_cover_each_rotation_and_repeating_element_size() {
    let mut seen = std::collections::BTreeSet::new();
    let mut image = Object::default();
    let mut out = emit(&mut image);
    for (width, prefix) in [(2, 60), (4, 56), (8, 48), (16, 32), (32, 0), (64, 0)] {
        let repeat = u64::MAX / (u64::MAX >> (64 - width));
        for len in 1..width {
            let pattern = ((1u64 << len) - 1) * repeat;
            for turn in 0..width {
                let mask = pattern.rotate_right(turn);
                assert!(seen.insert(mask));
                let fields = u32::from(width == 64) << 22 | turn << 16 | (prefix + len - 1) << 10;
                for (op, base) in [
                    (Alu::And, 0x92000000u32),
                    (Alu::Or, 0xb2000000),
                    (Alu::Xor, 0xd2000000),
                ] {
                    let word = base | fields | 2 << 5 | 3;
                    for (x, y) in [(Var(2), Num(mask)), (Num(mask), Var(2))] {
                        out.image.text.clear();
                        out.maths(3, op, x, y);
                        assert_eq!(out.image.text, word.to_le_bytes());
                    }
                }
            }
        }
    }
    assert_eq!(seen.len(), 5334);
    for n in (0..=u64::from(u16::MAX)).chain([u64::MAX, 0x5555555555555554, 0x1234123412341234]) {
        assert_eq!(
            logical_immediate(1, Alu::Or, Var(2), Num(n)).is_some(),
            seen.contains(&n)
        );
    }
    assert!(logical_immediate(SP, Alu::And, Var(2), Num(1)).is_none());
    assert!(logical_immediate(3, Alu::Sub, Num(1), Var(2)).is_none());
}

#[test]
fn only_direct_stack_indices_can_use_sp() {
    let words = |search, outgoing, base, shift| {
        let mut image = Object::default();
        let mut out = emit(&mut image);
        out.search = search;
        out.frame.outgoing = outgoing;
        let address = Index(base, Var(1), shift);
        out.expr(3, Expr::Pointer(address));
        if shift == 3 {
            out.access(address, 8, 2, Transfer::Load);
            out.access(address, 8, 4, Transfer::Store);
        }
        image
            .text
            .as_chunks::<4>()
            .0
            .iter()
            .map(|w| u32::from_le_bytes(*w))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        words(true, 0, Stack(0), 3),
        [0x8b216fe3, 0xf8617be2, 0xf8217be4]
    );
    for (outgoing, base, shift) in [
        (16, Stack(0), 3),
        (0, Stack(8), 3),
        (0, Stack(0), 5),
        (0, Var(0), 3),
    ] {
        assert_eq!(
            words(true, outgoing, base, shift),
            words(false, outgoing, base, shift)
        );
    }
    assert_eq!(words(false, 0, Stack(0), 3).len(), 6);
}

#[test]
fn local_frame_limit_includes_outgoing_arguments_and_retries_without_search() {
    let emit = |extra| {
        let mut body = Body::new("scratch", true);
        body.local_arrays = true;
        body.space(2048);
        body.space(extra);
        body.call("sink", vec![Num(0); 262], &[]);
        body.end(Exit::Return(vec![Num(0)]));
        let mut image = Object::default();
        function(&mut image, body).map(|()| image.text)
    };
    let plain = emit(0).unwrap();
    assert!(emit(32).unwrap_err().contains("4096"));
    let mut modes = Vec::new();
    let code = super::super::attempt(true, |search| {
        modes.push(search);
        emit(if search { 32 } else { 0 })
    })
    .unwrap();
    assert_eq!(modes, [true, false]);
    assert_eq!(code, plain);
}

#[test]
fn signed_register_operations_and_masked_shift_immediates() {
    for search in [false, true] {
        let mut image = Object::default();
        let mut out = emit(&mut image);
        out.search = search;
        let mut expected = Vec::new();
        for (op, word) in [
            (Alu::Asr, 0x9ac72844u32),
            (Alu::SDiv, 0x9ac70c44),
            (Alu::SHigh, 0x9b477c44),
            (Alu::Lsr, 0x9ac72444),
            (Alu::Div, 0x9ac70844),
            (Alu::High, 0x9bc77c44),
        ] {
            out.maths(4, op, Var(2), Var(7));
            expected.extend(word.to_le_bytes());
        }
        for n in (0..128).chain([1 << 63, u64::MAX]) {
            out.maths(4, Alu::Asr, Var(2), Num(n));
            expected.extend((0x9340fc44u32 + (((n % 64) as u32) << 16)).to_le_bytes());
        }
        assert_eq!(image.text, expected);
    }
}

#[test]
fn signed_load_replaces_only_a_matching_extension() {
    let mut image = Object::default();
    let mut out = emit(&mut image);
    for (addr, width, word) in [
        (Offset(Var(3), 7), 1, 0x39801c62u32),
        (Index(Var(3), Var(4), 1), 2, 0x78a47862),
        (Index(Var(3), Var(4), 0), 2, 0x78a46862),
        (Offset(Var(3), 3), 4, 0xb8803062),
    ] {
        out.image.text.clear();
        out.sequence(&[
            Inst::Set(5, Expr::Load(addr, width)),
            Inst::Set(2, Expr::Extend(Var(5), width)),
        ]);
        assert_eq!(out.image.text, word.to_le_bytes());
    }
    for (search, source, width) in [(true, 5, 1), (true, 6, 2), (false, 5, 2)] {
        out.search = search;
        out.image.text.clear();
        out.sequence(&[
            Inst::Set(5, Expr::Load(Offset(Var(3), 0), 2)),
            Inst::Set(2, Expr::Extend(Var(source), width)),
        ]);
        assert_eq!(out.image.text.len(), 8);
    }
    assert!(needs_compare(|out| out.sequence(&[
        Inst::Set(5, Expr::Load(Offset(Var(3), 0), 2)),
        Inst::Set(1, Expr::Extend(Var(5), 2)),
    ])));
}

#[test]
fn a_successor_can_still_need_the_unsigned_word() {
    let mut body = Body::new("read", true);
    let base = body.argument();
    let index = body.argument();
    let raw = body.value(Expr::Load(Index(base, index, 1), 2));
    let signed = body.value(Expr::Extend(raw, 2));
    let next = body.block();
    body.end(Exit::Jump(next));
    body.at = next;
    for (returns, expected) in [(vec![signed], 0x78a07800), (vec![signed, raw], 0x78607800)] {
        body.end(Exit::Return(returns));
        let mut image = Object::default();
        encode(
            &mut image,
            body.clone(),
            Some(&Default::default()),
            |_, _, _, _, _| {},
        )
        .unwrap();
        assert_eq!(memory_instructions(&image.text), 1);
        assert!(image
            .text
            .as_chunks::<4>()
            .0
            .iter()
            .any(|&word| u32::from_le_bytes(word) & 0xffe0fc00 == expected));
    }
}

#[test]
fn memory_cost_counts_actual_pairs_indexed_accesses_and_spills() {
    let mut image = Object::default();
    let mut output = emit(&mut image);
    output.memory(Transfer::Load, 1, 0, 3, 0);
    output.memory(Transfer::Store, 8, 2, 4, 3);
    output.access(Index(Var(2), Var(3), 2), 4, 1, Transfer::Load);
    output.spill(0, 16);
    output.sequence(&[
        Inst::Store(Offset(Var(0), 0), 8, Var(1)),
        Inst::Store(Offset(Var(0), 8), 8, Var(2)),
    ]);
    output.mov(0, 2);
    output.number(0, 42);
    output.maths(1, Alu::Add, Var(2), Var(3));
    assert_eq!(memory_instructions(&image.text), 5);
}
