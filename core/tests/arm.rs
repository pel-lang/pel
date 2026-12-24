use pel_core::{
    arm::{bytes, compile, Insn::*},
    model::Size,
    reference,
};

#[test]
fn ordinary_memory_has_no_observable_transient_write() {
    let src = include_str!("../examples/stage.pel");
    let model = reference(src).unwrap();
    let asm = compile(&model).unwrap();
    assert_eq!(model.stores.len(), 3);
    assert_eq!(
        asm.iter()
            .filter(|i| matches!(i, Store(_, _, _, Size::Byte)))
            .count(),
        2
    );
    assert_eq!(
        asm.iter()
            .filter(|i| matches!(i, Load(_, _, _, Size::Byte)))
            .count(),
        1
    );
    let simple = src
        .replace("snapshot staged = page;", "")
        .replace("assert staged[1] == key;", "");
    assert_eq!(compile(&reference(&simple).unwrap()).unwrap(), asm);
}

#[test]
fn assembled_control() {
    let code = [
        Movz(3, 0),
        Load(4, 0, 3, Size::Byte),
        Store(2, 0, 3, Size::Byte),
        Mov(0, 4),
        Ret,
    ];
    assert_eq!(
        bytes(&code),
        [
            0x03, 0x00, 0x80, 0xd2, 0x04, 0x68, 0x63, 0x38, 0x02, 0x68, 0x23, 0x38, 0xe0, 0x03,
            0x04, 0xaa, 0xc0, 0x03, 0x5f, 0xd6
        ]
    );
}

#[test]
fn branch_layouts() {
    let src = include_str!("../examples/prefix.pel");
    let code = compile(&reference(src).unwrap()).unwrap();
    for (i, inst) in code.iter().enumerate() {
        if let Bhs(k) | Blo(k) | Bne(k) = inst {
            assert!(*k > 0 && *k % 4 == 0 && i + ((*k / 4) as usize) < code.len());
        }
    }
}

#[test]
fn evidence_is_driven_by_the_final_bytes() {
    use pel_core::arm::inspect;
    for source in [
        include_str!("../examples/exchange.pel"),
        include_str!("../examples/stage.pel"),
        include_str!("../examples/prefix.pel"),
        include_str!("../examples/size.pel"),
    ] {
        let selected = compile(&reference(source).unwrap()).unwrap();
        let raw = bytes(&selected);
        assert_eq!(inspect(&raw).unwrap(), selected);
        assert_eq!(bytes(&inspect(&raw).unwrap()), raw);
    }
    for raw in [
        &[0, 0, 0, 0][..],
        &[0, 1],
        &[],
        &0xd2800010u32.to_le_bytes(),
    ] {
        assert!(inspect(raw).is_err());
    }
}

#[test]
fn contracts_and_path_conditions_are_optimizer_inputs() {
    let src = include_str!("../examples/lookup.pel");
    let tight = reference(src).unwrap();
    assert_eq!(compile(&tight).unwrap(), [Load(0, 0, 2, Size::Byte), Ret]);
    assert!(tight.contract().unwrap().reference.contains("if "));
    let weak = src.replace("requires index < data.len()", "").replace(
        "ensures result == data[index]",
        "ensures index < data.len() ==> result == data[index]",
    );
    let full = reference(&weak).unwrap();
    assert_eq!(full.evaluate(&mut [], &[5]).unwrap(), 0);
    assert!(compile(&full)
        .unwrap()
        .iter()
        .any(|op| matches!(op, Cmp(..))));
    let nested = weak.replace(
        "return data[index];",
        "if data.len() <= index { return 1; } return data[index];",
    );
    assert_eq!(
        compile(&reference(&nested).unwrap()).unwrap(),
        compile(&full).unwrap()
    );
}

#[test]
fn loops_use_one_back_edge_and_round_trip() {
    use pel_core::arm::inspect;
    let src = "fn first(data:&[u8], limit:usize)->usize {
        for i in 0..data.len() {
            if i < limit {continue;}
            if data[i] == 4 {return i;}
        }
        return data.len();
    }";
    for s in [
        src,
        include_str!("../examples/find_from.pel"),
        include_str!("../examples/line_end.pel"),
    ] {
        let code = compile(&reference(s).unwrap()).unwrap();
        assert_eq!(code.iter().filter(|i| matches!(i, Repeat(_))).count(), 1);
        assert_eq!(inspect(&bytes(&code)).unwrap(), code);
    }
}

#[test]
fn jump_to_a_room() {
    let code = [
        Base(11, 12),
        Hop(11, 11, 10, 7),
        Leap(11),
        Hole,
        Leap(30),
        Hop(0, 1, 2, 2),
    ];
    let words = [
        0x1000006bu32,
        0x8b0a1d6b,
        0xd61f0160,
        0,
        0xd61f03c0,
        0x8b020820,
    ];
    assert_eq!(bytes(&code), words.map(u32::to_le_bytes).concat());
}
