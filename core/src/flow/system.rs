use super::emit::{Code, Depth, Segment};
use crate::arm::Insn;
use crate::parse::{Kernel, System, Word};
use std::collections::BTreeMap;

const SPARE: u16 = 9;
const ZERO: u16 = 31;

fn arrange(words: &[Word], out: &mut Vec<Insn>) {
    let slots = words.iter().enumerate().filter_map(|(d, w)| match w {
        Word::Slot(s) if *s != d => Some((d as u16, *s as u16)),
        _ => None,
    });
    let mut open = slots.collect::<Vec<_>>();
    while !open.is_empty() {
        let free = |&(d, _): &(u16, u16)| open.iter().all(|&(_, s)| s != d);
        if let Some(k) = open.iter().position(free) {
            let (d, s) = open.remove(k);
            out.push(Insn::Mov(d, s));
        } else {
            let held = open[0].1;
            out.push(Insn::Mov(SPARE, held));
            for (_, s) in open.iter_mut().filter(|m| m.1 == held) {
                *s = SPARE;
            }
        }
    }
    for (d, word) in words.iter().enumerate() {
        if let Word::Num(n) = *word {
            super::emit::load_constant(out, d as u16, n);
        }
    }
}

pub(super) fn code(system: &System) -> Code {
    let mut code = Vec::new();
    arrange(&system.words, &mut code);
    match system.kernel {
        Kernel::Linux => code.extend([
            Insn::Movz(8, system.number),
            Insn::Trap(0),
            Insn::Cmni(0, 4095),
            Insn::Choose(1, ZERO, 0, false, true),
            Insn::Choose(0, 0, ZERO, false, false),
        ]),
        Kernel::Macos => code.extend([
            Insn::Movz(16, system.number),
            Insn::Trap(128),
            Insn::Choose(1, 0, ZERO, true, false),
            Insn::Choose(0, ZERO, 0, true, false),
        ]),
    }
    code.push(Insn::Ret);
    let written = code.iter().flat_map(|op| op.written());
    Code {
        placed: vec![0],
        size: 4 * code.len(),
        own: 0,
        base: 0,
        linked: false,
        touched: written.filter(|&r| r < 16).chain([0, 1]).collect(),
        kept: Vec::new(),
        left: BTreeMap::new(),
        inputs: None,
        frame: 0,
        cells: 0,
        spots: BTreeMap::new(),
        flat: Vec::new(),
        raw: Vec::new(),
        dead: Default::default(),
        depth: Depth::default(),
        segments: BTreeMap::from([(
            0,
            Segment {
                code,
                ..Segment::default()
            },
        )]),
    }
}
