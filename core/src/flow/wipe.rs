use crate::arm::{Insn, Lanes, Reg, FRAME, SLOT};
use crate::model::{Signature, REGISTERS};

const TURN: u64 = 32;
const LINK: Reg = 30;
pub(super) const RETURN: usize = 12;
const ROOM: u16 = 16;
const PAIR: u32 = 0xad00_0060;
const AGAIN: u32 = 0xb5ff_ffa2;

pub(super) fn check(signature: &Signature, program: bool) -> Result<(), String> {
    if !signature.cleared {
        return Ok(());
    }
    if program {
        return Err("a function with io cannot be cleared: a program does not return, and threads have their own stacks".into());
    }
    if signature.slots() > REGISTERS {
        return Err("a cleared function takes at most eight argument words".into());
    }
    match signature.stack {
        Some(n) if n % TURN == 0 => Ok(()),
        _ => Err("the stack bound of a cleared function is a multiple of 32 bytes".into()),
    }
}

pub(super) fn room(signature: &Signature) -> u64 {
    match signature.cleared {
        true => u64::from(ROOM),
        false => 0,
    }
}

pub(super) fn entry(signature: &Signature, answers: usize) -> Vec<Insn> {
    let Some(bound) = signature.stack.filter(|_| signature.cleared) else {
        return Vec::new();
    };
    let mut out = vec![
        Insn::Lower(ROOM),
        Insn::Stash(FRAME, LINK),
        Insn::Call(0),
        Insn::Recall(LINK, FRAME),
        Insn::Raise(ROOM),
    ];
    let lanes = (0..8).chain(16..32).map(|k| SLOT + k);
    out.extend(lanes.map(|v| Insn::Lanes(Lanes::Differ(v, v, v))));
    let words = (1..2).filter(|_| answers == 1).chain(4..16);
    out.extend(words.map(|x| Insn::Movz(x, 0)));
    out.extend([
        Insn::Movz(2, (bound / TURN) as u16),
        Insn::Near(3, 0),
        Insn::Subi(3, 3, TURN as u16),
        Insn::Raw(PAIR),
        Insn::Subi(2, 2, 1),
        Insn::Raw(AGAIN),
        Insn::Movz(3, 0),
        Insn::Cmp(2, 2),
        Insn::Ret,
    ]);
    out[2] = Insn::Call(4 * out.len() as u32 - 8);
    out
}
