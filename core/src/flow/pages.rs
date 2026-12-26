use super::emit::{load_constant, lost, steps, Code, Segment};
use super::frame::Frame;
use crate::arm::{Insn, Reg, FRAME, SLOT};
use crate::model::INPUTS;
use crate::parse::{Function, Kernel, Pages, Word};
use Insn::*;

const LINK: Reg = FRAME;
const STATUS: Reg = FRAME + 1;
const VALUE: Reg = FRAME + 2;
const ARGS: Reg = FRAME + 3;

pub(super) fn first(function: &Function) -> Option<&Pages> {
    function.pages.first()
}

pub(super) fn target(
    function: &Function,
    drafted: bool,
    selected: Option<Kernel>,
) -> Result<Option<Kernel>, String> {
    let helpers = &function.helpers;
    if !function.pages.is_empty() {
        return Err("use pages in a helper that returns an error".into());
    }
    let Some(page) = helpers.iter().find_map(first) else {
        return Ok(None);
    };
    if !drafted {
        return Err(format!(
            "line {}: pages has no machine-code proof yet",
            page.line
        ));
    }
    if !function.effects || function.signature.stack.is_none() {
        return Err("pages needs an entry with io and a stack bound".into());
    }
    let mut kernels = helpers
        .iter()
        .filter_map(|f| Some(f.system.as_ref()?.kernel));
    let kernel = selected
        .or_else(|| kernels.next())
        .ok_or("pages needs a target system, build the program with --system")?;
    if kernels.any(|k| k != kernel) {
        return Err("pages needs one target system".into());
    }
    Ok(Some(kernel))
}

fn syscall(out: &mut Vec<Insn>, kernel: Kernel, map: bool, error: Reg) {
    match kernel {
        Kernel::Linux => out.extend([
            Movz(8, if map { 222 } else { 215 }),
            Trap(0),
            Cmni(0, 4095),
            Choose(error, 31, 0, false, true),
        ]),
        Kernel::Macos => out.extend([
            Movz(16, if map { 197 } else { 73 }),
            Trap(128),
            Choose(error, 0, 31, true, false),
        ]),
    }
}

struct Mapping {
    slot: Reg,
    count: Word,
    shift: u8,
    overflow: usize,
    missing: usize,
}

fn offset(out: &[Insn], at: usize) -> u32 {
    4 * (out.len() - at) as u32
}

fn length(out: &mut Vec<Insn>, count: Word) {
    match count {
        Word::Slot(i) => out.push(Recall(1, ARGS + i as Reg)),
        Word::Num(n) => load_constant(out, 1, n),
    }
}

impl Mapping {
    fn acquire(out: &mut Vec<Insn>, kernel: Kernel, page: &Pages, slot: Reg) -> Self {
        length(out, page.count);
        let shift = page.unit.stride.trailing_zeros() as u8;
        load_constant(out, 8, 1 << (63 - shift));
        out.extend([Cmp(1, 8), Movz(7, 12)]);
        let overflow = out.len();
        out.push(Bhs(0));
        if shift != 0 {
            out.push(Along(1, 31, 1, shift));
        }
        out.push(Movz(0, 0));
        let empty = out.len();
        let flags = match kernel {
            Kernel::Linux => 0x22,
            Kernel::Macos => 0x1002,
        };
        out.extend([
            Empty(1, 0),
            Movz(2, 3),
            Movz(3, flags),
            Movn(4, 0),
            Movz(5, 0),
        ]);
        syscall(out, kernel, true, 7);
        let missing = out.len();
        out.push(Filled(7, 0));
        out[empty] = Empty(1, offset(out, empty));
        out.push(Stash(slot, 0));
        Self {
            slot,
            count: page.count,
            shift,
            overflow,
            missing,
        }
    }

    fn release(self, out: &mut Vec<Insn>, kernel: Kernel, value: bool) {
        length(out, self.count);
        let empty = out.len();
        out.push(Empty(1, 0));
        if self.shift != 0 {
            out.push(Along(1, 31, 1, self.shift));
        }
        out.push(Recall(0, self.slot));
        syscall(out, kernel, false, 7);
        let success = out.len();
        out.extend([Empty(7, 0), Recall(6, STATUS)]);
        let prior = out.len();
        out.push(Filled(6, 0));
        out[self.overflow] = Bhs(offset(out, self.overflow));
        out[self.missing] = Filled(7, offset(out, self.missing));
        out.push(Stash(STATUS, 7));
        if value {
            out.push(Stash(VALUE, 31));
        }
        out[empty] = Empty(1, offset(out, empty));
        out[success] = Empty(7, offset(out, success));
        out[prior] = Filled(6, offset(out, prior));
    }
}

impl Frame {
    pub(super) fn wrap(
        self,
        code: &mut Code,
        function: &Function,
        kernel: Kernel,
    ) -> Result<(), String> {
        if !code.flat.is_empty() || function.decreases.is_some() {
            return Err("pages requires an ordinary function body with a fixed stack bound".into());
        }
        let error = function.others.len() as Reg;
        let mut out = steps(code.frame).map(Lower).collect::<Vec<_>>();
        out.push(Stash(LINK, 30));
        let inputs = (0..self.inputs).map(|j| (ARGS + j, self.input(usize::from(j))));
        for (slot, r) in inputs.clone() {
            if r < SLOT {
                out.push(Stash(slot, r));
            } else {
                out.extend([Recall(8, r), Stash(slot, 8)]);
            }
        }
        let mut live = Vec::new();
        for (i, page) in function.pages.iter().enumerate() {
            let slot = self.mapping(i);
            live.push(Mapping::acquire(&mut out, kernel, page, slot));
        }
        for (slot, r) in inputs.take(INPUTS).rev() {
            if r < SLOT {
                out.push(Recall(r, slot));
            } else {
                out.extend([Recall(8, slot), Stash(r, 8)]);
            }
            code.touched.insert(r);
            code.touched.extend(lost(r));
        }
        let call = out.len();
        out.extend([Hole, Stash(STATUS, error)]);
        if error != 0 {
            out.push(Stash(VALUE, 0));
        }
        for mapping in live.into_iter().rev() {
            mapping.release(&mut out, kernel, error != 0);
        }
        if error != 0 {
            out.push(Recall(0, VALUE));
        }
        out.extend([Recall(error, STATUS), Recall(30, LINK)]);
        out.extend(steps(code.frame).rev().map(Raise));
        out.push(Ret);
        out[call] = Raw(Call(offset(&out, call)).encode());
        self.resolve(&mut out, code.frame, true)?;
        let size = out.len() * 4;
        for segment in code.segments.values_mut() {
            segment.offset += size;
        }
        let start = usize::MAX;
        code.placed.insert(0, start);
        code.segments.insert(
            start,
            Segment {
                code: out,
                ..Segment::default()
            },
        );
        code.size += size;
        code.left.clear();
        code.touched.extend(0..9);
        if kernel == Kernel::Macos {
            code.touched.insert(16);
        }
        Ok(())
    }
}
