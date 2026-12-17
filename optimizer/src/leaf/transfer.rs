use super::{bit, mask, squeeze, Flow, Ins};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Offset {
    index: Option<u128>,
    shift: u128,
    delta: u128,
}

impl Offset {
    fn advance(self, bytes: u128) -> Option<Self> {
        Some(Self {
            delta: self.delta.checked_add(bytes)?,
            ..self
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Address {
    base: u128,
    offset: Offset,
}

impl Address {
    fn follows(self, first: Self, count: u128) -> bool {
        self.base == first.base && first.offset.advance(count) == Some(self.offset)
    }

    fn inputs(self) -> u32 {
        bit(self.base) | self.offset.index.map_or(0, bit)
    }
}

struct Pair {
    src: Address,
    dst: Address,
    count: u128,
}

fn emit(code: &mut Vec<Ins>, op: &str, a: Vec<u128>) {
    code.push(Ins {
        op: op.into(),
        a,
        to: None,
        fixed: false,
        mark: false,
    });
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Operand {
    Reg(u128),
    Scale(u128),
    Disp(u128),
}

impl Operand {
    fn access(self, code: &mut Vec<Ins>, load: bool, t: u128, base: u128, size: u128) {
        let (op, index) = match (self, load) {
            (Self::Reg(x), true) => ("Packed", x),
            (Self::Reg(x), false) => ("Store", x),
            (Self::Scale(x), true) => ("ScaledLoad", x),
            (Self::Scale(x), false) => ("ScaledStore", x),
            (Self::Disp(x), true) => ("OffsetLoad", x),
            (Self::Disp(x), false) => ("OffsetStore", x),
        };
        emit(code, op, vec![t, base, index, size]);
    }
}

impl Pair {
    fn lower(&self, dead: u32) -> Option<Vec<Ins>> {
        if !matches!(self.count, 2 | 4 | 8) {
            return None;
        }
        let size = u128::from(self.count.trailing_zeros());
        let mut free = dead & !self.src.inputs() & !self.dst.inputs();
        let mut take = || {
            let reg = u128::from(free.trailing_zeros());
            free &= !bit(reg);
            (reg < 16).then_some(reg)
        };
        let mut out = vec![];
        let mut materialize = |at: Offset| match (at.index, at.shift, at.delta) {
            (Some(r), 0, 0) => Some(Operand::Reg(r)),
            (Some(r), shift, 0) if shift == size => Some(Operand::Scale(r)),
            (Some(r), 0, k) if k < 4096 => {
                let temp = take()?;
                emit(&mut out, "Addi", vec![temp, r, k]);
                Some(Operand::Reg(temp))
            }
            (None, 0, k) if k % self.count == 0 && k / self.count < 4096 => Some(Operand::Disp(k)),
            (None, 0, k) if k < 65536 => {
                let temp = take()?;
                emit(&mut out, "Movz", vec![temp, k]);
                Some(Operand::Reg(temp))
            }
            _ => None,
        };
        let from = materialize(self.src.offset)?;
        let to = if self.dst.offset == self.src.offset {
            from
        } else {
            materialize(self.dst.offset)?
        };
        let value = match from {
            Operand::Reg(r)
                if from != to && bit(r) & (self.src.inputs() | self.dst.inputs()) == 0 =>
            {
                r
            }
            _ => take()?,
        };
        from.access(&mut out, true, value, self.src.base, size);
        to.access(&mut out, false, value, self.dst.base, size);
        Some(out)
    }
}

struct Window {
    regs: [Option<Offset>; 16],
    written: u32,
    pending: Option<(u128, Address)>,
    pair: Option<Pair>,
}

impl Window {
    fn new() -> Self {
        Self {
            regs: std::array::from_fn(|i| {
                Some(Offset {
                    index: Some(i as u128),
                    shift: 0,
                    delta: 0,
                })
            }),
            written: 0,
            pending: None,
            pair: None,
        }
    }

    fn step(&mut self, ins: &Ins, shared: u32, writable: u32) -> Option<()> {
        if ins.mark || ins.fixed || ins.to.is_some() {
            return None;
        }
        let a = &ins.a;
        let address = |allowed: u32| {
            let base = a[1];
            if bit(base) & allowed & !self.written == 0 {
                return None;
            }
            Some(Address {
                base,
                offset: *self.regs.get(a[2] as usize)?.as_ref()?,
            })
        };
        if ins.op == "Strb" {
            let (reg, src) = self.pending.take()?;
            if a[0] != reg {
                return None;
            }
            let dst = address(writable)?;
            match &mut self.pair {
                None => self.pair = Some(Pair { src, dst, count: 1 }),
                Some(group) => {
                    if !src.follows(group.src, group.count) || !dst.follows(group.dst, group.count)
                    {
                        return None;
                    }
                    group.count += 1;
                }
            }
            return Some(());
        }
        let target = *a.first()?;
        if self.pending.is_some_and(|(reg, _)| reg == target) || target >= 16 {
            return None;
        }
        let read = |i: usize| self.regs.get(a[i] as usize).copied().flatten();
        let value = match ins.op.as_str() {
            "Mov" => Some(read(1)?),
            "Movz" if a[1] < 65536 => Some(Offset {
                index: None,
                shift: 0,
                delta: a[1],
            }),
            "Lsli" if (1..=3).contains(&a[2]) => {
                let input = read(1)?;
                if input.index.is_none() || input.shift != 0 || input.delta != 0 {
                    return None;
                }
                Some(Offset {
                    shift: a[2],
                    ..input
                })
            }
            "Addi" if a[2] < 4096 => Some(read(1)?.advance(a[2])?),
            "Ldrb" if self.pending.is_none() => {
                self.pending = Some((target, address(shared)?));
                None
            }
            _ => return None,
        };
        self.regs[target as usize] = value;
        self.written |= bit(target);
        Some(())
    }
}

pub(crate) fn lower(code: &mut Vec<Ins>, shared: u16, writable: u16, keep: u16) -> bool {
    if shared == 0
        || writable == 0
        || shared & writable != 0
        || code.iter().filter(|ins| ins.op == "Strb").nth(1).is_none()
        || code
            .iter()
            .enumerate()
            .any(|(i, ins)| ins.to.is_some_and(|target| target <= i))
    {
        return false;
    }
    let flow = Flow::new(code, keep);
    let mut gone = vec![false; code.len()];
    let mut inputs = u32::from(shared | writable);
    let mut i = 0;
    while i < code.len() {
        let mut window = Window::new();
        let mut best = None;
        for j in i..code.len().min(i + 64) {
            if j != i && flow.lead[j]
                || window
                    .step(
                        &code[j],
                        inputs & u32::from(shared),
                        inputs & u32::from(writable),
                    )
                    .is_none()
            {
                break;
            }
            if code[j].op != "Strb" || window.written & flow.out[j] != 0 {
                continue;
            }
            if let Some(seq) = window.pair.as_ref().and_then(|p| p.lower(window.written)) {
                if seq.len() < j + 1 - i {
                    best = Some((j, seq));
                }
            }
        }
        let last = best.as_ref().map_or(i, |(end, _)| *end);
        for op in &code[i..=last] {
            inputs &= !mask(&op.defs());
        }
        if let Some((end, seq)) = best {
            gone[i + seq.len()..=end].fill(true);
            for (k, op) in seq.into_iter().enumerate() {
                code[i + k] = op;
            }
        }
        i = last + 1;
    }
    squeeze(code, &gone)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bytes(count: u128, src: Option<u128>, dst: Option<u128>) -> Vec<Ins> {
        let mut code = vec![];
        let offset = |out: &mut Vec<_>, var, index, i| match index {
            Some(r) => emit(out, "Addi", vec![var, r, i]),
            None => emit(out, "Movz", vec![var, i]),
        };
        for i in 0..count {
            offset(&mut code, 10, src, 3 + i);
            emit(&mut code, "Ldrb", vec![11, 0, 10]);
            offset(&mut code, 12, dst, 1 + i);
            emit(&mut code, "Strb", vec![11, 3, 12]);
        }
        emit(&mut code, "Movz", vec![0, count]);
        emit(&mut code, "Ret", vec![]);
        code
    }

    fn execute(code: &[Ins], seed: u64) -> ([u8; 96], u64) {
        let mut regs = [0u64; 32];
        let mut data = std::array::from_fn(|i| {
            (seed ^ (i as u64).wrapping_mul(0x9e3779b97f4a7c15)).rotate_right(i as u32) as u8
        });
        regs[2] = seed % 13;
        regs[3] = 48;
        regs[5] = (seed / 13) % 11;
        for ins in code {
            let a = &ins.a;
            let arg = |i: usize| regs[a[i] as usize];
            let at = || {
                let offset = match ins.op.as_str() {
                    "ScaledLoad" | "ScaledStore" => arg(2) << a[3],
                    "OffsetLoad" | "OffsetStore" => a[2] as u64,
                    _ => arg(2),
                };
                (arg(1) + offset) as usize
            };
            let size = || a.get(3).map_or(1, |s| 1usize << s);
            let value = match ins.op.as_str() {
                "Ret" => return (data, regs[0]),
                "Movz" => a[1] as u64,
                "Mov" => arg(1),
                "Addi" => arg(1).wrapping_add(a[2] as u64),
                "Lsli" => arg(1) << a[2],
                "Packed" | "ScaledLoad" | "OffsetLoad" | "Ldrb" => {
                    let mut word = [0; 8];
                    word[..size()].copy_from_slice(&data[at()..at() + size()]);
                    u64::from_le_bytes(word)
                }
                "Store" | "OffsetStore" | "ScaledStore" | "Strb" => {
                    data[at()..at() + size()].copy_from_slice(&arg(0).to_le_bytes()[..size()]);
                    continue;
                }
                _ => unreachable!(),
            };
            regs[a[0] as usize] = value;
        }
        unreachable!()
    }

    #[test]
    fn unaligned_independent_offsets_preserve_all_bytes() {
        for n in 1..=28 {
            for src in [None, Some(2)] {
                for dst in [None, Some(2), Some(5)] {
                    let code = bytes(n, src, dst);
                    let mut opt = code.clone();
                    assert_eq!(lower(&mut opt, 1, 8, 0), n > 1);
                    if n > 1 {
                        assert!(opt.len() < code.len());
                        assert!(opt.iter().any(|ins| ins.op == "Store" && !ins.pure()));
                        assert_eq!(
                            opt.iter().filter(|i| i.op == "Packed").count(),
                            opt.iter().filter(|i| i.op == "Store").count()
                        );
                    }
                    for i in 0..143u64 {
                        let seed = i.wrapping_mul(0x5851f42d4c957f2d);
                        assert_eq!(execute(&opt, seed), execute(&code, seed));
                    }
                }
            }
        }
    }

    #[test]
    fn scaled_and_immediate_addresses_keep_byte_semantics() {
        for shift in 1..=3 {
            let width = 1 << shift;
            for src in [false, true] {
                for dst in [false, true] {
                    let mut code = vec![];
                    if src {
                        emit(&mut code, "Lsli", vec![6, 2, shift]);
                    }
                    if dst {
                        emit(&mut code, "Lsli", vec![7, 5, shift]);
                    }
                    let mut body = bytes(width, src.then_some(6), dst.then_some(7));
                    for (i, block) in body.chunks_exact_mut(4).enumerate() {
                        *block[0].a.last_mut().unwrap() = i as u128 + if src { 0 } else { width };
                        *block[2].a.last_mut().unwrap() =
                            i as u128 + if dst { 0 } else { 2 * width };
                    }
                    code.extend(body);
                    let mut folded = code.clone();
                    assert!(lower(&mut folded, 1, 8, 0));
                    assert_eq!(folded.len(), 4);
                    assert_eq!(folded[0].op, if src { "ScaledLoad" } else { "OffsetLoad" });
                    assert_eq!(
                        folded[1].op,
                        if dst { "ScaledStore" } else { "OffsetStore" }
                    );
                    assert!(!folded[1].pure());
                    assert_eq!(folded[0].uses(), if src { vec![0, 2] } else { vec![0] });
                    assert_eq!(folded[1].uses().len(), if dst { 3 } else { 2 });
                    let asm = crate::render(&folded, true);
                    let decoded = crate::read(&asm).unwrap();
                    assert_eq!(crate::render(&decoded, true), asm);
                    for seed in 0..4096u64 {
                        let input = seed.wrapping_mul(0x9e3779b97f4a7c15);
                        if input % 13 < 5 && (input / 13) % 11 < 5 {
                            assert_eq!(execute(&code, input), execute(&decoded, input));
                        }
                    }
                }
            }
            let last = format!("Ext (Ldst {shift} 1 0 3 0 {})", 4095 * width);
            assert!(crate::read(&[last]).is_some());
            for k in [1, 4096 * width] {
                assert!(crate::read(&[format!("Ext (Ldst {shift} 1 0 3 0 {k})")]).is_none());
            }
        }
        for bad in [
            "Ext (Ldst 2 1 0 31 0 0)",
            "Ext (Ldst 1 1 0 3 1 0)",
            "Ext (Ldsr 1 1 0 2 31 3 1)",
            "Ext (Ldsr 2 1 0 3 2 2 1)",
            "Ext (Ldsr 2 2 0 3 2 3 1)",
        ] {
            assert!(crate::read(&[bad.into()]).is_none(), "{bad}");
        }
    }

    #[test]
    fn refuses_unknown_ownership_live_values_and_block_boundaries() {
        for (ro, rw) in [(0, 8), (1, 0), (9, 8), (8, 1), (2, 8), (1, 4)] {
            let mut code = bytes(2, Some(2), Some(5));
            assert!(!lower(&mut code, ro, rw, 0));
        }
        let reject = |change: fn(&mut Vec<Ins>)| {
            let mut code = bytes(2, Some(2), Some(5));
            change(&mut code);
            assert!(!lower(&mut code, 1, 8, 0));
        };
        reject(|c| c[1].a[1] = 2);
        reject(|c| c[6].a[2] += 1);
        reject(|c| c[4].a[2] -= 1);
        reject(|c| c[3].a[0] = 12);
        reject(|c| c[5].a[1] = 1);
        reject(|c| c[4].mark = true);
        reject(|c| c[5].fixed = true);
        reject(|c| c[8].to = Some(0));
        reject(|c| {
            emit(c, "Bne", vec![]);
            let mut jump = c.pop().unwrap();
            jump.to = Some(5);
            c.insert(0, jump);
        });
        reject(|c| {
            c[8].op = "Mov".into();
            c[8].a[1] = 11;
        });
        reject(|c| {
            emit(c, "Movz", vec![3, 0]);
            let clobber = c.pop().unwrap();
            c.insert(0, clobber);
        });
        reject(|c| {
            emit(c, "Movz", vec![11, 7]);
            let clobber = c.pop().unwrap();
            c.insert(2, clobber);
        });
        assert!(Offset {
            index: None,
            shift: 0,
            delta: u128::MAX
        }
        .advance(1)
        .is_none());
    }
}
