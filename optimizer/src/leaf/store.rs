use super::{bit, squeeze, Flow, Ins};

#[derive(Clone, Copy)]
enum Value {
    Input(u128, u128),
    Number(u128),
    Bits(u128, u128, u128),
}

impl Value {
    fn add(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Number(x), Self::Number(y)) => Some(Self::Number(x.checked_add(y)?)),
            (Self::Input(r, x), Self::Number(y)) | (Self::Number(y), Self::Input(r, x)) => {
                Some(Self::Input(r, x.checked_add(y)?))
            }
            _ => None,
        }
    }

    fn bits(self) -> Option<(u128, u128, u128)> {
        match self {
            Self::Input(r, 0) => Some((r, 0, 64)),
            Self::Bits(r, start, end) => Some((r, start, end)),
            _ => None,
        }
    }

    fn shift(self, distance: u128) -> Option<Self> {
        let (r, start, end) = self.bits()?;
        let from = start.checked_add(distance)?;
        (from < end).then_some(Self::Bits(r, from, end))
    }

    fn low(self, n: u128) -> Option<Self> {
        let (r, start, end) = self.bits()?;
        (n < 64).then_some(Self::Bits(r, start, end.min(start + n)))
    }
}

#[derive(Clone, Copy)]
struct Group {
    base: u128,
    index: Option<u128>,
    offset: u128,
    source: u128,
    first: u128,
    bytes: u128,
}

impl Group {
    fn append(&mut self, next: Self) -> Option<()> {
        if self.base != next.base
            || self.index != next.index
            || self.source != next.source
            || self.offset.checked_add(self.bytes)? != next.offset
            || self.bytes >= 8
        {
            return None;
        }
        let expected = if self.first == 0 {
            self.bytes * 8
        } else {
            self.first.checked_sub(self.bytes * 8)?
        };
        if next.first != expected {
            return None;
        }
        self.bytes += 1;
        Some(())
    }

    fn lower(&self, dead: u32) -> Option<Vec<Ins>> {
        if !matches!(self.bytes, 2 | 4 | 8)
            || self.first != 0 && self.first != 8 * (self.bytes - 1)
        {
            return None;
        }
        let sz = self.bytes.trailing_zeros() as u128;
        let mut code = vec![];
        let mut emit = |op: &str, a| {
            code.push(Ins {
                op: op.into(),
                a,
                to: None,
                fixed: false,
                mark: false,
            });
        };
        let mut free = dead & !bit(self.base) & !bit(self.source) & !self.index.map_or(0, bit);
        let mut take = || {
            let reg = free.trailing_zeros() as u128;
            free &= !bit(reg);
            (reg < 16).then_some(reg)
        };
        let idx = match (self.index, self.offset) {
            (Some(n), 0) => n,
            (Some(n), k) if k < 4096 => {
                let d = take()?;
                emit("Addi", vec![d, n, k]);
                d
            }
            (None, k) if k < 65536 => {
                let d = take()?;
                emit("Movz", vec![d, k]);
                d
            }
            _ => return None,
        };
        let value = if self.first == 0 {
            self.source
        } else {
            let d = take()?;
            emit("Rev", vec![d, self.source, sz]);
            d
        };
        emit("Store", vec![value, self.base, idx, sz]);
        Some(code)
    }
}

struct Window {
    regs: [Value; 16],
    written: u32,
    group: Option<Group>,
}

impl Window {
    fn new() -> Self {
        Self {
            regs: std::array::from_fn(|i| Value::Input(i as u128, 0)),
            written: 0,
            group: None,
        }
    }

    fn step(&mut self, ins: &Ins, writable: u16) -> Option<()> {
        let a = &ins.a;
        let r = |i: usize| self.regs[a[i] as usize];
        let result = match ins.op.as_str() {
            "Mov" => r(1),
            "Movz" if a[1] < 65536 => Value::Number(a[1]),
            "Add" => r(1).add(r(2))?,
            "Addi" if a[2] < 4096 => r(1).add(Value::Number(a[2]))?,
            "Low" => r(1).low(a[2])?,
            "Lsr8" => r(1).shift(8)?,
            "Lsri" => r(1).shift(a[2])?,
            "Strb" => {
                let Value::Input(base, 0) = r(1) else {
                    return None;
                };
                let (source, first, end) = r(0).bits()?;
                if bit(base) & u32::from(writable) == 0 || first % 8 != 0 || first + 8 > end {
                    return None;
                }
                let (index, offset) = match r(2) {
                    Value::Input(n, k) => (Some(n), k),
                    Value::Number(k) => (None, k),
                    _ => return None,
                };
                let entry = Group {
                    base,
                    index,
                    offset,
                    source,
                    first,
                    bytes: 1,
                };
                if let Some(group) = &mut self.group {
                    group.append(entry)?;
                } else {
                    self.group = Some(entry);
                }
                return Some(());
            }
            _ => return None,
        };
        self.regs[a[0] as usize] = result;
        self.written |= bit(a[0]);
        Some(())
    }
}

pub(super) fn lower(code: &mut Vec<Ins>, writable: u16, keep: u16) -> bool {
    if writable == 0 || code.iter().filter(|ins| ins.op == "Strb").nth(1).is_none() {
        return false;
    }
    let flow = Flow::new(code, keep);
    let mut gone = vec![false; code.len()];
    let mut i = 0;
    while i < code.len() {
        let mut window = Window::new();
        let mut best = None;
        for j in i..code.len().min(i + 64) {
            let ins = &code[j];
            if j != i && flow.lead[j] || window.step(ins, writable).is_none() {
                break;
            }
            if ins.op != "Strb" || window.written & flow.out[j] != 0 {
                continue;
            }
            if let Some(seq) = window.group.and_then(|g| g.lower(window.written)) {
                if seq.len() < j + 1 - i {
                    best = Some((j, seq));
                }
            }
        }
        if let Some((end, seq)) = best {
            gone[i + seq.len()..=end].fill(true);
            for (k, op) in seq.into_iter().enumerate() {
                code[i + k] = op;
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    squeeze(code, &gone)
}
