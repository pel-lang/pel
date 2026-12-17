use super::{bit, squeeze, Flow, Ins};
use crate::access::{Addresses, ReadSpan};

#[derive(Clone, Copy)]
enum Value {
    Unknown,
    Index(u128, u64),
    Number(u64),
    Bytes([u64; 8]),
}

impl Value {
    fn add(self, rhs: Self) -> Option<Self> {
        Some(match (self, rhs) {
            (Self::Number(a), Self::Number(b)) => Self::Number(a.checked_add(b)?),
            (Self::Index(r, a), Self::Number(b)) | (Self::Number(b), Self::Index(r, a)) => {
                Self::Index(r, a.checked_add(b)?)
            }
            (Self::Bytes(mut a), Self::Bytes(b)) => {
                for (x, y) in a.iter_mut().zip(b) {
                    if *x != 0 && y != 0 {
                        return None;
                    }
                    *x |= y;
                }
                Self::Bytes(a)
            }
            _ => return None,
        })
    }

    fn multiply(self, rhs: Self) -> Option<Self> {
        Some(match (self, rhs) {
            (Self::Number(a), Self::Number(b)) => Self::Number(a.checked_mul(b)?),
            (Self::Bytes(mut a), Self::Number(b)) | (Self::Number(b), Self::Bytes(mut a))
                if b != 0 =>
            {
                for x in &mut a {
                    *x = x.checked_mul(b)?;
                }
                Self::Bytes(a)
            }
            _ => return None,
        })
    }
}

struct Window {
    regs: [Value; 16],
    written: u32,
    base: u128,
    index: Option<u128>,
    offsets: [u64; 8],
    count: usize,
}

impl Window {
    fn new() -> Self {
        Self {
            regs: std::array::from_fn(|i| Value::Index(i as u128, 0)),
            written: 0,
            base: 0,
            index: None,
            offsets: [0; 8],
            count: 0,
        }
    }

    fn read(&mut self, base: Value, index: Value, shared: u16) -> Option<Value> {
        let Value::Index(n, 0) = base else {
            return None;
        };
        if self.count == 8 || bit(n) & u32::from(shared) == 0 {
            return None;
        }
        let (m, offset) = match index {
            Value::Index(r, x) => (Some(r), x),
            Value::Number(x) => (None, x),
            _ => return None,
        };
        if self.count == 0 {
            self.base = n;
            self.index = m;
        } else if n != self.base || m != self.index || self.offsets[..self.count].contains(&offset)
        {
            return None;
        }
        let mut weights = [0; 8];
        weights[self.count] = 1;
        self.offsets[self.count] = offset;
        self.count += 1;
        Some(Value::Bytes(weights))
    }

    fn step(&mut self, ins: &Ins, shared: u16) -> Option<Value> {
        let a = &ins.a;
        let r = |i: usize| self.regs[a[i] as usize];
        let result = match ins.op.as_str() {
            "Mov" => r(1),
            "Movz" => Value::Number(a[1].try_into().ok()?),
            "Movwide" => Value::Number((a[2] as u64) << (16 * a[1])),
            "Add" => r(1).add(r(2))?,
            "Addw" => {
                let Value::Bytes(weights) = r(1).add(r(2))? else {
                    return None;
                };
                if weights.iter().map(|&n| 255 * u128::from(n)).sum::<u128>() > u128::from(u32::MAX)
                {
                    return None;
                }
                Value::Bytes(weights)
            }
            "Addi" => r(1).add(Value::Number(a[2].try_into().ok()?))?,
            "Mul" => r(1).multiply(r(2))?,
            "Madd" => r(1).multiply(r(2))?.add(r(3))?,
            "Lsli" if a[2] < 64 => r(1).multiply(Value::Number(1u64 << a[2]))?,
            "Ldrb" => self.read(r(1), r(2), shared)?,
            _ => return None,
        };
        self.written |= bit(a[0]);
        self.regs[a[0] as usize] = result;
        Some(result)
    }

    fn lower(
        &self,
        result: Value,
        d: u128,
        live: u32,
        addresses: Option<&Addresses>,
    ) -> Option<Vec<Ins>> {
        let Value::Bytes(weights) = result else {
            return None;
        };
        let width = self.count;
        if !matches!(width, 2 | 4 | 8) || self.written & live & !bit(d) != 0 || bit(d) & live == 0 {
            return None;
        }
        let at = *self.offsets[..width].iter().min()?;
        let mut little = true;
        let mut big = true;
        for (i, &weight) in weights[..width].iter().enumerate() {
            let lane = self.offsets[i] - at;
            if lane >= width as u64 {
                return None;
            }
            little &= weight == 1u64 << (8 * lane);
            big &= weight == 1u64 << (8 * (width as u64 - lane - 1));
        }
        if !little && !big {
            return None;
        }
        if let Some(a) = addresses {
            if !a.permits(self.base, self.index, at, width) {
                return None;
            }
        }
        let mut code = Vec::with_capacity(3);
        let mut emit = |op: &str, a| {
            code.push(Ins {
                op: op.into(),
                a,
                to: None,
                fixed: false,
                mark: false,
            });
        };
        let temp = (self.written & !bit(self.base)).trailing_zeros() as u128;
        let idx = match self.index {
            Some(r) if at == 0 => r,
            Some(r) if at < 4096 && temp < 16 => {
                emit("Addi", vec![temp, r, at.into()]);
                temp
            }
            None if at < 65536 && temp < 16 => {
                emit("Movz", vec![temp, at.into()]);
                temp
            }
            _ => return None,
        };
        let sz = width.trailing_zeros() as u128;
        emit("Packed", vec![d, self.base, idx, sz]);
        if big {
            emit("Rev", vec![d, d, sz]);
        }
        Some(code)
    }
}

pub(super) fn lower(code: &mut Vec<Ins>, shared: u16, keep: u16) -> bool {
    combine(code, shared, keep, None)
}

pub(super) fn read_span(code: &mut Vec<Ins>, span: ReadSpan) -> bool {
    combine(code, 1 << span.base, 0, Some(Addresses::new(span))) || repeated_address(code, span)
}

fn repeated_address(code: &mut Vec<Ins>, span: ReadSpan) -> bool {
    if !matches!(span.bytes, 2 | 4 | 8)
        || code.iter().filter(|ins| ins.op == "Ldrb").count() < span.bytes
    {
        return false;
    }
    let flow = Flow::new(code, 0);
    let mut entry = Addresses::new(span);
    for i in 0..code.len() {
        if let Some(index) = entry.anchor() {
            let mut addresses = entry.clone();
            let mut state = Window::new();
            for j in i..code.len().min(i + 128) {
                let ins = &code[j];
                if j > i && flow.lead[j] {
                    break;
                }
                let a = &ins.a;
                let value = match ins.op.as_str() {
                    "Ldrb" => {
                        let Some(lane) = addresses.lane(a[1], a[2]) else {
                            break;
                        };
                        let Some(byte) = state.read(
                            Value::Index(span.base as u128, 0),
                            Value::Index(index as u128, lane),
                            1 << span.base,
                        ) else {
                            break;
                        };
                        byte
                    }
                    "Mov" | "Movz" | "Movwide" | "Add" | "Addw" | "Addi" | "Mul" | "Madd"
                    | "Lsli" => state.step(ins, 0).unwrap_or(Value::Unknown),
                    _ => break,
                };
                state.regs[a[0] as usize] = value;
                state.written |= bit(a[0]);
                addresses.step(ins);
                if state.count == span.bytes {
                    if let Some(ops) = state.lower(value, a[0], flow.out[j], Some(&entry)) {
                        if ops.len() < j + 1 - i {
                            code.splice(i..=j, ops);
                            return true;
                        }
                    }
                }
            }
        }
        entry.step(&code[i]);
    }
    false
}

fn combine(code: &mut Vec<Ins>, shared: u16, keep: u16, mut addresses: Option<Addresses>) -> bool {
    if shared == 0 || code.iter().filter(|op| op.op == "Ldrb").nth(1).is_none() {
        return false;
    }
    let flow = Flow::new(code, keep);
    let mut gone = vec![false; code.len()];
    let mut i = 0;
    while i < code.len() {
        let mut best = None;
        let mut state = Window::new();
        for j in i..code.len().min(i + 64) {
            if j > i && flow.lead[j] {
                break;
            }
            let ins = &code[j];
            let Some(value) = state.step(ins, shared) else {
                break;
            };
            if let Some(shorter) = state.lower(value, ins.a[0], flow.out[j], addresses.as_ref()) {
                if shorter.len() < j + 1 - i {
                    best = Some((j, shorter));
                }
            }
        }
        let start = i;
        if let Some((end, ops)) = best {
            gone[i + ops.len()..=end].fill(true);
            for (pos, op) in ops.into_iter().enumerate() {
                code[i + pos] = op;
            }
            i = end + 1;
        } else {
            i += 1;
        }
        if let Some(a) = &mut addresses {
            for k in start..i {
                if !gone[k] {
                    a.step(&code[k]);
                }
            }
        }
    }
    squeeze(code, &gone)
}

pub(super) fn addresses(code: &mut Vec<Ins>, keep: u16) {
    let flow = Flow::new(code, keep);
    let mut gone = vec![false; code.len()];
    for i in 1..code.len() {
        let (left, right) = code.split_at_mut(i);
        let (make, load) = (&left[i - 1], &mut right[0]);
        if make.fixed || load.fixed || flow.lead[i] || load.op != "Packed" {
            continue;
        }
        let (result, base, index, size) = (load.a[0], load.a[1], load.a[2], load.a[3]);
        if make.a.first() != Some(&index) || base == index || !matches!(size, 1..=3)
            || result != index && !flow.unused(i, index)
        {
            continue;
        }
        load.op = match make.op.as_str() {
            "Movz" if make.a[1] % (1 << size) == 0 && make.a[1] >> size < 4096 => "OffsetLoad",
            "Lsli" if make.a[2] == size => "ScaledLoad",
            _ => continue,
        }.into();
        load.a[2] = make.a[1];
        gone[i - 1] = true;
    }
    squeeze(code, &gone);
}
