use crate::Ins;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Offset {
    pub constant: u64,
    pub coefficients: [u64; 8],
}

impl Offset {
    fn number(constant: u64) -> Self {
        Self {
            constant,
            ..Self::default()
        }
    }

    fn register(n: usize) -> Option<Self> {
        let mut x = Self::default();
        *x.coefficients.get_mut(n)? = 1;
        Some(x)
    }

    fn add(mut self, other: Self) -> Option<Self> {
        self.constant = self.constant.checked_add(other.constant)?;
        for (a, b) in self.coefficients.iter_mut().zip(other.coefficients) {
            *a = a.checked_add(b)?;
        }
        Some(self)
    }

    fn scale(mut self, k: u64) -> Option<Self> {
        self.constant = self.constant.checked_mul(k)?;
        for a in &mut self.coefficients {
            *a = a.checked_mul(k)?;
        }
        Some(self)
    }

    fn product(self, other: Self) -> Option<Self> {
        if self.coefficients == [0; 8] {
            other.scale(self.constant)
        } else if other.coefficients == [0; 8] {
            self.scale(other.constant)
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReadSpan {
    pub base: usize,
    pub start: Offset,
    pub bytes: usize,
}

#[derive(Clone)]
pub(crate) struct Addresses {
    span: ReadSpan,
    values: [Option<Offset>; 16],
}

impl Addresses {
    pub(crate) fn new(span: ReadSpan) -> Self {
        Self {
            span,
            values: std::array::from_fn(Offset::register),
        }
    }

    pub(crate) fn permits(&self, base: u128, index: Option<u128>, at: u64, width: usize) -> bool {
        if base != self.span.base as u128
            || width != self.span.bytes
            || self.values[self.span.base] != Offset::register(self.span.base)
        {
            return false;
        }
        let offset = Offset::number(at);
        let start = match index {
            None => Some(offset),
            Some(idx) => self.values[idx as usize].and_then(|v| v.add(offset)),
        };
        start == Some(self.span.start)
    }

    pub(crate) fn anchor(&self) -> Option<usize> {
        let index = self.values.iter().position(|v| *v == Some(self.span.start))?;
        self.permits(self.span.base as u128, Some(index as u128), 0, self.span.bytes).then_some(index)
    }

    pub(crate) fn lane(&self, base: u128, index: u128) -> Option<u64> {
        if base != self.span.base as u128
            || self.values[self.span.base] != Offset::register(self.span.base)
        {
            return None;
        }
        let at = self.values[index as usize]?;
        let lane = at.constant.checked_sub(self.span.start.constant)?;
        (at.coefficients == self.span.start.coefficients && lane < self.span.bytes as u64).then_some(lane)
    }

    fn result(&self, ins: &Ins) -> Option<Offset> {
        let a = &ins.a;
        let val = |i: usize| self.values[a[i] as usize];
        let number = |i: usize| u64::try_from(a[i]).ok();
        match ins.op.as_str() {
            "Mov" => val(1),
            "Movz" => Some(Offset::number(number(1)?)),
            "Movwide" if a[1] < 4 && a[2] < 65536 => {
                Some(Offset::number(number(2)? << (a[1] * 16)))
            }
            "Add" => val(1)?.add(val(2)?),
            "Addi" => val(1)?.add(Offset::number(number(2)?)),
            "Mul" => val(1)?.product(val(2)?),
            "Madd" => val(1)?.product(val(2)?)?.add(val(3)?),
            "Lsli" if a[2] < 64 => val(1)?.scale(1u64 << a[2]),
            _ => None,
        }
    }

    pub(crate) fn step(&mut self, ins: &Ins) {
        let result = self.result(ins);
        for reg in ins.defs() {
            self.values[reg as usize] = result;
        }
    }
}
