use super::*;

pub(super) fn compare(cc: Cc, size: u32, masked: bool, d: u32, a: u32, b: u32) -> u32 {
    let op = match cc {
        Cc::Ne if !masked => 0x6e201c00,
        Cc::Eq | Cc::Ne => 0x6e208c00 | size << 22,
        Cc::Hi | Cc::Lo => 0x6e203400 | size << 22,
        Cc::Hs | Cc::Ls => 0x6e203c00 | size << 22,
        Cc::Gt | Cc::Lt => 0x4e203400 | size << 22,
        Cc::Ge | Cc::Le => 0x4e203c00 | size << 22,
    };
    let (n, m) = if matches!(cc, Cc::Lo | Cc::Ls | Cc::Lt | Cc::Le) {
        (b, a)
    } else {
        (a, b)
    };
    op | m << 16 | n << 5 | d
}

pub(super) fn splat(byte: u8, v: u32) -> u32 {
    let n = u32::from(byte);
    0x4f00e400 | (n >> 5) << 16 | (n & 31) << 5 | v
}

pub(super) fn binary(op: u32, d: u32, a: u32, b: u32) -> u32 {
    op | b << 16 | a << 5 | d
}

impl Emit<'_> {
    pub(super) fn row(&mut self, v: u32, bytes: [u8; 16]) {
        if bytes.iter().all(|&x| x == bytes[0]) {
            self.put(splat(bytes[0], v), Effect::Boundary);
            return;
        }
        let [low, high]: [[u8; 8]; 2] = bytes.as_chunks::<8>().0.try_into().unwrap();
        self.number(13, u64::from_le_bytes(high));
        self.put(0x4e080c00 | 13 << 5 | v, Effect::Boundary);
        if low != high {
            self.number(13, u64::from_le_bytes(low));
            self.put(0x4e081c00 | 13 << 5 | v, Effect::Boundary);
        }
    }
}

#[repr(u32)]
pub(super) enum Binary {
    And = 0x4e201c00,
    Bic = 0x4e601c00,
    Orr = 0x4ea01c00,
    Addp = 0x4e20bc00,
    Eor = 0x6e201c00,
    Add16b = 0x4e208400,
    Sub16b = 0x6e208400,
    Mul16b = 0x4e209c00,
    Sub8b = 0x2e208400,
    Zip1 = 0x4e003800,
    Zip2 = 0x4e007800,
    Ushl4s = 0x6ea04400,
    Tbl1 = 0x4e000000,
    Tbl2 = 0x4e002000,
}

impl Binary {
    pub(super) fn encode(self, d: u32, a: u32, b: u32) -> u32 {
        binary(self as u32, d, a, b)
    }
}

#[repr(u32)]
pub(super) enum Unary {
    Not = 0x6e205800,
    Addv = 0x4e31b800,
    Cnt = 0x4e205800,
    Neg = 0x6e20b800,
    Dup4s = 0x4e040c00,
    FmovW = 0x1e260000,
    FmovX = 0x9e660000,
}

#[repr(u32)]
pub(super) enum Pair {
    Load = 0xad400000,
    LoadPost = 0xacc00000,
    Store = 0xad000000,
}

impl Emit<'_> {
    pub(super) fn vector(&mut self, op: Binary, d: u32, a: u32, b: u32) {
        self.put(op.encode(d, a, b), Effect::Boundary);
    }

    pub(super) fn unary(&mut self, op: Unary, d: u32, a: u32) {
        self.put(op as u32 | a << 5 | d, Effect::Boundary);
    }

    pub(super) fn pair_q(&mut self, op: Pair, first: u32, base: u32, offset: i32) {
        debug_assert!(offset % 16 == 0 && (-1024..1024).contains(&offset));
        let field = (offset / 16) as u32 & 127;
        self.put(
            op as u32 | field << 15 | (first + 1) << 10 | base << 5 | first,
            Effect::Boundary,
        );
    }

    pub(super) fn store_lane(&mut self, v: u32, lane: u32, base: u32, step: u32) {
        self.put(
            0x0d808400 | lane << 30 | step << 16 | base << 5 | v,
            Effect::Boundary,
        );
    }

    pub(super) fn orr_high_bytes(&mut self, v: u32, n: u8) {
        let n = u32::from(n);
        self.put(
            0x4f00b400 | (n >> 5) << 16 | (n & 31) << 5 | v,
            Effect::Boundary,
        );
    }

    pub(super) fn ushr_bytes(&mut self, d: u32, a: u32, amount: u32) {
        debug_assert!((1..=8).contains(&amount));
        self.put(
            0x6f000400 | (16 - amount) << 16 | a << 5 | d,
            Effect::Boundary,
        );
    }

    pub(super) fn ushll_halves(&mut self, d: u32, a: u32, high: bool, amount: u32) {
        debug_assert!(amount < 16);
        self.put(
            0x2f10a400 | u32::from(high) << 30 | amount << 16 | a << 5 | d,
            Effect::Boundary,
        );
    }
}
