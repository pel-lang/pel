mod allocate;
mod blocks;
pub(crate) use blocks::Transfer;
mod facts;
pub(crate) mod interval;
mod mask;
pub use mask::mask;
mod memory;
mod pattern;
mod read;
pub(crate) mod scalar;
pub(crate) mod table;
mod traverse;
mod vector;
use crate::model::*;
use std::collections::{BTreeMap, BTreeSet};
pub(crate) use vector::{Double, Single};
pub use vector::{Trio, Vector};

pub type Reg = u16;

pub const SLOT: Reg = 32;
pub const HIGH: Reg = 64;
pub const FRAME: Reg = 96;
pub const CELLS: Reg = 510;
pub const FUEL: Reg = FRAME + CELLS;
pub const TOP: Reg = FUEL + (GHOSTS - GHOST) as Reg;

pub const PLACED: Reg = TOP + 1;
pub const SHADED: Reg = PLACED + (SHADES - TABLES) as Reg;

pub const HALVES: Reg = 40000;

pub fn seat(r: Reg) -> Option<(u64, u64)> {
    match r {
        FRAME..FUEL => Some((8 * u64::from(r - FRAME), 8)),
        HALVES.. => Some((4 * u64::from(r - HALVES), 4)),
        _ => None,
    }
}

pub fn input(slot: usize) -> Reg {
    if slot >= TABLES {
        return PLACED + (slot - TABLES) as Reg;
    }
    if slot >= GHOST {
        return FUEL + (slot - GHOST) as Reg;
    }
    match slot.checked_sub(DIRECT) {
        Some(k) => SLOT + k as Reg,
        None => slot as Reg,
    }
}

const HISTORY_BASE: usize = 40;

pub(crate) fn state_index(slot: usize) -> usize {
    if (GHOST..SHADES).contains(&slot) {
        HISTORY_BASE + (slot - GHOST)
    } else {
        slot
    }
}

pub fn cell(state: &str, r: Reg) -> String {
    match r {
        FUEL => format!("{state} 1000"),
        SHADED.. => crate::shade::cell(usize::from(r - SHADED)),
        PLACED.. => format!("table{}", (r - PLACED) / 2),
        _ if r > FUEL => format!("{state} {}", state_index(GHOST + usize::from(r - FUEL))),
        HIGH.. => format!("hget {state} {}", r - HIGH),
        SLOT.. => format!("dget {state} {}", r - SLOT),
        _ => format!("{state} {r}"),
    }
}

pub fn word(slot: usize) -> String {
    cell("r", input(slot))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Insn<R = Reg> {
    Movz(R, u16),
    Adr(R, u32),
    Table(R, u16, u32),
    Movk(R, u8, u16),
    Movn(R, u16),
    Mov(R, R),
    Add(R, R, R),
    Mul(R, R, R),
    Div(R, R, R),
    And(R, R, R),
    Or(R, R, R),
    Xor(R, R, R),
    Lslv(R, R, R),
    Lsrv(R, R, R),
    Field(R, R, u8, u8),
    Addi(R, R, u16),
    Sub(R, R, R),
    Subi(R, R, u16),
    Load(R, R, R, Size),
    Store(R, R, R, Size),
    Fetch(R, R, R, Size),
    Place(R, R, R, Size),
    Take(R, R, u16, Size),
    Give(R, R, u16, Size),
    Stash(Reg, R),
    Recall(R, Reg),
    Lower(u16),
    Raise(u16),
    Near(R, u16),
    Spot(R, R, R),
    StoreTwo(R, R, R, u8),
    LoadTwo(R, R, R, u8),
    LoadPair(R, R, R),
    StorePair(R, R, R),
    Cmp(R, R),
    Cmpi(R, u16),
    Bhs(u32),
    Blo(u32),
    Bne(u32),
    Jump(u32),
    Call(u32),
    Again(u32),
    Repeat(u32),
    RepeatHs(u32),
    RepeatNe(u32),
    Beq(u32),
    Empty(R, u32),
    Filled(R, u32),
    Back(u32),
    Reverse(R, R),
    Mirror(R, R),
    Zeros(R, R),
    Not(R, R),
    Cmn(R, R),
    Carry(R, R),
    Spread(R, R, u8, u8),
    Slide(R, R, R),
    Share(R, R, R),
    Bge(u32),
    Blt(u32),
    Orelse(R, u8),
    OrelseSame(R, R),
    Pick(R, R, R),
    High(R, R, R),
    Spin(R, R, u8),
    Select(R, R, R, u8, bool),
    Fill(R, u64),
    Masked(Gate, R, R, u64),
    Blend(Mesh, R, R, R, bool, u8),
    Lanes(Lanes),
    Vector(Vector),
    Along(R, R, R, u8),
    Trap(u16),
    Stop,
    Word(u32),
    Cmni(R, u16),
    Choose(R, R, R, bool, bool),
    Base(R, u32),
    Hop(R, R, R, u8),
    Leap(R),
    Raw(u32),
    Plain(u32),
    Outer(u16),
    Hole,
    Ret,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mesh {
    Add,
    Gate(Gate),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lanes {
    Quad(Reg, Reg, Reg),
    Same(Reg, Reg, Reg),
    Least(Reg, Reg, Reg),
    Above(Reg, Reg, Reg),
    Differ(Reg, Reg, Reg),
    Narrow(Reg, Reg),
}

impl Lanes {
    fn written(self) -> Reg {
        use Lanes::*;
        let (Quad(d, ..)
        | Same(d, ..)
        | Least(d, ..)
        | Above(d, ..)
        | Differ(d, ..)
        | Narrow(d, ..)) = self;
        d
    }

    fn encode(self) -> u32 {
        use Lanes::*;
        let rd = |d: Reg| (d - SLOT) as u32;
        let rn = |n: Reg| rd(n) << 5;
        let rm = |m: Reg| rd(m) << 16;
        match self {
            Quad(d, n, m) => 0x3ce06800 | (m as u32) << 16 | (n as u32) << 5 | rd(d),
            Same(d, n, m) => 0x6e208c00 | rm(m) | rn(n) | rd(d),
            Least(d, n, m) => 0x6e206c00 | rm(m) | rn(n) | rd(d),
            Above(d, n, m) => 0x6e203400 | rm(m) | rn(n) | rd(d),
            Differ(d, n, m) => 0x6e201c00 | rm(m) | rn(n) | rd(d),
            Narrow(d, n) => 0x0f0c8400 | rn(n) | rd(d),
        }
    }

    fn term(self) -> String {
        use Lanes::*;
        let v = |r: Reg| r - SLOT;
        match self {
            Quad(d, n, m) => format!("Vector (Vldr 16 {} {n} {m})", v(d)),
            Same(d, n, m) => format!("Vector (Vceq {} {} {})", v(d), v(n), v(m)),
            Least(d, n, m) => format!("Vector (Vmin {} {} {})", v(d), v(n), v(m)),
            Above(d, n, m) => format!("Vector (Vhi {} {} {})", v(d), v(n), v(m)),
            Differ(d, n, m) => format!("Vector (Veor {} {} {})", v(d), v(n), v(m)),
            Narrow(d, n) => format!("Vector (Vshrn {} {})", v(d), v(n)),
        }
    }
}

impl Insn {
    pub fn written(self) -> impl Iterator<Item = Reg> {
        let second = match self {
            Insn::LoadTwo(_, u, ..) => Some(u),
            Insn::Plain(word) => scalar::scalar(word).and_then(|s| s.written().get(1).copied()),
            _ => None,
        };
        [self.first(), second].into_iter().flatten()
    }

    fn first(self) -> Option<Reg> {
        use Insn::*;
        match self {
            Movz(d, _)
            | Adr(d, _)
            | Table(d, ..)
            | Movk(d, ..)
            | Movn(d, _)
            | Mov(d, _)
            | Field(d, ..) => Some(d),
            Add(d, ..) | Mul(d, ..) | Div(d, ..) | And(d, ..) | Or(d, ..) | Xor(d, ..) => Some(d),
            Lslv(d, ..) | Lsrv(d, ..) | Addi(d, ..) | Sub(d, ..) | Subi(d, ..) => Some(d),
            Load(d, ..) | Fetch(d, ..) | Recall(d, _) | Stash(d, _) | Near(d, _) => Some(d),
            Mirror(d, _) | Reverse(d, _) | Zeros(d, _) | Pick(d, ..) | Choose(d, ..) => Some(d),
            Select(d, ..)
            | High(d, ..)
            | Spin(d, ..)
            | Base(d, _)
            | Hop(d, ..)
            | Not(d, _)
            | Spread(d, ..)
            | Slide(d, ..)
            | Share(d, ..)
            | Carry(d, _) => Some(d),
            Fill(d, _) | Masked(_, d, ..) | Spot(d, ..) | Take(d, ..) => Some(d),
            Blend(_, d, ..) | LoadTwo(d, ..) => Some(d),
            Lanes(op) => Some(op.written()),
            Vector(op) => op.written(),
            Along(d, ..) => Some(d),
            Plain(word) => scalar::scalar(word)?.written().first().copied(),
            _ => None,
        }
    }

    pub fn encode(self) -> u32 {
        use Insn::*;
        let rd = |d: Reg| d as u32;
        let rn = |n: Reg| (n as u32) << 5;
        let rm = |m: Reg| (m as u32) << 16;
        match self {
            Movz(d, n) => 0xd2800000 | (n as u32) << 5 | rd(d),
            Adr(d, off) | Base(d, off) | Table(d, _, off) => 0x10000000 | (off / 4) << 5 | rd(d),
            Hop(d, n, m, s) => 0x8b000000 | rm(m) | u32::from(s) << 10 | rn(n) | rd(d),
            Leap(n) => 0xd61f0000 | rn(n),
            Raw(word) | Plain(word) => word,
            Hole | Outer(_) => 0,
            Movn(d, n) => 0x92800000 | (n as u32) << 5 | rd(d),
            Movk(d, lane, n) => 0xf2800000 | (lane as u32) << 21 | (n as u32) << 5 | rd(d),
            Mov(d, n) => 0xaa0003e0 | rm(n) | rd(d),
            Mul(d, n, m) => 0x9b007c00 | rm(m) | rn(n) | rd(d),
            Div(d, n, m) => 0x9ac00800 | rm(m) | rn(n) | rd(d),
            And(d, n, m) => 0x8a000000 | rm(m) | rn(n) | rd(d),
            Or(d, n, m) => 0xaa000000 | rm(m) | rn(n) | rd(d),
            Xor(d, n, m) => 0xca000000 | rm(m) | rn(n) | rd(d),
            Lslv(d, n, m) => 0x9ac02000 | rm(m) | rn(n) | rd(d),
            Lsrv(d, n, m) => 0x9ac02400 | rm(m) | rn(n) | rd(d),
            Field(d, n, r, s) => 0xd3400000 | (r as u32) << 16 | (s as u32) << 10 | rn(n) | rd(d),
            LoadTwo(t, u, b, k) => 0xa9400000 | u32::from(k) << 15 | rd(u) << 10 | rn(b) | rd(t),
            StoreTwo(t, u, b, k) => 0xa9000000 | u32::from(k) << 15 | rd(u) << 10 | rn(b) | rd(t),
            Spot(d, n, m) => 0x8b000000 | rm(m) | rn(n) | rd(d),
            Add(d, n, m) => 0x8b000000 | rm(m) | rn(n) | rd(d),
            Sub(d, n, m) => 0xcb000000 | rm(m) | rn(n) | rd(d),
            Subi(d, n, i) => 0xd1000000 | (i as u32) << 10 | rn(n) | rd(d),
            Addi(d, n, i) => 0x91000000 | (i as u32) << 10 | rn(n) | rd(d),
            Load(t, n, m, size) => 0x38606800 | ((size as u32) << 30) | rm(m) | rn(n) | rd(t),
            Store(t, n, m, size) => 0x38206800 | ((size as u32) << 30) | rm(m) | rn(n) | rd(t),
            Fetch(t, n, m, size) => 0x38607800 | ((size as u32) << 30) | rm(m) | rn(n) | rd(t),
            Place(t, n, m, size) => 0x38207800 | ((size as u32) << 30) | rm(m) | rn(n) | rd(t),
            Take(t, n, k, size) => {
                0x39400000 | (size as u32) << 30 | u32::from(k) << 10 | rn(n) | rd(t)
            }
            Give(t, n, k, size) => {
                0x39000000 | (size as u32) << 30 | u32::from(k) << 10 | rn(n) | rd(t)
            }
            Stash(d @ FRAME.., n) => 0xf90003e0 | ((d - FRAME) as u32) << 10 | rd(n),
            Recall(d, n @ FRAME..) => 0xf94003e0 | ((n - FRAME) as u32) << 10 | rd(d),
            Lower(n) => 0xd10003ff | (n as u32) << 10,
            Raise(n) => 0x910003ff | (n as u32) << 10,
            Near(d, n) => 0x910003e0 | (n as u32) << 10 | rd(d),
            Stash(d @ HIGH.., n) => 0x4e181c00 | rn(n) | rd(d - HIGH),
            Recall(d, n @ HIGH..) => 0x4e183c00 | rn(n - HIGH) | rd(d),
            Stash(d, n) => 0x9e670000 | rn(n) | rd(d - SLOT),
            Recall(d, n) => 0x9e660000 | rn(n - SLOT) | rd(d),
            LoadPair(t, u, b) => 0xa8c10000 | (rd(u) << 10) | rn(b) | rd(t),
            StorePair(t, u, b) => 0xa8810000 | (rd(u) << 10) | rn(b) | rd(t),
            Cmp(n, m) => 0xeb00001f | rm(m) | rn(n),
            Cmpi(n, i) => 0xf100001f | (i as u32) << 10 | rn(n),
            Bhs(off) => 0x54000002 | (off / 4) << 5,
            Blo(off) => 0x54000003 | (off / 4) << 5,
            Bne(off) => 0x54000001 | (off / 4) << 5,
            Call(off) => 0x94000000 | (off / 4),
            Again(off) => 0x94000000 | (0u32.wrapping_sub(off / 4) & 0x03ffffff),
            Jump(off) => 0x14000000 | (off / 4),
            Beq(off) => 0x54000000 | (off / 4) << 5,
            Empty(n, off) => 0xb4000000 | (off / 4) << 5 | rd(n),
            Filled(n, off) => 0xb5000000 | (off / 4) << 5 | rd(n),
            RepeatHs(off) => 0x54000002 | ((0u32.wrapping_sub(off / 4) & 0x7ffff) << 5),
            RepeatNe(off) => 0x54000001 | ((0u32.wrapping_sub(off / 4) & 0x7ffff) << 5),
            Repeat(off) => 0x54000003 | ((0u32.wrapping_sub(off / 4) & 0x7ffff) << 5),
            Back(off) => 0x14000000 | (0u32.wrapping_sub(off / 4) & 0x03ffffff),
            Mirror(d, n) => 0xdac00000 | rn(n) | rd(d),
            Reverse(d, n) => 0xdac00c00 | rn(n) | rd(d),
            Zeros(d, n) => 0xdac01000 | rn(n) | rd(d),
            Not(d, m) => 0xaa2003e0 | rm(m) | rd(d),
            Spread(d, n, r, s) => 0x93400000 | (r as u32) << 16 | (s as u32) << 10 | rn(n) | rd(d),
            Slide(d, n, m) => 0x9ac02800 | rm(m) | rn(n) | rd(d),
            Share(d, n, m) => 0x9ac00c00 | rm(m) | rn(n) | rd(d),
            Bge(off) => 0x5400000a | (off / 4) << 5,
            Blt(off) => 0x5400000b | (off / 4) << 5,
            Cmn(n, m) => 0xab00001f | rm(m) | rn(n),
            Carry(d, n) => 0x9a803400 | rm(n) | rn(n) | rd(d),
            Orelse(n, i) => 0xfa401804 | (i as u32) << 16 | rn(n),
            Pick(d, n, m) => 0x9a800000 | rm(m) | rn(n) | rd(d),
            High(d, n, m) => 0x9bc07c00 | rm(m) | rn(n) | rd(d),
            Spin(d, n, by) => 0x13800000 | rm(n) | u32::from(by) << 10 | rn(n) | rd(d),
            Select(d, n, m, c, next) => {
                let form = 0x9a800000 | u32::from(next) << 10;
                form | u32::from(c) << 12 | rm(m) | rn(n) | rd(d)
            }
            OrelseSame(n, m) => 0xfa401004 | rm(m) | rn(n),
            Fill(d, v) => Masked(Gate::Or, d, 31, v).encode(),
            Masked(op, d, n, v) => {
                let m = mask(v).expect("a mask");
                let shape = u32::from(m.wide) << 22 | u32::from(m.turn) << 16;
                let shape = shape | u32::from(m.ones) << 10;
                0x92000000 | (op as u32) << 29 | shape | rn(n) | rd(d)
            }
            Blend(mesh, d, n, m, right, k) => {
                let form = match mesh {
                    Mesh::Add => 0x8b000000,
                    Mesh::Gate(Gate::And) => 0x8a000000,
                    Mesh::Gate(Gate::Or) => 0xaa000000,
                    Mesh::Gate(Gate::Xor) => 0xca000000,
                };
                form | u32::from(right) << 22 | rm(m) | u32::from(k) << 10 | rn(n) | rd(d)
            }
            Lanes(op) => op.encode(),
            Vector(op) => op.encode(),
            Along(d, n, m, k) => 0x8b000000 | rm(m) | u32::from(k) << 10 | rn(n) | rd(d),
            Trap(n) => 0xd4000001 | (n as u32) << 5,
            Stop => 0xd42cad80,
            Word(n) => n,
            Cmni(n, i) => 0xb100001f | (i as u32) << 10 | rn(n),
            Choose(d, n, m, high, minus) => {
                let form = if minus { 0xda800400 } else { 0x9a800000 };
                form | rm(m) | (if high { 2 } else { 3 }) << 12 | rn(n) | rd(d)
            }
            Ret => 0xd65f03c0,
        }
    }
    pub fn term(self) -> String {
        use Insn::*;
        match self {
            Movz(d, n) => format!("Movz {d} {n}"),
            Adr(d, off) | Base(d, off) | Table(d, _, off) => format!("Adr {d} {off}"),
            Hop(d, n, m, s) => format!("Ext (AddR 1 0 0 0 {d} {n} {m} {s})"),
            Leap(n) => format!("Ext (Breg 0 {n})"),
            Raw(word) => raw(word),
            Plain(word) => table::meaning(word).map_or("Undefined".into(), |x| x.text()),
            Hole | Outer(_) => "Undefined".into(),
            Movn(d, n) => format!("Ext (Movw 1 0 {d} 0 {n})"),
            Movk(d, lane, n) => format!("Ext (Movw 1 3 {d} {lane} {n})"),
            Mov(d, n) => format!("Mov {d} {n}"),
            Mul(d, n, m) => format!("Mul {d} {n} {m}"),
            Div(d, n, m) => format!("Udiv {d} {n} {m}"),
            And(d, n, m) => format!("Andx {d} {n} {m}"),
            Or(d, n, m) => format!("Orr {d} {n} {m}"),
            Xor(d, n, m) => format!("Eor {d} {n} {m}"),
            Lslv(d, n, m) => format!("Ext (Dp2 1 8 {d} {n} {m})"),
            Lsrv(d, n, m) => format!("Ext (Dp2 1 9 {d} {n} {m})"),
            Field(d, n, 8, 63) => format!("Lsr8 {d} {n}"),
            Field(d, n, r, s) => format!("Ext (Bfm 1 2 {d} {n} {r} {s})"),
            Add(d, n, m) | Spot(d, n, m) => format!("Add {d} {n} {m}"),
            LoadTwo(t, u, b, k) => format!("Ext (Ldp 2 1 {t} {u} {b} 0 {})", 8 * u16::from(k)),
            StoreTwo(t, u, b, k) => format!("Ext (Ldp 2 0 {t} {u} {b} 0 {})", 8 * u16::from(k)),
            Sub(d, n, m) => format!("Sub {d} {n} {m}"),
            Subi(d, n, i) => format!("Subi {d} {n} {i}"),
            Addi(d, n, i) => format!("Addi {d} {n} {i}"),
            Load(d, n, m, Size::Byte) => format!("Ldrb {d} {n} {m}"),
            Load(d, n, m, size) => format!("Ext (Ldsr {} 1 {d} {n} {m} 3 0)", size as u8),
            Store(d, n, m, Size::Byte) => format!("Strb {d} {n} {m}"),
            Store(d, n, m, size) => format!("Ext (Ldsr {} 0 {d} {n} {m} 3 0)", size as u8),
            Fetch(d, n, m, Size::Double) => format!("Ldrq {d} {n} {m}"),
            Place(d, n, m, Size::Double) => format!("Strq {d} {n} {m}"),
            Fetch(d, n, m, size) => format!("Ext (Ldsr {} 1 {d} {n} {m} 3 1)", size as u8),
            Place(d, n, m, size) => format!("Ext (Ldsr {} 0 {d} {n} {m} 3 1)", size as u8),
            Take(d, n, k, size) => {
                let off = u64::from(k) * size.bytes();
                format!("Ext (Ldst {} 1 {d} {n} 0 {off})", size as u8)
            }
            Give(d, n, k, size) => {
                let off = u64::from(k) * size.bytes();
                format!("Ext (Ldst {} 0 {d} {n} 0 {off})", size as u8)
            }
            Stash(d @ FRAME.., n) => format!("Strx {n} {}", 8 * (d - FRAME)),
            Recall(d, n @ FRAME..) => format!("Ldrx {d} {}", 8 * (n - FRAME)),
            Lower(n) => format!("Subsp {n}"),
            Raise(n) => format!("Addsp {n}"),
            Near(d, n) => format!("Spadd {d} {n}"),
            Stash(d @ HIGH.., n) => format!("Vector (Vinsh {} {n})", d - HIGH),
            Recall(d, n @ HIGH..) => format!("Vector (Vmovh {d} {})", n - HIGH),
            Stash(d, n) => format!("Vector (Vfmovd {} {n})", d - SLOT),
            Recall(d, n) => format!("Vector (Vfmovx {d} {})", n - SLOT),
            LoadPair(t, u, b) => format!("Ext (Ldp 2 1 {t} {u} {b} 2 16)"),
            StorePair(t, u, b) => format!("Ext (Ldp 2 0 {t} {u} {b} 2 16)"),
            Cmp(n, m) => format!("Cmp {n} {m}"),
            Cmpi(n, i) => format!("Ext (AddI 1 1 1 31 {n} {i})"),
            Bhs(off) => format!("Bhs {off}"),
            Blo(off) => format!("Blo {off}"),
            Bne(off) => format!("Bne {off}"),
            Call(off) => format!("Ext (Bl {off})"),
            Again(off) => format!("Ext (Bl {})", 0u64.wrapping_sub(u64::from(off))),
            Jump(off) => format!("Branch {off}"),
            Beq(off) => format!("Ext (Bcond 0 {off})"),
            Empty(n, off) => format!("Cbz {n} {off}"),
            Filled(n, off) => format!("Ext (Cbr 1 1 {n} {off})"),
            RepeatHs(off) => format!("Bhs {}", 0u64.wrapping_sub(u64::from(off))),
            RepeatNe(off) => format!("Bne {}", 0u64.wrapping_sub(u64::from(off))),
            Repeat(off) => format!("Blo {}", 0u64.wrapping_sub(u64::from(off))),
            Back(off) => format!("Branch {}", 0u64.wrapping_sub(u64::from(off))),
            Mirror(d, n) => format!("Ext (Dp1 1 0 {d} {n})"),
            Reverse(d, n) => format!("Ext (Dp1 1 3 {d} {n})"),
            Zeros(d, n) => format!("Ext (Dp1 1 4 {d} {n})"),
            Not(d, m) => format!("Ext (LogR 1 1 1 0 {d} 31 {m} 0)"),
            Spread(d, n, r, s) => format!("Ext (Bfm 1 0 {d} {n} {r} {s})"),
            Slide(d, n, m) => format!("Ext (Dp2 1 10 {d} {n} {m})"),
            Share(d, n, m) => format!("Ext (Dp2 1 3 {d} {n} {m})"),
            Bge(off) => format!("Ext (Bcond 10 {off})"),
            Blt(off) => format!("Ext (Bcond 11 {off})"),
            Cmn(n, m) => format!("Ext (AddR 1 0 1 0 31 {n} {m} 0)"),
            Carry(d, n) => format!("Ext (Csel 1 0 1 {d} {n} {n} 3)"),
            Orelse(n, i) => format!("Ext (Ccmp 1 1 1 {n} {i} 1 4)"),
            Pick(d, n, m) => format!("Ext (Csel 1 0 0 {d} {n} {m} 0)"),
            High(d, n, m) => format!("Ext (Dp3 1 6 0 {d} {n} {m} 31)"),
            Spin(d, n, by) => format!("Ext (Extr 0 {d} {n} {n} {by})"),
            Select(d, 31, 31, 1, true) => format!("CsetEq {d}"),
            Select(d, 31, 31, 2, true) => format!("CsetLo {d}"),
            Select(d, n, m, c, next) => {
                format!("Ext (Csel 1 0 {} {d} {n} {m} {c})", u8::from(next))
            }
            OrelseSame(n, m) => format!("Ext (Ccmp 1 1 0 {n} {m} 1 4)"),
            Fill(d, v) => Masked(Gate::Or, d, 31, v).term(),
            Masked(op, d, n, v) => {
                let m = mask(v).expect("a mask");
                format!(
                    "Ext (LogI 1 {} {d} {n} {} {} {})",
                    op as u8, m.wide, m.turn, m.ones
                )
            }
            Blend(mesh, d, n, m, right, k) => {
                let (form, right) = match mesh {
                    Mesh::Add => ("AddR 1 0 0".to_string(), u8::from(right)),
                    Mesh::Gate(gate) => (format!("LogR 1 {} 0", gate as u8), u8::from(right)),
                };
                format!("Ext ({form} {right} {d} {n} {m} {k})")
            }
            Lanes(op) => op.term(),
            Vector(op) => op.term(),
            Along(d, n, m, 0) => format!("Add {d} {n} {m}"),
            Along(d, n, m, k) => format!("Ext (AddR 1 0 0 0 {d} {n} {m} {k})"),
            Trap(_) | Stop | Word(_) => "Undefined".into(),
            Cmni(n, i) => format!("Ext (AddI 1 0 1 31 {n} {i})"),
            Choose(d, n, m, high, minus) => {
                let (minus, high) = (u8::from(minus), if high { 2 } else { 3 });
                format!("Ext (Csel 1 {minus} {minus} {d} {n} {m} {high})")
            }
            Ret => "Ret".into(),
        }
    }
}

pub fn bytes(code: &[Insn]) -> Vec<u8> {
    code.iter().flat_map(|i| i.encode().to_le_bytes()).collect()
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Captured(Id),
    Literal(u64),
    Indexed(Region, usize, Size),
    Sum(usize, usize),
    Product(usize, usize),
    Increment(usize, u16),
    Difference(usize, usize),
    Decrement(usize, u16),
}

#[derive(Clone)]
struct Selection {
    values: BTreeMap<Key, usize>,
    pack: bool,
    written: Option<usize>,
}

impl Selection {
    fn emit(
        &mut self,
        k: Key,
        inst: impl FnOnce(usize) -> Insn<usize>,
        out: &mut Vec<Insn<usize>>,
    ) -> Result<usize, String> {
        if let Some(&d) = self.values.get(&k) {
            return Ok(d);
        }
        let d = 16 + out.len();
        out.push(inst(d));
        self.values.insert(k, d);
        Ok(d)
    }
    fn constant(&mut self, x: u64, out: &mut Vec<Insn<usize>>) -> Result<usize, String> {
        if let Some(&d) = self.values.get(&Key::Literal(x)) {
            return Ok(d);
        }
        let d = self.emit(Key::Literal(x), |d| Insn::Movz(d, x as u16), out)?;
        for lane in 1..4 {
            let n = (x >> (16 * lane)) as u16;
            if n != 0 {
                out.push(Insn::Movk(d, lane, n));
            }
        }
        Ok(d)
    }
    fn compute(&mut self, m: &Model, x: Id, out: &mut Vec<Insn<usize>>) -> Result<usize, String> {
        match m.value(x) {
            Value::Num(n) | Value::Variant(_, n) => self.constant(n, out),
            Value::Index | Value::Reply => Ok(8),
            Value::Carried(k, _) => Ok(9 + k),
            Value::Same(..)
            | Value::Find(..)
            | Value::Decide(_)
            | Value::And(..)
            | Value::Bound
            | Value::Answer(_)
            | Value::Decoded => Err("specification values have no machine representation".into()),
            Value::Argument(i) => Ok(i),
            Value::Read(mut v, region, i, size) => {
                if let Some(&value) = self.values.get(&Key::Captured(x)) {
                    return Ok(value);
                }
                if let Version::Stored(j) = v {
                    if self.written == Some(j) {
                        let w = m.stores[j];
                        if (w.region, w.index, w.size) == (region, i, size) {
                            return self.compute(m, w.value, out);
                        }
                        let index = self.compute(m, i, out)?;
                        return self.emit(
                            Key::Captured(x),
                            |d| Insn::Load(d, region.0, index, size),
                            out,
                        );
                    }
                }
                while let Some(w) = m.store(v) {
                    if w.region == region {
                        if w.index == i && size == w.size {
                            return self.compute(m, w.value, out);
                        }
                        let disjoint = match (m.value(w.index), m.value(i)) {
                            (Value::Num(a), Value::Num(b)) => {
                                if a <= b {
                                    b - a >= w.size.bytes()
                                } else {
                                    a - b >= size.bytes()
                                }
                            }
                            _ => false,
                        };
                        if !disjoint {
                            return Err("read may overlap a previous dynamic write".into());
                        }
                    }
                    v = w.parent;
                }
                let index = self.compute(m, i, out)?;
                self.emit(
                    Key::Indexed(region, index, size),
                    |d| Insn::Load(d, region.0, index, size),
                    out,
                )
            }
            Value::Minus(a, b) => {
                let n = self.compute(m, a, out)?;
                if let Value::Num(i @ 0..=4095) = m.value(b) {
                    self.emit(
                        Key::Decrement(n, i as u16),
                        |d| Insn::Subi(d, n, i as u16),
                        out,
                    )
                } else {
                    let r = self.compute(m, b, out)?;
                    self.emit(Key::Difference(n, r), |d| Insn::Sub(d, n, r), out)
                }
            }
            Value::Times(a, b) => {
                let n = self.compute(m, a, out)?;
                let r = self.compute(m, b, out)?;
                self.emit(Key::Product(n, r), |d| Insn::Mul(d, n, r), out)
            }
            Value::Plus(a, b) => {
                let n = self.compute(m, a, out)?;
                if let Value::Num(i @ 0..=4095) = m.value(b) {
                    let i = i as u16;
                    self.emit(Key::Increment(n, i), |d| Insn::Addi(d, n, i), out)
                } else {
                    let r = self.compute(m, b, out)?;
                    self.emit(Key::Sum(n, r), |d| Insn::Add(d, n, r), out)
                }
            }
        }
    }
    fn writes(
        &mut self,
        m: &Model,
        v: Version,
        out: &mut Vec<Insn<usize>>,
    ) -> Result<Vec<Insn<usize>>, String> {
        let mut seen = BTreeSet::new();
        let mut writes = Vec::new();
        let effects = m.writes(v);
        let bytes = effects.iter().all(|w| w.size == Size::Byte);
        for w in effects.into_iter().rev() {
            if !bytes || seen.insert((w.region, w.index)) {
                let data = self.compute(m, w.value, out)?;
                let index = self.compute(m, w.index, out)?;
                writes.push(Insn::Store(data, w.region.0, index, w.size));
            }
        }
        writes.reverse();
        Ok(writes)
    }
    fn arguments(
        &mut self,
        m: &Model,
        args: &[Id],
        out: &mut Vec<Insn<usize>>,
    ) -> Result<(), String> {
        let mut moves = Vec::new();
        for (slot, &value) in args.iter().enumerate() {
            let reg = self.compute(m, value, out)?;
            if reg != slot {
                moves.push((slot, reg));
            }
        }
        allocate::parallel_moves(out, moves);
        Ok(())
    }

    fn lower(
        mut self,
        m: &Model,
        e: &Outcome,
        out: &mut Vec<Insn<usize>>,
        exits: &mut Exits,
    ) -> Result<(), String> {
        let ordered = self.order(m, e, out)?;
        match e {
            Outcome::Next(..) => return Err("continue outside loop lowering".into()),
            Outcome::Enter => {
                exits.entry.push(out.len());
                out.push(Insn::Jump(0));
            }
            Outcome::Traverse {
                header,
                step,
                finish,
                ..
            } => {
                if header.initial.len() > 6 {
                    return Err("loop state exceeds register capacity".into());
                }
                for (at, &id) in header.initial.iter().enumerate() {
                    let dest = 8 + at;
                    out.push(match m.value(id) {
                        Value::Num(n) | Value::Variant(_, n) => Insn::Movz(
                            dest,
                            u16::try_from(n)
                                .map_err(|_| "loop initializer exceeds one instruction")?,
                        ),
                        Value::Argument(a) => Insn::Mov(dest, a),
                        _ => return Err("expected a scalar or constant initializer".into()),
                    });
                }
                self.traverse(m, header.length, step, finish, out, exits)?;
            }
            Outcome::Tail(args) => {
                self.arguments(m, args, out)?;
                exits.callee.push(out.len());
                out.push(Insn::Jump(0));
            }
            Outcome::Resume(args, next) => {
                let start = out.len();
                self.arguments(m, args, out)?;
                out.push(Insn::Call(start as u32));
                self.values.clear();
                self.lower(m, next, out, exits)?;
            }
            Outcome::Return(x, v) => {
                let writes = if ordered {
                    Vec::new()
                } else {
                    self.writes(m, *v, out)?
                };
                let (rejected, result) = self.match_tests(m, *x, out)?;
                let r = self.compute(m, result, out)?;
                out.extend_from_slice(&writes);
                out.push(Insn::Mov(0, r));
                out.push(Insn::Ret);
                if !rejected.is_empty() {
                    pattern::join(out, rejected);
                    out.extend(writes);
                    out.push(Insn::Movz(0, 0));
                    out.push(Insn::Ret);
                }
            }
            Outcome::Case(t, left, right) => {
                if pattern::guard(m, *t) {
                    let mut success = self.clone();
                    let (rejected, _) = success.match_tests(m, t.0, out)?;
                    success.lower(m, left, out, exits)?;
                    pattern::join(out, rejected);
                    return self.lower(m, right, out, exits);
                }
                let (first, second, guard) = if t.1 == Cmp::Ne {
                    (right, left, *t)
                } else {
                    (left, right, t.invert())
                };
                let (site, skip) = self.conditional(m, guard, out)?;
                self.clone().lower(m, first, out, exits)?;
                let distance = (out.len() - site) * 4;
                if distance >= 1 << 20 {
                    return Err("branch displacement exceeds range".into());
                }
                out[site] = skip(distance as u32);
                self.lower(m, second, out, exits)?;
            }
        }
        Ok(())
    }
}

pub fn compile(m: &Model) -> Result<Vec<Insn>, String> {
    select(m, true)
}

pub fn scalar(m: &Model) -> Result<Vec<Insn>, String> {
    select(m, false)
}

#[derive(Default)]
struct Exits {
    entry: Vec<usize>,
    callee: Vec<usize>,
    advance: Vec<usize>,
}

fn bind(out: &mut Vec<Insn<usize>>, sites: &mut Vec<usize>, following: bool) {
    if !following && out.len() > 1 && sites.last() == Some(&(out.len() - 1)) {
        out.pop();
        sites.pop();
    }
    let end = out.len() + usize::from(following);
    for site in sites.drain(..) {
        out[site] = Insn::Jump(((end - site) * 4) as u32);
    }
}

fn select(m: &Model, pack: bool) -> Result<Vec<Insn>, String> {
    let effect = facts::simplify(m);
    let Outcome::Traverse { entry, .. } = &effect else {
        let ordinary = emit(m, &effect, pack, 0)?;
        if pack {
            if let Some(code) = interval::select(m, &effect, &ordinary) {
                return Ok(code);
            }
        }
        return Ok(ordinary);
    };
    if !entry.enters() {
        return emit(m, entry, pack, 0);
    }
    let mut tail = emit(m, &effect, pack, 0)?;
    if pack {
        if let Some(transfer) = Transfer::select(m) {
            transfer.lower(&mut tail);
        }
    }
    if matches!(&**entry, Outcome::Enter) {
        return Ok(tail);
    }
    let mut code = emit(m, entry, pack, tail.len())?;
    code.extend(tail);
    if code.len() > 1024 {
        return Err("too many machine instructions".into());
    }
    Ok(code)
}

fn emit(m: &Model, effect: &Outcome, pack: bool, following: usize) -> Result<Vec<Insn>, String> {
    let mut exits = Exits::default();
    let mut out = Vec::new();
    let regs = Selection {
        values: BTreeMap::new(),
        written: None,
        pack,
    };
    regs.lower(m, effect, &mut out, &mut exits)?;
    let tail = !exits.entry.is_empty() || !exits.callee.is_empty();
    bind(&mut out, &mut exits.entry, false);
    bind(&mut out, &mut exits.callee, following != 0);
    if out.len() > 1024 {
        return Err("too many machine instructions".into());
    }
    allocate::assign(
        out,
        tail,
        following,
        if let Outcome::Traverse { header, .. } = effect {
            header.initial.len()
        } else {
            0
        },
    )
}

pub fn inspect(data: &[u8]) -> Result<Vec<Insn>, String> {
    use Insn::*;
    if data.is_empty() || !data.len().is_multiple_of(4) || data.len() > 4096 {
        return Err("expected a nonempty leaf with at most 1024 instructions".into());
    }
    data.as_chunks::<4>()
        .0
        .iter()
        .enumerate()
        .map(|(i, chunk)| {
            let word = u32::from_le_bytes(*chunk);
            let d = (word & 15) as Reg;
            let n = ((word >> 5) & 15) as Reg;
            let m = ((word >> 16) & 15) as Reg;
            let offset = ((word >> 5) & 0x7ffff) * 4;
            let size = [Size::Byte, Size::Half, Size::Word, Size::Double][(word >> 30) as usize];
            [
                Movz(d, (word >> 5) as u16),
                Movk(d, ((word >> 21) & 3) as u8, (word >> 5) as u16),
                Mov((word & 31) as Reg, ((word >> 16) & 31) as Reg),
                Call((word & 0x03ffffff) * 4),
                Mul(d, n, m),
                Add(d, n, m),
                Along(d, n, m, ((word >> 10) & 63) as u8),
                Sub(d, n, m),
                Subi(d, n, ((word >> 10) & 4095) as u16),
                Addi(d, n, ((word >> 10) & 4095) as u16),
                Load(d, n, m, size),
                Store(d, n, m, size),
                Fetch(d, n, m, size),
                Place(d, n, m, size),
                LoadPair(d, ((word >> 10) & 15) as Reg, n),
                StorePair(d, ((word >> 10) & 15) as Reg, n),
                Cmp(n, m),
                Cmpi(n, ((word >> 10) & 4095) as u16),
                Select(
                    0,
                    ((word >> 5) & 31) as Reg,
                    ((word >> 16) & 31) as Reg,
                    3,
                    false,
                ),
                if offset >= 1 << 20 {
                    Repeat((1 << 21) - offset)
                } else {
                    Blo(offset)
                },
                Beq(offset),
                if offset >= 1 << 20 {
                    RepeatHs((1 << 21) - offset)
                } else {
                    Bhs(offset)
                },
                Bne(offset),
                if word & 0x02000000 == 0 {
                    Jump((word & 0x03ffffff) * 4)
                } else {
                    Back((0x04000000 - (word & 0x03ffffff)) * 4)
                },
                Ret,
            ]
            .into_iter()
            .find(|op| op.encode() == word && !matches!(op, Mov(31, _) | Mov(_, 31)))
            .ok_or_else(|| format!("unsupported instruction at byte {}", 4 * i))
        })
        .collect()
}

fn raw(w: u32) -> String {
    let (d, n, m) = (w & 31, w >> 5 & 31, w >> 16 & 31);
    let (at, i) = (8 * (w >> 10 & 0xfff), w >> 10 & 0xfff);
    let far = |bits: u32, from: u32| {
        let all = i64::from(w >> from & ((1 << bits) - 1));
        let below = if all >> (bits - 1) == 1 { 1 << bits } else { 0 };
        (4 * (all - below)).cast_unsigned()
    };
    let two = |mode: u32| {
        let all = i64::from(w >> 15 & 127);
        let by = (8 * if all > 63 { all - 128 } else { all }).cast_unsigned();
        let (load, u) = (w >> 22 & 1, w >> 10 & 31);
        format!("Ext (Ldp 2 {load} {d} {u} {n} {mode} {by})")
    };
    match (w >> 22, w >> 24) {
        (0x3e5, _) if n == 31 => format!("Ldrx {d} {at}"),
        (0x3e4, _) if n == 31 => format!("Strx {d} {at}"),
        (0x3e5, _) => format!("Ext (Ldst 3 1 {d} {n} 0 {at})"),
        (0x3e4, _) => format!("Ext (Ldst 3 0 {d} {n} 0 {at})"),
        (0x3f4, _) => format!("Wide (Ws 3 0 {d} {n} {i})"),
        (0x3f5, _) => format!("Wide (Ws 3 1 {d} {n} {i})"),
        (0x2a4 | 0x2a5, _) => two(0),
        (0x2b4, _) => format!(
            "Wide (Wtwin 2 0 {d} {} {n} {})",
            w >> 10 & 31,
            w >> 15 & 127
        ),
        (0x2a6 | 0x2a7, _) => two(1),
        (0x2a2 | 0x2a3, _) => two(2),
        (_, 0xcb) => format!("Sub {d} {n} {m}"),
        (_, 0xaa) => format!("Mov {d} {m}"),
        (_, 0xd2) => format!("Movz {d} {}", w >> 5 & 0xffff),
        (_, 0x91) if d == 31 => format!("Addsp {i}"),
        (_, 0x91) if n == 31 => format!("Spadd {d} {i}"),
        (_, 0x91) => format!("Addi {d} {n} {i}"),
        (_, 0xd1) if d == 31 => format!("Subsp {i}"),
        (_, 0xd1) => format!("Subi {d} {n} {i}"),
        (_, 0xeb) => format!("Cmp {n} {m}"),
        (_, 0x8b) => format!("Ext (AddR 1 0 0 0 {d} {n} {m} {})", w >> 10 & 63),
        (_, 0xd3) => format!("Ext (Bfm 1 2 {d} {n} {} {})", w >> 16 & 63, w >> 10 & 63),
        (_, 0xd6) => "Ret".into(),
        (_, 0x14..=0x17) => format!("Branch {}", far(26, 0)),
        (_, 0x94..=0x97) => format!("Ext (Bl {})", far(26, 0)),
        (_, 0x54) => format!("Bhs {}", far(19, 5)),
        (_, 0xb4) => format!("Cbz {d} {}", far(19, 5)),
        (_, 0xb5) => format!("Ext (Cbr 1 1 {d} {})", far(19, 5)),
        (_, 0x10) => format!("Adr {d} {}", far(19, 5)),
        _ => "Undefined".into(),
    }
}
