mod checked;
mod flags;
mod probe;
mod retain;
mod rows;
mod stream;
mod vector;
use super::allocate::{Frame, Home};
use super::machine::*;
use crate::object::{Kind, Object, Relocation, Symbol};
use flags::{Difference, Effect, State};
pub(super) use retain::encode as retain;

const SP: u32 = 31;
const ZERO: u32 = 31;

#[derive(Clone, Copy)]
enum Transfer {
    Store = 0,
    Load = 1,
    Signed = 2,
}

impl Transfer {
    fn effect(self) -> Effect {
        match self {
            Self::Store => Effect::Store,
            Self::Load | Self::Signed => Effect::Register,
        }
    }
}

pub(super) fn arithmetic_immediate(arg: Arg) -> Option<u32> {
    match arg {
        Num(n) if n < 4096 => Some((n as u32) << 10),
        Num(n) if n < 1 << 24 && n.is_multiple_of(4096) => Some(1 << 22 | ((n >> 12) as u32) << 10),
        _ => None,
    }
}

fn logical_immediate(d: u32, op: Alu, a: Arg, b: Arg) -> Option<(Arg, u32)> {
    let base = match op {
        Alu::And => 0x92000000,
        Alu::Or => 0xb2000000,
        Alu::Xor => 0xd2000000,
        _ => return None,
    };
    let (input, value) = match (a, b) {
        (x, Num(n)) | (Num(n), x) if d != SP => (x, n),
        _ => return None,
    };
    let starts = value & !value.rotate_left(1);
    let repeats = starts.count_ones();
    if !repeats.is_power_of_two() {
        return None;
    }
    let width = 64 / repeats;
    if value.rotate_right(width) != value {
        return None;
    }
    let ones = value.count_ones() / repeats;
    let turn = (64 - starts.trailing_zeros()) & (width - 1);
    let prefix = if width == 64 { 0 } else { 64 - 2 * width };
    let fields = u32::from(width == 64) << 22 | turn << 16 | (prefix + ones - 1) << 10;
    Some((input, base | fields | d))
}

fn bits(cond: Cc) -> u32 {
    match cond {
        Cc::Eq => 0,
        Cc::Ne => 1,
        Cc::Hs => 2,
        Cc::Lo => 3,
        Cc::Hi => 8,
        Cc::Ls => 9,
        Cc::Ge => 10,
        Cc::Lt => 11,
        Cc::Gt => 12,
        Cc::Le => 13,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Cpu(u32),
    Stack(usize),
    Address(usize),
    Literal(u64),
}

struct Emit<'a> {
    name: &'a str,
    image: &'a mut Object,
    frame: Frame,
    jumps: Vec<(usize, Label, bool)>,
    state: State,
    search: bool,
}

impl Emit<'_> {
    fn put(&mut self, word: u32, effect: Effect) {
        self.state.observe(word, effect);
        self.image.text.extend(word.to_le_bytes());
    }

    fn relocated(&mut self, word: u32, name: &str, kind: Kind) {
        self.image.relocations.push(Relocation {
            offset: self.image.text.len(),
            name: name.into(),
            kind,
        });
        match kind {
            Kind::Branch26 => self.put(word, Effect::Boundary),
            Kind::Page21 | Kind::PageOff12 | Kind::CodePage21 | Kind::CodePageOff12 => {
                self.put(word, Effect::Register)
            }
        }
    }

    fn mov(&mut self, d: u32, a: u32) {
        if d != a {
            self.put(0xaa0003e0 | a << 16 | d, Effect::Register);
        }
    }

    fn number(&mut self, d: u32, n: u64) {
        if self.search && self.state.literal == Some((d, n)) {
            return;
        }
        let lanes = [0, 16, 32, 48].map(|s| (n >> s) as u16);
        let ones = lanes.iter().filter(|&&v| v == u16::MAX).count();
        let zeroes = lanes.iter().filter(|&&v| v == 0).count();
        let invert = ones > zeroes;
        let skip = if invert { u16::MAX } else { 0 };
        let mut op = if invert { 0x92800000 } else { 0xd2800000 };
        for (i, &value) in lanes.iter().enumerate() {
            if value == skip && (i > 0 || n != 0 && n != u64::MAX) {
                continue;
            }
            let imm = if op == 0x92800000 { !value } else { value };
            self.put(
                op | (i as u32) << 21 | u32::from(imm) << 5 | d,
                Effect::Register,
            );
            op = 0xf2800000;
        }
        if self.search && d != ZERO {
            self.state.literal = Some((d, n));
        }
    }

    fn adjust(&mut self, d: u32, base: u32, offset: usize, subtract: bool) {
        if offset > 0xff_ffff {
            let op = if subtract { 0xcb206000 } else { 0x8b206000 };
            self.number(16, offset as u64);
            self.put(op | 16 << 16 | base << 5 | d, Effect::Register);
            return;
        }
        let mut n = offset;
        let mut a = base;
        let op = if subtract { 0xd1000000 } else { 0x91000000 };
        while n >= 4096 {
            let count = (n >> 12).min(4095);
            self.put(
                op | 1 << 22 | (count as u32) << 10 | a << 5 | d,
                Effect::Register,
            );
            a = d;
            n -= count << 12;
        }
        if n != 0 || a != d {
            self.put(op | (n as u32) << 10 | a << 5 | d, Effect::Register);
        }
    }

    fn memory(&mut self, kind: Transfer, width: usize, r: u32, base: u32, offset: usize) {
        let fields = width.trailing_zeros() << 30 | (kind as u32) << 22 | r;
        if offset.is_multiple_of(width) && offset / width < 4096 {
            self.put(
                0x39000000 | fields | base << 5 | ((offset / width) as u32) << 10,
                kind.effect(),
            );
        } else if offset < 256 {
            self.put(
                0x38000000 | fields | base << 5 | (offset as u32) << 12,
                kind.effect(),
            );
        } else {
            self.adjust(16, base, offset, false);
            self.put(0x39000000 | fields | 16 << 5, kind.effect());
        }
    }

    fn spill(&mut self, r: u32, at: usize) {
        self.memory(Transfer::Store, 8, r, SP, at);
    }

    fn saves(&mut self, load: bool, call: bool) {
        let end = self.frame.saved.len();
        let split = end - self.frame.deferred;
        let extra = self.frame.deferred * 8;
        let (start, end, frame) = if call {
            (split, end, extra)
        } else {
            (0, split, self.frame.bytes - extra)
        };
        if frame == 0 {
            return;
        }
        if !load {
            self.adjust(SP, SP, frame, true);
        }
        for pos in (start..end).step_by(2) {
            let a = self.frame.saved[pos];
            let b = self.frame.saved[pos + 1];
            let mut offset = frame - (end - pos) * 8;
            let mut base = SP;
            if offset > 504 {
                self.adjust(16, SP, offset, false);
                base = 16;
                offset = 0;
            }
            self.put(
                0xa9000000
                    | u32::from(load) << 22
                    | ((offset / 8) as u32) << 15
                    | b << 10
                    | base << 5
                    | a,
                Effect::Pair,
            );
            if !load && a == 29 {
                self.adjust(29, base, offset, false);
            }
        }
        if load {
            self.adjust(SP, SP, frame, false);
        }
    }

    fn home(&self, r: Reg) -> Home {
        self.frame.homes[r].unwrap()
    }

    fn source(&self, a: Arg) -> Source {
        match a {
            Num(n) => Source::Literal(n),
            Stack(n) => Source::Address(n + self.frame.outgoing),
            Var(r) => match self.home(r) {
                Home::Cpu(i) => Source::Cpu(i),
                Home::Spill(at) => Source::Stack(at),
            },
        }
    }

    fn assign(&mut self, d: u32, s: Source) {
        match s {
            Source::Cpu(r) => self.mov(d, r),
            Source::Stack(at) => self.memory(Transfer::Load, 8, d, SP, at),
            Source::Address(at) => self.adjust(d, SP, at, false),
            Source::Literal(n) => self.number(d, n),
        }
    }

    fn use_source(&mut self, s: Source, scratch: u32) -> u32 {
        if let Source::Cpu(r) = s {
            r
        } else {
            self.assign(scratch, s);
            scratch
        }
    }

    fn read(&mut self, a: Arg, scratch: u32) -> u32 {
        self.use_source(self.source(a), scratch)
    }

    fn transfer(&mut self, pairs: &[(Home, Source)]) {
        let mut queue = Vec::new();
        for &(d, s) in pairs {
            match d {
                Home::Cpu(r) if s != Source::Cpu(r) => queue.push((r, s)),
                Home::Spill(at) => {
                    let r = self.use_source(s, 12);
                    self.spill(r, at);
                }
                _ => {}
            }
        }
        while !queue.is_empty() {
            if let Some(i) = queue
                .iter()
                .position(|&(r, _)| !queue.iter().any(|&(_, s)| s == Source::Cpu(r)))
            {
                let (d, s) = queue.swap_remove(i);
                self.assign(d, s);
            } else {
                let r = queue[0].0;
                self.mov(17, r);
                for (_, s) in &mut queue {
                    if *s == Source::Cpu(r) {
                        *s = Source::Cpu(17);
                    }
                }
            }
        }
    }

    fn inputs(&mut self, args: &[Option<Reg>]) {
        let pairs = args
            .iter()
            .enumerate()
            .filter_map(|(i, &v)| {
                Some((
                    self.home(v?),
                    if i < 8 {
                        Source::Cpu(i as u32)
                    } else {
                        Source::Stack(self.frame.bytes + (i - 8) * 8)
                    },
                ))
            })
            .collect::<Vec<_>>();
        self.transfer(&pairs);
    }

    fn outputs(&mut self, args: &[Arg], registers: usize) {
        let pairs = args
            .iter()
            .enumerate()
            .map(|(i, &a)| {
                (
                    if i < registers {
                        Home::Cpu(i as u32)
                    } else {
                        Home::Spill((i - registers) * 8)
                    },
                    self.source(a),
                )
            })
            .collect::<Vec<_>>();
        self.transfer(&pairs);
    }

    fn index_base(&mut self, base: Arg, shift: u8) -> u32 {
        if self.search && shift <= 4 && base == Stack(0) && self.frame.outgoing == 0 {
            SP
        } else {
            self.read(base, 12)
        }
    }

    fn access(&mut self, addr: Address, width: usize, r: u32, kind: Transfer) {
        match addr {
            Offset(Stack(index), step) => {
                self.memory(kind, width, r, SP, self.frame.outgoing + index + step)
            }
            Offset(base, step) => {
                let a = self.read(base, 12);
                self.memory(kind, width, r, a, step);
            }
            Index(base, index, shift) => {
                let a = self.index_base(base, shift);
                let b = self.read(index, 13);
                debug_assert!(shift == 0 || 1usize << shift == width);
                let scaled = u32::from(shift != 0);
                self.put(
                    0x38206800
                        | width.trailing_zeros() << 30
                        | (kind as u32) << 22
                        | b << 16
                        | scaled << 12
                        | a << 5
                        | r,
                    kind.effect(),
                );
            }
        }
    }

    fn maths(&mut self, d: u32, op: Alu, a: Arg, b: Arg) {
        if let Some((input, word)) = logical_immediate(d, op, a, b) {
            let x = self.read(input, 12);
            self.put(word | x << 5, Effect::Register);
            return;
        }
        let x = self.read(a, 12);
        match (op, b) {
            (Alu::Add | Alu::Sub, Num(n)) if arithmetic_immediate(b).is_some() => {
                self.adjust(d, x, n as usize, op == Alu::Sub)
            }
            (Alu::Lsl, Num(n)) => {
                let s = n as u32 & 63;
                self.put(
                    0xd3400000 | ((64 - s) & 63) << 16 | (63 - s) << 10 | x << 5 | d,
                    Effect::Register,
                );
            }
            (Alu::Lsr | Alu::Asr, Num(n)) => {
                let base = if op == Alu::Asr {
                    0x9340fc00
                } else {
                    0xd340fc00
                };
                self.put(
                    base | ((n as u32) & 63) << 16 | x << 5 | d,
                    Effect::Register,
                );
            }
            _ => {
                let y = self.read(b, 13);
                let word = match op {
                    Alu::Add => 0x8b000000,
                    Alu::Sub => 0xcb000000,
                    Alu::Mul => 0x9b007c00,
                    Alu::High => 0x9bc07c00,
                    Alu::SHigh => 0x9b407c00,
                    Alu::Carry => {
                        self.put(0xab00001f | y << 16 | x << 5, Effect::Flags);
                        self.put(0x9a9f37e0 | d, Effect::Register);
                        return;
                    }
                    Alu::Div => 0x9ac00800,
                    Alu::SDiv => 0x9ac00c00,
                    Alu::Lsl => 0x9ac02000,
                    Alu::Lsr => 0x9ac02400,
                    Alu::Asr => 0x9ac02800,
                    Alu::And => 0x8a000000,
                    Alu::Or => 0xaa000000,
                    Alu::Xor => 0xca000000,
                };
                self.put(word | y << 16 | x << 5 | d, Effect::Register);
            }
        }
    }

    fn subtract_flags(&mut self, d: u32, Test(cc, a, b): Test) -> Cc {
        let compared = Difference(self.source(a), self.source(b));
        if d == ZERO {
            if let Some(saved) = self.state.reuse(compared, cc) {
                return saved;
            }
        }
        let x = self.read(a, 12);
        let word = if let Some(field) = arithmetic_immediate(b) {
            0xf1000000 | field
        } else {
            let y = self.read(b, 13);
            0xeb000000 | y << 16
        };
        self.put(word | x << 5 | d, Effect::Subtract(compared));
        cc
    }

    fn select(&mut self, d: u32, cc: Cc, left: Arg, right: Arg, op: Alternative) {
        let x = if left == Num(0) {
            ZERO
        } else {
            self.read(left, 12)
        };
        let y = if right == Num(0) {
            ZERO
        } else {
            self.read(right, 13)
        };
        let word = match op {
            Alternative::Same => 0x9a800000,
            Alternative::Increment => 0x9a800400,
            Alternative::Negate => 0xda800400,
        };
        self.put(
            word | y << 16 | bits(cc) << 12 | x << 5 | d,
            Effect::Register,
        );
    }

    fn expr(&mut self, d: u32, op: Expr) {
        match op {
            Expr::Copy(a) => self.assign(d, self.source(a)),
            Expr::Materialize(n) => self.number(d, n),
            Expr::Sibling(suffix) => {
                let name = format!("{}{suffix}", self.name);
                self.relocated(0x90000000 | d, &name, Kind::CodePage21);
                self.relocated(0x91000000 | d << 5 | d, &name, Kind::CodePageOff12);
            }
            Expr::Static(id) => {
                let name = self.image.constants[id].name.clone();
                self.relocated(0x90000000 | d, &name, Kind::Page21);
                self.relocated(0x91000000 | d << 5 | d, &name, Kind::PageOff12);
            }
            Expr::Math(op, a, b) => self.maths(d, op, a, b),
            Expr::SubProduct(c, a, b) => {
                let x = self.read(a, 12);
                let y = self.read(b, 13);
                let z = self.read(c, 14);
                self.put(
                    0x9b008000 | y << 16 | z << 10 | x << 5 | d,
                    Effect::Register,
                );
            }
            Expr::Select(test, left, right, alternate) => {
                let cc = self.subtract_flags(ZERO, test);
                self.select(d, cc, left, right, alternate);
            }
            Expr::Flag(test, n) => {
                let cc = self.subtract_flags(ZERO, test);
                if n == 1 {
                    self.put(0x9a9f07e0 | bits(cc.invert()) << 12 | d, Effect::Register);
                } else {
                    self.number(14, n);
                    self.put(0x9a9f0000 | bits(cc) << 12 | 14 << 5 | d, Effect::Register);
                }
            }
            Expr::Pointer(Offset(arg, step)) => {
                let base = self.read(arg, 12);
                self.adjust(d, base, step, false);
            }
            Expr::Pointer(Index(base, index, shift)) => {
                let a = self.index_base(base, shift);
                let add = if a == SP { 0x8b206000 } else { 0x8b000000 };
                let i = self.read(index, 13);
                self.put(
                    add | i << 16 | u32::from(shift) << 10 | a << 5 | d,
                    Effect::Register,
                );
            }
            Expr::Probe(probe) => self.probe(d, probe),
            Expr::Bitmap {
                base,
                key,
                weights,
                cc,
                wide,
            } => self.events(d, base, ByteTest::Compare(cc, key), Some(weights), wide),
            Expr::Tally { base, test, wide } => self.events(d, base, test, None, wide),
            Expr::Trailing(a) | Expr::Leading(a) => {
                let mut x = self.read(a, 12);
                if matches!(op, Expr::Trailing(_)) {
                    self.put(0xdac00000 | x << 5 | d, Effect::Register);
                    x = d;
                }
                self.put(0xdac01000 | x << 5 | d, Effect::Register);
            }
            Expr::Load(addr, width) => self.access(addr, width, d, Transfer::Load),
            Expr::Extend(a, width) => {
                let r = self.read(a, 12);
                let end = (width * 8 - 1) as u32;
                self.put(0x93400000 | end << 10 | r << 5 | d, Effect::Register);
            }
            Expr::Reverse(a, width) => {
                let r = self.read(a, 12);
                let word = match width {
                    2 => 0x5ac00400,
                    4 => 0x5ac00800,
                    8 => 0xdac00c00,
                    _ => unreachable!(),
                };
                self.put(word | r << 5 | d, Effect::Register);
            }
        }
    }

    fn adjacent(&self, first: &Inst, second: &Inst) -> Option<u32> {
        let transfer = |op: &Inst| match *op {
            Inst::Set(r, Expr::Load(Offset(base, offset), width)) => {
                Some((true, base, offset, width, Var(r)))
            }
            Inst::Store(Offset(base, offset), width, value) => {
                Some((false, base, offset, width, value))
            }
            _ => None,
        };
        let (load, ptr, off, width, a) = transfer(first)?;
        let (read, base, next, w, b) = transfer(second)?;
        if (read, base, w) != (load, ptr, width) || next != off.checked_add(width)? {
            return None;
        }
        let word = match width {
            4 => 0x29000000,
            8 => 0xa9000000,
            _ => return None,
        };
        let data = |v| match self.source(v) {
            Source::Literal(0) if !load => Some(ZERO),
            Source::Cpu(r) => Some(r),
            _ => None,
        };
        let (x, y) = (data(a)?, data(b)?);
        let (n, offset) = match self.source(ptr) {
            Source::Cpu(r) => (r, off),
            Source::Address(k) => (SP, k.checked_add(off)?),
            _ => return None,
        };
        if load && (x == y || x == n) || offset % width != 0 || offset / width > 63 {
            return None;
        }
        Some(word | u32::from(load) << 22 | ((offset / width) as u32) << 15 | y << 10 | n << 5 | x)
    }

    fn signed_load(&mut self, first: &Inst, second: &Inst) -> bool {
        let Inst::Set(r, Expr::Load(addr, width @ (1 | 2 | 4))) = *first else {
            return false;
        };
        let Inst::Set(s, Expr::Extend(Var(source), bytes)) = *second else {
            return false;
        };
        if (r, width) != (source, bytes) || self.frame.live_after_extend.contains(&r) {
            return false;
        }
        let Home::Cpu(d) = self.home(s) else {
            return false;
        };
        self.access(addr, width, d, Transfer::Signed);
        true
    }

    fn reuse_flags(&mut self, first: &Inst, second: &Inst) -> bool {
        let Inst::Set(r, Expr::Math(Alu::Sub, a, b)) = *first else {
            return false;
        };
        let Inst::Set(s, Expr::Select(Test(cc, l, h), left, right, op)) = *second else {
            return false;
        };
        if Var(r) == l || Var(r) == h {
            return false;
        }
        let cond = if (a, b) == (l, h) {
            cc
        } else if (a, b) == (h, l) {
            cc.swap()
        } else {
            return false;
        };
        let (Home::Cpu(x), Home::Cpu(d)) = (self.home(r), self.home(s)) else {
            return false;
        };
        let cond = self.subtract_flags(x, Test(cond, a, b));
        self.select(d, cond, left, right, op);
        true
    }

    fn sequence(&mut self, mut ops: &[Inst]) {
        while let Some((first, tail)) = ops.split_first() {
            if let Some(word) = tail.first().and_then(|next| self.adjacent(first, next)) {
                self.put(word, Effect::Pair);
                ops = &tail[1..];
            } else if tail.first().is_some_and(|next| {
                self.reuse_flags(first, next) || self.search && self.signed_load(first, next)
            }) {
                ops = &tail[1..];
            } else {
                self.step(first);
                ops = tail;
            }
        }
    }

    fn step(&mut self, inst: &Inst) {
        match inst {
            Inst::Set(r, op) => match self.home(*r) {
                Home::Cpu(d) => self.expr(d, *op),
                Home::Spill(at) => {
                    self.expr(15, *op);
                    self.spill(15, at);
                }
            },
            Inst::Store(addr, width, value) => {
                let r = if *value == Num(0) {
                    ZERO
                } else {
                    self.read(*value, 14)
                };
                self.access(*addr, *width, r, Transfer::Store);
            }
            Inst::Call(name, args, results, registers, _) => {
                self.saves(false, true);
                self.outputs(args, *registers);
                self.relocated(0x94000000, name, Kind::Branch26);
                self.inputs(results);
                self.saves(true, true);
            }
        }
    }

    fn jump(&mut self, to: Label, word: u32, cond: bool) {
        self.jumps.push((self.image.text.len(), to, cond));
        self.put(word, Effect::Branch);
    }

    fn conditional(&mut self, test: Test, to: Label) {
        let Test(cc, a, b) = test;
        if b == Num(0) && matches!(cc, Cc::Eq | Cc::Ne) {
            let r = self.read(a, 12);
            self.jump(to, 0xb4000000 | u32::from(cc == Cc::Ne) << 24 | r, true);
        } else {
            let cond = self.subtract_flags(ZERO, test);
            self.jump(to, 0x54000000 | bits(cond), true);
        }
    }

    fn exit(&mut self, term: &Exit, next: Option<Label>) -> bool {
        let to = match *term {
            Exit::Jump(to) if Some(to) == next => return true,
            Exit::Jump(to) => to,
            Exit::If(Test(cc, a, b), yes, no) => {
                if Some(yes) == next {
                    self.conditional(Test(cc.invert(), a, b), no);
                    return true;
                }
                self.conditional(Test(cc, a, b), yes);
                if Some(no) == next {
                    return true;
                }
                no
            }
            Exit::Trap => {
                self.put(0xd4200000, Effect::Boundary);
                return false;
            }
            Exit::Return(ref args) => {
                self.outputs(args, 8);
                self.saves(true, false);
                self.put(0xd65f03c0, Effect::Boundary);
                return false;
            }
        };
        self.jump(to, 0x14000000, false);
        false
    }

    fn resolve(&mut self, labels: &[usize]) -> Result<(), String> {
        for &(at, id, cond) in &self.jumps {
            let delta = (labels[id] as i64 - at as i64) / 4;
            let (bits, shift) = if cond { (19, 5) } else { (26, 0) };
            let limit = 1i64 << (bits - 1);
            if !(-limit..limit).contains(&delta) {
                return Err("branch outside AArch64 displacement range".into());
            }
            let dst = &mut self.image.text[at..at + 4];
            let word = u32::from_le_bytes(dst[..].try_into().unwrap());
            let fixup = ((delta as u32) & ((1 << bits) - 1)) << shift;
            dst.copy_from_slice(&(word | fixup).to_le_bytes());
        }
        Ok(())
    }
}

pub fn function(image: &mut Object, body: Body) -> Result<(), String> {
    observe(image, body, |_, _, _, _| {})
}

pub(super) fn observe(
    image: &mut Object,
    mut body: Body,
    mut block: impl FnMut(Label, &Exit, Option<Label>, usize),
) -> Result<(), String> {
    prepare(&mut body, false);
    encode(image, body, None, |i, b, next, n, _| {
        block(i, &b.end, next, n)
    })
}

pub(super) fn prepare(body: &mut Body, search: bool) {
    super::simplify::optimize(body, search);
    super::thread::run(body);
    super::select::run(body);
}

fn loads(b: &Block) -> impl Iterator<Item = Reg> + '_ {
    b.ops.iter().filter_map(|op| match op {
        Inst::Set(
            r,
            Expr::Load(..) | Expr::Probe(_) | Expr::Bitmap { .. } | Expr::Tally { .. },
        ) => Some(*r),
        _ => None,
    })
}

fn memory_instructions(text: &[u8]) -> usize {
    text.as_chunks::<4>()
        .0
        .iter()
        .filter(|word| u32::from_le_bytes(**word) & 0x0a00_0000 == 0x0800_0000)
        .count()
}

#[derive(Default)]
struct Cost {
    sizes: Vec<usize>,
    reads: Vec<(Label, Reg)>,
    stack: usize,
}

impl Cost {
    fn measure(
        image: &mut Object,
        body: Body,
        checked: &checked::Branches,
    ) -> Result<Self, String> {
        let mut cost = Self {
            sizes: vec![0; body.blocks.len()],
            ..Self::default()
        };
        encode(image, body, Some(checked), |i, b, _, size, stack| {
            if cost.sizes.len() <= i {
                cost.sizes.resize(i + 1, 0);
            }
            cost.sizes[i] = size;
            cost.stack = stack;
            cost.reads.extend(loads(b).map(|r| (i, r)));
        })?;
        cost.reads.sort_unstable();
        Ok(cost)
    }

    fn accepts(
        &self,
        candidate: &Self,
        same_blocks: bool,
        forwarded: Option<&std::collections::BTreeSet<(Label, Reg)>>,
    ) -> bool {
        candidate.stack <= self.stack
            && match forwarded {
                Some(removed) => {
                    candidate.reads.len() + removed.len() == self.reads.len()
                        && self
                            .reads
                            .iter()
                            .filter(|id| !removed.contains(id))
                            .eq(&candidate.reads)
                }
                None => candidate.reads == self.reads,
            }
            && (!same_blocks
                || (candidate.sizes.len() == self.sizes.len()
                    && candidate.sizes.iter().zip(&self.sizes).all(|(a, b)| a <= b)))
    }
}

fn trial_layout(image: &mut Object, body: &Body) -> Option<(usize, usize)> {
    let mut candidate = body.clone();
    prepare_search(&mut candidate);
    let checked = finish_search(&mut candidate);
    let mut trial = Object {
        constants: std::mem::take(&mut image.constants),
        ..Default::default()
    };
    let cost = Cost::measure(&mut trial, candidate, &checked);
    image.constants = trial.constants;
    cost.ok().map(|cost| (trial.text.len(), cost.stack))
}

pub(super) fn reduces_frame(image: &mut Object, original: &Body, expanded: &Body) -> bool {
    matches!((trial_layout(image, original), trial_layout(image, expanded)),
        (Some((bytes, frame)), Some((size, stack))) if stack < frame && size <= 2 * bytes)
}

pub(super) fn cheaper_call(
    image: &mut Object,
    caller: &Body,
    callee: &Body,
    proposal: &Body,
) -> bool {
    matches!((trial_layout(image, caller), trial_layout(image, callee), trial_layout(image, proposal)),
        (Some((outer, x)), Some((inner, y)), Some((bytes, frame))) if bytes < outer + inner && frame <= x + y)
}

pub(super) fn cheaper_projection(image: &mut Object, original: &Body, projected: &Body) -> bool {
    matches!((trial_layout(image, original), trial_layout(image, projected)),
        (Some((bytes, frame)), Some((size, stack))) if size < bytes && stack <= frame)
}

fn prepare_search(body: &mut Body) {
    super::ssa::run(body, true);
    prepare(body, true);
}

fn finish_search(body: &mut Body) -> checked::Branches {
    stream::run(body);
    checked::sink(body)
}

fn replace_function(image: &mut Object, at: usize, refs: usize, trial: Object) {
    image.functions.last_mut().unwrap().size = trial.text.len();
    image.text.truncate(at);
    image.text.extend_from_slice(&trial.text);
    image.relocations.truncate(refs);
    image
        .relocations
        .extend(trial.relocations.into_iter().map(|mut r| {
            r.offset += at;
            r
        }));
}

pub(super) fn search(image: &mut Object, mut body: Body) -> Result<(), String> {
    let eligible = |b: &Body| b.frame > 0 && b.registers <= 2048 && b.blocks.len() <= 384;
    let mut alternative = if eligible(&body) {
        super::promote::partial(body.clone())
    } else {
        None
    };
    let retry =
        alternative.is_none() && eligible(&body) && super::promote::private_words(&mut body);
    let at = image.text.len();
    let refs = image.relocations.len();
    prepare_search(&mut body);
    if retry && eligible(&body) {
        let mut clean = body.clone();
        super::inline::compact(&mut clean);
        alternative = super::promote::fields(clean);
    }
    let stack = select(image, body)?;
    let Some(mut candidate) = alternative else {
        return Ok(());
    };
    let mut trial = Object {
        constants: std::mem::take(&mut image.constants),
        ..Default::default()
    };
    prepare_search(&mut candidate);
    let proposed = select(&mut trial, candidate);
    image.constants = std::mem::take(&mut trial.constants);
    let current = &image.text[at..];
    if proposed.is_ok_and(|size| size <= stack)
        && trial.text.len() <= current.len()
        && memory_instructions(&trial.text) < memory_instructions(current)
    {
        replace_function(image, at, refs, trial);
    }
    Ok(())
}

fn select(image: &mut Object, mut body: Body) -> Result<usize, String> {
    let checked = finish_search(&mut body);
    let linear = super::region::rewrite(&body);
    let branches = super::partition::rewrite(linear.as_ref().unwrap_or(&body));
    let same_blocks = branches.is_none();
    let addresses =
        super::region::addresses(branches.as_ref().or(linear.as_ref()).unwrap_or(&body));
    let latest = addresses
        .as_ref()
        .or(branches.as_ref())
        .or(linear.as_ref())
        .unwrap_or(&body);
    let (mut forwarded, removed) = super::region::forward(latest).unzip();
    if let Some(b) = forwarded.as_mut().filter(|b| b.frame > 0) {
        super::simplify::run(b);
    }
    let local = forwarded.as_ref().unwrap_or(latest);
    let bounded = super::bounds::rewrite(local);
    let (projected, mut replaced) = bounded
        .as_ref()
        .filter(|b| b.frame > 0)
        .and_then(super::region::forward)
        .unzip();
    if let (Some(replaced), Some(removed)) = (&mut replaced, &removed) {
        replaced.extend(removed);
    }
    let projected = projected.map(|b| super::bounds::rewrite(&b).unwrap_or(b));
    let (joined, mut omitted) = super::region::joined(local).unzip();
    if let (Some(omitted), Some(removed)) = (&mut omitted, &removed) {
        omitted.extend(removed);
    }
    let reduced = joined
        .as_ref()
        .and_then(super::bounds::rewrite)
        .map(|b| super::region::rewrite(&b).unwrap_or(b));
    if linear.is_none()
        && addresses.is_none()
        && branches.is_none()
        && forwarded.is_none()
        && bounded.is_none()
        && joined.is_none()
    {
        let mut stack = 0;
        encode(image, body, Some(&checked), |_, _, _, _, n| stack = n)?;
        return Ok(stack);
    }
    let at = image.text.len();
    let refs = image.relocations.len();
    let baseline = Cost::measure(image, body, &checked)?;
    let mut stack = baseline.stack;
    let mut reused = false;
    for (candidate, same_blocks, omit, narrowed, extra) in [
        (linear, true, None, false, false),
        (branches, false, None, false, false),
        (addresses, same_blocks, None, false, false),
        (forwarded, same_blocks, removed.as_ref(), false, false),
        (bounded, false, removed.as_ref(), true, false),
        (projected, false, replaced.as_ref(), true, true),
        (joined, same_blocks, omitted.as_ref(), false, true),
        (reduced, false, omitted.as_ref(), true, true),
    ] {
        let Some(proposal) = candidate else {
            continue;
        };
        let mut trial = Object {
            constants: std::mem::take(&mut image.constants),
            ..Default::default()
        };
        let produced = Cost::measure(&mut trial, proposal, &checked);
        image.constants = std::mem::take(&mut trial.constants);
        let Ok(cost) = produced else { continue };
        let current = &image.text[at..];
        if trial.text.len() > current.len() || !baseline.accepts(&cost, same_blocks, omit) {
            continue;
        }
        if !extra && (narrowed || omit.is_none()) && trial.text.len() == current.len() {
            continue;
        }
        if narrowed || omit.is_some() {
            let before = memory_instructions(current);
            let after = memory_instructions(&trial.text);
            if cost.stack > stack
                || after > before
                || (omit.is_some() && (!reused || extra) && after == before)
            {
                continue;
            }
        }
        reused |= omit.is_some();
        stack = cost.stack;
        replace_function(image, at, refs, trial);
    }
    Ok(stack)
}

fn encode(
    image: &mut Object,
    mut body: Body,
    search: Option<&checked::Branches>,
    mut block: impl FnMut(Label, &Block, Option<Label>, usize, usize),
) -> Result<(), String> {
    let pairs = search
        .map(|_| checked::pairs(&mut body))
        .unwrap_or_default();
    let order = body.order();
    let frame = Frame::allocate(&mut body, &order, search.is_some());
    if body.local_arrays && frame.bytes > 4096 {
        return Err(format!(
            "local_array frame for '{}' exceeds 4096 bytes after register allocation",
            body.name
        ));
    }
    let offset = image.text.len();
    let name = std::mem::take(&mut body.name);
    let mut output = Emit {
        name: &name,
        image,
        frame,
        jumps: Vec::new(),
        state: State::default(),
        search: search.is_some(),
    };
    for (i, bits) in body.input_bits.into_iter().enumerate() {
        if bits < 64 {
            let r = i as u32;
            let end = u32::from(bits) - 1;
            output.put(0xd3400000 | end << 10 | r << 5 | r, Effect::Register);
        }
    }
    output.saves(false, false);
    output.inputs(&body.params);
    let mut labels = vec![0; body.blocks.len()];
    let mut incoming = vec![0; body.blocks.len()];
    for &i in &order {
        for j in body.blocks[i].end.targets() {
            incoming[j] += 1;
        }
    }
    let tables = search
        .map(|_| rows::place(&mut body, &order, &incoming))
        .unwrap_or_default();
    let mut fallthrough = false;
    let mut pending = None;
    for (i, &id) in order.iter().enumerate() {
        labels[id] = output.image.text.len();
        let b = &body.blocks[id];
        output
            .state
            .enter(fallthrough, incoming[id], b.ops.is_empty());
        let next = order.get(i + 1).copied();
        let fused = search.and_then(|branches| {
            if pending.is_none() && !branches.contains(&id) && !pairs.contains(&id) {
                return None;
            }
            let following = next
                .filter(|&j| pairs.contains(&id) && incoming[j] == 1)
                .map(|j| &body.blocks[j]);
            output.checked_branch(b, next, following, &mut pending)
        });
        fallthrough = fused.unwrap_or_else(|| {
            output.sequence(&b.ops);
            if let Some(&table) = tables.get(&id) {
                output.score_rows(table);
            }
            output.exit(&b.end, next)
        });
        let start = if i == 0 { offset } else { labels[id] };
        block(
            id,
            b,
            next,
            output.image.text.len() - start,
            output.frame.bytes,
        );
    }
    output.resolve(&labels)?;
    image.functions.push(Symbol {
        name,
        public: body.public,
        offset,
        size: image.text.len() - offset,
    });
    Ok(())
}

#[cfg(test)]
mod tests;
