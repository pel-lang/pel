use super::allocate::{Frame, Home};
use super::machine::*;
use crate::object::{Kind, Object, Relocation, Symbol};

const SP: u32 = 31;
const ZERO: u32 = 31;

pub(super) fn arithmetic_immediate(arg: Arg) -> Option<u32> {
    match arg {
        Num(n) if n < 4096 => Some((n as u32) << 10),
        Num(n) if n < 1 << 24 && n.is_multiple_of(4096) => Some(1 << 22 | ((n >> 12) as u32) << 10),
        _ => None,
    }
}

fn bits(cond: Cc) -> u32 {
    match cond {
        Cc::Eq => 0,
        Cc::Ne => 1,
        Cc::Hs => 2,
        Cc::Lo => 3,
        Cc::Hi => 8,
        Cc::Ls => 9,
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
    image: &'a mut Object,
    frame: Frame,
    jumps: Vec<(usize, Label, bool)>,
}

impl Emit<'_> {
    fn put(&mut self, word: u32) {
        self.image.text.extend(word.to_le_bytes());
    }

    fn relocated(&mut self, word: u32, name: &str, kind: Kind) {
        self.image.relocations.push(Relocation {
            offset: self.image.text.len(),
            name: name.into(),
            kind,
        });
        self.put(word);
    }

    fn mov(&mut self, d: u32, a: u32) {
        if d != a {
            self.put(0xaa0003e0 | a << 16 | d);
        }
    }

    fn number(&mut self, d: u32, n: u64) {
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
            self.put(op | (i as u32) << 21 | u32::from(imm) << 5 | d);
            op = 0xf2800000;
        }
    }

    fn adjust(&mut self, d: u32, base: u32, offset: usize, subtract: bool) {
        if offset > 0xff_ffff {
            let op = if subtract { 0xcb206000 } else { 0x8b206000 };
            self.number(16, offset as u64);
            self.put(op | 16 << 16 | base << 5 | d);
            return;
        }
        let mut n = offset;
        let mut a = base;
        let op = if subtract { 0xd1000000 } else { 0x91000000 };
        while n >= 4096 {
            let count = (n >> 12).min(4095);
            self.put(op | 1 << 22 | (count as u32) << 10 | a << 5 | d);
            a = d;
            n -= count << 12;
        }
        if n != 0 || a != d {
            self.put(op | (n as u32) << 10 | a << 5 | d);
        }
    }

    fn memory(&mut self, load: bool, width: usize, r: u32, base: u32, offset: usize) {
        let fields = width.trailing_zeros() << 30 | u32::from(load) << 22 | r;
        if offset.is_multiple_of(width) && offset / width < 4096 {
            self.put(0x39000000 | fields | base << 5 | ((offset / width) as u32) << 10);
        } else if offset < 256 {
            self.put(0x38000000 | fields | base << 5 | (offset as u32) << 12);
        } else {
            self.adjust(16, base, offset, false);
            self.put(0x39000000 | fields | 16 << 5);
        }
    }

    fn spill(&mut self, r: u32, at: usize) {
        self.memory(false, 8, r, SP, at);
    }

    fn saves(&mut self, load: bool) {
        let frame = self.frame.bytes;
        if !load {
            self.adjust(SP, SP, frame, true);
        }
        for pos in (0..self.frame.saved.len()).step_by(2) {
            let a = self.frame.saved[pos];
            let b = self.frame.saved[pos + 1];
            let mut offset = frame - (self.frame.saved.len() - pos) * 8;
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
            Source::Stack(at) => self.memory(true, 8, d, SP, at),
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

    fn access(&mut self, addr: Address, width: usize, r: u32, load: bool) {
        match addr {
            Offset(Stack(index), step) => {
                self.memory(load, width, r, SP, self.frame.outgoing + index + step)
            }
            Offset(base, step) => {
                let a = self.read(base, 12);
                self.memory(load, width, r, a, step);
            }
            Index(base, index, shift) => {
                let a = self.read(base, 12);
                let b = self.read(index, 13);
                debug_assert!(shift == 0 || 1usize << shift == width);
                let scaled = u32::from(shift != 0);
                self.put(
                    0x38206800
                        | width.trailing_zeros() << 30
                        | u32::from(load) << 22
                        | b << 16
                        | scaled << 12
                        | a << 5
                        | r,
                );
            }
        }
    }

    fn maths(&mut self, d: u32, op: Alu, a: Arg, b: Arg) {
        let x = self.read(a, 12);
        match (op, b) {
            (Alu::Add | Alu::Sub, Num(n)) if arithmetic_immediate(b).is_some() => {
                self.adjust(d, x, n as usize, op == Alu::Sub)
            }
            (Alu::Lsl, Num(n)) => {
                let s = n as u32 & 63;
                self.put(0xd3400000 | ((64 - s) & 63) << 16 | (63 - s) << 10 | x << 5 | d);
            }
            (Alu::Lsr, Num(n)) => self.put(0xd340fc00 | ((n as u32) & 63) << 16 | x << 5 | d),
            (Alu::And, Num(n))
                if n != 0 && n != u64::MAX && n.wrapping_add(1).is_power_of_two() =>
            {
                self.put(0x92400000 | (n.trailing_ones() - 1) << 10 | x << 5 | d)
            }
            _ => {
                let y = self.read(b, 13);
                let word = match op {
                    Alu::Add => 0x8b000000,
                    Alu::Sub => 0xcb000000,
                    Alu::Mul => 0x9b007c00,
                    Alu::High => 0x9bc07c00,
                    Alu::Carry => {
                        self.put(0xab00001f | y << 16 | x << 5);
                        self.put(0x9a9f37e0 | d);
                        return;
                    }
                    Alu::Div => 0x9ac00800,
                    Alu::Lsl => 0x9ac02000,
                    Alu::Lsr => 0x9ac02400,
                    Alu::And => 0x8a000000,
                    Alu::Or => 0xaa000000,
                    Alu::Xor => 0xca000000,
                };
                self.put(word | y << 16 | x << 5 | d);
            }
        }
    }

    fn subtract_flags(&mut self, d: u32, a: Arg, b: Arg) {
        let x = self.read(a, 12);
        if let Some(field) = arithmetic_immediate(b) {
            self.put(0xf1000000 | field | x << 5 | d);
        } else {
            let y = self.read(b, 13);
            self.put(0xeb000000 | y << 16 | x << 5 | d);
        }
    }

    fn compare(&mut self, a: Arg, b: Arg) {
        self.subtract_flags(ZERO, a, b);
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
        self.put(word | y << 16 | bits(cc) << 12 | x << 5 | d);
    }

    fn expr(&mut self, d: u32, op: Expr) {
        match op {
            Expr::Copy(a) => self.assign(d, self.source(a)),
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
                self.put(0x9b008000 | y << 16 | z << 10 | x << 5 | d);
            }
            Expr::Select(Test(cc, a, b), left, right, alternate) => {
                self.compare(a, b);
                self.select(d, cc, left, right, alternate);
            }
            Expr::Flag(Test(cc, a, b), n) => {
                self.compare(a, b);
                if n == 1 {
                    self.put(0x9a9f07e0 | bits(cc.invert()) << 12 | d);
                } else {
                    self.number(14, n);
                    self.put(0x9a9f0000 | bits(cc) << 12 | 14 << 5 | d);
                }
            }
            Expr::Pointer(Offset(arg, step)) => {
                let base = self.read(arg, 12);
                self.adjust(d, base, step, false);
            }
            Expr::Pointer(Index(base, index, shift)) => {
                let a = self.read(base, 12);
                let i = self.read(index, 13);
                self.put(0x8b000000 | i << 16 | u32::from(shift) << 10 | a << 5 | d);
            }
            Expr::Load(addr, width) => self.access(addr, width, d, true),
            Expr::Reverse(a, width) => {
                let r = self.read(a, 12);
                let word = match width {
                    2 => 0x5ac00400,
                    4 => 0x5ac00800,
                    8 => 0xdac00c00,
                    _ => unreachable!(),
                };
                self.put(word | r << 5 | d);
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
        self.subtract_flags(x, a, b);
        self.select(d, cond, left, right, op);
        true
    }

    fn sequence(&mut self, mut ops: &[Inst]) {
        while let Some((first, tail)) = ops.split_first() {
            if let Some(word) = tail.first().and_then(|next| self.adjacent(first, next)) {
                self.put(word);
                ops = &tail[1..];
            } else if tail
                .first()
                .is_some_and(|next| self.reuse_flags(first, next))
            {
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
                self.access(*addr, *width, r, false);
            }
            Inst::Call(name, args, results, registers, _) => {
                self.outputs(args, *registers);
                self.relocated(0x94000000, name, Kind::Branch26);
                self.inputs(results);
            }
        }
    }

    fn jump(&mut self, to: Label, word: u32, cond: bool) {
        self.jumps.push((self.image.text.len(), to, cond));
        self.put(word);
    }

    fn conditional(
        &mut self,
        test: Test,
        to: Label,
        flags: Option<(Arg, Arg)>,
    ) -> Option<(Arg, Arg)> {
        let Test(cc, a, b) = test;
        if let Some((x, y)) = flags {
            if (a, b) == (x, y) || (a, b) == (y, x) {
                let cond = if a == x { cc } else { cc.swap() };
                self.jump(to, 0x54000000 | bits(cond), true);
                return flags;
            }
        }
        if b == Num(0) && matches!(cc, Cc::Eq | Cc::Ne) {
            let r = self.read(a, 12);
            self.jump(to, 0xb4000000 | u32::from(cc == Cc::Ne) << 24 | r, true);
            None
        } else {
            self.compare(a, b);
            self.jump(to, 0x54000000 | bits(cc), true);
            Some((a, b))
        }
    }

    fn exit(
        &mut self,
        term: &Exit,
        next: Option<Label>,
        flags: Option<(Arg, Arg)>,
    ) -> Option<(Arg, Arg)> {
        let to = match *term {
            Exit::Jump(to) if Some(to) == next => return flags,
            Exit::Jump(to) => to,
            Exit::If(Test(cc, a, b), yes, no) => {
                if Some(yes) == next {
                    return self.conditional(Test(cc.invert(), a, b), no, flags);
                }
                let compared = self.conditional(Test(cc, a, b), yes, flags);
                if Some(no) == next {
                    return compared;
                }
                no
            }
            Exit::Trap => {
                self.put(0xd4200000);
                return None;
            }
            Exit::Return(ref args) => {
                self.outputs(args, 8);
                self.saves(true);
                self.put(0xd65f03c0);
                return None;
            }
        };
        self.jump(to, 0x14000000, false);
        None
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

pub fn function(image: &mut Object, mut body: Body) -> Result<(), String> {
    super::simplify::run(&mut body);
    super::thread::run(&mut body);
    super::choose::run(&mut body);
    let order = body.order();
    let frame = Frame::allocate(&mut body, &order);
    let offset = image.text.len();
    let mut output = Emit {
        image,
        frame,
        jumps: Vec::new(),
    };
    output.saves(false);
    output.inputs(&body.params);
    let mut labels = vec![0; body.blocks.len()];
    let mut incoming = vec![0; body.blocks.len()];
    for &i in &order {
        for j in body.blocks[i].end.targets() {
            incoming[j] += 1;
        }
    }
    let mut flags = None;
    for (i, &id) in order.iter().enumerate() {
        labels[id] = output.image.text.len();
        let b = &body.blocks[id];
        if incoming[id] != 1 || !b.ops.is_empty() {
            flags = None;
        }
        output.sequence(&b.ops);
        flags = output.exit(&b.end, order.get(i + 1).copied(), flags);
    }
    output.resolve(&labels)?;
    image.functions.push(Symbol {
        name: body.name,
        public: body.public,
        offset,
        size: image.text.len() - offset,
    });
    Ok(())
}
