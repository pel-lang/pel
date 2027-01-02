use std::collections::BTreeSet;

pub type Reg = usize;
pub type Label = usize;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Arg {
    Var(Reg),
    Num(u64),
    Stack(usize),
}

pub use Arg::{Num, Stack, Var};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Alu {
    Add,
    Sub,
    Mul,
    High,
    SHigh,
    Carry,
    Div,
    SDiv,
    And,
    Or,
    Xor,
    Lsl,
    Lsr,
    Asr,
}

pub(crate) use crate::ir::Comparison as Cc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Test(pub Cc, pub Arg, pub Arg);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Address {
    Offset(Arg, usize),
    Index(Arg, Arg, u8),
}

pub use Address::{Index, Offset};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Alternative {
    Same,
    Increment,
    Negate,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Probe {
    pub cc: Cc,
    pub masked: bool,
    pub a: Arg,
    pub b: Arg,
    pub scalar: bool,
    pub width: usize,
}

impl Probe {
    pub const BYTES: usize = 64;
    pub const MASK_BYTES: usize = 16;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ByteTest {
    Compare(Cc, Arg),
    Class(crate::range::scan::Mapping),
    Prepared(crate::range::score::Score),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Expr {
    Probe(Probe),
    Bitmap {
        base: Arg,
        key: Arg,
        weights: Arg,
        cc: Cc,
        wide: bool,
    },
    Tally {
        base: Arg,
        test: ByteTest,
        wide: bool,
    },
    Trailing(Arg),
    Leading(Arg),
    Copy(Arg),
    Materialize(u64),
    Static(usize),
    Sibling(&'static str),
    Math(Alu, Arg, Arg),
    Flag(Test, u64),
    Select(Test, Arg, Arg, Alternative),
    SubProduct(Arg, Arg, Arg),
    Pointer(Address),
    Load(Address, usize),
    Reverse(Arg, usize),
    Extend(Arg, usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inst {
    Set(Reg, Expr),
    Store(Address, usize, Arg),
    Call(
        String,
        Vec<Arg>,
        Vec<Option<Reg>>,
        usize,
        Option<(Label, usize)>,
    ),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum Exit {
    #[default]
    Trap,
    Jump(Label),
    If(Test, Label, Label),
    Return(Vec<Arg>),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Block {
    pub ops: Vec<Inst>,
    pub end: Exit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Body {
    pub name: String,
    pub public: bool,
    pub params: Vec<Option<Reg>>,
    pub(super) fresh: Vec<super::slices::Fresh>,
    pub input_bits: [u8; 8],
    pub blocks: Vec<Block>,
    pub frame: usize,
    pub(super) allocation_ends: Vec<usize>,
    pub local_arrays: bool,
    pub registers: usize,
    pub at: Label,
}

impl Address {
    pub fn visit(&mut self, f: &mut impl FnMut(&mut Arg)) {
        match self {
            Offset(a, _) => f(a),
            Index(a, b, _) => {
                f(a);
                f(b);
            }
        }
    }
}

impl Expr {
    pub fn visit(&mut self, f: &mut impl FnMut(&mut Arg)) {
        match self {
            Self::Static(_) | Self::Sibling(_) | Self::Materialize(_) => {}
            Self::Probe(probe) => {
                f(&mut probe.a);
                f(&mut probe.b);
            }
            Self::Bitmap {
                base, key, weights, ..
            } => {
                f(base);
                f(key);
                f(weights);
            }
            Self::Tally { base, test, .. } => {
                f(base);
                if let ByteTest::Compare(_, key) = test {
                    f(key);
                }
            }
            Self::Copy(a)
            | Self::Extend(a, _)
            | Self::Reverse(a, _)
            | Self::Trailing(a)
            | Self::Leading(a) => f(a),
            Self::Math(_, a, b) | Self::Flag(Test(_, a, b), _) => {
                f(a);
                f(b);
            }
            Self::Select(Test(_, a, b), x, y, _) => {
                f(a);
                f(b);
                f(x);
                f(y);
            }
            Self::SubProduct(a, b, c) => {
                f(a);
                f(b);
                f(c);
            }
            Self::Pointer(ptr) | Self::Load(ptr, _) => ptr.visit(f),
        }
    }
}

impl Inst {
    pub fn visit(&mut self, f: &mut impl FnMut(&mut Arg)) {
        match self {
            Self::Set(_, op) => op.visit(f),
            Self::Store(ptr, _, value) => {
                ptr.visit(f);
                f(value);
            }
            Self::Call(_, args, ..) => args.iter_mut().for_each(f),
        }
    }

    pub fn defs(&self, mut f: impl FnMut(Reg)) {
        match self {
            Self::Set(d, _) => f(*d),
            Self::Call(_, _, results, ..) => results.iter().flatten().copied().for_each(f),
            Self::Store(..) => {}
        }
    }
}

impl Exit {
    pub fn visit(&mut self, f: &mut impl FnMut(&mut Arg)) {
        match self {
            Self::Trap | Self::Jump(_) => {}
            Self::If(Test(_, a, b), _, _) => {
                f(a);
                f(b);
            }
            Self::Return(args) => args.iter_mut().for_each(f),
        }
    }

    pub fn targets(&self) -> impl Iterator<Item = Label> {
        match *self {
            Self::Jump(l) => [Some(l), None],
            Self::If(_, a, b) => [Some(a), Some(b)],
            _ => [None, None],
        }
        .into_iter()
        .flatten()
    }
}

impl Body {
    pub fn new(name: &str, public: bool) -> Self {
        Self {
            name: name.into(),
            public,
            params: vec![],
            fresh: vec![],
            input_bits: [64; 8],
            blocks: vec![Block::default()],
            frame: 0,
            allocation_ends: vec![],
            local_arrays: false,
            registers: 0,
            at: 0,
        }
    }

    pub fn reg(&mut self) -> Reg {
        let r = self.registers;
        self.registers += 1;
        r
    }

    pub fn argument(&mut self) -> Arg {
        let r = self.reg();
        self.params.push(Some(r));
        Var(r)
    }

    pub fn parameter(&mut self, bytes: usize) -> Arg {
        let slot = self.params.len();
        let raw = self.argument();
        if self.public && bytes < 8 {
            let bits = bytes * 8;
            if let Some(width) = self.input_bits.get_mut(slot) {
                *width = bits as u8;
            } else {
                return self.math(Alu::And, raw, Num((1 << bits) - 1));
            }
        }
        raw
    }

    pub fn space(&mut self, bytes: usize) -> Arg {
        let here = self.frame;
        self.frame += bytes.next_multiple_of(8);
        if bytes != 0 {
            self.allocation_ends.push(self.frame);
        }
        Stack(here)
    }

    pub fn block(&mut self) -> Label {
        self.blocks.push(Block::default());
        self.blocks.len() - 1
    }

    pub fn push(&mut self, inst: Inst) {
        self.blocks[self.at].ops.push(inst);
    }

    pub fn end(&mut self, end: Exit) {
        self.blocks[self.at].end = end;
    }

    pub fn require(&mut self, test: Test) {
        let next = self.block();
        let trap = self.block();
        self.end(Exit::If(test, next, trap));
        self.at = next;
    }

    pub fn set(&mut self, r: Reg, op: Expr) {
        self.push(Inst::Set(r, op));
    }

    pub fn value(&mut self, op: Expr) -> Arg {
        let r = self.reg();
        self.set(r, op);
        Var(r)
    }

    pub fn math(&mut self, op: Alu, a: Arg, b: Arg) -> Arg {
        self.value(Expr::Math(op, a, b))
    }

    pub fn offset(&mut self, base: Arg, offset: usize) -> Arg {
        if offset == 0 {
            base
        } else if let Stack(i) = base {
            Stack(i + offset)
        } else {
            self.value(Expr::Pointer(Offset(base, offset)))
        }
    }

    pub fn index(&mut self, base: Arg, n: Arg, stride: usize) -> Arg {
        if stride.is_power_of_two() {
            self.value(Expr::Pointer(Index(base, n, stride.trailing_zeros() as u8)))
        } else {
            let bytes = self.math(Alu::Mul, n, Num(stride as u64));
            self.math(Alu::Add, base, bytes)
        }
    }

    pub fn load(&mut self, base: Arg, at: usize, width: usize) -> Arg {
        self.value(Expr::Load(Offset(base, at), width))
    }

    pub fn store(&mut self, base: Arg, at: usize, width: usize, value: Arg) {
        self.push(Inst::Store(Offset(base, at), width, value));
    }

    pub fn call(&mut self, name: &str, args: Vec<Arg>, results: &[Reg]) {
        self.call_with(name, args, results, 8);
    }

    pub fn call_with(&mut self, name: &str, args: Vec<Arg>, results: &[Reg], registers: usize) {
        self.call_at(name, args, results, registers, None);
    }

    pub fn call_at(
        &mut self,
        name: &str,
        args: Vec<Arg>,
        results: &[Reg],
        registers: usize,
        at: Option<(Label, usize)>,
    ) {
        let registers = registers.min(args.len());
        self.push(Inst::Call(
            name.to_owned(),
            args,
            results.iter().map(|&r| Some(r)).collect(),
            registers,
            at,
        ));
    }

    pub fn invoke(&mut self, name: &str, args: Vec<Arg>) -> Arg {
        let r = self.reg();
        self.call(name, args, &[r]);
        Var(r)
    }

    pub fn order(&self) -> Vec<Label> {
        let mut seen = BTreeSet::new();
        let mut order = Vec::new();
        let mut todo = vec![0];
        while let Some(i) = todo.pop() {
            if seen.insert(i) {
                order.push(i);
                match self.blocks[i].end {
                    Exit::If(_, y, n) => {
                        todo.push(n);
                        todo.push(y);
                    }
                    Exit::Jump(j) => todo.push(j),
                    _ => {}
                }
            }
        }
        order
    }
}
