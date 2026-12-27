use super::super::machine::*;
use super::{single, Writer};
use crate::range::transfer::{Scalar, Source, Span, Transfer};

const BYTES: usize = 32;

impl Writer<'_, '_> {
    fn scalar(&mut self, value: Scalar) -> Arg {
        match value {
            Scalar::Literal(n) => Num(n),
            Scalar::Slot(p) => self.read(p)[0],
        }
    }

    fn guard(&mut self, test: Test, fallback: Label) {
        let next = self.b.block();
        self.b.end(Exit::If(test, next, fallback));
        self.b.at = next;
    }

    fn span(&mut self, span: Span, high: Arg, fallback: Label) -> Arg {
        let [base, length] = self.read(span.storage);
        self.guard(Test(Cc::Ls, high, length), fallback);
        if let Some(value) = span.offset {
            let off = self.scalar(value);
            let remaining = self.b.math(Alu::Sub, length, high);
            self.guard(Test(Cc::Ls, off, remaining), fallback);
            self.b.index(base, off, span.unit.width())
        } else {
            base
        }
    }

    fn repeat_word(&mut self, scalar: Scalar, width: usize) -> Arg {
        let value = self.scalar(scalar);
        if width == 8 {
            return value;
        }
        let mask = (1u64 << (width * 8)) - 1;
        let x = self.b.math(Alu::And, value, Num(mask));
        self.b.math(Alu::Mul, x, Num(u64::MAX / mask))
    }

    pub(super) fn transfer(&mut self, op: Transfer, fallback: Label) {
        let it = op.iteration;
        let width = op.output.unit.width();
        let step = Num((BYTES / width) as u64);
        let (lo, hi) = (self.v(it.low), self.v(it.high));
        self.guard(Test(Cc::Lo, lo, hi), fallback);
        let count = self.b.math(Alu::Sub, hi, lo);
        self.guard(Test(Cc::Hs, count, step), fallback);
        let out = self.span(op.output, hi, fallback);
        let input = match op.source {
            Source::Copy(span) => {
                let src = self.span(span, hi, fallback);
                let gap = self.b.math(Alu::Sub, out, src);
                self.guard(Test(Cc::Hs, gap, Num(BYTES as u64)), fallback);
                src
            }
            Source::Fill(value) => self.repeat_word(value, width),
        };
        let last = self.b.math(Alu::Sub, hi, step);
        let head = self.b.block();
        self.b.end(Exit::Jump(head));
        self.b.at = head;
        let i = self.read(it.cursor)[0];
        let dst = self.b.index(out, i, width);
        let mut words = [input; BYTES / 8];
        if matches!(op.source, Source::Copy(_)) {
            let src = self.b.index(input, i, width);
            for (j, w) in words.iter_mut().enumerate() {
                *w = self.b.load(src, j * 8, 8);
            }
        }
        for (j, w) in words.into_iter().enumerate() {
            self.b.store(dst, j * 8, 8, w);
        }
        let next = self.b.math(Alu::Add, i, step);
        self.store(it.cursor, single(next));
        self.b
            .end(Exit::If(Test(Cc::Ls, next, last), head, fallback));
    }
}
