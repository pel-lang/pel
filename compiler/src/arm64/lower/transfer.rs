use super::super::machine::*;
use super::{single, Writer};
use crate::ir::Op;
use crate::range::transfer::{Scalar, Source, Span, Transfer};
use crate::tree::Binary;

const BYTES: usize = 32;

impl Writer<'_, '_> {
    pub(super) fn scalar(&mut self, value: Scalar) -> Arg {
        match value {
            Scalar::Literal(n) => Num(n),
            Scalar::Slot(p) => self.read(p)[0],
        }
    }

    pub(super) fn guard(&mut self, test: Test, fallback: Label) {
        let next = self.b.block();
        self.b.end(Exit::If(test, next, fallback));
        self.b.at = next;
    }

    pub(super) fn span(&mut self, span: Span, high: Arg, fallback: Label) -> Arg {
        let [base, length] = self.read(span.storage);
        if span.order.is_some() {
            let (start, remaining) = if let Some(value) = span.offset {
                let off = self.scalar(value);
                self.guard(Test(Cc::Ls, off, length), fallback);
                (
                    self.b.index(base, off, 1),
                    self.b.math(Alu::Sub, length, off),
                )
            } else {
                (base, length)
            };
            let shift = span.unit.width().trailing_zeros();
            let capacity = self.b.math(Alu::Lsr, remaining, Num(shift.into()));
            self.guard(Test(Cc::Ls, high, capacity), fallback);
            return start;
        }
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

    fn transfer_base(&mut self, span: Span, high: Arg, fallback: Label, bounded: bool) -> Arg {
        if !bounded || span.order.is_some() {
            return self.span(span, high, fallback);
        }
        let base = self.read(span.storage)[0];
        if let Some(offset) = span.offset {
            let at = self.scalar(offset);
            return self.b.index(base, at, span.unit.width());
        }
        base
    }

    fn repeat_word(&mut self, value: Arg, width: usize) -> Arg {
        if width == 8 {
            return value;
        }
        let mask = (1u64 << (width * 8)) - 1;
        let x = self.b.math(Alu::And, value, Num(mask));
        self.b.math(Alu::Mul, x, Num(u64::MAX / mask))
    }

    pub(super) fn transfer(&mut self, op: Transfer, fallback: Label) {
        let packed = op.output.order.is_some()
            || matches!(op.source, Source::Copy(span) if span.order.is_some());
        let mapping = matches!(op.source, Source::Map(..));
        if (packed || mapping) && !self.checked_search {
            self.b.end(Exit::Jump(fallback));
            return;
        }
        let it = op.iteration;
        let width = op.output.unit.width();
        let step = Num((BYTES / width) as u64);
        let (lo, hi) = (self.v(it.low), self.v(it.high));
        let prefix = mapping
            && self.g.blocks[it.enter]
                .steps
                .iter()
                .any(|s| s.value == Some(it.low) && matches!(s.op, Op::Constant(0)));
        if !prefix {
            self.guard(Test(Cc::Lo, lo, hi), fallback);
        }
        let count = self.b.math(Alu::Sub, hi, lo);
        self.guard(Test(Cc::Hs, count, step), fallback);
        let out = self.transfer_base(op.output, hi, fallback, op.bounded);
        let in_place = matches!(op.source, Source::Map(span, ..) if span == op.output);
        let input = match op.source {
            Source::Map(..) if in_place => out,
            Source::Copy(span) | Source::Map(span, ..) => {
                let src = self.transfer_base(span, hi, fallback, op.bounded);
                if span.storage != op.output.storage || op.output.offset.is_some() {
                    let gap = self.b.math(Alu::Sub, out, src);
                    self.guard(Test(Cc::Hs, gap, Num(BYTES as u64)), fallback);
                }
                src
            }
            Source::Fill(value) => {
                let x = self.scalar(value);
                self.repeat_word(x, width)
            }
        };
        let transform = if let Source::Map(_, op_kind, mask) = op.source {
            let x = self.scalar(mask);
            if op_kind != Binary::Band && matches!(mask, Scalar::Slot(_)) {
                let max = op.output.unit.value_type().maximum();
                self.guard(Test(Cc::Ls, x, Num(max)), fallback);
            }
            Some((op_kind, self.repeat_word(x, width)))
        } else {
            None
        };
        let last = self.b.math(Alu::Sub, hi, step);
        let head = self.b.block();
        self.b.end(Exit::Jump(head));
        self.b.at = head;
        let i = self.read(it.cursor)[0];
        let dst = self.b.index(out, i, width);
        let mut words = [input; BYTES / 8];
        if !matches!(op.source, Source::Fill(_)) {
            let src = if in_place {
                dst
            } else {
                self.b.index(input, i, width)
            };
            for (j, w) in words.iter_mut().enumerate() {
                *w = self.b.load(src, j * 8, 8);
            }
        }
        if let Some((kind, mask)) = transform {
            for w in &mut words {
                let dst = self.b.reg();
                self.binary(kind, *w, mask, dst, None);
                *w = Var(dst);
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
