mod dispatch;

use super::machine::{Alu, Arg, Body, Cc, Exit, Expr, Num, Test};
use crate::ir::{Actual, Graph, Module, Op};
pub(super) use crate::range::literals::Literals;
use crate::range::literals::{Key, VIEW};
use crate::tree::Type;

impl Key {
    fn load(self, body: &mut Body, base: Arg) -> Arg {
        let n = self.width;
        let first = 1 << n.ilog2();
        let mut input = body.load(base, 0, first);
        if first < n {
            let tail = (n - first).next_power_of_two();
            let offset = n - tail;
            let high = body.load(base, offset, tail);
            let shifted = body.math(Alu::Lsl, high, Num((8 * offset) as u64));
            input = body.math(Alu::Or, input, shifted);
        }
        let mut mask = self.mask;
        let mut span = n;
        while span < 8 {
            mask |= mask << (8 * span);
            span *= 2;
        }
        if mask == u64::MAX {
            input
        } else {
            body.math(Alu::And, input, Num(mask))
        }
    }

    fn compare(self, name: &str, fixed: usize) -> Body {
        let mut body = Body::new(name, false);
        let args = [
            [body.argument(), body.argument()],
            [body.argument(), body.argument()],
        ];
        let [base, len] = args[1 - fixed];
        let read = body.block();
        let other = body.block();
        body.end(Exit::If(
            Test(Cc::Eq, len, Num(self.width as u64)),
            read,
            other,
        ));
        body.at = other;
        body.end(Exit::Return(vec![Num(0)]));
        body.at = read;
        let word = self.load(&mut body, base);
        let matched = body.value(Expr::Flag(Test(Cc::Eq, word, Num(self.value)), 1));
        body.end(Exit::Return(vec![matched]));
        body.at = 0;
        body
    }
}

impl Literals {
    fn key(&mut self, module: &Module, id: usize, fixed: usize, bytes: &[u8]) -> Option<Key> {
        if module.graphs.get(id)?.sig.public {
            return None;
        }
        self.accepted(&module.graphs, id, fixed, bytes)
    }

    pub(super) fn specialize(
        &mut self,
        module: &Module,
        caller: &Graph,
        at: (usize, usize),
        callee: usize,
    ) -> Option<Body> {
        let steps = &caller.blocks.get(at.0)?.steps;
        let step = steps.get(at.1)?;
        let Op::Call(id, args) = &step.op else {
            return None;
        };
        let [Actual::Value(a), Actual::Value(b)] = args.as_slice() else {
            return None;
        };
        if *id != callee
            || step.error.is_some()
            || caller.regs.get(step.value?)?.ty != Type::Bool
            || caller.regs.get(*a)?.ty != VIEW
            || caller.regs.get(*b)?.ty != VIEW
        {
            return None;
        }
        let (fixed, data) = steps[..at.1].iter().rev().take(12).find_map(|s| {
            let Op::Bytes(text) = &s.op else { return None };
            let side = [*a, *b].iter().position(|&v| s.value == Some(v))?;
            Some((side, text.as_slice()))
        })?;
        let key = self.key(module, *id, fixed, data)?;
        Some(key.compare(module.graphs[*id].symbol(), fixed))
    }
}
