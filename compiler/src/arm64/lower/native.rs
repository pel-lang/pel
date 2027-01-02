use super::*;
use crate::tree::ForeignAbi;

impl Writer<'_, '_> {
    pub(super) fn native(&mut self, args: Vec<Arg>, value: Option<Reg>, status: Option<Reg>) {
        let interface = self.g.interface.as_ref().unwrap();
        let word = self.g.sig.result.value() == Some(Type::Number(Unit::WORD));
        let b = &mut self.b;
        let registers = match interface.args.variadic {
            Some(first) if !self.support.linux => self.g.sig.inputs[..first as usize]
                .iter()
                .enumerate()
                .map(|(i, &ty)| interface.args.words(i, ty))
                .sum(),
            _ => 8,
        };
        if interface.abi == ForeignAbi::C && value.is_none() {
            b.call_with(&interface.name, args, &[], registers);
            return;
        }
        let output = b.reg();
        b.call_with(&interface.name, args, &[output], registers);
        let raw = Var(output);
        let (result, failure) = if word {
            (raw, Num(u64::MAX))
        } else {
            let mask = Num(u32::MAX as u64);
            (b.math(Alu::And, raw, mask), mask)
        };
        if interface.abi == ForeignAbi::C {
            b.set(value.unwrap(), Expr::Copy(result));
            return;
        }
        let error = status.unwrap();
        let failed = b.block();
        let ok = b.block();
        let done = b.block();
        b.end(Exit::If(Test(Cc::Eq, result, failure), failed, ok));
        b.at = ok;
        b.set(error, Expr::Copy(Num(0)));
        if let Some(r) = value {
            b.set(r, Expr::Copy(result));
        }
        b.end(Exit::Jump(done));
        b.at = failed;
        let location = if self.support.linux {
            "__errno_location"
        } else {
            "__error"
        };
        let ptr = b.invoke(location, vec![]);
        let code = b.load(ptr, 0, 4);
        let fallback = b.value(Expr::Flag(Test(Cc::Eq, code, Num(0)), 5));
        let code = b.math(Alu::Or, code, fallback);
        let sign = Num(1 << 31);
        let biased = b.math(Alu::Xor, code, sign);
        let code = b.math(Alu::Sub, biased, sign);
        b.set(error, Expr::Copy(code));
        if let Some(r) = value {
            b.set(r, Expr::Copy(Num(0)));
        }
        b.end(Exit::Jump(done));
        b.at = done;
    }
}
