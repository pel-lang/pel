use super::{
    Arithmetic, Binary, Builder, Condition, Expr, Input, Op, Operation, Scalar, Scope, Test, Value,
    Word,
};
use crate::model::Cmp;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write};

const MAX: u128 = u64::MAX as u128;
const WIDE: &str = "cannot bound the executable helper precondition to 128 bits";
const DIVISION: &str =
    "expected word-sized operands for division or remainder in an executable helper precondition";

impl Arithmetic {
    pub(super) fn operands(e: &Expr) -> Option<(&Expr, Self, &Expr)> {
        use Arithmetic::*;
        Some(match e {
            Expr::Plus(a, b) => (a, Add, b),
            Expr::Minus(a, b) => (a, Sub, b),
            Expr::Times(a, b) => (a, Mul, b),
            Expr::Binary(Op::Add, a, b) => (a, WrappingAdd, b),
            Expr::Binary(Op::Minus, a, b) => (a, WrappingSub, b),
            Expr::Binary(Op::Mul, a, b) => (a, WrappingMul, b),
            Expr::Binary(Op::Div, a, b) => (a, Div, b),
            Expr::Binary(Op::Rem, a, b) => (a, Rem, b),
            Expr::Binary(Op::And, a, b) => (a, And, b),
            Expr::Binary(Op::Or, a, b) => (a, Or, b),
            Expr::Binary(Op::Xor, a, b) => (a, Xor, b),
            Expr::Binary(Op::Not, a, b) => (a, Not, b),
            Expr::Binary(Op::Shl, a, b) => (a, Shl, b),
            Expr::Binary(Op::Shr, a, b) => (a, Shr, b),
            Expr::Binary(Op::Swap, a, b) => (a, Swap, b),
            Expr::Binary(Op::Leading, a, b) => (a, Leading, b),
            Expr::Binary(Op::Trailing, a, b) => (a, Trailing, b),
            Expr::Binary(Op::Spin, a, b) => (a, Rotate, b),
            _ => return None,
        })
    }

    pub(super) fn natural(self, x: u128, y: u128) -> Option<u128> {
        use Arithmetic::*;
        let distance = u32::try_from(y).unwrap_or(u32::MAX);
        Some(match self {
            Add => x.checked_add(y)?,
            Mul => x.checked_mul(y)?,
            Sub => x.saturating_sub(y),
            Div => x.checked_div(y).unwrap_or(0),
            Rem => x.checked_rem(y).unwrap_or(0),
            Shl => u128::from((x as u64).checked_shl(distance).unwrap_or(0)),
            Shr => x.checked_shr(distance).unwrap_or(0),
            Rotate if !(1..32).contains(&y) => return None,
            _ => u128::from(self.apply(x as u64, y as u64)?),
        })
    }

    fn bound(self, x: u128, y: u128) -> Result<u128, String> {
        use Arithmetic::*;
        Ok(match self {
            Add | Mul => self.natural(x, y).ok_or(WIDE)?,
            Div | Rem if x > MAX || y > MAX => return Err(DIVISION.into()),
            Div | Sub | Shr => x,
            Rem => x.min(y.saturating_sub(1)),
            Leading | Trailing => 64,
            _ => MAX,
        })
    }
}

struct Step {
    local: Word,
    expression: Binary,
    bound: u128,
}

#[derive(Default)]
struct Plan(Vec<Step>);

pub(super) struct Formula {
    plan: Plan,
    left: Word,
    test: Option<(Cmp, Word)>,
}

impl Plan {
    fn bound(&self, word: &Word) -> u128 {
        if let Word::Number(n) = word {
            return u128::from(*n);
        }
        self.0
            .iter()
            .rev()
            .find(|s| &s.local == word)
            .map_or(u128::from(word.shape().most()), |s| s.bound)
    }

    fn bind(&mut self, id: usize, a: Word, op: Arithmetic, b: Word) -> Result<Word, String> {
        Scalar::Word.accepts(a.shape())?;
        Scalar::Word.accepts(b.shape())?;
        if matches!(op, Arithmetic::Rotate) && !matches!(b, Word::Number(1..=31)) {
            return Err(crate::flow::SPIN.into());
        }
        let bound = op.bound(self.bound(&a), self.bound(&b))?;
        let local = Word::temporary(id);
        self.0.push(Step {
            local: local.clone(),
            expression: Binary(a, op, b),
            bound,
        });
        Ok(local)
    }

    fn high(&self, word: &Word) -> String {
        if self.bound(word) > MAX {
            format!("{word}_upper")
        } else {
            "0".into()
        }
    }
}

impl Formula {
    pub(super) fn operations(&self) -> impl Iterator<Item = (&Word, &Binary)> {
        self.plan.0.iter().map(|s| (&s.local, &s.expression))
    }

    pub(super) fn result(&self) -> (&Word, Option<(Cmp, &Word)>) {
        (&self.left, self.test.as_ref().map(|(c, w)| (*c, w)))
    }

    pub(super) fn steps(&self) -> usize {
        self.plan.0.len()
    }

    pub(super) fn free(&self, names: &mut BTreeSet<Input>) {
        names.insert(Input::Scalar(self.left.clone()));
        if let Some((_, b)) = &self.test {
            names.insert(Input::Scalar(b.clone()));
        }
        for step in self.plan.0.iter().rev() {
            names.remove(&Input::Scalar(step.local.clone()));
            let Binary(a, _, b) = &step.expression;
            names.extend([a.clone(), b.clone()].map(Input::Scalar));
        }
    }

    pub(super) fn evaluate(&self, read: impl Fn(&Word) -> Option<u64>) -> Option<u64> {
        let mut values = BTreeMap::new();
        let get = |w: &Word, values: &BTreeMap<Word, u128>| {
            values.get(w).copied().or_else(|| read(w).map(u128::from))
        };
        for step in &self.plan.0 {
            let Binary(a, op, b) = &step.expression;
            let value = op.natural(get(a, &values)?, get(b, &values)?)?;
            values.insert(step.local.clone(), value);
        }
        let a = get(&self.left, &values)?;
        Some(match &self.test {
            Some((cmp, b)) => u64::from(cmp.test(a, get(b, &values)?)),
            None => a.min(MAX) as u64,
        })
    }

    fn prepare(&self, text: &mut String, run: bool, spaces: &str) {
        for step in &self.plan.0 {
            if run {
                step.write(text, spaces, &self.plan);
            } else {
                writeln!(text, "{spaces}let {} = {};", step.local, step.expression).unwrap();
            }
        }
    }
    pub(super) fn index(&self, text: &mut String, run: bool, spaces: &str, id: usize) {
        self.prepare(text, run, spaces);
        let name = Word::temporary(id);
        let upper = self.plan.high(&self.left);
        if run && upper != "0" {
            writeln!(
                text,
                "{spaces}let mut {name} = {self};\n{spaces}if {upper} != 0 {{ {name} = {MAX}; }}"
            )
            .unwrap();
        } else {
            writeln!(text, "{spaces}let {name} = {self};").unwrap();
        }
    }

    pub(super) fn condition(&self, text: &mut String, run: bool, spaces: &str) -> String {
        self.prepare(text, run, spaces);
        if let Some((cmp, b)) = &self.test {
            let high_a = self.plan.high(&self.left);
            let high_b = self.plan.high(b);
            if run && high_a != high_b {
                let op = super::path::comparison(*cmp);
                return format!("({high_a} == {high_b} && {self}) || ({high_a} != {high_b} && {high_a} {op} {high_b})");
            }
        }
        self.to_string()
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.left)?;
        if let Some((cmp, b)) = &self.test {
            write!(f, " {} {b}", super::path::comparison(*cmp))?;
        }
        Ok(())
    }
}

impl Step {
    fn write(&self, text: &mut String, s: &str, plan: &Plan) {
        use Arithmetic::*;
        let Binary(x, op, y) = &self.expression;
        let n = &self.local;
        let a = plan.high(x);
        let b = plan.high(y);
        let wide = self.bound > MAX;
        let mut line = |body: String| writeln!(text, "{s}{body}").unwrap();
        match op {
            Add | Mul if wide => {
                let (low, high) = if matches!(op, Add) {
                    let high = format!("{x}.add_high({y}).wrapping_add({a}).wrapping_add({b})");
                    ("wrapping_add", high)
                } else {
                    let first = format!("{x}.wrapping_mul({b})");
                    let second = format!("{y}.wrapping_mul({a})");
                    let high =
                        format!("{x}.mul_high({y}).wrapping_add({first}).wrapping_add({second})");
                    ("wrapping_mul", high)
                };
                line(format!("let {n} = {x}.{low}({y});"));
                line(format!("let {n}_upper = {high};"));
            }
            Sub if wide || b != "0" => {
                line(format!("let mut {n} = 0;"));
                if wide {
                    line(format!("let mut {n}_upper = 0;"));
                }
                line(format!("if {a} > {b} || {a} == {b} && {x} >= {y} {{"));
                line(format!("    {n} = {x}.wrapping_sub({y});"));
                if wide {
                    line(format!("    {n}_upper = {a}.wrapping_sub({b});"));
                    line(format!(
                        "    if {x} < {y} {{ {n}_upper = {n}_upper.wrapping_sub(1); }}"
                    ));
                }
                line("}".into());
            }
            Shr if wide => {
                line(format!("let mut {n} = 0;"));
                line(format!("let mut {n}_upper = 0;"));
                line(format!("if {b} == 0 && {y} < 128 {{"));
                line(format!("    let {n}_offset = {y} & 63;"));
                line(format!("    if {y} < 64 {{"));
                line(format!("        {n} = {x} >> {n}_offset;"));
                line(format!("        {n}_upper = {a} >> {n}_offset;"));
                line(format!("        if {n}_offset != 0 {{"));
                line(format!(
                    "            {n} = {n} | ({a} << ((64 - {n}_offset) & 63));"
                ));
                line("        }".into());
                line(format!("    }} else {{ {n} = {a} >> {n}_offset; }}"));
                line("}".into());
            }
            Div | Rem if matches!(y, Word::Number(0)) => line(format!("let {n} = 0;")),
            Sub | Div | Rem | Shl | Shr => {
                let (test, expr) = match op {
                    Sub => (format!("{x} >= {y}"), format!("{x}.wrapping_sub({y})")),
                    Div | Rem => (format!("{y} != 0"), self.expression.to_string()),
                    _ => {
                        let shift = if matches!(op, Shl) { "<<" } else { ">>" };
                        (
                            format!("{b} == 0 && {y} < 64"),
                            format!("{x} {shift} ({y} & 63)"),
                        )
                    }
                };
                line(format!("let mut {n} = 0;"));
                line(format!("if {test} {{ {n} = {expr}; }}"));
            }
            _ => line(format!("let {n} = {};", self.expression)),
        }
    }
}

impl Builder {
    fn formula(
        &mut self,
        plan: Plan,
        left: Word,
        ops: &mut Vec<Operation>,
    ) -> Result<Word, String> {
        if plan.0.is_empty() {
            return Ok(left);
        }
        self.step()?;
        let value = Value::Contract(Box::new(Formula {
            plan,
            left,
            test: None,
        }));
        let local = value.local(self.count);
        ops.push(Operation::Bind(self.count, value));
        Ok(local)
    }

    fn contract_value(
        &mut self,
        expr: &Expr,
        names: &Scope,
        ops: &mut Vec<Operation>,
        plan: &mut Plan,
    ) -> Result<Word, String> {
        if let Some((left, op, right)) = Arithmetic::operands(expr) {
            self.step()?;
            let id = self.count;
            let a = self.contract_value(left, names, ops, plan)?;
            let b = self.contract_value(right, names, ops, plan)?;
            return plan.bind(id, a, op, b);
        }
        match expr {
            Expr::At(name, at, part) => {
                self.step()?;
                let id = self.count;
                let slice = names.view(self, name)?;
                let mut index = Plan::default();
                let word = self.contract_value(at, names, ops, &mut index)?;
                let word = self.formula(index, word, ops)?;
                self.read(id, names, slice, word, *part, ops)
            }
            Expr::Predicate(c) => {
                let Test::Compare(a, cmp, b) = self.requirement(c, names, ops)? else {
                    return Err("unsupported nested helper precondition".into());
                };
                self.step()?;
                let id = self.count;
                let value = Value::Predicate(a, cmp, b);
                let local = value.local(id);
                ops.push(Operation::Bind(id, value));
                Ok(local)
            }
            _ => self.value(expr, names, ops),
        }
    }

    pub(super) fn requirement(
        &mut self,
        Condition(a, cmp, b): &Condition,
        names: &Scope,
        ops: &mut Vec<Operation>,
    ) -> Result<Test, String> {
        let mut plan = Plan::default();
        let a = self.contract_value(a, names, ops, &mut plan)?;
        let b = self.contract_value(b, names, ops, &mut plan)?;
        a.shape().accepts(b.shape())?;
        if a.shape() == Scalar::Bool && !matches!(cmp, Cmp::Eq | Cmp::Ne) {
            return Err("booleans support only equality and inequality".into());
        }
        if plan.0.is_empty() {
            return Ok(Test::Compare(a, *cmp, b));
        }
        Ok(Test::Contract(Box::new(Formula {
            plan,
            left: a,
            test: Some((*cmp, b)),
        })))
    }
}
