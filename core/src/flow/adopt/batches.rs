use super::*;
use crate::model::{Access as Mode, Signature};

impl Walk<'_> {
    pub(super) fn negative(&self, x: Term) -> Option<Term> {
        match self.flow.node(x) {
            Node::Bits(Logic::Minus, a, y) if self.flow.number(a) == Some(0) => Some(y),
            _ => None,
        }
    }

    pub(super) fn decrease(&mut self, x: Term, y: Term) -> Option<Term> {
        let zero = self.flow.constant(0);
        if x == zero {
            return self.negative(y);
        }
        let offset = self.negative(x)?;
        let sum = match self.flow.node(offset) {
            Node::Mul(q, k) if y == k => {
                let one = self.flow.constant(1);
                let j = self.flow.term(Node::Add(q, one));
                self.flow.term(Node::Mul(j, k))
            }
            _ => self.flow.term(Node::Add(offset, y)),
        };
        Some(self.flow.term(Node::Bits(Logic::Minus, zero, sum)))
    }

    pub(super) fn round(&mut self, x: Term, mask: Term) -> Option<Term> {
        let amount = self.flow.number(mask)?.wrapping_neg();
        if !amount.is_power_of_two() || !(2..=TURNS).contains(&amount) {
            return None;
        }
        let k = self.flow.constant(amount);
        let q = self.flow.term(Node::Div(x, k));
        Some(self.flow.term(Node::Mul(q, k)))
    }

    pub(super) fn cursor(&mut self, x: Term, start: Term, own: Term, pace: i64) -> Option<Term> {
        match pace {
            1.. => {
                let (region, index) = self.spot(x).ok()?;
                let stride = self.flow.constant(pace as u64);
                let initial = self.flow.term(Node::Mul(start, stride));
                if !self.alike(index, initial) {
                    return None;
                }
                let base = self.flow.term(Node::Arg(region.0));
                let next = self.flow.term(Node::Mul(own, stride));
                Some(self.flow.term(Node::Add(base, next)))
            }
            -1 => {
                let Node::Sub(n, used) = self.flow.node(x) else {
                    return None;
                };
                self.alike(used, start)
                    .then(|| self.flow.term(Node::Sub(n, own)))
            }
            _ => None,
        }
    }

    pub(super) fn known_load(&mut self, node: Node) -> Term {
        let own = self.flow.term(node);
        let Node::Load(from, region, index, size) = node else {
            return own;
        };
        if !batched() {
            return own;
        }
        let mut terms = (0..own.0).map(Term);
        terms
            .find(|&x| match self.flow.node(x) {
                Node::Load(a, b, i, s) => (a, b, s) == (from, region, size) && self.alike(i, index),
                _ => false,
            })
            .unwrap_or(own)
    }
}

fn count(signature: &Signature, steps: impl Iterator<Item = Scalar>) -> Option<u64> {
    let mut outputs = signature.buffers.iter().filter(|b| b.access == Mode::Write);
    let stride = outputs.next()?.unit.stride;
    if outputs.next().is_some() || stride == 0 {
        return None;
    }
    let mut bytes = 0;
    for step in steps {
        bytes += match step {
            Scalar::Memory(size, 0, ..) => 1u64 << size,
            Scalar::Pair(size, false, ..) => {
                if size == 2 {
                    16
                } else {
                    8
                }
            }
            Scalar::Quads(_, false, ..) | Scalar::Group(..) => return None,
            _ => 0,
        };
    }
    let turns = bytes / stride;
    (bytes.is_multiple_of(stride) && (2..=TURNS).contains(&turns)).then_some(turns)
}

pub(super) fn rates(
    signature: &Signature,
    steps: impl Iterator<Item = Scalar> + Clone,
) -> BTreeMap<Reg, i64> {
    let mut speeds = paces(steps.clone());
    if TURNED.load(Ordering::Relaxed) == BATCHED {
        if let Some(n) = count(signature, steps) {
            let ratio = n as i64;
            speeds.retain(|_, step| {
                let exact = *step % ratio == 0;
                *step /= ratio;
                exact
            });
        }
    }
    speeds
}

pub(super) struct Schedule<'a> {
    pub(super) shape: usize,
    width: u64,
    line: usize,
    var: &'a str,
    high: &'a Expr,
    invariant: &'a Line,
    write: &'a Line,
    exit: &'a Line,
}

pub(super) fn schedule(function: &Function) -> Option<Schedule<'_>> {
    let [Line(line, Stmt::For(var, Expr::Num(0), high, scalar)), exit @ Line(_, Stmt::Return(_))] =
        function.body.as_slice()
    else {
        return None;
    };
    let [invariant @ Line(_, Stmt::Invariant(_)), write @ Line(_, Stmt::Write(_, Expr::Name(index), ..))] =
        scalar.as_slice()
    else {
        return None;
    };
    if index != var {
        return None;
    }
    let (words, []) = given()?.as_chunks::<4>() else {
        return None;
    };
    let steps = words
        .iter()
        .map(|word| Insn::read(u32::from_le_bytes(*word))?.scalar())
        .collect::<Option<Vec<_>>>()?;
    let (head, width) = (0..steps.len()).find_map(|i| {
        let (start, always) = lands(&steps, i)?;
        if always || start >= i || (start..i).any(|j| lands(&steps, j).is_some()) {
            return None;
        }
        Some((
            start,
            count(&function.signature, steps[start..i].iter().copied())?,
        ))
    })?;
    let rounded = width.is_power_of_two() && steps[..head].iter().any(|step| {
        matches!(step, Scalar::Logic(true, 0, false, _, _, Second::Const(mask)) if mask.wrapping_neg() == width)
    });
    let shape = if rounded { ALIGNED } else { BATCHED };
    Some(Schedule {
        shape,
        width,
        line: *line,
        var,
        high,
        invariant,
        write,
        exit,
    })
}

fn at_index(line: &Line, var: &str, index: &Expr) -> Option<Line> {
    let mut line = line.clone();
    let Stmt::Invariant(all) = &mut line.1 else {
        return None;
    };
    let mut replace = |e: &mut Expr| {
        if matches!(e, Expr::Name(x) if x==var) {
            *e = index.clone();
        }
    };
    for (_, claim) in all {
        if let Some((bound, a, b)) = &mut claim.range {
            crate::parse::turn::visit(a, &mut replace);
            crate::parse::turn::visit(b, &mut replace);
            if bound == var {
                continue;
            }
        }
        claim.each(&mut replace);
    }
    Some(line)
}

fn increment(line: usize, var: &str) -> Line {
    let next = Expr::Plus(Expr::Name(var.to_string()).into(), Expr::Num(1).into());
    Line(line, Stmt::Set(var.to_string(), next))
}

impl Schedule<'_> {
    pub(super) fn grouped(self) -> Option<Vec<Line>> {
        use crate::parse::Op;
        let Self {
            shape,
            width,
            line,
            var,
            high,
            invariant,
            write,
            exit,
        } = self;
        let declare = |value| Line(line, Stmt::Let(var.to_string(), value, true, None));
        let check = |a, op, b| Line(line, Stmt::Assert(Condition(a, op, b)));
        let i = Expr::Name(var.to_string());
        let k = Expr::Num(width);
        let step = increment(line, var);
        let tail = Condition(i.clone(), Cmp::Lt, high.clone());
        let body = vec![invariant.clone(), write.clone(), step.clone()];
        let rest = foot(line, tail.clone(), tail, body, None);
        let finish = [Line(line, rest), exit.clone()];
        let mut out = Vec::new();
        let mut yes = Vec::new();
        let mut no = vec![declare(Expr::Num(0))];
        let mut body = Vec::new();
        let mut leave = Vec::new();
        let test = if shape == ALIGNED {
            let binary = |op| Expr::Binary(op, high.clone().into(), k.clone().into());
            let groups = binary(Op::Div);
            let left = binary(Op::Rem);
            let full = Expr::Times(groups.clone().into(), k.clone().into());
            let sum = Expr::Plus(full.into(), left.clone().into());
            out.push(check(left, Cmp::Lt, k.clone()));
            out.push(check(sum, Cmp::Eq, high.clone()));
            let name = "#groups";
            let q = Expr::Name(name.into());
            let low = Expr::Times(q.clone().into(), k.clone().into());
            yes.push(Line(line, Stmt::Let(name.into(), Expr::Num(0), true, None)));
            yes.push(check(Expr::Num(0), Cmp::Lt, groups.clone()));
            body.push(at_index(invariant, var, &low)?);
            body.push(declare(low.clone()));
            leave.push(check(q.clone(), Cmp::Eq, groups.clone()));
            leave.push(declare(low));
            Condition(q, Cmp::Lt, groups)
        } else {
            yes.push(declare(Expr::Num(0)));
            body.push(invariant.clone());
            let past = Expr::Minus(high.clone().into(), Expr::Num(width - 1).into());
            Condition(i, Cmp::Lt, past)
        };
        for _ in 0..width {
            body.extend([write.clone(), step.clone()]);
        }
        if shape == ALIGNED {
            body.push(increment(line, "#groups"));
        }
        yes.push(Line(line, bottom(line, test, body)));
        yes.extend(leave);
        yes.extend(finish.clone());
        no.extend(finish);
        let first = Condition(k, Cmp::Le, high.clone());
        out.push(Line(line, Stmt::If(Guard::Test(line, first), yes, no)));
        Some(out)
    }
}
