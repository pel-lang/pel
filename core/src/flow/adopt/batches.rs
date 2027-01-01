use super::*;
use crate::model::{Access as Mode, Signature};

impl Flow {
    pub(super) fn repeated_lane(&self, word: Term, part: Size) -> Option<Term> {
        if !matches!(part, Size::Byte | Size::Half | Size::Word) {
            return None;
        }
        let product = match self.node(word) {
            Node::Wrap(x) => x,
            _ => word,
        };
        let Node::Mul(a, b) = self.node(product) else {
            return None;
        };
        let mask = (1_u64 << (8 * part.bytes())) - 1;
        [(a, b), (b, a)].into_iter().find_map(|(value, factor)| {
            (self.number(factor) == Some(u64::MAX / mask) && self.ceiling(value) <= mask)
                .then_some(value)
        })
    }

    pub(super) fn word_bytes(&self, x: Term) -> Option<(Term, Option<(Logic, u64)>)> {
        let (source, operation) = match self.node(x) {
            Node::Bits(op @ (Logic::And | Logic::Or | Logic::Xor), a, b) => {
                let mask = self.number(b)?;
                let byte = mask & 255;
                if mask != byte * (u64::MAX / 255) {
                    return None;
                }
                (a, Some((op, byte)))
            }
            _ => (x, None),
        };
        matches!(self.node(source), Node::Load(_, _, _, Size::Double))
            .then_some((source, operation))
    }
}

impl Walk<'_> {
    pub(super) fn mapped_byte(&mut self, word: Term, lane: u64) -> Result<Term, String> {
        let Some((source, operation)) = self.flow.word_bytes(word) else {
            return Err(crate::OPEN.into());
        };
        let Node::Load(from, base, offset, _) = self.flow.node(source) else {
            return Err(crate::OPEN.into());
        };
        let place = self.shifted(offset, lane.cast_signed());
        let x = self.known_load(Node::Load(from, base, place, Size::Byte));
        Ok(match operation {
            Some((op, value)) => {
                let byte = self.flow.constant(value);
                self.flow.term(Node::Bits(op, x, byte))
            }
            None => x,
        })
    }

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
            Scalar::Quads(_, false, ..) | Scalar::StoreLane(..) | Scalar::Group(..) => return None,
            _ => 0,
        };
    }
    let turns = bytes / stride;
    (bytes.is_multiple_of(stride) && (1..=TURNS).contains(&turns)).then_some(turns)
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
    prefix: &'a [Line],
    width: u64,
    tail_at_head: bool,
    line: usize,
    var: &'a str,
    low: &'a Expr,
    high: &'a Expr,
    invariant: &'a Line,
    write: &'a Line,
    exit: &'a Line,
}

fn latch(steps: &[Scalar], at: usize) -> Option<(usize, bool)> {
    let (head, always) = lands(steps, at)?;
    if head >= at {
        return None;
    }
    let mut inside = (head..at).filter_map(|j| {
        let jump = lands(steps, j)?;
        (jump.1 || steps.get(jump.0) != Some(&Scalar::Break)).then_some((j, jump))
    });
    if !always {
        return inside.next().is_none().then_some((head, false));
    }
    let (test, (exit, false)) = inside.next()? else {
        return None;
    };
    if (head..=at).contains(&exit) || inside.any(|(_, (to, always))| always || to <= at) {
        return None;
    }
    let writes = |part: &[Scalar]| {
        part.iter()
            .any(|s| matches!(s, Scalar::Memory(_, 0, ..) | Scalar::Pair(_, false, ..)))
    };
    match (writes(&steps[head..test]), writes(&steps[test + 1..at])) {
        (true, false) => Some((head, false)),
        (false, true) => Some((head, true)),
        _ => None,
    }
}

pub(super) fn schedule(function: &Function) -> Option<Schedule<'_>> {
    let [prefix @ .., Line(line, Stmt::For(var, low, high, scalar)), exit @ Line(_, Stmt::Return(_))] =
        function.body.as_slice()
    else {
        return None;
    };
    let [invariant @ Line(_, Stmt::Invariant(_)), write @ Line(_, Stmt::Write(_, Expr::Name(index), ..))] =
        scalar.as_slice()
    else {
        return None;
    };
    if index != var
        || !prefix
            .iter()
            .all(|Line(_, step)| matches!(step, Stmt::Let(_, _, false, _)))
    {
        return None;
    }
    let (words, []) = given()?.as_chunks::<4>() else {
        return None;
    };
    let steps = words
        .iter()
        .map(|word| decoded(u32::from_le_bytes(*word)).map(|(_, step)| step))
        .collect::<Option<Vec<_>>>()?;
    let mut loops = (0..steps.len()).filter_map(|i| {
        let (head, top) = latch(&steps, i)?;
        let width = count(&function.signature, steps[head..i].iter().copied())?;
        Some((head, width, top))
    });
    let (head, width, _) = loops.clone().find(|&(_, width, top)| width > 1 && !top)?;
    let tail_at_head = loops.any(|(_, width, top)| width == 1 && top);
    let rounded = width.is_power_of_two() && steps[..head].iter().any(|step| {
        matches!(step, Scalar::Logic(true, 0, false, _, _, Second::Const(mask)) if mask.wrapping_neg() == width)
    });
    let shape = if rounded { ALIGNED } else { BATCHED };
    if rounded && !matches!(low, Expr::Num(0)) {
        return None;
    }
    Some(Schedule {
        shape,
        prefix,
        width,
        tail_at_head,
        line: *line,
        var,
        low,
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
            prefix,
            width,
            tail_at_head,
            line,
            var,
            low,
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
        let mut body = vec![invariant.clone(), write.clone(), step.clone()];
        let rest = if tail_at_head {
            let Stmt::Invariant(all) = &mut body[0].1 else {
                return None;
            };
            let bound = Condition(i.clone(), Cmp::Le, high.clone());
            all.push((line, plainly(&bound)));
            Stmt::While(Pace::Test(tail), body)
        } else {
            foot(line, tail.clone(), tail, body, None)
        };
        let finish = [Line(line, rest), exit.clone()];
        let mut out = prefix.to_vec();
        let span = if matches!(low, Expr::Num(0)) {
            high.clone()
        } else {
            let empty = Condition(low.clone(), Cmp::Ge, high.clone());
            out.push(Line(
                line,
                Stmt::If(Guard::Test(line, empty), vec![exit.clone()], vec![]),
            ));
            Expr::Minus(high.clone().into(), low.clone().into())
        };
        let mut yes = Vec::new();
        let mut no = vec![declare(low.clone())];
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
            yes.push(declare(low.clone()));
            body.push(invariant.clone());
            let past = Expr::Minus(high.clone().into(), Expr::Num(width - 1).into());
            Condition(i, Cmp::Lt, past)
        };
        let Stmt::Write(dst, at, value, part) = &write.1 else {
            return None;
        };
        let preload = match value {
            Expr::At(src, _, _) => src == dst,
            Expr::Binary(Op::And | Op::Or | Op::Xor, a, b) => {
                let point =
                    |e: &Expr| matches!(e, Expr::At(src, index, _) if src == dst && **index == *at);
                (point(a) && matches!(**b, Expr::Num(_)))
                    || (point(b) && matches!(**a, Expr::Num(_)))
            }
            _ => false,
        };
        let mut writes = Vec::new();
        for lane in 0..width {
            let copy = if preload {
                let name = format!("#load{lane}");
                let mut read = value.clone();
                if lane > 0 {
                    crate::parse::turn::visit(&mut read, &mut |e| {
                        if matches!(e, Expr::Name(n) if n == var) {
                            *e = Expr::Plus(e.clone().into(), Expr::Num(lane).into());
                        }
                    });
                }
                body.push(Line(line, Stmt::Let(name.clone(), read, false, None)));
                Line(
                    line,
                    Stmt::Write(dst.clone(), at.clone(), Expr::Name(name), *part),
                )
            } else {
                write.clone()
            };
            writes.extend([copy, step.clone()]);
        }
        body.extend(writes);
        if shape == ALIGNED {
            body.push(increment(line, "#groups"));
        }
        yes.push(Line(line, bottom(line, test, body)));
        yes.extend(leave);
        yes.extend(finish.clone());
        no.extend(finish);
        let first = Condition(k, Cmp::Le, span);
        out.push(Line(line, Stmt::If(Guard::Test(line, first), yes, no)));
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_stores_require_the_whole_multiplier_and_a_bounded_lane() {
        let mut flow = Flow::default();
        let input = flow.term(Node::Arg(3));
        for (size, factor) in [
            (Size::Byte, 0x0101010101010101),
            (Size::Half, 0x0001000100010001),
            (Size::Word, 0x0000000100000001),
        ] {
            let radix = flow.constant(1 << (8 * size.bytes()));
            let lane = flow.term(Node::Mod(input, radix));
            let right = flow.constant(factor);
            let wrong = flow.constant(factor ^ (1 << 48));
            for (a, b) in [(lane, right), (right, lane)] {
                let word = flow.term(Node::Mul(a, b));
                assert_eq!(flow.repeated_lane(word, size), Some(lane));
            }
            for (a, b) in [(input, right), (lane, wrong)] {
                let word = flow.term(Node::Mul(a, b));
                assert_eq!(flow.repeated_lane(word, size), None);
            }
        }
    }

    #[test]
    fn branches_straddle_the_transfer_even_with_a_trailing_register_copy() {
        use Scalar::{Jump, Logic, Pair, Ret, Test};
        let store = Pair(2, false, [0, 1], 2, At::Near(0, 0));
        let copy = Logic(true, 1, false, 4, 31, Second::Reg(1, 0, 0));
        assert_eq!(
            latch(&[store, Test(1, 12), copy, Jump(-12), Ret], 3),
            Some((0, false))
        );
        assert_eq!(
            latch(&[Test(1, 12), store, Jump(-8), Ret], 2),
            Some((0, true))
        );
        assert_eq!(
            latch(
                &[Test(1, 24), Test(1, 12), store, Jump(-12), copy, Ret, Ret],
                3
            ),
            Some((0, true))
        );
        assert_eq!(
            latch(&[Test(1, 16), Test(1, 8), store, Jump(-12), Ret], 3),
            None
        );
        assert_eq!(
            latch(
                &[
                    Test(1, 20),
                    Test(1, 12),
                    store,
                    Jump(-12),
                    Scalar::Break,
                    Ret
                ],
                3,
            ),
            Some((0, true))
        );
        assert_eq!(latch(&[store, Test(1, 12), store, Jump(-12), Ret], 3), None);
        assert_eq!(latch(&[Test(1, 12), copy, Jump(-8), Ret], 2), None);
    }
}
