use super::{allocate, machine::*};
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
enum Value {
    Plain(Arg),
    Flag(Test, u64),
}

impl Value {
    fn compared(self, cc: Cc, n: u64) -> Self {
        match self {
            Self::Plain(a) => Self::test(cc, a, Num(n)),
            Self::Flag(Test(inner, x, y), set) => match (cc.test(0, n), cc.test(set, n)) {
                (false, true) => Self::Flag(Test(inner, x, y), 1),
                (true, false) => Self::Flag(Test(inner.invert(), x, y), 1),
                (b, _) => Self::Plain(Num(b.into())),
            },
        }
    }

    fn test(cc: Cc, a: Arg, b: Arg) -> Self {
        let holds = match (a, b) {
            (Num(x), Num(y)) => cc.test(x, y),
            _ if a == b => cc.test(0, 0),
            _ => return Self::Flag(Test(cc, a, b), 1),
        };
        Self::Plain(Num(holds.into()))
    }
}

#[derive(Default)]
struct Path {
    values: Vec<(Reg, Value)>,
    given: Option<Test>,
}

impl Path {
    fn read(&self, a: Arg) -> Value {
        self.values
            .iter()
            .rev()
            .find(|(r, _)| Var(*r) == a)
            .map_or(Value::Plain(a), |&(_, x)| x)
    }

    fn test(&self, Test(cc, a, b): Test) -> Option<Value> {
        use Value::*;
        let predicate = match (self.read(a), self.read(b)) {
            (Plain(x), Plain(y)) => Value::test(cc, x, y),
            (v, Plain(Num(n))) => v.compared(cc, n),
            (Plain(Num(n)), v) => v.compared(cc.swap(), n),
            _ => return None,
        };
        if let (Flag(Test(c, x, y), _), Some(Test(known, l, r))) = (predicate, self.given) {
            let c = if (x, y) == (l, r) {
                c
            } else if (x, y) == (r, l) {
                c.swap()
            } else {
                return Some(predicate);
            };
            if let Some(v) = c.assuming(known) {
                return Some(Plain(Num(v.into())));
            }
        }
        Some(predicate)
    }

    fn append(&mut self, op: &Inst) -> bool {
        let (reg, value) = match *op {
            Inst::Set(d, Expr::Copy(a)) => (d, self.read(a)),
            Inst::Set(d, Expr::Flag(t, n)) => match self.test(t) {
                Some(Value::Plain(Num(k))) => (d, Value::Plain(Num(if k == 0 { 0 } else { n }))),
                Some(Value::Flag(p, _)) => (d, Value::Flag(p, n)),
                _ => return false,
            },
            _ => return false,
        };
        self.values.push((reg, value));
        true
    }

    fn start(&mut self, origin: &Block, fact: Option<Test>) {
        self.given = None;
        self.values.clear();
        let tail = origin
            .ops
            .iter()
            .rev()
            .take(16)
            .take_while(|op| matches!(op, Inst::Set(_, Expr::Flag(..) | Expr::Copy(..))))
            .count();
        for op in &origin.ops[origin.ops.len() - tail..] {
            if !self.append(op) {
                self.values.clear();
                break;
            }
        }
        if let Some(Value::Flag(t, _)) = fact.and_then(|t| self.test(t)) {
            self.given = Some(t);
        }
    }

    fn target(&mut self, blocks: &[Block], live: &[BTreeSet<Reg>], mut at: Label) -> Label {
        let mut best = at;
        let start = self.values.len();
        for _ in 0..24 {
            let b = &blocks[at];
            if self.values.len() + b.ops.len() > 48 || !b.ops.iter().all(|op| self.append(op)) {
                break;
            }
            at = match b.end {
                Exit::Jump(j) if j != at => j,
                Exit::If(t, yes, no) => match self.test(t) {
                    Some(Value::Plain(Num(0))) => no,
                    Some(Value::Plain(Num(_))) => yes,
                    _ => break,
                },
                _ => break,
            };
            if self.values[start..]
                .iter()
                .all(|(r, _)| !live[at].contains(r))
            {
                best = at;
            }
        }
        best
    }
}

pub(super) fn continuation(from: &mut Block, next: &Block) {
    let Exit::If(test, yes, no) = next.end else {
        return;
    };
    if next.ops.len() > 3 || yes == no {
        return;
    }
    let mut path = Path::default();
    path.start(from, None);
    if !next.ops.iter().all(|op| path.append(op)) {
        return;
    }
    if let Some(Value::Plain(Num(flag))) = path.test(test) {
        from.ops.extend_from_slice(&next.ops);
        from.end = Exit::Jump(if flag != 0 { yes } else { no });
    }
}

pub(super) fn run(body: &mut Body) {
    if body.blocks.len() < 3 {
        return;
    }
    let live = allocate::discard_unused(body);
    let mut edits = Vec::new();
    let mut path = Path::default();
    for i in body.order() {
        let b = &body.blocks[i];
        let mut follow = |fact, to| {
            path.start(b, fact);
            path.target(&body.blocks, &live, to)
        };
        let term = match b.end {
            Exit::Jump(to) => Exit::Jump(follow(None, to)),
            Exit::If(test @ Test(c, x, y), a, b) => {
                let yes = follow(Some(test), a);
                let no = follow(Some(Test(c.invert(), x, y)), b);
                if yes == no {
                    Exit::Jump(yes)
                } else {
                    Exit::If(test, yes, no)
                }
            }
            _ => continue,
        };
        edits.push((i, term));
    }
    for (i, end) in edits {
        body.blocks[i].end = end;
    }
    let order = body.order();
    let mut incoming = vec![0usize; body.blocks.len()];
    incoming[0] = 1;
    for &i in &order {
        for to in body.blocks[i].end.targets() {
            incoming[to] += 1;
        }
    }
    for i in order {
        while let Exit::Jump(to) = body.blocks[i].end {
            if to == i || incoming[to] != 1 {
                break;
            }
            let next = std::mem::take(&mut body.blocks[to]);
            body.blocks[i].ops.extend(next.ops);
            body.blocks[i].end = next.end;
        }
    }
}

#[test]
fn path_implications_preserve_both_word_orders() {
    use Cc::*;
    let tests = [Eq, Ne, Lo, Ls, Hi, Hs, Lt, Le, Gt, Ge];
    let words = [0, 1, (1 << 63) - 1, 1 << 63, u64::MAX];
    for fact in tests {
        for test in tests {
            let mut answers = [false; 2];
            for a in words {
                for b in words {
                    if fact.test(a, b) {
                        answers[usize::from(test.test(a, b))] = true;
                    }
                }
            }
            let expected = match answers {
                [true, false] => Some(false),
                [false, true] => Some(true),
                [true, true] => None,
                _ => unreachable!(),
            };
            assert_eq!(test.assuming(fact), expected, "{fact:?} then {test:?}");
        }
    }
}
