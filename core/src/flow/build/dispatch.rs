use super::{Builder, Cursor, End, Fact, Slot, Term, PLAIN};
use crate::flow::{adopt, emit, Logic, Node};
use crate::model::{Cmp, Width};
use crate::parse::{Condition, Expr, Guard, Line, Stmt};

const MIN_KEYS: usize = 5;

#[derive(Clone, Copy)]
struct Key {
    value: u64,
    line: usize,
    target: usize,
}

#[derive(Default)]
struct Cases<'a> {
    value: Option<Term>,
    keys: Vec<Key>,
    arms: Vec<&'a [Line]>,
}

impl<'a> Cases<'a> {
    fn alternatives(&mut self, s: &Cursor, guard: &'a Guard) -> Option<()> {
        match guard {
            Guard::Or(a, b) => {
                self.alternatives(s, a)?;
                self.alternatives(s, b)
            }
            Guard::Test(line, Condition(a, Cmp::Eq, b)) => {
                let (name, n) = match (a, b) {
                    (Expr::Name(name), Expr::Num(n)) | (Expr::Num(n), Expr::Name(name)) => {
                        (name, n)
                    }
                    _ => return None,
                };
                let slot = s.names.get(name)?;
                if slot.origin.is_some()
                    || slot.tag.is_some()
                    || matches!(slot.width, Width::Signed(_))
                    || *self.value.get_or_insert(slot.term) != slot.term
                {
                    return None;
                }
                self.keys.push(Key {
                    value: *n,
                    line: *line,
                    target: self.arms.len(),
                });
                Some(())
            }
            _ => None,
        }
    }

    fn from_tail(s: &Cursor, mut lines: &'a [Line]) -> Option<Self> {
        let mut cases = Self::default();
        let returns = |body: &[Line]| {
            matches!(
                body,
                [Line(
                    _,
                    Stmt::Return(Expr::Num(_) | Expr::Variant(..) | Expr::Name(_))
                )]
            )
        };
        while let [Line(_, Stmt::If(guard, yes, no)), rest @ ..] = lines {
            if !returns(yes) {
                return None;
            }
            cases.alternatives(s, guard)?;
            cases.arms.push(yes);
            lines = match (no.is_empty(), rest.is_empty()) {
                (true, _) => rest,
                (_, true) => no,
                _ => return None,
            };
        }
        if !returns(lines) || cases.keys.len() < MIN_KEYS {
            return None;
        }
        cases.arms.push(lines);
        cases.keys.sort_unstable_by_key(|k| k.value);
        let count = cases.keys.last()?.value.saturating_add(1);
        if emit::dense(count, cases.keys.len())
            || cases.keys.windows(2).any(|p| p[0].value == p[1].value)
        {
            return None;
        }
        Some(cases)
    }

    fn constants(&self) -> Option<Vec<u64>> {
        const STRAIGHT_LINE: usize = 128;
        if self.keys.len() * 2 > STRAIGHT_LINE {
            return None;
        }
        let payload = self
            .arms
            .iter()
            .map(|arm| match arm {
                [Line(_, Stmt::Return(Expr::Num(n)))] => Some(*n),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let fallback = *payload.last()?;
        let mut buffer = Vec::new();
        let mut words = |value| {
            buffer.clear();
            emit::load_constant(&mut buffer, 0, value);
            buffer.len()
        };
        let mut selected = 1 + words(fallback);
        let mut branches = payload.iter().map(|&n| 1 + words(n)).sum::<usize>();
        let mut previous: Option<u64> = None;
        for key in &self.keys {
            let compare = if key.value < 4096 {
                0
            } else {
                words(key.value)
            };
            let written = previous.map_or(compare, |last| {
                let diff = last ^ key.value;
                let lanes = (0..4).filter(|i| (diff >> (16 * i)) as u16 != 0).count();
                compare.min(lanes)
            });
            branches += 2 + written;
            let result = payload[key.target];
            if result != fallback {
                selected += 2 + compare + words(result);
            }
            previous = Some(key.value);
        }
        (selected <= STRAIGHT_LINE && selected < branches).then_some(payload)
    }
}

impl<'a> Builder<'a> {
    pub(super) fn dispatch(&mut self, s: &Cursor, lines: &'a [Line]) -> Result<bool, String> {
        if !self.frames.is_empty()
            || !self.function.signature.returned.is_empty()
            || adopt::given().is_some()
            || !crate::switch::on("PEL_DISPATCH")
        {
            return Ok(false);
        }
        let Some(mut cases) = Cases::from_tail(s, lines) else {
            return Ok(false);
        };
        let value = cases.value.expect("a tested value");
        if matches!(
            self.flow.node(value),
            Node::Num(_) | Node::Bits(Logic::Flip, ..)
        ) {
            return Ok(false);
        }
        let continued = self.flow.blocks[s.block]
            .via
            .and_then(|fact| self.flow.immediate(fact))
            .is_some_and(|(x, op, _)| x == value && matches!(op, Cmp::Eq | Cmp::Ne));
        if !continued && self.function.results() == [Width::Word] {
            if let Some(payload) = cases.constants() {
                self.blend(s.clone(), value, &cases, &payload)?;
                return Ok(true);
            }
        }
        let exits = cases
            .arms
            .iter()
            .map(|body| {
                self.line = body[0].0;
                self.block(None, None)
            })
            .collect::<Vec<_>>();
        for key in &mut cases.keys {
            key.target = exits[key.target];
        }
        let other = *exits.last().expect("a default");
        self.split_keys(s.block, value, &cases.keys, other)?;
        for (block, body) in exits.into_iter().zip(cases.arms) {
            self.settle(block, s.block);
            self.start(block);
            self.flow.dispatch_exits.insert(block);
            self.lines(
                Cursor {
                    block,
                    names: s.names.clone(),
                },
                body,
            )?;
        }
        Ok(true)
    }

    fn blend(
        &mut self,
        mut s: Cursor,
        value: Term,
        cases: &Cases<'_>,
        payload: &[u64],
    ) -> Result<(), String> {
        const NAME: &str = "$choice";
        let fallback = *payload.last().expect("a default");
        let init = Slot {
            term: self.flow.constant(fallback),
            tag: None,
            mutable: true,
            origin: None,
            width: Width::Word,
        };
        s.names.insert(NAME.into(), init);
        for key in &cases.keys {
            if payload[key.target] == fallback {
                continue;
            }
            self.line = key.line;
            let split = s.block;
            self.flow.blocks[split].level = true;
            let a = self.block(None, None);
            let b = self.block(None, None);
            let n = self.flow.constant(key.value);
            self.finish(split, End::Branch(Fact(value, Cmp::Eq, n), a, b))?;
            let mut ends = Vec::new();
            for block in [a, b] {
                self.settle(block, split);
                self.start(block);
                let mut names = s.names.clone();
                if block == a {
                    let hit = self.flow.constant(payload[key.target]);
                    names.get_mut(NAME).expect("a choice").term = hit;
                }
                ends.push(Cursor { block, names });
            }
            s = self
                .join(split, &s.names, ends, &[], PLAIN)?
                .expect("two arms");
        }
        self.line = cases.arms.last().expect("a default")[0].0;
        self.flow.dispatch_exits.insert(s.block);
        let result = s.names[NAME].term;
        self.leave(self.line, s, &[(result, None)])
    }

    fn split_keys(
        &mut self,
        mut at: usize,
        value: Term,
        keys: &[Key],
        other: usize,
    ) -> Result<(), String> {
        let mid = keys.len() / 2;
        if keys.len() >= MIN_KEYS {
            let key = keys[mid];
            self.line = key.line;
            let n = self.flow.constant(key.value);
            let test = self.block(None, None);
            self.finish(at, End::Branch(Fact(value, Cmp::Eq, n), key.target, test))?;
            self.settle(test, at);
            self.start(test);
            let low = self.block(None, None);
            let high = self.block(None, None);
            self.finish(test, End::Branch(Fact(value, Cmp::Lt, n), low, high))?;
            for (block, part) in [(low, &keys[..mid]), (high, &keys[mid + 1..])] {
                self.settle(block, test);
                self.start(block);
                self.split_keys(block, value, part, other)?;
            }
        } else {
            for (index, key) in keys.iter().enumerate() {
                self.line = key.line;
                let last = index + 1 == keys.len();
                let next = if last { other } else { self.block(None, None) };
                let n = self.flow.constant(key.value);
                self.finish(at, End::Branch(Fact(value, Cmp::Eq, n), key.target, next))?;
                if !last {
                    self.settle(next, at);
                    self.start(next);
                    at = next;
                }
            }
        }
        Ok(())
    }
}
