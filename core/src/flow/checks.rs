use super::emit::SKIP;
use super::sieve::Places as Spots;
use super::{Claim, End, Fact, Flow, Item, Logic, Node, Term, TOP};
use crate::arm::{Insn, Reg};
use crate::model::{Cmp, Reason};
use crate::parse::place::Places;
use std::collections::BTreeSet;

pub(super) const TRAP: u32 = 1 << 30;
const TEXTS: u32 = (1 << 24) - 1;

#[derive(Clone, Debug)]
pub(super) struct Check {
    any: Vec<Fact>,
    text: u32,
}

#[derive(Default)]
pub(super) struct Rows {
    pub tests: usize,
    texts: Vec<String>,
    open: BTreeSet<(usize, &'static str)>,
}

#[derive(Default)]
pub(super) struct Armed {
    pub open: Spots,
    pub given: Vec<usize>,
    pub left: Vec<(usize, Reason, usize, Claim)>,
    pub entry: usize,
}

fn carried(goal: Fact, left: (Term, Term), right: (Term, Term)) -> Vec<Vec<Fact>> {
    let whole = |(sum, part): (Term, Term)| Fact(sum, Cmp::Ge, part);
    let over = |side: (Term, Term)| whole(side).invert();
    match goal.1 {
        Cmp::Eq => vec![
            vec![whole(left), over(right)],
            vec![over(left), whole(right)],
            vec![goal],
        ],
        Cmp::Ne => vec![
            vec![over(left), over(right), goal],
            vec![whole(left), whole(right), goal],
        ],
        _ => vec![
            vec![whole(left), over(right)],
            vec![over(right), goal],
            vec![whole(left), goal],
        ],
    }
}

pub(super) fn trapped(op: &Insn) -> Option<u32> {
    match *op {
        Insn::Blo(to) | Insn::Bhs(to) | Insn::Beq(to) | Insn::Bne(to) => {
            (to & !TEXTS == TRAP).then_some(to & TEXTS)
        }
        _ => None,
    }
}

impl Rows {
    pub fn untested(&mut self, all: &[(usize, Reason)]) {
        self.open.extend(all.iter().map(|x| (x.0, kind(x.1))));
    }

    fn told(&mut self, text: String) -> u32 {
        let known = self.texts.last() == Some(&text);
        if !known {
            self.texts.push(text);
        }
        self.texts.len() as u32 - 1
    }

    pub fn unchecked(&mut self, line: usize, what: &'static str) {
        self.open.insert((line, what));
    }

    pub fn add(&self, image: &mut Vec<u8>, code: &[Insn], places: &Places) {
        let told = self.texts.iter().map(|text| places.told(text));
        let told = told.collect::<Vec<_>>();
        let mut place = image.len();
        let mut starts = Vec::new();
        for text in &told {
            starts.push(place);
            place += text.len() + 1;
        }
        for (i, op) in code.iter().enumerate() {
            let paired = i > 0 && matches!(code[i - 1], Insn::Table(..));
            if let (Insn::Word(k), false) = (op, paired) {
                let far = (starts[*k as usize] - 4 * i) as u32;
                image[4 * i..4 * i + 4].copy_from_slice(&far.to_le_bytes());
            }
        }
        for text in &told {
            image.extend(text.bytes().chain([0]));
        }
        image.resize(image.len().next_multiple_of(4), 0);
    }

    pub fn text(&self, places: &Places) -> String {
        let open = self.open.iter();
        let open = open.map(|(line, why)| format!("{}\t{why}\n", places.line(*line)));
        format!("{}\n", self.tests) + &open.collect::<String>()
    }
}

pub(super) fn title(why: Reason) -> &'static str {
    match why {
        Reason::Access => "an index is outside its slice",
        Reason::Range => "a range is outside its slice",
        Reason::Length => "a slice has another length",
        Reason::Disjoint => "two slices of a call overlap",
        Reason::Byte => "a value does not fit into a byte",
        Reason::Narrowing => "a value does not fit into its type",
        Reason::Addition => "a sum overflows",
        Reason::Multiplication => "a product overflows",
        Reason::Subtraction => "a difference is negative",
        Reason::Assertion => "an assertion is false",
        Reason::Precondition => "a precondition is false",
        Reason::Postcondition => "a postcondition is false",
        Reason::Progress => "a recursive call makes no progress",
        Reason::Invariant => "an invariant is false",
        Reason::Division => "a division by zero",
        Reason::Shift => "a shift by 64 or more",
    }
}

fn needed(item: &Item, turn: bool) -> Option<(&usize, &Reason, &Claim)> {
    match item {
        Item::Need(_, Reason::Progress, _) if turn => None,
        Item::Need(line, why, claim) => Some((line, why, claim)),
        _ => None,
    }
}

fn kind(why: Reason) -> &'static str {
    match why {
        Reason::Precondition => "precondition",
        Reason::Postcondition => "postcondition",
        Reason::Invariant => "invariant",
        Reason::Progress => "decreases",
        _ => "assertion",
    }
}

#[derive(Default, Clone)]
struct Seen {
    params: BTreeSet<usize>,
    facts: Vec<Fact>,
    tests: Vec<Vec<Fact>>,
    loads: BTreeSet<Term>,
    given: BTreeSet<Term>,
}

impl Flow {
    fn runs(&self, x: Term, seen: &Seen) -> bool {
        let most = |x: Term| {
            let tested = |f: &Fact| f.0 == x && f.1 == Cmp::Le && self.number(f.2).is_some();
            seen.facts.iter().any(tested)
        };
        match self.node(x) {
            _ if seen.given.contains(&x) => true,
            Node::Num(_) => true,
            Node::Arg(slot) => slot < self.entry_slots,
            Node::Param(p) => seen.params.contains(&p),
            Node::Load(..) => seen.loads.contains(&x),
            Node::Add(a, b) | Node::Mul(a, b) => {
                most(x) && self.runs(a, seen) && self.runs(b, seen)
            }
            Node::Sub(a, b) => {
                let fits = seen.facts.contains(&Fact(b, Cmp::Le, a));
                fits && self.runs(a, seen) && self.runs(b, seen)
            }
            Node::Div(a, b) | Node::Mod(a, b) => {
                let divides = self.number(b).is_some_and(|n| n > 0);
                let divides = divides || matches!(self.node(b), Node::Pow2(_));
                divides && self.runs(a, seen) && self.runs(b, seen)
            }
            Node::Bits(_, a, b) => self.runs(a, seen) && self.runs(b, seen),
            Node::Pow2(b) => {
                let small = |f: &Fact| *f == Fact(b, Cmp::Le, f.2) && self.number(f.2) == Some(63);
                seen.facts.iter().any(small) && self.runs(b, seen)
            }
            _ => false,
        }
    }

    fn machine(&mut self, x: Term) -> Term {
        let (kind, a, b) = match self.node(x) {
            Node::Add(a, b) => (Node::Add as fn(Term, Term) -> Node, a, b),
            Node::Sub(a, b) => (Node::Sub as _, a, b),
            Node::Mul(a, b) => (Node::Mul as _, a, b),
            Node::Div(a, b) => (Node::Div as _, a, b),
            Node::Mod(a, b) => (Node::Mod as _, a, b),
            _ => return x,
        };
        let (left, right) = (self.machine(a), self.machine(b));
        let power = self.number(right).is_some_and(u64::is_power_of_two);
        if matches!(self.node(x), Node::Mod(..)) && !power {
            let quotient = self.term(Node::Div(left, right));
            let whole = self.term(Node::Mul(right, quotient));
            return self.term(Node::Sub(left, whole));
        }
        match (left, right) == (a, b) {
            true => x,
            false => self.term(kind(left, right)),
        }
    }

    fn settled(&self, any: Vec<Fact>) -> Option<Vec<Fact>> {
        let mut open = Vec::new();
        for fact in any {
            match (self.number(fact.0), self.number(fact.2)) {
                (Some(a), Some(b)) if fact.1.test(a, b) => return None,
                (Some(_), Some(_)) => {}
                _ => open.push(fact),
            }
        }
        Some(open)
    }

    fn carries(&mut self, x: Term) -> Vec<Fact> {
        match self.node(x) {
            Node::Add(a, _) => vec![Fact(x, Cmp::Ge, a)],
            Node::Mul(a, b) => match self.number(b) {
                Some(n) if n > 0 => {
                    let most = self.constant(u64::MAX / n);
                    vec![Fact(a, Cmp::Le, most)]
                }
                Some(_) => Vec::new(),
                None => {
                    let half = self.constant(1 << 32);
                    let upper = self.term(Node::Div(x, half));
                    let upper = self.term(Node::Div(upper, half));
                    vec![Fact(upper, Cmp::Eq, self.constant(0))]
                }
            },
            _ => Vec::new(),
        }
    }

    fn posed(&mut self, why: Reason, claim: &Claim, seen: &Seen) -> Option<Vec<Vec<Fact>>> {
        let goal = claim.goal;
        if claim.bound.is_some() || claim.guards.len() > 2 {
            return None;
        }
        let other = self.swaps.iter().find(|s| s.0 == goal).map(|s| s.1);
        let other = other.filter(|_| why == Reason::Disjoint);
        let given = claim.guards.iter().map(|g| g.invert());
        let given = given.filter(|&f| Some(f) != other).collect::<Vec<_>>();
        if !given
            .iter()
            .all(|f| self.runs(f.0, seen) && self.runs(f.2, seen))
        {
            return None;
        }
        let with = |more: Vec<Fact>| given.iter().copied().chain(more).collect::<Vec<_>>();
        match why {
            Reason::Addition | Reason::Multiplication => {
                let all = self.fits(goal)?.into_iter();
                return Some(all.map(with).collect());
            }
            Reason::Access => {
                let mut out = vec![with(vec![goal])];
                if matches!(self.node(goal.0), Node::Add(..)) {
                    out.insert(0, with(self.carries(goal.0)));
                }
                return Some(out);
            }
            Reason::Disjoint => {
                return Some(vec![with(std::iter::once(goal).chain(other).collect())]);
            }
            Reason::Subtraction if self.sums(goal) => {}
            Reason::Range
            | Reason::Length
            | Reason::Byte
            | Reason::Narrowing
            | Reason::Subtraction
            | Reason::Division
            | Reason::Shift => return Some(vec![with(vec![goal])]),
            Reason::Assertion
            | Reason::Precondition
            | Reason::Postcondition
            | Reason::Progress
            | Reason::Invariant => {}
        }
        let (small, large) = match goal.1 {
            Cmp::Lt | Cmp::Le | Cmp::Eq => (goal.0, goal.2),
            Cmp::Gt | Cmp::Ge | Cmp::Ne => (goal.2, goal.0),
        };
        let (mut low, mut high) = (Vec::new(), Vec::new());
        if !self.climbs(small, seen, &mut low) || !self.climbs(large, seen, &mut high) {
            return None;
        }
        if !low.is_empty() && !high.is_empty() {
            if let (Node::Add(a, _), Node::Add(b, _), 1, 1) =
                (self.node(small), self.node(large), low.len(), high.len())
            {
                let all = carried(goal, (small, a), (large, b)).into_iter();
                return Some(all.map(with).collect());
            }
            if self.offset(small) || self.offset(large) {
                return None;
            }
        }
        if goal.1 == Cmp::Ne && !(low.is_empty() && high.is_empty()) {
            return None;
        }
        if goal.1 == Cmp::Eq {
            low.append(&mut high);
        }
        let mut out = low.into_iter().map(with).collect::<Vec<_>>();
        let over = high.into_iter().flatten().map(|f| f.invert());
        out.push(with(over.chain([goal]).collect()));
        Some(out)
    }

    fn offset(&self, x: Term) -> bool {
        match self.node(x) {
            Node::Add(a, b) | Node::Mul(a, b) => self.offset(a) || self.offset(b),
            Node::Num(n) => n >= TOP,
            Node::Bits(Logic::Flip, ..) => true,
            _ => false,
        }
    }

    fn sums(&self, goal: Fact) -> bool {
        let sum = |x: Term| matches!(self.node(x), Node::Add(..));
        sum(goal.0) || sum(goal.2)
    }

    fn fits(&mut self, goal: Fact) -> Option<Vec<Vec<Fact>>> {
        let Fact(small, Cmp::Le, large) = goal else {
            return None;
        };
        if self.number(large) == Some(u64::MAX) {
            let any = self.carries(small);
            return Some(match any.is_empty() {
                true => Vec::new(),
                false => vec![any],
            });
        }
        let top = self.constant(TOP);
        if let Some((p, n)) = self.times(large) {
            let least = self.constant(TOP - TOP / n);
            return Some(vec![vec![Fact(least, Cmp::Le, p)]]);
        }
        if let Some((p, n)) = self.times(small) {
            let most = self.constant(TOP + (TOP - 1) / n);
            return Some(vec![vec![Fact(p, Cmp::Le, most)]]);
        }
        match (self.node(small), self.node(large)) {
            (Node::Mul(..), Node::Num(_)) => Some(vec![self.carries(small), vec![goal]]),
            (Node::Num(TOP), Node::Add(p, _)) => Some(vec![vec![Fact(large, Cmp::Lt, p), goal]]),
            (Node::Add(p, _), Node::Add(a, _)) if self.number(a) == Some(u64::MAX) => Some(vec![
                vec![Fact(small, Cmp::Ge, p), Fact(small, Cmp::Lt, top)],
            ]),
            _ => None,
        }
    }

    fn times(&self, x: Term) -> Option<(Term, u64)> {
        let Node::Add(a, b) = self.node(x) else {
            return None;
        };
        let (Node::Mul(p, n), Some(TOP)) = (self.node(a), self.number(b)) else {
            return None;
        };
        let n = self.number(n).filter(|&n| n > 0 && n < TOP)?;
        self.number(p).is_none().then_some((p, n))
    }

    fn climbs(&mut self, x: Term, seen: &Seen, out: &mut Vec<Vec<Fact>>) -> bool {
        if self.runs(x, seen) {
            return true;
        }
        let fine = match self.node(x) {
            Node::Add(a, b) => self.climbs(a, seen, out) && self.climbs(b, seen, out),
            Node::Mul(a, b) => match self.number(b) {
                Some(n) => n > 0 && self.climbs(a, seen, out),
                None => self.runs(a, seen) && self.runs(b, seen),
            },
            _ => false,
        };
        if fine {
            out.push(self.carries(x));
        }
        fine
    }

    pub(super) fn called(&self, k: usize) -> Option<usize> {
        match self.blocks[k].end {
            End::Call(_, _, to) => Some(self.blocks[to].line),
            _ => None,
        }
    }

    pub(super) fn arm(&mut self, hidden: Option<usize>, done: &Spots, rows: &mut Rows) -> Armed {
        let mut armed = Armed::default();
        let mut after = std::collections::BTreeMap::<usize, Seen>::new();
        for k in self.order.clone() {
            let above = self.blocks[k].above;
            let mut seen = above.map_or_else(Seen::default, |j| after[&j].clone());
            seen.params.extend(&self.blocks[k].params);
            let mut items = std::mem::take(&mut self.blocks[k].items);
            let own = items.len();
            if let Some(hidden) = hidden.filter(|_| above.is_none()) {
                let given = self.duties.iter().skip(hidden).cloned();
                let given = given.map(|(line, c)| Item::Need(line, Reason::Precondition, c));
                let typed = self.typed.iter();
                let typed = typed.map(|&(line, f)| Item::Need(line, Reason::Narrowing, f.into()));
                let given = given.chain(typed);
                items.splice(0..0, given.collect::<Vec<_>>());
            }
            let left = match &self.blocks[k].end {
                End::Return(line, values) => {
                    seen.given.extend(values);
                    Some(*line)
                }
                _ => None,
            };
            let mut out = Vec::new();
            let lead = items.len() - own;
            for (at, item) in items.into_iter().enumerate() {
                let place = at.checked_sub(lead).map(|i| (k, i));
                let before = rows.tests;
                let turn = self.blocks[k].height.is_none();
                if let Some((line, why, claim)) = needed(&item, turn) {
                    match self.posed(*why, claim, &seen) {
                        None => {
                            match place {
                                Some(place) => drop(armed.open.insert(place)),
                                None => armed.given.push(at + hidden.unwrap_or(0)),
                            }
                            if place.is_none_or(|p| !done.contains(&p)) {
                                rows.open.insert((*line, kind(*why)));
                            }
                        }
                        Some(mut all) => {
                            if place.is_some_and(|p| done.contains(&p)) {
                                all.clear();
                            }
                            for any in all {
                                let Some(any) = self.settled(any) else {
                                    continue;
                                };
                                let real =
                                    |f: Fact| Fact(self.machine(f.0), f.1, self.machine(f.2));
                                let any = any.into_iter().map(real).collect::<Vec<_>>();
                                if !seen.tests.contains(&any) {
                                    seen.tests.push(any.clone());
                                    rows.tests += 1;
                                    let own = self.constant(rows.tests as u64);
                                    let x = self.term(Node::Decide(own, Cmp::Eq, own));
                                    let called = place.and_then(|p| {
                                        self.sources
                                            .inlined
                                            .get(&p)
                                            .copied()
                                            .or_else(|| self.called(k))
                                    });
                                    let text = match called {
                                        Some(at) if *why == Reason::Precondition => {
                                            format!("line {at}: the precondition in line {line} is false
")
                                        }
                                        _ if left.is_some() && *why == Reason::Postcondition => {
                                            format!(
                                            "line {}: the postcondition in line {line} is false\n",
                                            left.unwrap_or_default()
                                        )
                                        }
                                        _ => format!(
                                            "line {line}: {}
",
                                            title(*why)
                                        ),
                                    };
                                    let text = rows.told(text);
                                    self.checks.insert(x, Check { any, text });
                                    out.push(Item::Test(x));
                                }
                            }
                            if claim.is_plain() && *why != Reason::Progress {
                                seen.facts.push(claim.goal);
                            }
                        }
                    }
                }
                if let (Item::Need(line, why, claim), true) = (&item, rows.tests > before) {
                    let left = (*line, *why, rows.tests - before, claim.clone());
                    armed.entry += usize::from(place.is_none());
                    armed.left.push(left);
                }
                if let Item::Typed(x, _) = &item {
                    seen.loads.insert(*x);
                }
                out.push(item);
            }
            self.blocks[k].items = out;
            after.insert(k, seen);
        }
        for k in 0..self.blocks.len() {
            let tests = |&j: &usize| {
                let mut items = self.blocks[j].items.iter();
                items.any(|i| matches!(i, Item::Test(_)))
            };
            if self.blocks[k].targets().iter().any(tests) {
                self.blocks[k].level = false;
                self.blocks[k].soft = false;
            }
        }
        armed
    }

    pub(super) fn compares(&self, check: &Check) -> Vec<Term> {
        let sides = |&f: &Fact| match self.immediate(f) {
            Some((x, ..)) => vec![x],
            None => vec![f.0, f.2],
        };
        check.any.iter().flat_map(sides).collect()
    }

    pub(super) fn stop(&self, check: &Check, regs: &[Reg]) -> Result<Vec<Insn>, String> {
        if check.any.is_empty() {
            return Ok(vec![Insn::Cmp(0, 0), Insn::Beq(TRAP | check.text)]);
        }
        let mut out = Vec::new();
        let mut regs = regs.iter().copied();
        let mut next = || regs.next().ok_or("missing operand of a test");
        for (i, &fact) in check.any.iter().enumerate() {
            let rest = (check.any.len() - 1 - i) as u32;
            let (compare, op) = match self.immediate(fact) {
                Some((_, op, n)) => (Insn::Cmpi(next()?, n), op),
                None => {
                    let (a, b) = (next()?, next()?);
                    match fact.1 {
                        Cmp::Gt => (Insn::Cmp(b, a), Cmp::Lt),
                        Cmp::Le => (Insn::Cmp(b, a), Cmp::Ge),
                        op => (Insn::Cmp(a, b), op),
                    }
                }
            };
            let (op, to) = match rest {
                0 => (op.invert(), TRAP | check.text),
                _ => (op, SKIP - (2 * rest - 1)),
            };
            let jump = match op {
                Cmp::Lt => Insn::Blo(to),
                Cmp::Ge => Insn::Bhs(to),
                Cmp::Eq => Insn::Beq(to),
                _ => Insn::Bne(to),
            };
            out.extend([compare, jump]);
        }
        Ok(out)
    }
}
