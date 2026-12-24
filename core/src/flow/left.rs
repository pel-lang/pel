use super::checks::title;
use super::tell::{Seen, Voice};
use super::{Claim, Flow, Node, Term};
use crate::model::{Cmp, Reason};
use crate::parse::place::Places;
use std::collections::BTreeMap;

const SHOWN: usize = 6;
const LARGEST: &str = " <= 18446744073709551615";

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Cause {
    Entry,
    Length(String),
    Argument(String),
    Result(String),
    Loop(String),
    Memory(String),
    Packed(String),
    Other,
}

pub(super) type Left = (usize, Reason, usize, Claim);

pub(super) struct Gap {
    line: usize,
    why: Reason,
    tests: usize,
    open: String,
    least: u64,
    cause: Cause,
}

impl Flow {
    fn leaves(&self, x: Term, packed: bool, out: &mut Vec<(Term, bool)>) {
        match self.node(x) {
            Node::Num(_) => {}
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                self.leaves(a, packed, out);
                self.leaves(b, packed, out);
            }
            Node::Div(a, b) | Node::Mod(a, b) | Node::Bits(_, a, b) => {
                self.leaves(a, true, out);
                self.leaves(b, true, out);
            }
            Node::Pow2(a) | Node::Wrap(a) => self.leaves(a, true, out),
            _ => out.push((x, packed)),
        }
    }

    fn cause(&self, claim: &Claim, voice: &Voice) -> (Cause, u64) {
        let goal = claim.goal;
        let (small, large) = match goal.1 {
            Cmp::Gt | Cmp::Ge => (goal.2, goal.0),
            _ => (goal.0, goal.2),
        };
        let own = |x: Term| matches!(self.node(x), Node::Arg(_));
        if let (Some(n), true, Cmp::Lt | Cmp::Le | Cmp::Gt | Cmp::Ge) =
            (self.number(small), own(large), goal.1)
        {
            let least = n.saturating_add(u64::from(matches!(goal.1, Cmp::Lt | Cmp::Gt)));
            return (Cause::Length(voice.term(large, false)), least);
        }
        let mut leaves = Vec::new();
        self.leaves(small, false, &mut leaves);
        self.leaves(large, false, &mut leaves);
        if !leaves.is_empty() && leaves.iter().all(|&(x, _)| own(x)) {
            return (Cause::Argument(voice.claim(claim)), 0);
        }
        let read = |x: Term| matches!(self.node(x), Node::Load(..));
        if let Some(&(x, packed)) = leaves.iter().find(|l| read(l.0)) {
            let text = voice.term(x, false);
            let cause = if packed { Cause::Packed } else { Cause::Memory };
            return (cause(text), 0);
        }
        for &(x, packed) in &leaves {
            let Node::Param(p) = self.node(x) else {
                continue;
            };
            let name = voice.term(x, false);
            let home = self.blocks.iter().position(|b| b.params.contains(&p));
            let Some(home) = home else {
                continue;
            };
            let cause = match &self.blocks[home] {
                _ if packed => Cause::Packed(name),
                _ if self.resumes(home) => Cause::Result(name),
                b if b.loops.last() == Some(&home) => Cause::Loop(name),
                _ => continue,
            };
            return (cause, 0);
        }
        (Cause::Other, 0)
    }

    pub(super) fn lacking(&self, left: &Left, entry: bool) -> Gap {
        let (line, why, tests, claim) = left;
        let (line, why, tests) = (*line, *why, *tests);
        let mut own = Seen::default();
        self.look_claim(claim, &mut own);
        let now = own.states.iter().copied().max_by_key(|&m| self.age(m));
        let voice = Voice { flow: self, now };
        let (cause, least) = match entry {
            true => (Cause::Entry, 0),
            false => self.cause(claim, &voice),
        };
        Gap {
            line,
            why,
            tests,
            open: voice
                .claim(claim)
                .replace(&u64::MAX.to_string(), "the largest number"),
            least,
            cause,
        }
    }
}

impl Cause {
    fn advice(&self, least: u64) -> String {
        match self {
            Self::Length(name) => format!("add `requires {name} >= {least}`"),
            Self::Argument(claim) if claim.ends_with(LARGEST) => {
                "an argument has no known limit: add one to `requires`, or test it".into()
            }
            Self::Argument(claim) => format!("add `requires {claim}`, or test it"),
            Self::Result(name) => {
                format!("`{name}` is the result of a call: say its limit in the `ensures` there")
            }
            Self::Loop(name) => {
                format!("`{name}` changes in a loop: say its limit in an `invariant`")
            }
            Self::Memory(cell) => {
                format!("`{cell}` is read from memory and has no known limit: test it before use")
            }
            Self::Packed(value) => format!(
                "a part of `{value}` is used: the limit of the packed value is not known, test the part"
            ),
            Self::Entry => {
                "the contract of the public function, tested once for each call".into()
            }
            Self::Other => "no proposal".into(),
        }
    }
}

pub(super) fn report(functions: &[(String, Vec<Gap>)], all: usize, places: &Places) -> String {
    let count = |gaps: &[Gap]| gaps.iter().map(|g| g.tests).sum::<usize>();
    let open = functions.iter().filter(|f| !f.1.is_empty());
    let mut open = open.collect::<Vec<_>>();
    open.sort_by_key(|f| std::cmp::Reverse(count(&f.1)));
    let total = open.iter().map(|f| count(&f.1)).sum::<usize>();
    let mut out = format!(
        "{total} of {all} tests remain, in {} of {} functions\n",
        open.len(),
        functions.len()
    );
    for (name, gaps) in open {
        out += &format!("\n{name}: {}\n", count(gaps));
        let mut groups = BTreeMap::<&Cause, Vec<&Gap>>::new();
        for gap in gaps {
            groups.entry(&gap.cause).or_default().push(gap);
        }
        let mut groups = groups.into_iter().collect::<Vec<_>>();
        let size = |g: &[&Gap]| g.iter().map(|g| g.tests).sum::<usize>();
        groups.sort_by_key(|g| std::cmp::Reverse(size(&g.1)));
        for (cause, group) in groups {
            let least = group.iter().map(|g| g.least).max().unwrap_or(0);
            out += &format!("  {}: {}\n", size(&group), cause.advice(least));
            for gap in group.iter().take(SHOWN) {
                let line = places.line(gap.line);
                out += &format!("    line {line}: {}, open: {}\n", title(gap.why), gap.open);
            }
            if group.len() > SHOWN {
                out += &format!("    and {} more\n", group.len() - SHOWN);
            }
        }
    }
    out
}
