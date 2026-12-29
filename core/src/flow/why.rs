use super::solve::{Known, Solver};
use super::spec::Tree;
use super::{Claim, Fact, Flow, Node, Term};
use crate::model::Cmp;

const PURSE: usize = 40_000_000;
const TRIAL: usize = 4_000_000;
const PARTS: usize = 12;
const DEPTH: usize = 3;

struct Trials<'a> {
    flow: &'a Flow,
    edits: Option<&'a super::cache::Edits>,
    known: &'a Known,
    base: &'a [Fact],
    purse: usize,
}

impl Trials<'_> {
    fn holds(&mut self, goal: &Claim) -> Option<bool> {
        let most = self.purse.min(TRIAL);
        let left = self.purse.checked_sub(TRIAL);
        let search = || Solver::fairly(self.flow, self.known, self.base, goal, most);
        let (found, cost) = match self.edits {
            Some(edits) => edits.trial(self.flow, (self.known, self.base, goal), most, search),
            None => search(),
        };
        self.purse = left.map(|_| self.purse.saturating_sub(cost))?;
        Some(found)
    }
}

fn under(goal: &Claim, guards: &[Fact], fact: Fact) -> Claim {
    let mut out = goal.clone();
    out.guards.extend(guards);
    out.goal = fact;
    out
}

impl Flow {
    fn one_step(&mut self, x: Term) -> Option<(usize, Tree)> {
        let Node::Spec(k, list) = self.node(x) else {
            return None;
        };
        let def = self.specs[k].clone();
        if def.least() || def.equates() {
            return None;
        }
        let less = match def.descent {
            None => None,
            Some(w) => {
                let at = self.actual_word(list, w)?;
                let (rest, n) = match self.node(at) {
                    Node::Num(n) => (None, n),
                    Node::Add(y, c) => (Some(y), self.number(c)?),
                    _ => return None,
                };
                let less = self.constant(n.checked_sub(1)?);
                Some((w, rest.map_or(less, |y| self.term(Node::Add(y, less)))))
            }
        };
        let less = less.map(|(w, x)| match self.node(x) {
            Node::Add(y, c) if self.number(c) == Some(0) => (w, y),
            _ => (w, x),
        });
        Some((k, self.replaced(&def.step, list, less)))
    }

    fn replaced(&mut self, tree: &Tree, list: usize, less: Option<(usize, Term)>) -> Tree {
        match tree {
            Tree::Leaf(x) => Tree::Leaf(self.rebase(*x, list, less)),
            Tree::Test(f, yes, no) => {
                let mut side = |x: Term| self.rebase(x, list, less);
                let fact = Fact(side(f.0), f.1, side(f.2));
                let [yes, no] = [yes, no].map(|t| Box::new(self.replaced(t, list, less)));
                Tree::Test(fact, yes, no)
            }
        }
    }

    fn never(&self, tree: &Tree, value: u64) -> bool {
        match tree {
            Tree::Leaf(x) => self.number(*x).is_some_and(|n| n != value),
            Tree::Test(_, yes, no) => self.never(yes, value) && self.never(no, value),
        }
    }

    fn unsaid(
        &mut self,
        tree: &Tree,
        value: u64,
        guards: &mut Vec<Fact>,
        out: &mut Vec<(Vec<Fact>, Fact)>,
    ) {
        match tree {
            Tree::Leaf(x) => {
                if self.number(*x) != Some(value) {
                    let value = self.constant(value);
                    out.push((guards.clone(), Fact(*x, Cmp::Eq, value)));
                }
            }
            Tree::Test(fact, yes, no) => {
                let sides = [(*fact, yes, no), (fact.invert(), no, yes)];
                for (fact, good, bad) in sides {
                    if self.never(bad, value) {
                        out.push((guards.clone(), fact));
                        return self.unsaid(good, value, guards, out);
                    }
                }
                for (fact, side, _) in sides {
                    guards.push(fact);
                    self.unsaid(side, value, guards, out);
                    guards.pop();
                }
            }
        }
    }

    pub(super) fn role(&self, at: usize, text: &mut String) {
        for role in self.titles.roles.get(&at).into_iter().flatten() {
            text.push_str("\u{1f}hint: ");
            text.push_str(role);
        }
    }

    pub(super) fn narrower(
        &mut self,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
        text: &mut String,
        edits: Option<&super::cache::Edits>,
    ) {
        let mut now = goal.clone();
        let mut cases = Vec::new();
        let mut purse = PURSE;
        for _ in 0..DEPTH {
            let Some((case, left)) = self.case(known, base, &now, purse, edits) else {
                break;
            };
            now.guards.push(case);
            cases.push(Claim::from(case));
            purse = left;
        }
        let mut out = Vec::new();
        if !cases.is_empty() {
            let texts = cases.iter().map(|c| self.voiced(known, c));
            let texts = texts.map(|t| format!("`{t}`")).collect::<Vec<_>>();
            out.push(format!(
                "only the case with {} is open",
                texts.join(" and ")
            ));
        }
        if let Some((name, parts)) = self.broken(known, base, &now, purse, edits) {
            let texts = parts.iter().map(|c| self.voiced(known, c));
            let texts = texts.map(|t| format!("`{t}`")).collect::<Vec<_>>();
            out.push(format!("not shown of '{name}': {}", texts.join(", ")));
        }
        for hint in out {
            text.push_str("\u{1f}hint: ");
            text.push_str(&hint.replace(['\t', '\n'], " "));
        }
    }

    fn broken(
        &mut self,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
        purse: usize,
        edits: Option<&super::cache::Edits>,
    ) -> Option<(String, Vec<Claim>)> {
        let Fact(a, Cmp::Eq, b) = goal.goal else {
            return None;
        };
        let (x, value) = match (self.number(a), self.number(b)) {
            (None, Some(n)) => (a, n),
            (Some(n), None) => (b, n),
            _ => return None,
        };
        let (k, tree) = self.one_step(x)?;
        let mut parts = Vec::new();
        self.unsaid(&tree, value, &mut Vec::new(), &mut parts);
        if parts.len() < 2 || parts.len() > PARTS {
            return None;
        }
        let flow = &*self;
        let mut trials = Trials {
            flow,
            edits,
            known,
            base,
            purse,
        };
        let mut open = Vec::new();
        for (guards, fact) in &parts {
            if !trials.holds(&under(goal, guards, *fact))? {
                open.push(Claim {
                    bound: None,
                    guards: guards.clone(),
                    goal: *fact,
                });
            }
        }
        let some = !open.is_empty() && open.len() < parts.len();
        let name = self.specs[k].name.trim_start_matches("spec_").to_string();
        some.then_some((name, open))
    }

    fn case(
        &mut self,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
        purse: usize,
        edits: Option<&super::cache::Edits>,
    ) -> Option<(Fact, usize)> {
        let mut tests = Vec::new();
        for x in [goal.goal.0, goal.goal.2] {
            if let Some((_, Tree::Test(fact, ..))) = self.one_step(x) {
                if !goal.guards.iter().any(|&g| g == fact || g == fact.invert()) {
                    tests.push(fact);
                }
            }
        }
        let flow = &*self;
        let mut trials = Trials {
            flow,
            edits,
            known,
            base,
            purse,
        };
        for fact in tests {
            let sure = [fact, fact.invert()].map(|f| trials.holds(&under(goal, &[], f)));
            if sure[0]? || sure[1]? {
                continue;
            }
            let [yes, no] = [fact, fact.invert()].map(|f| under(goal, &[f], goal.goal));
            let (yes, no) = (trials.holds(&yes)?, trials.holds(&no)?);
            if yes != no {
                let open = if yes { fact.invert() } else { fact };
                return Some((open, trials.purse));
            }
        }
        None
    }
}
