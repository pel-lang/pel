use super::{plain, Cmp, Fact, Node, Solver, State, Term};
use crate::flow::spec::{Proved, FORMAL};
use crate::flow::{Actual, Claim, Flow, Slot};
use crate::parse::Kind;
use std::collections::BTreeSet;
use std::fmt::Write;

pub(in crate::flow) const TRY: &str = "{ assumption | arith | { diffs; arith } | { simp >> { arith | { diffs; arith } | { ifs >> { arith | simp } } } } | close }";

const JOINED: usize = usize::MAX;

fn opened(claim: &Claim) -> String {
    match claim.goal.1 {
        Cmp::Ne => (0..claim.guards.len() + 2)
            .map(|i| format!("take g{i}; "))
            .collect(),
        _ => "intro; ".to_string(),
    }
}

type Given = Vec<Option<Actual>>;

fn param(lemma: &Proved, word: usize) -> Option<usize> {
    let mut at = 0;
    lemma.kinds.iter().position(|kind| {
        let here = at == word;
        at += if matches!(kind, Kind::Slice(_)) { 3 } else { 1 };
        here
    })
}

impl Solver<'_> {
    pub(super) fn goes_on(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let made = self.flow.keeping && !s.nested;
        if !made || self.flow.lemmas.iter().all(|l| l.joins.is_none()) {
            return false;
        }
        let calls = atoms.iter().filter_map(|&x| match self.flow.node(x) {
            Node::Spec(k, list) => Some((x, k, list)),
            _ => None,
        });
        let calls = calls.collect::<Vec<_>>();
        for (index, lemma) in self.flow.lemmas.clone().iter().enumerate() {
            let (Some((k, _)), Some(_)) = (lemma.keeps, lemma.joins) else {
                continue;
            };
            let own = calls.iter().filter(|c| c.1 == k);
            let own = own.map(|c| (c.0, c.2)).collect::<Vec<_>>();
            for &(y, rest) in &own {
                let Some(field) = self.field(lemma, rest) else {
                    continue;
                };
                for list in self.origins(s, (lemma, field), rest) {
                    if self.gone_on(s, (index, field), (y, rest), list, &own) {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub(super) fn continues(&mut self, s: &mut State, atoms: &[Term], tests: &[Fact]) -> bool {
        if self.flow.lemmas.iter().all(|l| l.joins.is_none()) {
            return false;
        }
        let mut near = atoms.to_vec();
        for test in tests.iter().chain(&self.later.clone()) {
            let own = self.atoms(&[], *test);
            near.extend(own.into_iter().filter(|x| !atoms.contains(x)));
        }
        near.len() > atoms.len() && self.goes_on(s, &near)
    }

    fn field(&self, lemma: &Proved, list: usize) -> Option<usize> {
        if lemma.ensures.len() < 2 {
            return Some(0);
        }
        let Some(Actual::Scalar(x)) = self.flow.lists[list].last() else {
            return None;
        };
        let field = usize::try_from(self.flow.number(*x)?).ok()?;
        (field < lemma.ensures.len()).then_some(field)
    }

    fn given(&self, lemma: &Proved, formal: usize, actual: usize, out: &mut Given) -> bool {
        let mut pairs = self.flow.lists[formal].iter().zip(&self.flow.lists[actual]);
        pairs.all(|(formal, actual)| {
            let word = match *formal {
                Actual::Slice(x, ..) | Actual::Scalar(x) => self.flow.node(x),
            };
            let Node::Arg(word) = word else {
                return true;
            };
            let at = word.checked_sub(FORMAL).and_then(|w| param(lemma, w));
            at.is_some_and(|at| out[at].replace(*actual).is_none_or(|x| x == *actual))
        })
    }

    fn origins(&mut self, s: &State, (lemma, field): (&Proved, usize), rest: usize) -> Vec<usize> {
        let formal = match self.flow.node(lemma.ensures[field].goal.0) {
            Node::Add(_, after) => self.flow.node(after),
            node => node,
        };
        let Node::Spec(_, formal) = formal else {
            return Vec::new();
        };
        let mut known = vec![None; lemma.kinds.len()];
        if !self.given(lemma, formal, rest, &mut known) {
            return Vec::new();
        }
        let mut starts = self.flow.lists[formal].iter().zip(&self.flow.lists[rest]);
        let start = starts.find_map(|pair| match pair {
            (Actual::Scalar(a), Actual::Scalar(b)) => match self.flow.node(*a) {
                Node::Spec(g, list) => Some((g, list, *b)),
                _ => None,
            },
            _ => None,
        });
        let Some((g, before, value)) = start else {
            return Vec::new();
        };
        let sides = s.facts.iter().filter(|f| f.1 == Cmp::Eq);
        let sides = sides.flat_map(|f| [(f.0, f.2), (f.2, f.0)]);
        let sides = sides.filter(|f| f.0 == value).map(|f| f.1);
        let mut out = Vec::<Vec<Actual>>::new();
        for call in std::iter::once(value).chain(sides) {
            let Node::Spec(own, list) = self.flow.node(call) else {
                continue;
            };
            let mut found = known.clone();
            let round = self.flow.lists[list].contains(&Actual::Scalar(value));
            if own != g || round || !self.given(lemma, before, list, &mut found) {
                continue;
            }
            let found = found.into_iter().collect::<Option<Vec<_>>>();
            let mut slices = found.iter().flatten();
            let mut slices = slices.by_ref().filter(|a| matches!(a, Actual::Slice(..)));
            if slices.next() != slices.next() {
                out.extend(found);
            }
        }
        let mut lists = Vec::<usize>::new();
        for list in out {
            let list = self.flow.list(list);
            if !lists.iter().any(|&other| self.even(s, other, list)) {
                lists.push(list);
            }
        }
        lists
    }

    fn even(&self, s: &State, a: usize, b: usize) -> bool {
        let mut pairs = self.flow.lists[a].iter().zip(&self.flow.lists[b]);
        pairs.all(|pair| match pair {
            (Actual::Scalar(a), Actual::Scalar(b)) => {
                a == b || self.flow.entails(&s.facts, Fact(*a, Cmp::Eq, *b))
            }
            (a, b) => a == b,
        })
    }

    fn renamed(&mut self, s: &State, k: usize, list: usize, other: usize) -> Option<String> {
        let pairs = self.flow.lists[list].iter().zip(&self.flow.lists[other]);
        let pairs = pairs.filter_map(|pair| match pair {
            (Actual::Scalar(a), Actual::Scalar(b)) if a != b => Some((*a, *b)),
            _ => None,
        });
        let pairs = pairs.collect::<Vec<_>>();
        if pairs.is_empty() {
            return None;
        }
        let sides = [list, other].map(|list| {
            let words = self.flow.words(list, &plain);
            self.flow.applied(k, &words)
        });
        let equal = self.alike(s, pairs);
        let name = self.fresh("join");
        self.line(&format!(
            "have {name} \"{} = {}\" {{ {equal} }}",
            sides[0], sides[1]
        ));
        Some(name)
    }

    fn gone_on(
        &mut self,
        s: &mut State,
        (index, field): (usize, usize),
        (y, rest): (Term, usize),
        list: usize,
        calls: &[(Term, usize)],
    ) -> bool {
        let lemma = self.flow.lemmas[index].clone();
        let fact = self.flow.rebase_claim(&lemma.ensures[field], list, None);
        let fact = fact.goal;
        let (before, after) = match self.flow.node(fact.0) {
            Node::Add(before, after) => (Some(before), after),
            _ => (None, fact.0),
        };
        let sides = (self.flow.node(after), self.flow.node(fact.2));
        let (Node::Spec(k, near), Node::Spec(_, far)) = sides else {
            return false;
        };
        if !self.even(s, near, rest) {
            return false;
        }
        let known = |x: Term| {
            let sides = s.facts.iter().flat_map(|f| [f.0, f.2]);
            sides.into_iter().any(|side| side == x)
        };
        let whole = calls.iter().find(|c| self.even(s, c.1, far)).copied();
        let made = (s.cases.is_empty() && known(y)).then_some((fact.2, far));
        let Some((x, whole)) = whole.or(made) else {
            return false;
        };
        if x == y || !s.paired.insert((x, y, JOINED)) {
            return false;
        }
        let mark = self.out.len();
        let needs = lemma.requires.iter();
        let needs = needs.map(|c| self.flow.rebase_claim(c, list, None));
        let needs = needs.collect::<Vec<_>>();
        if !needs.iter().all(|need| self.supply(s, need)) {
            self.out.truncate(mark);
            return false;
        }
        let name = format!("{}_{field} \"h\"", lemma.name);
        let proof = self.flow.using(&name, (index, list, field), "", &[]);
        let own = self.fresh("join");
        let text = self.state(fact);
        self.line(&format!("have {own} \"{text}\" {{ {proof} }}"));
        let mut rules = Vec::new();
        for (list, made) in [(whole, far), (rest, near)] {
            rules.extend(self.renamed(s, k, list, made));
        }
        rules.push(own);
        let y = before.map_or(y, |before| self.flow.term(Node::Add(before, y)));
        let rules = rules.join(", ");
        let proof = format!("rewrite [{rules}] >> {{ assumption | rewrite [reflexive] }}");
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }
}

impl Flow {
    fn offset_rules(&self, list: usize, goal: Fact) -> (String, String) {
        let starts = self.lists[list].iter().filter_map(|a| match a {
            Actual::Slice(_, _, start, _) => self.number(*start).filter(|&n| n > 0),
            Actual::Scalar(_) => None,
        });
        let starts = starts.collect::<BTreeSet<_>>();
        let (mut turns, mut rules) = (String::new(), "add_assoc".to_string());
        let steps = self.steps(goal);
        for n in starts.union(&steps) {
            write!(
                turns,
                "have turn{n} \"!j. {n} + j = j + {n}\" {{ intro; arith }}; "
            )
            .unwrap();
            write!(rules, ", turn{n}").unwrap();
        }
        (turns, rules)
    }

    pub(super) fn align_offsets(&self, list: usize, goal: Fact) -> String {
        if !self.lists[list]
            .iter()
            .any(|arg| matches!(arg, Actual::Slice(_, _, base, _) if self.number(*base) != Some(0)))
        {
            return String::new();
        }
        let (turns, rules) = self.offset_rules(list, goal);
        if turns.is_empty() {
            return String::new();
        }
        format!(" | {{ {turns}simp_at raw [{rules}]; simp [{rules}] >> assumption }}")
    }

    pub(in crate::flow) fn using(
        &mut self,
        name: &str,
        (index, list, j): (usize, usize, usize),
        first: &str,
        near: &[(usize, String)],
    ) -> String {
        let lemma = self.lemmas[index].clone();
        let words = self.words(list, &plain);
        let skip = lemma.induction.filter(|_| !first.is_empty());
        let given = words
            .iter()
            .enumerate()
            .filter(|(w, _)| Some(*w) != skip)
            .map(|(_, w)| format!(" \"{w}\""))
            .collect::<String>();
        let names = |slot: Slot| match slot {
            Slot::Arg(k) if k >= FORMAL => words[k - FORMAL].clone(),
            slot => plain(slot),
        };
        let names = |slot: Slot| match names(slot) {
            zero if zero == "0" => "(0)".to_string(),
            name => name,
        };
        let raw = self.announce(&lemma.ensures[j], &names);
        let mut close = String::new();
        for claim in &lemma.requires {
            let real = self.rebase_claim(claim, list, None);
            let Some((p, ..)) = real.bound else {
                let mut tries = TRY.to_string();
                let near = near.iter().filter(|_| !real.guards.is_empty());
                for (n, spot) in near {
                    write!(tries, " | {{ intro; apply need{n}{spot} >> {TRY} }}").unwrap();
                }
                write!(close, " {{ {tries} }}").unwrap();
                continue;
            };
            let (turns, rules) = self.offset_rules(list, real.goal);
            let text = self.announce(&real, &plain);
            let goal = self.state(real.goal, &plain);
            let spot = plain(Slot::Param(p));
            let open = opened(&real);
            write!(close, " {{ {TRY} | {{ have every \"{text}\" {{ assumption }}; intro_as \"{spot}\"; {open}have part \"{goal}\" {{ apply every \"{spot}\" >> {TRY} }}; {{ assumption | {{ {turns}simp_at part [{rules}]; simp [{rules}] >> {TRY} }} }} }} }}").unwrap();
        }
        let rule = format!("apply {name}{given}{first}{close}");
        let real = self.rebase_claim(&lemma.ensures[j], list, None);
        let moved = real.bound.is_some() && self.announce(&real, &plain) != raw;
        let inner = match real.bound {
            Some((p, ..)) if moved => {
                let (spot, open) = (plain(Slot::Param(p)), opened(&real));
                format!(" | {{ intro_as \"{spot}\"; {open}apply raw \"{spot}\" >> {TRY} }} | {{ simp_at raw [add_assoc] >> {TRY} }}")
            }
            _ => String::new(),
        };
        let turn = self.align_offsets(list, real.goal);
        format!(
            "have raw \"{raw}\" {{ {rule} }}; {{ {TRY} | {{ simp [add_assoc] >> {TRY} }}{inner}{turn} }}"
        )
    }
}
