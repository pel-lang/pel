use super::spec::{Actual, Tree, FORMAL};
use super::{Fact, Flow, Node, Slot, Term};
use std::cell::Cell;
use std::collections::BTreeSet;
use std::fmt::Write;

const FUEL: usize = 4_000_000;
const DEPTH: usize = 900;
const CELL: usize = 32;
pub(super) const LARGE: usize = 64;

struct Run<'a> {
    flow: &'a Flow,
    fuel: Cell<usize>,
}

impl Run<'_> {
    fn value(&self, x: Term, words: &[u128], depth: usize) -> Option<u128> {
        self.fuel.set(self.fuel.get().checked_sub(1)?);
        if depth > DEPTH {
            return None;
        }
        let of = |x| self.value(x, words, depth + 1);
        match self.flow.node(x) {
            Node::Num(n) => Some(n.into()),
            Node::Arg(w) => words.get(w.checked_sub(FORMAL)?).copied(),
            Node::Add(a, b) => of(a)?.checked_add(of(b)?),
            Node::Sub(a, b) => of(a)?.checked_sub(of(b)?),
            Node::Mul(a, b) => of(a)?.checked_mul(of(b)?),
            Node::Div(a, b) => of(a)?.checked_div(of(b)?),
            Node::Mod(a, b) => of(a)?.checked_rem(of(b)?),
            Node::Wrap(a) => Some(of(a)? % (1 << 64)),
            Node::Decide(a, op, b) => Some(self.test(Fact(a, op, b), words, depth + 1)?.into()),
            Node::Spec(k, list) => {
                let mut given = Vec::new();
                for actual in &self.flow.lists[list] {
                    let Actual::Scalar(x) = *actual else {
                        return None;
                    };
                    given.push(of(x)?);
                }
                self.call(k, given, depth + 1)
            }
            _ => None,
        }
    }

    fn test(&self, Fact(a, op, b): Fact, words: &[u128], depth: usize) -> Option<bool> {
        let a = self.value(a, words, depth + 1)?;
        let b = self.value(b, words, depth + 1)?;
        Some(op.test(a, b))
    }

    fn call(&self, k: usize, mut words: Vec<u128>, mut depth: usize) -> Option<u128> {
        let def = &self.flow.specs[k];
        if def.least() {
            return None;
        }
        let mut at = &def.step;
        if let (Some(w), Some(base)) = (def.descent, &def.base) {
            depth += 1;
            match words[w].checked_sub(1) {
                None => at = base,
                Some(n) => words[w] = n,
            }
        }
        loop {
            match at {
                Tree::Leaf(x) => return self.value(*x, &words, depth),
                Tree::Test(f, yes, no) => {
                    at = if self.test(*f, &words, depth)? {
                        yes
                    } else {
                        no
                    };
                    depth += 1;
                }
            }
        }
    }
}

impl Flow {
    pub(super) fn closed(&self, k: usize, words: &[u64]) -> Option<u64> {
        let run = Run {
            flow: self,
            fuel: Cell::new(FUEL),
        };
        let words = words.iter().map(|&n| n.into()).collect();
        u64::try_from(run.call(k, words, 0)?).ok()
    }

    fn used(&self, x: Term, out: &mut BTreeSet<usize>) -> bool {
        match self.node(x) {
            Node::Num(_) | Node::Arg(_) => true,
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Decide(a, _, b) => self.used(a, out) && self.used(b, out),
            Node::Wrap(a) => self.used(a, out),
            Node::Spec(k, list) => {
                let args = self.lists[list].iter();
                args.fold(true, |all, a| match a {
                    Actual::Scalar(x) => self.used(*x, out) && all,
                    Actual::Slice(..) => false,
                }) && (!out.insert(k) || self.uses(k, out))
            }
            _ => false,
        }
    }

    fn uses(&self, k: usize, out: &mut BTreeSet<usize>) -> bool {
        let def = &self.specs[k];
        let terms = def.base.iter().chain([&def.step]).flat_map(Tree::terms);
        def.words > 0 && !def.least() && terms.into_iter().all(|x| self.used(x, out))
    }

    pub(super) fn codes(&self, k: usize) -> Option<Vec<String>> {
        let mut out = BTreeSet::from([k]);
        self.uses(k, &mut out).then_some(())?;
        let names = out.iter().flat_map(|&k| {
            let name = &self.specs[k].name;
            let cells = self.blocks(k).len();
            let cells = (0..cells).map(move |i| format!("cell_{i}_{name}_code"));
            cells.chain([format!("{name}_code")])
        });
        Some(names.collect())
    }

    fn blocks(&self, k: usize) -> Vec<&Tree> {
        let def = &self.specs[k];
        let mut out = Vec::new();
        if def.descent.is_none() && def.step.count() > LARGE {
            let mut open = vec![&def.step];
            while let Some(tree) = open.pop() {
                match tree {
                    Tree::Test(_, yes, no) if tree.count() > CELL => {
                        open.extend([&**no, &**yes]);
                    }
                    tree => out.push(tree),
                }
            }
        }
        out
    }

    fn outline(&self, tree: &Tree, name: &str, formals: &str, at: &mut usize) -> String {
        match tree {
            Tree::Test(fact, yes, no) if tree.count() > CELL => {
                let yes = self.outline(yes, name, formals, at);
                let no = self.outline(no, name, formals, at);
                format!(
                    "(if {} then {yes} else {no})",
                    self.state(*fact, &super::plain)
                )
            }
            _ => {
                *at += 1;
                format!("(cell_{}_{name} {formals})", *at - 1)
            }
        }
    }

    fn block_codes(&self, k: usize) -> String {
        let def = &self.specs[k];
        let (name, binders, formals) = (&def.name, def.binders(), def.formals().join(" "));
        let mut out = String::new();
        let mut opened = format!("{name}_def");
        for (i, tree) in self.blocks(k).into_iter().enumerate() {
            let text = self.formula(tree, &super::plain);
            writeln!(
                out,
                "define cell_{i}_{name} {binders} = {text};\ntheorem cell_{i}_{name}_code: !{binders}. cell_{i}_{name} {formals} = {text}\nproof intro; unfold [cell_{i}_{name}_def]; rewrite [reflexive] qed"
            )
            .unwrap();
            write!(opened, ", cell_{i}_{name}_def").unwrap();
        }
        let upper = self.outline(&def.step, name, &formals, &mut 0);
        writeln!(
            out,
            "theorem {name}_code: !{binders}. {name} {formals} = {upper}\nproof intro; unfold [{opened}]; rewrite [reflexive] qed"
        )
        .unwrap();
        out
    }

    pub(super) fn code(&self, k: usize) -> String {
        let def = &self.specs[k];
        let name = &def.name;
        let step = self.formula(&def.step, &super::plain);
        let binders = def.binders();
        let formals = def.formals().join(" ");
        if def.words == 0 {
            return String::new();
        }
        if !self.blocks(k).is_empty() {
            return self.block_codes(k);
        }
        let (Some(w), Some(base)) = (def.descent, &def.base) else {
            return format!("theorem {name}_code: !{binders}. {name} {formals} = {step}\nproof intro; unfold [{name}_def]; rewrite [reflexive] qed\n");
        };
        let base = self.formula(base, &super::plain);
        let less = |slot: Slot| match slot {
            Slot::Arg(a) if a == FORMAL + w => format!("(DIFF a{w} 1)"),
            slot => super::plain(slot),
        };
        let down = self.formula(&def.step, &less);
        let others = def.formals()[1..].join(" ");
        let given = def.formals()[1..].iter().fold(String::new(), |mut out, x| {
            write!(out, " \"{x}\"").unwrap();
            out
        });
        format!(
            "theorem {name}_join: !(y:num) (x:num) (z:num). x = y ==> y = z ==> x = z\nproof intro; have one \"x = y\" {{ assumption }}; rewrite [one]; assumption qed\ntheorem {name}_first: !{binders}. a{w} = 0 ==> {name} {formals} = {base}\nproof intro; have none \"a{w} = 0\" {{ assumption }}; rewrite [none]; rewrite [{name}_unfold] qed\ntheorem {name}_later: !{binders}. {name} (a{w} + 1) {others} = {step}\nproof intro; rewrite [{name}_unfold] qed\ntheorem {name}_down: !{binders}. ~(a{w} = 0) ==> {name} {formals} = {down}\nproof intro; have up \"DIFF a{w} 1 + 1 = a{w}\" {{ close }}; have same \"{name} {formals} = {name} (DIFF a{w} 1 + 1) {others}\" {{ rewrite [up] }}; note next {name}_later \"DIFF a{w} 1\"{given}; apply {name}_join \"{name} (DIFF a{w} 1 + 1) {others}\" >> assumption qed\ntheorem {name}_code: !{binders}. {name} {formals} = (if (a{w} = 0) then {base} else {down})\nproof\n  intro; have turn \"(if (a{w} = 0) then {base} else {down}) = {name} {formals}\"\n  {{ cases \"a{w} = 0\"\n    {{ apply take_yes {{ assumption }}; have own \"{name} {formals} = {base}\" {{ apply {name}_first; assumption }}; rewrite [own]; rewrite [reflexive] }}\n    {{ apply take_no {{ assumption }}; have own \"{name} {formals} = {down}\" {{ apply {name}_down; assumption }}; rewrite [own]; rewrite [reflexive] }} }}\n  rewrite [turn]; rewrite [reflexive]\nqed\n"
        )
    }
}
