use super::{build, calls::Family, plain, BTreeMap, BTreeSet, End, Execution, Flow, Slot};
use crate::flow::{Fact, Term};
use crate::model::Cmp;
use std::fmt::Write;

struct Test {
    at: usize,
    value: Term,
    key: u64,
    yes: usize,
    no: usize,
    fact: Fact,
}

impl Test {
    fn read(flow: &Flow, at: usize) -> Option<Self> {
        let End::Branch(fact @ Fact(a, Cmp::Eq, b), yes, no) = flow.blocks[at].end else {
            return None;
        };
        let (value, key) = match flow.number(b) {
            Some(n) => (a, n),
            None => (b, flow.number(a)?),
        };
        Some(Self {
            at,
            value,
            key,
            yes,
            no,
            fact,
        })
    }

    fn chain(flow: &Flow, mut at: usize) -> Option<Vec<Self>> {
        let mut tests = Vec::new();
        let mut seen = BTreeSet::new();
        let value = Self::read(flow, at)?.value;
        while let Some(test) = Self::read(flow, at) {
            if test.value != value
                || !seen.insert(test.key)
                || !matches!(flow.blocks[test.yes].end, End::Return(..))
            {
                return None;
            }
            at = test.no;
            tests.push(test);
        }
        matches!(flow.blocks[at].end, End::Return(..)).then_some(tests)
    }
}

struct Chain<'a> {
    source: &'a Flow,
    tests: Vec<Test>,
    at: BTreeMap<usize, String>,
    step: BTreeMap<(usize, usize), String>,
}

impl Chain<'_> {
    fn visit(&self, from: usize, to: usize, text: &mut String) -> Option<()> {
        let state = self.at.get(&to)?;
        let proof = self.step.get(&(from, to))?;
        write!(text, "have visit{to} \"{state}\" {{ {proof} }}; ").unwrap();
        Some(())
    }

    fn prove(&self, key: Option<u64>, selected: Option<&BTreeSet<u64>>) -> Option<String> {
        let mut text = String::new();
        let mut cases = 0;
        let finish = |k| self.step.get(&(k, self.source.blocks.len()));
        for test in &self.tests {
            if key == Some(test.key) {
                self.visit(test.at, test.yes, &mut text)?;
                text.push_str(finish(test.yes)?);
                return Some(text);
            }
            if selected.is_some_and(|keys| !keys.contains(&test.key)) {
                let guard = self.source.state(test.fact, &plain);
                write!(text, "cases \"{guard}\" {{ ").unwrap();
                self.visit(test.at, test.yes, &mut text)?;
                write!(text, "{} }} {{ ", finish(test.yes)?).unwrap();
                cases += 1;
            }
            self.visit(test.at, test.no, &mut text)?;
        }
        key.is_none().then_some(())?;
        text.push_str(finish(self.tests.last()?.no)?);
        text.push_str(&" }".repeat(cases));
        Some(text)
    }

    fn branches(&self, paths: &mut Execution, flow: &Flow, rest: &[usize]) -> Option<()> {
        let base = self.at.get(&rest[0])?;
        let mut budget = 1usize << 24;
        for &at in rest {
            if flow.dispatch_exits.contains(&at) {
                paths.exit_block(flow, at).ok()?;
                continue;
            }
            let End::Branch(_, yes, no) = flow.blocks[at].end else {
                return None;
            };
            paths.at.insert(at, base.clone());
            for to in [yes, no] {
                let proof = if !flow.dispatch_exits.contains(&to) {
                    "assumption".into()
                } else if to == yes {
                    self.prove(Some(Test::read(flow, at)?.key), None)?
                } else {
                    self.prove(None, None)?
                };
                budget = budget.checked_sub(proof.len())?;
                paths.step.insert((at, to), proof);
            }
        }
        Some(())
    }

    fn choices(&self, paths: &mut Execution, flow: &Flow, rest: &[usize]) -> Option<()> {
        let mut at = rest[0];
        let mut choices = Vec::new();
        let mut keys = BTreeSet::new();
        while let Some(test) = Test::read(flow, at) {
            let End::Jump(to, _) = flow.blocks[test.yes].end else {
                return None;
            };
            let End::Jump(other, _) = flow.blocks[test.no].end else {
                return None;
            };
            if to != other || !keys.insert(test.key) {
                return None;
            }
            choices.push((test, to));
            at = to;
        }
        if !flow.dispatch_exits.contains(&at) || rest.len() != 3 * choices.len() + 1 {
            return None;
        }
        let base = self.at.get(&rest[0])?;
        let mut default = self.prove(None, Some(&keys))?;
        if choices.is_empty() {
            paths.at.insert(at, base.clone());
            paths.step.insert((at, flow.blocks.len()), default);
            return Some(());
        }
        let mut previous = None;
        for (i, (test, to)) in choices.iter().enumerate() {
            let next = &flow.blocks[*to];
            let &[param] = next.params.as_slice() else {
                return None;
            };
            for j in [test.at, test.yes, test.no] {
                if let Some(law) = &previous {
                    paths.anchors.insert(j, base.clone());
                    paths.at.insert(j, format!("({law})"));
                } else {
                    paths.at.insert(j, base.clone());
                }
            }
            let carry = match previous {
                None => std::mem::take(&mut default),
                Some(law) => format!("have prior \"{law}\" {{ assumption }}; apply prior >> {{ assumption | arith }}"),
            };
            let before = if i + 1 < choices.len() {
                let mut law = String::new();
                for (later, _) in &choices[i + 1..] {
                    let missed = flow.state(later.fact.invert(), &plain);
                    write!(law, "({missed}) ==> ").unwrap();
                }
                let last = plain(Slot::Answer(0));
                let map = [
                    (last.as_str(), plain(Slot::Param(param))),
                    ("after", flow.show(next.memory?, &plain)),
                ]
                .into_iter()
                .collect();
                law.push_str(&crate::module::rename(&map, &paths.finish));
                previous = Some(law);
                "intro; "
            } else {
                previous = None;
                paths.exit_block(flow, *to).ok()?;
                ""
            };
            let hit = self.prove(Some(test.key), None)?;
            for (arm, proof) in [(test.yes, hit), (test.no, carry)] {
                paths.step.insert((test.at, arm), "assumption".into());
                paths.step.insert((arm, *to), format!("{before}{proof}"));
            }
        }
        Some(())
    }
}

pub(super) fn align(
    body: &build::Body,
    emitted: &Flow,
    fused: &BTreeSet<usize>,
    family: &Family<'_>,
) -> Result<Option<Execution>, String> {
    let source = &body.graph;
    let mut prefix = BTreeSet::new();
    for (i, &k) in source.order.iter().enumerate() {
        if emitted.order.get(i) != Some(&k)
            || source.blocks[k].owned().ne(emitted.blocks[k].owned())
        {
            break;
        }
        if let Some(tests) = Test::chain(source, k).filter(|_| !fused.contains(&k)) {
            let entries = fused.intersection(&prefix).copied().collect();
            let mut paths = Execution::of(body, &entries, Some(source), family)?;
            let chain = Chain {
                source,
                tests,
                at: std::mem::take(&mut paths.at),
                step: std::mem::take(&mut paths.step),
            };
            for &p in &prefix {
                paths.at.insert(p, chain.at[&p].clone());
            }
            for (&(from, to), proof) in &chain.step {
                if prefix.contains(&from) {
                    let dest = if to == source.blocks.len() {
                        emitted.blocks.len()
                    } else {
                        to
                    };
                    paths.step.insert((from, dest), proof.clone());
                }
            }
            let rest = &emitted.order[i..];
            let aligned = if emitted.dispatch_exits.len() == 1 {
                chain.choices(&mut paths, emitted, rest)
            } else {
                chain.branches(&mut paths, emitted, rest)
            };
            if aligned.is_some() && paths.at.len() == emitted.order.len() {
                return Ok(Some(paths));
            }
        }
        if source.blocks[k].targets() != emitted.blocks[k].targets() {
            break;
        }
        prefix.insert(k);
    }
    Ok(None)
}
