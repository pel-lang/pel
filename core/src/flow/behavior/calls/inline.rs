use super::{build, plain, rename, Execution, Family, Flow, Slot};
use crate::flow::{behavior::bindings, End, Term};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const GAP: &str = "the expanded calls need a separate proof against the source execution";
const CHECK: &str = "{ assumption | simp | arith | { diffs; arith } }";
type Env = BTreeMap<usize, String>;

fn replace(names: &[(String, String)], text: &str) -> String {
    let map = names.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
    rename(&map, text)
}

fn mapped(env: &Env, text: &str) -> String {
    let names = env
        .iter()
        .map(|(&p, v)| (plain(Slot::Param(p)), v.clone()))
        .collect::<Vec<_>>();
    replace(&names, text)
}

struct Link<'a> {
    source: &'a Flow,
    scopes: BTreeMap<usize, Vec<usize>>,
    family: &'a Family<'a>,
    at: BTreeMap<usize, String>,
    intro: &'a BTreeMap<(usize, usize), usize>,
}

impl Link<'_> {
    fn apply(&self, env: &Env, k: usize, next: usize) -> Result<String, String> {
        let id = self.intro.get(&(k, next)).ok_or(GAP)?;
        let mut step = format!(
            "apply follow{}_rule{id} \"r\" \"h\"{}",
            self.family.tag, self.family.tables.names
        );
        for p in &self.scopes[&k] {
            write!(step, " \"{}\"", env.get(p).ok_or(GAP)?).unwrap();
        }
        Ok(step)
    }

    fn child(
        &self,
        env: &mut Env,
        k: usize,
        leaf: usize,
        facts: &mut String,
    ) -> Result<(usize, String), String> {
        let block = &self.source.blocks[k];
        let End::Call(index, input, next) = &block.end else {
            return Err(GAP.into());
        };
        let next = *next;
        let (body, _) = &self.family.earlier[*index];
        let target = &body.graph;
        let start = *target.order.first().ok_or(GAP)?;
        let last = &target.blocks[leaf];
        let End::Return(_, values) = &last.end else {
            return Err(GAP.into());
        };
        let landing = &self.source.blocks[next];
        let render = |x: Term| {
            self.source.show(x, &|slot| match slot {
                Slot::Param(p) if env.contains_key(&p) => env[&p].clone(),
                _ => plain(slot),
            })
        };
        let before = render(block.left.ok_or(GAP)?);
        let args = input.iter().map(|&x| render(x)).collect::<Vec<_>>();
        if args.iter().map(String::len).sum::<usize>() + before.len() > 1 << 17 {
            return Err(GAP.into());
        }
        let mut sent = "r".to_string();
        for (i, x) in args.iter().enumerate() {
            sent = format!("(UPDATE {sent} {i} {x})");
        }
        let mut rules = Vec::new();
        for (i, x) in args.iter().enumerate() {
            let name = format!("input{k}_{i}");
            write!(
                facts,
                "have {name} \"{sent} {i} = {x}\" {{ simp [UPDATE_def] }}; "
            )
            .unwrap();
            rules.push(name);
        }
        let result = &self.family.exits[*index].statement;
        let mut terms = vec![("r".into(), sent.clone()), ("h".into(), before.clone())];
        let mut assigned = Vec::new();
        let expression = |word, raw| {
            target.show(word, &|slot| match slot {
                Slot::Arg(i) if i < args.len() => {
                    if raw {
                        format!("({sent} {i})")
                    } else {
                        args[i].clone()
                    }
                }
                Slot::Memory => before.clone(),
                _ => plain(slot),
            })
        };
        let mut apply = self.apply(env, k, next)?;
        write!(apply, " \"{sent}\"").unwrap();
        for (i, (&word, &p)) in values.iter().zip(&landing.params).enumerate() {
            terms.push((plain(Slot::Answer(i)), expression(word, true)));
            let value = expression(word, false);
            write!(apply, " \"{value}\"").unwrap();
            assigned.push((p, value));
        }
        let memory = last.left.ok_or(GAP)?;
        terms.push(("after".into(), expression(memory, true)));
        let after = expression(memory, false);
        write!(apply, " \"{after}\" >> {CHECK}").unwrap();
        if let Some(p) = landing.fresh {
            assigned.push((p, after));
        }
        let relation = format!("follow_{}", index + 1);
        let inv = |from, to| -> Result<String, String> {
            let id = self.family.exits[*index]
                .intro
                .get(&(from, to))
                .ok_or(GAP)?;
            Ok(format!("apply {relation}_rule{id} \"{sent}\" \"{before}\""))
        };
        let rewrite = if rules.is_empty() {
            String::new()
        } else {
            format!("unfold_at child{k} [{}]; ", rules.join(", "))
        };
        let solve = if rules.is_empty() {
            CHECK.to_string()
        } else {
            format!(
                "{{ assumption | {{ unfold [{}]; {CHECK} }} | {CHECK} }}",
                rules.join(", ")
            )
        };
        let mut reach = format!("apply {relation}_rule1");
        if start != leaf {
            reach = format!("{} >> {{ {reach} | {solve} }}", inv(start, leaf)?);
        }
        write!(
            facts,
            "have child{k} \"{}\" {{ {} >> {{ {{ {reach} }} | {solve} }} }}; {rewrite}",
            replace(&terms, result),
            inv(leaf, target.blocks.len())?
        )
        .unwrap();
        env.extend(assigned);
        Ok((next, apply))
    }
}

pub(in crate::flow::behavior) fn expand(
    body: &build::Body,
    emitted: &Flow,
    fused: &BTreeSet<usize>,
    family: &Family<'_>,
) -> Result<Execution, String> {
    let source = &body.graph;
    let mut paths = Execution::of(body, &BTreeSet::new(), None, family)?;
    let link = Link {
        source,
        scopes: bindings(source),
        family,
        at: std::mem::take(&mut paths.at),
        intro: &paths.intro,
    };
    let mut pending = vec![(source.order[0], emitted.order[0], Env::new())];
    let mut owners = BTreeMap::new();
    'trace: while let Some((mut k, j, mut env)) = pending.pop() {
        let block = &emitted.blocks[j];
        let original = &source.blocks[k];
        if original.owned().count() != block.owned().count() {
            return Err(GAP.into());
        }
        for (p, v) in original.owned().zip(block.owned()) {
            env.insert(p, plain(Slot::Param(v)));
        }
        let here = mapped(&env, &link.at[&k]);
        if let Some(old) = owners.insert(j, k) {
            if old == k && paths.at.get(&j) == Some(&here) {
                continue;
            }
            return Err(GAP.into());
        }
        paths.at.insert(j, here.clone());
        let mut facts = String::new();
        if let [from] = block.entries.as_slice() {
            if fused.contains(&j) {
                let prefix = paths.step.get(&(*from, j)).ok_or(GAP)?;
                write!(facts, "have visit{j} \"{here}\" {{ {prefix} }}; ").unwrap();
            }
        }
        let mut left = source.blocks.len();
        while let End::Call(index, _, _) = source.blocks[k].end {
            left = left.checked_sub(1).ok_or(GAP)?;
            let target = &family.earlier[index].0.graph;
            let start = *target.order.first().ok_or(GAP)?;
            if let End::Branch(_, pos, neg) = target.blocks[start].end {
                let End::Branch(_, yes, no) = block.end else {
                    return Err(GAP.into());
                };
                if target.order.len() != 3 || yes == no || pos == neg {
                    return Err(GAP.into());
                }
                for (leaf, arm) in [(pos, yes), (neg, no)] {
                    let End::Jump(join, _) = emitted.blocks[arm].end else {
                        return Err(GAP.into());
                    };
                    if paths.at.insert(arm, here.clone()).is_some() {
                        return Err(GAP.into());
                    }
                    paths.step.insert((j, arm), "assumption".into());
                    let mut branch = facts.clone();
                    let mut args = env.clone();
                    let (to, applied) = link.child(&mut args, k, leaf, &mut branch)?;
                    paths.step.insert((arm, join), format!("{branch}{applied}"));
                    pending.push((to, join, env.clone()));
                }
                continue 'trace;
            }
            if target.order.len() != 1 {
                return Err(GAP.into());
            }
            let (to, applied) = link.child(&mut env, k, start, &mut facts)?;
            let state = mapped(&env, &link.at[&to]);
            write!(facts, "have taken{k} \"{state}\" {{ {applied} }}; ").unwrap();
            if facts.len() > 1 << 20 {
                return Err(GAP.into());
            }
            k = to;
        }
        let edges = match (&source.blocks[k].end, &block.end) {
            (End::Return(..), End::Return(..)) => vec![(source.blocks.len(), emitted.blocks.len())],
            (End::Jump(a, _), End::Jump(b, _)) => vec![(*a, *b)],
            (End::Branch(_, a, b), End::Branch(_, c, d)) => vec![(*a, *c), (*b, *d)],
            _ => return Err(GAP.into()),
        };
        for (next, dest) in edges {
            let applied = link.apply(&env, k, next)?;
            paths
                .step
                .insert((j, dest), format!("{facts}{applied} >> {CHECK}"));
            if next < source.blocks.len() {
                pending.push((next, dest, env.clone()));
            }
        }
    }
    if paths.at.len() != emitted.order.len() {
        return Err(GAP.into());
    }
    Ok(paths)
}
