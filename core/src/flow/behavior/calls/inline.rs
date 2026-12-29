use super::{build, plain, rename, Execution, Family, Flow, Introductions, Slot};
use crate::arm::{cell, input as location, SLOT};
use crate::flow::{behavior::bindings, End, Term};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

mod choice;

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

impl Introductions {
    fn apply(&self, relation: &str, from: usize, to: usize) -> Result<String, String> {
        let id = self.ids.get(&(from, to)).ok_or(GAP)?;
        let rule = format!("{relation}_rule{id}");
        if self.definitions.is_empty() {
            return Ok(format!("apply {rule}"));
        }
        Ok(format!(
            "note bound_{rule} {rule}; unfold_last [{}]; apply bound_{rule}",
            self.definitions
        ))
    }
}

struct Link<'a> {
    source: &'a Flow,
    scopes: BTreeMap<usize, Vec<usize>>,
    family: &'a Family<'a>,
    at: BTreeMap<usize, String>,
    intro: &'a Introductions,
}

impl Link<'_> {
    fn apply(&self, env: &Env, k: usize, next: usize) -> Result<String, String> {
        let relation = format!("follow{}", self.family.tag);
        let rule = self.intro.apply(&relation, k, next)?;
        let mut step = format!("{rule} \"r\" \"h\"{}", self.family.tables.names);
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
        let (body, tables) = self.family.earlier.get(*index).ok_or(GAP)?;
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
            let reg = location(i);
            sent = if reg < SLOT {
                format!("(UPDATE {sent} {reg} {x})")
            } else {
                format!("(setv {sent} {} (dput {x}))", reg - SLOT)
            };
        }
        let mut rules = Vec::new();
        for (i, x) in args.iter().enumerate() {
            let name = format!("input{k}_{i}");
            let reg = location(i);
            let slot = cell(&sent, reg);
            let proof = if reg >= SLOT {
                if i + 1 == args.len() {
                    "apply dget_dput >> { assumption | arith }"
                } else {
                    "simp [dget_below]; apply dget_dput >> { assumption | arith }"
                }
            } else if args.len() > crate::model::DIRECT {
                "simp [setv_low, UPDATE_def]"
            } else {
                "simp [UPDATE_def]"
            };
            write!(facts, "have {name} \"{slot} = {x}\" {{ {proof} }}; ").unwrap();
            rules.push(name);
        }
        let result = &self.family.exits[*index].statement;
        let mut terms = vec![("r".into(), sent.clone()), ("h".into(), before.clone())];
        let mut assigned = Vec::new();
        let expression = |word, raw| {
            target.show(word, &|slot| match slot {
                Slot::Arg(i) if i < args.len() => {
                    if raw {
                        format!("({})", cell(&sent, location(i)))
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
        let tag = format!("_{}", index + 1);
        let relation = format!("follow{tag}");
        let inv = |from, to| -> Result<String, String> {
            let rule = self.family.exits[*index].intro.apply(&relation, from, to)?;
            Ok(format!("{rule} \"{sent}\" \"{before}\"{}", tables.names))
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
        let mut trail = Vec::new();
        let mut point = leaf;
        while point != start {
            let [before] = target.blocks[point].entries.as_slice() else {
                return Err(GAP.into());
            };
            trail.push((*before, point));
            if trail.len() >= target.order.len() {
                return Err(GAP.into());
            }
            point = *before;
        }
        let mut reach = tables.start(&relation);
        for (from, to) in trail.into_iter().rev() {
            reach = format!("{} >> {{ {{ {reach} }} | {solve} }}", inv(from, to)?);
            if reach.len() > 1 << 20 {
                return Err(GAP.into());
            }
        }
        write!(
            facts,
            "have child{k} \"{}\" {{ {}{} >> {{ {{ {reach} }} | {solve} }} }}; {rewrite}",
            replace(&terms, result),
            tables.expose(&tag),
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
    let mut paths = Execution::of(body, &BTreeSet::new(), Some(source), family)?;
    let original_steps = std::mem::take(&mut paths.step);
    let intro = std::mem::take(&mut paths.intro);
    let link = Link {
        source,
        scopes: bindings(source),
        family,
        at: std::mem::take(&mut paths.at),
        intro: &intro,
    };
    let mut pending = vec![(source.order[0], emitted.order[0], Env::new())];
    let mut owners = BTreeMap::new();
    let mut expanded = false;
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
        while let End::Call(index, _, next) = source.blocks[k].end {
            if let End::Call(actual, _, dest) = block.end {
                if family.retained.get(actual) == Some(&index) {
                    let proof = mapped(&env, original_steps.get(&(k, next)).ok_or(GAP)?);
                    paths.step.insert((j, dest), format!("{facts}{proof}"));
                    pending.push((next, dest, env));
                    continue 'trace;
                }
            }
            expanded = true;
            left = left.checked_sub(1).ok_or(GAP)?;
            let target = &family.earlier.get(index).ok_or(GAP)?.0.graph;
            let start = *target.order.first().ok_or(GAP)?;
            if matches!(target.blocks[start].end, End::Branch(..)) {
                let mut work = vec![(start, j)];
                let mut visited = BTreeSet::new();
                let mut room = 1usize << 20;
                while let Some((leaf, arm)) = work.pop() {
                    let node = &target.blocks[leaf];
                    if !visited.insert(leaf) || node.owned().next().is_some() {
                        return Err(GAP.into());
                    }
                    match (&node.end, &emitted.blocks[arm].end) {
                        (End::Branch(_, pos, neg), End::Branch(_, yes, no)) => {
                            for (child, site) in [(*pos, *yes), (*neg, *no)] {
                                if paths.at.insert(site, here.clone()).is_some() {
                                    return Err(GAP.into());
                                }
                                paths.step.insert((arm, site), "assumption".into());
                                work.push((child, site));
                            }
                        }
                        (End::Return(..), End::Jump(join, _)) => {
                            let mut branch = facts.clone();
                            let mut args = env.clone();
                            let (to, applied) = link.child(&mut args, k, leaf, &mut branch)?;
                            room = room.checked_sub(branch.len() + applied.len()).ok_or(GAP)?;
                            paths
                                .step
                                .insert((arm, *join), format!("{branch}{applied}"));
                            pending.push((to, *join, env.clone()));
                        }
                        _ => return Err(GAP.into()),
                    }
                }
                if visited.len() != target.order.len() {
                    return Err(GAP.into());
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
        if facts.is_empty() {
            if let Some(choice) = choice::Split::recognize(source, k, emitted, j) {
                expanded = true;
                if let Some((next, dest)) =
                    choice.bridge(&mut paths, emitted, &link, &original_steps, &env)?
                {
                    pending.push((next, dest, env));
                }
                continue;
            }
        }
        let edges = match (&source.blocks[k].end, &block.end) {
            (End::Return(..), End::Return(..)) => vec![(source.blocks.len(), emitted.blocks.len())],
            (End::Jump(a, _), End::Jump(b, _)) => vec![(*a, *b)],
            (End::Branch(_, a, b), End::Branch(_, c, d)) => vec![(*a, *c), (*b, *d)],
            _ => return Err(GAP.into()),
        };
        for (next, dest) in edges {
            let applied = link.apply(&env, k, next)?;
            let mut step = format!("{facts}{applied} >> {CHECK}");
            if next < source.blocks.len() {
                pending.push((next, dest, env.clone()));
            } else {
                step.insert_str(0, &family.tables.expose(&family.tag));
            }
            paths.step.insert((j, dest), step);
        }
    }
    if !expanded || paths.at.len() != emitted.order.len() {
        return Err(GAP.into());
    }
    paths.intro = intro;
    Ok(paths)
}
