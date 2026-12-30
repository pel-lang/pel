use super::{build, plain, rename, Execution, Family, Flow, Introductions, Slot};
use crate::arm::{cell, input as location, SLOT};
use crate::flow::{behavior::source_bindings, End, Fact, Node, Term};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

mod choice;
mod preserved;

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

struct Child {
    next: usize,
    inputs: String,
    statement: String,
    proof: String,
    rewrite: String,
    apply: String,
}

impl Child {
    fn establish(&self, k: usize, facts: &mut String) {
        write!(
            facts,
            "{}have child{k} \"{}\" {{ {} }}; ",
            self.inputs, self.statement, self.proof
        )
        .unwrap();
        facts.push_str(&self.rewrite);
    }

    fn shared(&self, k: usize, facts: &str) -> (String, String, String) {
        let state = format!("({})", self.statement);
        let enter = format!("{}{}", self.inputs, self.proof);
        let leave = format!(
            "{facts}{}have child{k} \"{}\" {{ assumption }}; {}{}",
            self.inputs, self.statement, self.rewrite, self.apply
        );
        (state, enter, leave)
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
        if self.family.events {
            if !self.family.tag.is_empty() {
                step.push_str(" \"prior\"");
            }
            step.push_str(" \"log\"");
        }
        Ok(step)
    }

    fn child(
        &self,
        env: &mut Env,
        k: usize,
        leaf: usize,
        via: Option<usize>,
    ) -> Result<Child, String> {
        let mut facts = String::new();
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
        self.restore_inputs(k, env, &mut facts);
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
        let mut trail = Vec::new();
        let mut point = leaf;
        while point != start {
            let entries = &target.blocks[point].entries;
            let before = match (entries.as_slice(), via) {
                ([one], _) => *one,
                (_, Some(chosen)) if point == leaf && entries.contains(&chosen) => chosen,
                _ => return Err(GAP.into()),
            };
            trail.push((before, point));
            if trail.len() >= target.order.len() {
                return Err(GAP.into());
            }
            point = before;
        }
        let fixed = self.preserved_reads(
            k,
            target,
            trail.iter().map(|&(from, _)| from).chain([leaf]),
            &before,
            &mut facts,
            &|slot| match slot {
                Slot::Arg(i) if i < args.len() => args[i].clone(),
                Slot::Memory => before.clone(),
                _ => plain(slot),
            },
        );
        rules.extend(fixed.iter().cloned());
        let solve = if rules.is_empty() {
            CHECK.to_string()
        } else {
            format!(
                "{{ assumption | {{ unfold [{}]; {CHECK} }} | {CHECK} }}",
                rules.join(", ")
            )
        };
        let mut reach = tables.start(&relation);
        for (from, to) in trail.into_iter().rev() {
            reach = format!("{} >> {{ {{ {reach} }} | {solve} }}", inv(from, to)?);
            if reach.len() > 1 << 20 {
                return Err(GAP.into());
            }
        }
        let proof = format!(
            "{}{} >> {{ {{ {reach} }} | {solve} }}",
            tables.expose(&tag),
            inv(leaf, target.blocks.len())?
        );
        env.extend(assigned);
        if !fixed.is_empty() || landing.fresh.is_some() {
            let reached = mapped(env, &self.at[&next]);
            let names = fixed.join(", ");
            let rewrite = if fixed.is_empty() {
                String::new()
            } else {
                format!(" | {{ unfold_at continued{k} [{names}]; assumption }}")
            };
            apply = format!(
                "have continued{k} \"{reached}\" {{ {apply} }}; {{ assumption{rewrite} | close }}"
            );
        }
        Ok(Child {
            next,
            inputs: facts,
            statement: replace(&terms, result),
            proof,
            rewrite,
            apply,
        })
    }
}

struct Branches<'a> {
    link: &'a Link<'a>,
    target: &'a Flow,
    code: &'a Flow,
    paths: &'a mut Execution,
    pending: &'a mut Vec<(usize, usize, Env)>,
    caller: usize,
    env: &'a Env,
    anchor: &'a str,
    facts: &'a str,
    room: usize,
}

impl Branches<'_> {
    fn step(&mut self, from: usize, to: usize, proof: String) -> Result<(), String> {
        self.room = self.room.checked_sub(proof.len()).ok_or(GAP)?;
        if self.paths.step.insert((from, to), proof).is_some() {
            return Err(GAP.into());
        }
        Ok(())
    }

    fn expand(&mut self, start: usize, at: usize) -> Result<(), String> {
        let mut work = vec![(start, at)];
        let mut visited = BTreeSet::new();
        let mut shared = BTreeMap::new();
        while let Some((leaf, arm)) = work.pop() {
            let node = &self.target.blocks[leaf];
            if !visited.insert(leaf) || node.owned().next().is_some() {
                return Err(GAP.into());
            }
            if let Some(short) = choice::ShortCircuit::recognize(self.target, leaf, self.code, arm)
            {
                visited.extend(short.returning(self)?);
                continue;
            }
            match (&node.end, &self.code.blocks[arm].end) {
                (End::Branch(_, pos, neg), End::Branch(_, yes, no)) => {
                    for (child, site) in [(*pos, *yes), (*neg, *no)] {
                        let end = &self.target.blocks[child];
                        if matches!(end.end, End::Return(..))
                            && (end.entries.len() > 1
                                || !matches!(self.code.blocks[site].end, End::Jump(..)))
                        {
                            if end.owned().next().is_some()
                                || self.code.blocks[site].owned().next().is_some()
                            {
                                return Err(GAP.into());
                            }
                            visited.insert(child);
                            let mut args = self.env.clone();
                            let done =
                                self.link.child(&mut args, self.caller, child, Some(leaf))?;
                            let (state, enter, leave) = done.shared(self.caller, self.facts);
                            self.step(arm, site, enter)?;
                            if let Some(old) = shared.insert(site, child) {
                                if old != child || self.paths.at.get(&site) != Some(&state) {
                                    return Err(GAP.into());
                                }
                                continue;
                            }
                            self.room = self
                                .room
                                .checked_sub(state.len() + self.anchor.len())
                                .ok_or(GAP)?;
                            if self.paths.at.insert(site, state).is_some() {
                                return Err(GAP.into());
                            }
                            self.paths.anchors.insert(site, self.anchor.to_owned());
                            self.exit(child, site, done.next, &args, leave)?;
                        } else {
                            if self.paths.at.insert(site, self.anchor.to_owned()).is_some() {
                                return Err(GAP.into());
                            }
                            self.step(arm, site, "assumption".into())?;
                            work.push((child, site));
                        }
                    }
                }
                (End::Return(..), End::Jump(join, _)) => {
                    let mut branch = self.facts.to_owned();
                    let done = self
                        .link
                        .child(&mut self.env.clone(), self.caller, leaf, None)?;
                    done.establish(self.caller, &mut branch);
                    branch.push_str(&done.apply);
                    self.step(arm, *join, branch)?;
                    self.pending.push((done.next, *join, self.env.clone()));
                }
                _ => return Err(GAP.into()),
            }
        }
        if visited.len() != self.target.order.len() {
            return Err(GAP.into());
        }
        Ok(())
    }

    fn exit(
        &mut self,
        leaf: usize,
        site: usize,
        next: usize,
        args: &Env,
        leave: String,
    ) -> Result<(), String> {
        let source = self.link.source;
        if let End::Jump(join, _) = self.code.blocks[site].end {
            self.step(site, join, leave)?;
            self.pending.push((next, join, self.env.clone()));
            return Ok(());
        }
        let landing = &source.blocks[next];
        let End::Branch(Fact(l, op, r), pos, neg) = landing.end else {
            return Err(GAP.into());
        };
        let landed = mapped(args, &self.link.at[&next]);
        let taken = format!("have taken{} \"{landed}\" {{ {leave} }}; ", self.caller);
        match self.code.blocks[site].end {
            End::Branch(_, yes, no) => {
                for (to, dest) in [(pos, yes), (neg, no)] {
                    let test = self.link.apply(args, next, to)?;
                    self.step(site, dest, format!("{taken}{test} >> {CHECK}"))?;
                    self.pending.push((to, dest, args.clone()));
                }
                Ok(())
            }
            End::Return(..) => {
                let End::Return(_, values) = &self.target.blocks[leaf].end else {
                    return Err(GAP.into());
                };
                let value = |t| match source.node(t) {
                    Node::Param(p) => {
                        let i = landing.params.iter().position(|&q| q == p)?;
                        self.target.number(*values.get(i)?)
                    }
                    _ => source.number(t),
                };
                let yes = op.test(value(l).ok_or(GAP)?, value(r).ok_or(GAP)?);
                let branch = if yes { pos } else { neg };
                let exit = &source.blocks[branch];
                if !matches!(exit.end, End::Return(..)) || exit.owned().next().is_some() {
                    return Err(GAP.into());
                }
                let at = mapped(args, &self.link.at[&branch]);
                let test = self.link.apply(args, next, branch)?;
                let finish = self.link.apply(args, branch, source.blocks.len())?;
                let family = self.link.family;
                let expose = family.tables.expose(&family.tag);
                let step = format!("{expose}{taken}have arm{branch} \"{at}\" {{ {test} >> {CHECK} }}; {finish} >> {CHECK}");
                self.step(site, self.code.blocks.len(), step)
            }
            _ => Err(GAP.into()),
        }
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
    let original_pauses = std::mem::take(&mut paths.pause);
    let intro = std::mem::take(&mut paths.intro);
    let link = Link {
        source,
        scopes: source_bindings(source, family.events),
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
                    if let Some((callee, pause)) = original_pauses.get(&k) {
                        let proof = mapped(&env, pause);
                        paths.pause.insert(j, (*callee, format!("{facts}{proof}")));
                    }
                    let proof = mapped(&env, original_steps.get(&(k, next)).ok_or(GAP)?);
                    paths.step.insert((j, dest), format!("{facts}{proof}"));
                    pending.push((next, dest, env));
                    continue 'trace;
                }
            }
            if family.exits.get(index).ok_or(GAP)?.events {
                return Err("an event proof requires retained effectful calls".into());
            }
            expanded = true;
            left = left.checked_sub(1).ok_or(GAP)?;
            let target = &family.earlier.get(index).ok_or(GAP)?.0.graph;
            let start = *target.order.first().ok_or(GAP)?;
            if matches!(target.blocks[start].end, End::Branch(..)) {
                Branches {
                    link: &link,
                    target,
                    code: emitted,
                    paths: &mut paths,
                    pending: &mut pending,
                    caller: k,
                    env: &env,
                    anchor: &here,
                    facts: &facts,
                    room: 1 << 20,
                }
                .expand(start, j)?;
                continue 'trace;
            }
            if target.order.len() != 1 {
                return Err(GAP.into());
            }
            let done = link.child(&mut env, k, start, None)?;
            done.establish(k, &mut facts);
            let (to, applied) = (done.next, done.apply);
            let state = mapped(&env, &link.at[&to]);
            write!(facts, "have taken{k} \"{state}\" {{ {applied} }}; ").unwrap();
            if facts.len() > 1 << 20 {
                return Err(GAP.into());
            }
            k = to;
        }
        if facts.is_empty() {
            if let Some(short) = choice::ShortCircuit::recognize(source, k, emitted, j) {
                expanded = true;
                let (next, dest) =
                    short.bridge(&mut paths, emitted, &link, &original_steps, &env)?;
                pending.push((next, dest, env));
                continue;
            }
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
                if !facts.is_empty() {
                    let finish = mapped(&env, &paths.returned(source, k)?);
                    step = format!("{facts}have completed \"{finish}\" {{ {applied} >> {CHECK} }}; {{ assumption | {{ simp_at completed [add_assoc]; simp [add_assoc] >> assumption }} }}");
                }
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
