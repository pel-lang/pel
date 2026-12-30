use super::{mapped, plain, BTreeMap, End, Env, Execution, Flow, Link, Node, Slot, Term, GAP};
use crate::flow::{behavior::compatible, Fact};
use std::{collections::BTreeSet, fmt::Write};

struct Pick {
    at: usize,
    test: Fact,
    arms: [usize; 2],
    values: [Term; 2],
    join: usize,
    param: usize,
}

impl Pick {
    fn read(code: &Flow, at: usize) -> Option<Self> {
        let End::Branch(test, yes, no) = code.blocks[at].end else {
            return None;
        };
        let arms = [yes, no];
        let arm = |k: usize| {
            let block = &code.blocks[k];
            let End::Jump(to, values) = &block.end else {
                return None;
            };
            let [value] = values.as_slice() else {
                return None;
            };
            (block.entries == [at] && block.owned().next().is_none()).then_some((*to, *value))
        };
        let (join, first) = arm(yes)?;
        let (other, last) = arm(no)?;
        let dest = &code.blocks[join];
        let &[param] = dest.params.as_slice() else {
            return None;
        };
        if yes == no || join != other || dest.entries.len() != 2 || dest.owned().count() != 1 {
            return None;
        }
        Some(Self {
            at,
            test,
            arms,
            values: [first, last],
            join,
            param,
        })
    }

    fn enter(&self, paths: &mut Execution, state: &str) -> Result<(), String> {
        for arm in self.arms {
            if paths.at.insert(arm, state.to_owned()).is_some() {
                return Err(GAP.into());
            }
            paths.step.insert((self.at, arm), "assumption".into());
        }
        Ok(())
    }
}

pub(super) struct Split {
    source: usize,
    arms: [usize; 2],
    first: Pick,
    second: Option<Pick>,
    next: Option<(usize, usize)>,
}

impl Split {
    pub(super) fn recognize(src: &Flow, source: usize, code: &Flow, at: usize) -> Option<Self> {
        let End::Branch(_, yes, no) = src.blocks[source].end else {
            return None;
        };
        let arms = [yes, no];
        if yes == no
            || arms.iter().any(|&i| {
                src.blocks[i].entries != [source] || src.blocks[i].owned().next().is_some()
            })
        {
            return None;
        }
        let first = Pick::read(code, at)?;
        let second = Pick::read(code, first.join).filter(|p| p.test == first.test);
        if second.as_ref().is_some_and(|p| {
            p.values
                .iter()
                .any(|v| code.free[v.0].contains(&first.param))
        }) {
            return None;
        }
        let joined = second.as_ref().unwrap_or(&first).join;
        let next = match (
            &src.blocks[yes].end,
            &src.blocks[no].end,
            &code.blocks[joined].end,
        ) {
            (End::Return(..), End::Return(..), End::Return(..)) => None,
            (End::Jump(a, _), End::Jump(b, _), End::Jump(to, _)) if a == b => {
                let target = &src.blocks[*a];
                if target.entries.len() == 2 && target.owned().count() == 1 {
                    return None;
                }
                Some((*a, *to))
            }
            _ => return None,
        };
        Some(Self {
            source,
            arms,
            first,
            second,
            next,
        })
    }

    pub(super) fn bridge(
        &self,
        paths: &mut Execution,
        code: &Flow,
        link: &Link<'_>,
        steps: &BTreeMap<(usize, usize), String>,
        env: &Env,
    ) -> Result<Option<(usize, usize)>, String> {
        let join = self.second.as_ref().unwrap_or(&self.first).join;
        if paths.at.contains_key(&join) {
            return Err(GAP.into());
        }
        let end = match self.next {
            Some((target, to)) => {
                let a = &link.source.blocks[target];
                let b = &code.blocks[to];
                if !compatible(a, b) {
                    return Err(GAP.into());
                }
                let (_, args) = code
                    .edges(to)
                    .into_iter()
                    .find(|(k, _)| *k == join)
                    .ok_or(GAP)?;
                let mut then = env.clone();
                for (p, q) in a.owned().zip(b.owned()) {
                    then.insert(p, code.show(*args.get(&q).ok_or(GAP)?, &plain));
                }
                paths.at.insert(join, mapped(&then, &link.at[&target]));
                paths.step.insert((join, to), "assumption".into());
                target
            }
            None => {
                paths.exit_block(code, join)?;
                link.source.blocks.len()
            }
        };
        let mut before = [String::new(), String::new()];
        if let Some(pick) = &self.second {
            let guard = code.state(pick.test, &plain);
            let values = pick.values.map(|x| code.show(x, &plain));
            let expr = format!("(if {guard} then {} else {})", values[0], values[1]);
            let state = mapped(&Env::from([(pick.param, expr.clone())]), &paths.at[&join]);
            if paths.at.insert(pick.at, state.clone()).is_some() {
                return Err(GAP.into());
            }
            pick.enter(paths, &state)?;
            for (i, value) in values.iter().enumerate() {
                let take = if i == 0 { "take_yes" } else { "take_no" };
                let proof = format!("have chosen \"{expr} = {value}\" {{ apply {take} >> {{ assumption | arith | simp }} }}; ");
                before[i] = format!("{proof}rewrite [chosen]; ");
                let step = format!("{proof}have prior \"{state}\" {{ assumption }}; unfold_at prior [chosen]; assumption");
                paths.step.insert((pick.arms[i], pick.join), step);
            }
        }
        let here = paths.at[&self.first.at].clone();
        self.first.enter(paths, &here)?;
        let original = |from, to| Ok::<_, String>(mapped(env, steps.get(&(from, to)).ok_or(GAP)?));
        for (i, &arm) in self.arms.iter().enumerate() {
            let visit = mapped(env, &link.at[&arm]);
            let step = original(self.source, arm)?;
            let exit = original(arm, end)?;
            let proof = format!(
                "{}have visit{arm} \"{visit}\" {{ {step} }}; {exit}",
                before[i]
            );
            paths
                .step
                .insert((self.first.arms[i], self.first.join), proof);
        }
        Ok(self.next)
    }
}

pub(super) struct ShortCircuit {
    guards: Vec<usize>,
    take: usize,
    selected: usize,
    fallback: usize,
    choices: Vec<Pick>,
}

impl ShortCircuit {
    pub(super) fn recognize(src: &Flow, root: usize, code: &Flow, at: usize) -> Option<Self> {
        let End::Branch(_, yes, no) = src.blocks[root].end else {
            return None;
        };
        let first = Pick::read(code, at)?;
        let next = Pick::read(code, first.join)?;
        let take = next
            .values
            .iter()
            .position(|&x| code.node(x) == Node::Param(first.param))?;
        let fallback = [yes, no][1 - take];
        let mut selected = [yes, no][take];
        let mut guards = vec![root];
        let mut choices = vec![first];
        let mut bound = BTreeSet::new();
        while let End::Branch(_, a, b) = src.blocks[selected].end {
            let here = &src.blocks[selected];
            let previous = choices.last()?;
            bound.insert(previous.param);
            let pick = Pick::read(code, previous.join)?;
            if a == b
                || [a, b][1 - take] != fallback
                || here.entries != [*guards.last()?]
                || here.owned().next().is_some()
                || guards.len() >= src.order.len()
                || code.node(pick.values[take]) != Node::Param(previous.param)
                || !bound.is_disjoint(&code.scope(pick.test))
                || !bound.is_disjoint(&code.free[pick.values[1 - take].0])
            {
                return None;
            }
            guards.push(selected);
            choices.push(pick);
            selected = [a, b][take];
        }
        if guards.len() < 2
            || [selected, fallback]
                .iter()
                .any(|&k| src.blocks[k].owned().next().is_some())
        {
            return None;
        }
        Some(Self {
            guards,
            take,
            selected,
            fallback,
            choices,
        })
    }

    fn bind(
        &self,
        paths: &mut Execution,
        code: &Flow,
        anchor: &str,
        proof: impl Fn(usize, usize) -> Result<String, String>,
    ) -> Result<(), String> {
        let (outer, inner) = self.choices.split_last().ok_or(GAP)?;
        let mut active = proof(inner.len(), self.selected)?;
        let mut expression = String::new();
        let mut state = anchor.to_owned();
        let mut room = 1usize << 20;
        for (pick, site) in inner.iter().zip((1..self.guards.len()).rev()) {
            pick.enter(paths, &state)?;
            let guard = code.state(pick.test, &plain);
            let mut values = pick.values.map(|v| code.show(v, &plain));
            if !expression.is_empty() {
                values[self.take] = expression;
                for k in pick.arms {
                    paths.anchors.insert(k, anchor.to_owned());
                }
            }
            expression = format!("(if {guard} then {} else {})", values[0], values[1]);
            state = format!("{} = {expression}", plain(Slot::Param(pick.param)));
            room = room.checked_sub(state.len() + anchor.len()).ok_or(GAP)?;
            if paths.at.insert(pick.join, state.clone()).is_some() {
                return Err(GAP.into());
            }
            paths.anchors.insert(pick.join, anchor.to_owned());
            let mut arms = [active, proof(site, self.fallback)?];
            arms.swap(0, self.take);
            active = format!("cases \"{guard}\"");
            for (i, value) in values.iter().enumerate() {
                let rule = if i == 0 { "take_yes" } else { "take_no" };
                let decision = format!("have decision{site} \"{expression} = {value}\" {{ apply {rule} >> {{ assumption | arith | simp }} }}; ");
                let enter =
                    format!("{decision}rewrite [decision{site}] >> {{ assumption | simp }}");
                paths.step.insert((pick.arms[i], pick.join), enter);
                write!(
                    active,
                    " {{ {decision}rewrite [decision{site}]; {} }}",
                    arms[i]
                )
                .unwrap();
            }
            if active.len() > room {
                return Err(GAP.into());
            }
        }
        outer.enter(paths, &state)?;
        for k in outer.arms {
            paths.anchors.insert(k, anchor.to_owned());
        }
        let active =
            format!("have tested \"{state}\" {{ assumption }}; rewrite [tested]; {active}");
        let other = proof(0, self.fallback)?;
        if active.len() + other.len() > room {
            return Err(GAP.into());
        }
        paths
            .step
            .insert((outer.arms[self.take], outer.join), active);
        paths
            .step
            .insert((outer.arms[1 - self.take], outer.join), other);
        Ok(())
    }

    pub(super) fn bridge(
        &self,
        paths: &mut Execution,
        code: &Flow,
        link: &Link<'_>,
        steps: &BTreeMap<(usize, usize), String>,
        env: &Env,
    ) -> Result<(usize, usize), String> {
        let src = link.source;
        let end = |k: usize| match src.blocks[k].end {
            End::Jump(to, _) => Ok(to),
            _ => Err(GAP.to_owned()),
        };
        let to = end(self.selected)?;
        let join = self.choices.last().ok_or(GAP)?.join;
        if to != end(self.fallback)? || !compatible(&src.blocks[to], &code.blocks[join]) {
            return Err(GAP.into());
        }
        let here = paths.at[&self.choices[0].at].clone();
        let original = |from, to| Ok::<_, String>(mapped(env, steps.get(&(from, to)).ok_or(GAP)?));
        self.bind(paths, code, &here, |site, leaf| {
            let mut parts = String::new();
            let mut from = self.guards[0];
            for dest in self.guards[1..=site].iter().copied().chain([leaf]) {
                let visit = mapped(env, &link.at[&dest]);
                let step = original(from, dest)?;
                write!(parts, "have reached{dest} \"{visit}\" {{ {step} }}; ").unwrap();
                from = dest;
            }
            parts.push_str(&original(leaf, to)?);
            Ok(parts)
        })?;
        Ok((to, join))
    }

    pub(super) fn returning(&self, family: &mut super::Branches<'_>) -> Result<Vec<usize>, String> {
        let source = family.link.source;
        let End::Call(_, _, next) = source.blocks[family.caller].end else {
            return Err(GAP.into());
        };
        let landing = &source.blocks[next];
        let [word] = landing.params.as_slice() else {
            return Err(GAP.into());
        };
        if landing.owned().count() != 1 {
            return Err(GAP.into());
        }
        let join = self.choices.last().ok_or(GAP)?.join;
        let End::Jump(dest, ref values) = family.code.blocks[join].end else {
            return Err(GAP.into());
        };
        if values.len() != 1 || !compatible(landing, &family.code.blocks[dest]) {
            return Err(GAP.into());
        }
        let mut env = family.env.clone();
        env.insert(*word, family.code.show(values[0], &plain));
        let reached = mapped(&env, &family.link.at[&next]);
        if family.paths.at.insert(join, reached).is_some() {
            return Err(GAP.into());
        }
        family.paths.step.insert((join, dest), "assumption".into());
        family.pending.push((next, dest, family.env.clone()));
        self.bind(family.paths, family.code, family.anchor, |site, leaf| {
            let mut branch = family.facts.to_owned();
            let result = family.link.child(
                &mut family.env.clone(),
                family.caller,
                leaf,
                Some(self.guards[site]),
            )?;
            result.establish(family.caller, &mut branch);
            branch.push_str(&result.apply);
            Ok(branch)
        })?;
        Ok(self
            .guards
            .iter()
            .copied()
            .chain([self.selected, self.fallback])
            .collect())
    }
}
