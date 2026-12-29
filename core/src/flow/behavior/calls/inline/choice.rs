use super::{mapped, plain, BTreeMap, End, Env, Execution, Flow, Link, Term, GAP};
use crate::flow::{behavior::compatible, Fact};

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
