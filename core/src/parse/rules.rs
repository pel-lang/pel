use super::record::Form;
use super::spec::Lemma;
use super::{Claim, Condition, Expr, Parser};
use crate::model::{Cmp, Width};
use std::sync::Arc;

fn own(e: &Expr, index: usize) -> bool {
    matches!(e, Expr::Spec(k, _) if *k == index)
}

fn within(e: &Expr, index: usize) -> bool {
    let mut found = false;
    super::turn::visit(&mut e.clone(), &mut |x| found |= own(x, index));
    found
}

fn named(c: &Condition, index: usize) -> bool {
    within(&c.0, index) || within(&c.2, index)
}

fn holds(c: &Condition, index: usize) -> bool {
    let Condition(Expr::Spec(k, args), Cmp::Eq, Expr::Variant(Width::Bool, 1)) = c else {
        return false;
    };
    *k == index && !args.iter().any(|a| within(a, index))
}

impl Parser<'_> {
    pub(super) fn ruled(&self) -> bool {
        let next = |k: usize| self.tokens.get(self.pos + k).map_or("", |t| t.1);
        next(0) == "{" && next(1) == "rule" && next(2) != "("
    }

    pub(super) fn rules(&mut self, index: usize) -> Result<Vec<Arc<Lemma>>, String> {
        let owner = self.specs[index].name.clone();
        if self.specs[index].result != Width::Bool {
            return Err(format!("'{owner}' is given by rules and must return bool"));
        }
        self.expect("{")?;
        let mut out = Vec::<Arc<Lemma>>::new();
        while !self.eat("}") {
            let line = self.line();
            self.expect("rule")?;
            let name = self.ident()?;
            self.user_definition(&name)?;
            let taken = self.known(&name).is_some() || self.proved(&name).is_some();
            if taken || out.iter().any(|r| r.name == name) {
                return Err(format!("duplicate name '{name}' of a rule"));
            }
            let (params, shapes) = self.parameters()?;
            self.ghosts.push(Form {
                name: name.clone(),
                params: shapes,
                groups: Vec::new(),
                results: Vec::new(),
                tables: Vec::new(),
                writes: false,
                effects: false,
                outside: false,
                fails: false,
                crew: None,
                loans: Vec::new(),
                access: Vec::new(),
            });
            let mut requires = self.claims("requires")?;
            requires.iter_mut().for_each(|c| turned(&mut c.1, index));
            let ensures = self.claims("ensures")?;
            self.expect(";")?;
            for (line, claim) in &requires {
                if let Some(e) = refused(claim, index) {
                    let text = format!("rule '{name}' {e}").replace("{}", &owner);
                    return Err(self.about(*line, &text));
                }
            }
            let plain = |c: &Claim| c.range.is_none() && c.guards.is_empty();
            if !matches!(&ensures[..], [(_, c)] if plain(c) && holds(&c.goal, index)) {
                let at = ensures.first().map_or(line, |e| e.0);
                let text = format!("rule '{name}' must end with 'ensures {owner}(..) == true'");
                return Err(self.about(at, &text));
            }
            out.push(Arc::new(Lemma {
                name,
                params,
                requires,
                ensures,
                induction: None,
                steps: Vec::new(),
                rule: Some((index, out.len())),
                keeps: None,
                joins: None,
                line,
            }));
        }
        Ok(out)
    }
}

fn turned(claim: &mut Claim, index: usize) {
    let Claim { guards, goal, .. } = claim;
    let own = |c: &Condition| holds(&Condition(c.0.clone(), c.1.invert(), c.2.clone()), index);
    let own = guards.iter().position(own).filter(|_| !named(goal, index));
    if let Some(at) = own {
        std::mem::swap(&mut guards[at], goal);
        for c in [&mut guards[at], goal] {
            c.1 = c.1.invert();
        }
    }
}

fn refused(claim: &Claim, index: usize) -> Option<&'static str> {
    let ends = claim.range.iter().flat_map(|(_, a, b)| [a, b]);
    let mut ends = ends.chain(claim.guards.iter().flat_map(|c| [&c.0, &c.2]));
    if ends.any(|e| within(e, index)) {
        return Some("names '{}' on the left of '==>', in a range or twice in one condition, it can only ask that '{}(..) == true'");
    }
    if !named(&claim.goal, index) || holds(&claim.goal, index) {
        return None;
    }
    let Condition(a, _, b) = &claim.goal;
    let truth = |e: &Expr| matches!(e, Expr::Variant(..));
    Some(
        match own(a, index) && truth(b) || own(b, index) && truth(a) {
            true => {
                "asks that '{}' does not hold or uses '!=', it can only ask that '{}(..) == true'"
            }
            false => "names '{}' inside another expression, it can only ask that '{}(..) == true'",
        },
    )
}
