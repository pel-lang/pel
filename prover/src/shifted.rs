use super::*;
use crate::arith::decide;

const MOST: usize = 12;

struct Place {
    base: Term,
    index: Term,
    start: Term,
}

fn reads(t: &Term, out: &mut Vec<(Term, Term)>) {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "sq_at") && args.len() == 2 && t.is_closed() {
        let pair = (args[0].clone(), args[1].clone());
        if !out.contains(&pair) {
            out.push(pair);
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            reads(f, out);
            reads(x, out);
        }
        Kind::Abs(_, body) => reads(body, out),
        _ => {}
    }
}

fn summands(t: &Term, out: &mut Vec<Term>) {
    match dest_binary("+", t) {
        Some((a, b)) => {
            summands(&a, out);
            summands(&b, out);
        }
        None => out.push(t.clone()),
    }
}

fn start(index: &Term, v: &Term) -> Option<Term> {
    let mut terms = vec![];
    summands(index, &mut terms);
    let at = terms.iter().position(|t| t == v)?;
    terms.remove(at);
    if terms.iter().any(|t| t.has_free(v)) {
        return None;
    }
    let mut terms = terms.into_iter();
    let first = terms.next()?;
    terms.try_fold(first, |sum, t| num_op("+", &sum, &t).ok())
}

fn guards(t: &Term, out: &mut Vec<Term>) {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "COND") && args.len() == 3 && args[0].is_closed() && !out.contains(&args[0]) {
        out.push(args[0].clone());
    }
    if let Kind::App(f, x) = t.kind() {
        guards(f, out);
        guards(x, out);
    }
}

fn ranged(t: &Term) -> bool {
    has_const(t, "sq_sub") || has_const(t, "sq_of")
}

impl Context {
    pub(super) fn shifted(&self, g: &Goal, defs: &[String]) -> Res<Thm> {
        if !g.asms.iter().any(|(_, t)| ranged(t)) {
            return Err("shifted: no fact about a subrange".into());
        }
        let before = g.asms.len();
        self.intro(g, usize::MAX, &mut |h| self.shifted_at(h, defs, before))
    }

    fn shifted_at(&self, g: &Goal, defs: &[String], before: usize) -> Res<Thm> {
        let mut wanted = vec![];
        reads(&g.concl, &mut wanted);
        for skip in [before, 0] {
            if wanted.is_empty() {
                g.asms.iter().skip(skip).for_each(|(_, t)| reads(t, &mut wanted));
            }
        }
        if wanted.is_empty() {
            return Err("shifted: no element in the goal".into());
        }
        let sources: Vec<Vec<Term>> = wanted
            .iter()
            .map(|(base, _)| {
                let mut vars = vec![];
                base.free_vars(&mut vars);
                vars
            })
            .collect();
        let mut facts = g.asms.iter().map(|(_, t)| Thm::assume(t)).collect::<Res<Vec<_>>>()?;
        let base = Simp::based(&[], &self.base_rules()?)?;
        let mut made = vec![];
        let mut rules = vec![];
        let opener = self.simplifier(&Goal { asms: Default::default(), concl: g.concl.clone() }, defs, false, false)?;
        for (_, held) in g.asms.iter() {
            if !ranged(held) || !sources.iter().any(|vars| vars.iter().all(|v| held.has_free(v))) {
                continue;
            }
            if dest_unary("!", held).is_some() {
                rules.push(Thm::assume(held)?);
                continue;
            }
            let (head, _) = crate::syntax::strip_app(held);
            if defs.is_empty() || !matches!(head.kind(), Kind::Const(n) if defs.iter().any(|d| d.strip_suffix("_def") == Some(&**n))) {
                continue;
            }
            let opened = beta_rule(&Thm::eq_mp(&opener.conv(held)?, &Thm::assume(held)?)?)?;
            for part in conjuncts(&opened)? {
                match dest_unary("!", part.concl()) {
                    Some(_) => rules.push(part),
                    None => facts.push(Thm::eq_mp(&base.conv(part.concl())?, &part)?),
                }
            }
        }
        for held in rules {
            let Some((x, _)) = open_quant("!", held.concl()) else { continue };
            if *x.ty() != crate::arith::num() {
                continue;
            }
            let v = g.fresh_var("shift", x.ty())?;
            let open = beta_rule(&spec(&v, &held)?)?;
            let rule = Thm::eq_mp(&base.conv(open.concl())?, &open)?;
            if dest_unary("!", rule.concl()).is_some() {
                continue;
            }
            let mut inner = vec![];
            reads(rule.concl(), &mut inner);
            let places = inner.into_iter().filter(|(_, i)| i.has_free(&v)).filter_map(|(base, index)| {
                let start = start(&index, &v)?;
                (!base.has_free(&v)).then_some(Place { base, index, start })
            });
            let every = gen(&v, &rule)?;
            for place in places {
                for (_, t) in wanted.iter().filter(|(s, _)| *s == place.base) {
                    if made.len() == MOST {
                        break;
                    }
                    let at = num_op("DIFF", t, &place.start)?;
                    let full = beta_rule(&spec(&at, &gen(&v, &Thm::refl(&place.index)?)?)?)?;
                    let Some(split) = self.difference(&at, &facts)? else { continue };
                    let same = Term::eq(&rhs(&full)?, t)?;
                    let Ok(same) = decide(&same, &[&facts[..], &[split.clone()]].concat()) else { continue };
                    let th = beta_rule(&spec(&at, &every)?)?;
                    let th = Thm::eq_mp(&Simp::new(&[same])?.conv(th.concl())?, &th)?;
                    let mut lengths = vec![];
                    collect_diffs(th.concl(), &mut lengths);
                    let mut known = facts.clone();
                    known.push(split);
                    for d in lengths.iter().filter(|d| **d != at) {
                        known.extend(self.difference(d, &facts)?);
                    }
                    made.push(self.settled(th, &known)?);
                }
            }
        }
        if made.is_empty() {
            return Err("shifted: no subrange reaches an element of the goal".into());
        }
        facts.extend(made);
        decide(&g.concl, &facts)
    }

    fn difference(&self, d: &Term, facts: &[Thm]) -> Res<Option<Thm>> {
        let (_, args) = crate::syntax::strip_app(d);
        let rule = self.thms.get("diff_spec").ok_or("shifted: diff_spec is missing")?;
        let rule = spec(&args[1], &spec(&args[0], rule)?)?;
        let (low, _) = dest_binary("==>", rule.concl()).ok_or("shifted: diff_spec has another form")?;
        match decide(&low, facts) {
            Ok(low) => Ok(Some(mp(&rule, &low)?)),
            Err(_) => Ok(None),
        }
    }

    fn settled(&self, mut th: Thm, facts: &[Thm]) -> Res<Thm> {
        while let Some((guard, _)) = dest_binary("==>", th.concl()) {
            let Ok(yes) = decide(&guard, facts) else { return Ok(th) };
            th = mp(&th, &yes)?;
        }
        let mut conditions = vec![];
        guards(th.concl(), &mut conditions);
        let known = conditions.iter().filter_map(|c| decide(c, facts).ok()).map(|c| eqt_intro(&c)).collect::<Res<Vec<_>>>()?;
        if known.is_empty() {
            return Ok(th);
        }
        let eq = Simp::based(&known, &self.base_rules()?)?.conv(th.concl())?;
        Thm::eq_mp(&eq, &th)
    }
}
