use super::swap;
use crate::derive::*;
use crate::syntax::strip_app;
use crate::Res;
use pel_hol::term::Term;
use pel_hol::thm::Thm;
use pel_hol::trace::seal;

fn specialize(th: &Thm, args: &[Term]) -> Res<Thm> {
    args.iter().try_fold(th.clone(), |th, x| spec(x, &th))
}

fn lift_premise(given: &Thm, target: &Term, relation: &Term, step: &Thm) -> Res<Thm> {
    if given.concl() == target {
        return Ok(given.clone());
    }
    if let Some((a, b)) = dest_binary("/\\", target) {
        let left = lift_premise(&conjunct1(given)?, &a, relation, step)?;
        let right = lift_premise(&conjunct2(given)?, &b, relation, step)?;
        return conj(&left, &right);
    }
    let (head, args) = strip_app(given.concl());
    if head != *relation {
        return Err("expected a positive relation premise".into());
    }
    let at = specialize(step, &args)?;
    mp(&at, given)
}

fn introduce(
    clause: &Term,
    closure: &Thm,
    relation: &Term,
    predicate: &Term,
    step: &Thm,
    fold: &Thm,
    condition: &Term,
) -> Res<Thm> {
    let (vars, mut derived) = spec_all(closure)?;
    let mut goal = clause.clone();
    for x in &vars {
        goal = dest_unary("!", &goal)
            .ok_or("missing clause variable")?
            .open(x)?;
    }
    let mut prems = Vec::new();
    while let Some((prem, next)) = dest_binary("==>", &goal) {
        let (target, _) = dest_binary("==>", derived.concl()).ok_or("missing closure premise")?;
        let fact = lift_premise(&Thm::assume(&prem)?, &target, relation, step)?;
        derived = mp(&derived, &fact)?;
        prems.push(prem);
        goal = next;
    }
    let (symbol, args) = strip_app(&goal);
    if symbol != *relation {
        return Err("expected a relation conclusion".into());
    }
    let restore = specialize(fold, &args)?;
    let all = gen(predicate, &disch(condition, &derived)?)?;
    let mut proof = mp(&restore, &all)?;
    for prem in prems.iter().rev() {
        proof = disch(prem, &proof)?;
    }
    let result = gen_all(&vars, &proof)?;
    if result.concl() != clause {
        return Err("the introduction conclusion changed".into());
    }
    Ok(result)
}

fn together(proofs: &[Thm]) -> Res<Thm> {
    match proofs {
        [] => Err("no introduction rules".into()),
        [only] => Ok(only.clone()),
        _ => {
            let (a, b) = proofs.split_at(proofs.len() / 2);
            conj(&together(a)?, &together(b)?)
        }
    }
}

fn unpack(proof: &Thm, n: usize, out: &mut Vec<Thm>) -> Res<()> {
    if n == 1 {
        out.push(proof.clone());
    } else {
        let page = seal(proof)?;
        unpack(&conjunct1(&page)?, n / 2, out)?;
        unpack(&conjunct2(&page)?, n - n / 2, out)?;
    }
    Ok(())
}

fn split(root: &Thm) -> Res<Vec<Thm>> {
    let mut proofs = Vec::new();
    let mut pending = vec![root.clone()];
    while let Some(th) = pending.pop() {
        if dest_binary("/\\", th.concl()).is_some() {
            pending.push(conjunct2(&th)?);
            pending.push(conjunct1(&th)?);
        } else {
            proofs.push(th);
        }
    }
    let mut split = Vec::with_capacity(proofs.len());
    unpack(&together(&proofs)?, proofs.len(), &mut split)?;
    Ok(split)
}

pub(super) fn derive(
    list: &[Term],
    rel: &Term,
    c: &Term,
    r: &Term,
    closed: &Term,
    induction: &Thm,
    fold: &Thm,
) -> Res<Vec<Thm>> {
    let meaning = Term::abs(r, closed)?;
    let shared = fresh("premises__", meaning.ty())?;
    let defined = Thm::assume(&Term::eq(&shared, &meaning)?)?;
    let app = ap_thm(&defined, r)?;
    let open = Thm::trans(&app, &Thm::beta(&rhs(&app)?)?)?;
    let short = Term::app(&shared, r)?;
    let assumed = Thm::eq_mp(&open, &Thm::assume(&short)?)?;
    let rules = split(&assumed)?;
    if rules.len() != list.len() {
        return Err("unexpected number of rules".into());
    }
    let step = seal(&mp(&spec(r, induction)?, &assumed)?)?;
    let (args, restore) = spec_all(fold)?;
    let conclusion = args.iter().try_fold(r.clone(), |f, x| Term::app(&f, x))?;
    let premise = quant("!", r, &binary("==>", &short, &conclusion)?)?;
    let given = Thm::eq_mp(&sym(&open)?, &Thm::assume(closed)?)?;
    let at = mp(&spec(r, &Thm::assume(&premise)?)?, &given)?;
    let actual = mp(&restore, &gen(r, &disch(closed, &at)?)?)?;
    let fold = seal(&gen_all(&args, &disch(&premise, &actual)?)?)?;
    let results = list
        .iter()
        .zip(rules)
        .map(|(clause, rule)| introduce(&swap(clause, rel, c)?, &rule, c, r, &step, &fold, &short))
        .collect::<Res<Vec<_>>>()?;
    let applied = Thm::inst(&[(shared, meaning.clone())], &together(&results)?)?;
    let proved = prove_hyp(&Thm::refl(&meaning)?, &applied)?;
    if !proved.hyps().is_empty() {
        return Err("introduction still has hypotheses".into());
    }
    let mut done = Vec::with_capacity(list.len());
    unpack(&proved, list.len(), &mut done)?;
    Ok(done)
}
