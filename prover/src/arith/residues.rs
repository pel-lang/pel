use super::*;

#[derive(Default)]
struct Gap {
    terms: Vec<(Term, i128)>,
    offset: i128,
    remainders: Vec<(Term, Term)>,
    differences: Vec<(Term, Term)>,
    visited: usize,
}

fn number(t: &Term) -> Option<i128> {
    i128::try_from(dest_numeral(t)?).ok()
}

impl Gap {
    fn term(&mut self, t: &Term, weight: i128) -> Option<()> {
        if let Some((_, count)) = self.terms.iter_mut().find(|(x, _)| x == t) {
            *count = count.checked_add(weight)?;
        } else {
            self.terms.push((t.clone(), weight));
        }
        Some(())
    }

    fn expand(&mut self, t: &Term, weight: i128) -> Option<()> {
        self.visited += 1;
        if self.visited > 96 {
            return None;
        }
        if let Some(k) = number(t) {
            self.offset = self.offset.checked_add(weight.checked_mul(k)?)?;
            return Some(());
        }
        if let Some((a, b)) = dest_binary("+", t) {
            self.expand(&a, weight)?;
            return self.expand(&b, weight);
        }
        if let Some((a, b)) = dest_binary("DIFF", t) {
            self.expand(&a, weight)?;
            self.expand(&b, weight.checked_neg()?)?;
            self.differences.push((a, b));
            return Some(());
        }
        if let Some((a, b)) = dest_binary("*", t) {
            if let Some(k) = number(&a) {
                return self.expand(&b, weight.checked_mul(k)?);
            }
            if let Some(k) = number(&b) {
                return self.expand(&a, weight.checked_mul(k)?);
            }
        }
        if let Some((a, b)) = dest_binary("MOD", t) {
            if let Some(k) = number(&b).filter(|&k| k > 0) {
                self.expand(&a, weight)?;
                self.term(&op("DIV", &a, &b).ok()?, weight.checked_mul(-k)?)?;
                self.remainders.push((a, b));
                return Some(());
            }
        }
        self.term(t, weight)
    }

    fn shifts(&self, n: i128) -> Option<[Term; 2]> {
        if self.offset % n != 0 || self.terms.iter().any(|(_, k)| k % n != 0) {
            return None;
        }
        let mut sum = [mk_numeral(0).ok()?, mk_numeral(0).ok()?];
        let slot = usize::from(self.offset > 0);
        sum[slot] = mk_numeral((self.offset / n).unsigned_abs()).ok()?;
        for (term, k) in &self.terms {
            if *k != 0 {
                let slot = usize::from(*k > 0);
                let times = mk_numeral((k / n).unsigned_abs()).ok()?;
                let part = op("*", &times, term).ok()?;
                sum[slot] = op("+", &sum[slot], &part).ok()?;
            }
        }
        Some(sum)
    }
}

fn division(a: &Term, n: &Term) -> Res<Thm> {
    let pos = eval(&binary("<", &mk_numeral(0)?, n)?)?.ok_or("positive divisor required")?;
    mp(&with("arith_div_mod", &[a, n])?, &eqt_elim(&pos)?)
}

fn residue(common: &Term, a: &Term, shift: &Term, n: &Term, support: &[Thm]) -> Res<Thm> {
    let q = op("+", &op("DIV", a, n)?, shift)?;
    let r = op("MOD", a, n)?;
    let left = op("+", &op("*", &q, n)?, &r)?;
    let eq = linear_do(&Term::eq(&left, common)?, support, 0)?;
    let bound = conjunct2(&division(a, n)?)?;
    mp(&mp(&with("arith_mod", &[common, n, &q, &r])?, &eq)?, &bound)
}

fn same(a: &Term, b: &Term, n: &Term, facts: &[Thm]) -> Option<Thm> {
    let mut gap = Gap::default();
    gap.expand(a, 1)?;
    gap.expand(b, -1)?;
    let [u, v] = gap.shifts(number(n).filter(|&n| n > 0)?)?;
    let common = op("+", a, &op("*", n, &u).ok()?).ok()?;
    let mut support = vec![division(a, n).ok()?, division(b, n).ok()?];
    for (x, m) in gap.remainders {
        support.push(division(&x, &m).ok()?);
    }
    for (x, y) in gap.differences {
        let goal = binary("<=", &y, &x).ok()?;
        let bound = linear_do(&goal, &support, 0).or_else(|_| linear_do(&goal, facts, 2)).ok()?;
        support.push(mp(&with("arith_diff_ge", &[&x, &y]).ok()?, &bound).ok()?);
    }
    let l = residue(&common, a, &u, n, &support).ok()?;
    let r = residue(&common, b, &v, n, &support).ok()?;
    Thm::trans(&sym(&l).ok()?, &r).ok()
}

pub(super) fn prove(goal: &Term, facts: &[Thm], deep: u8) -> Option<Thm> {
    if deep != 2 || rule("arith_div_mod").is_none() {
        return None;
    }
    let mut found = vec![];
    divisions(goal, &mut found);
    let contradiction = found.is_empty() && is_const(goal, "F") && facts.len() <= 32;
    if found.is_empty() && !contradiction {
        return None;
    }
    let target = if contradiction { 12 } else { found.len() };
    for th in facts {
        if found.len() > 48 {
            break;
        }
        divisions(th.concl(), &mut found);
    }
    if found.len() < 2 {
        return None;
    }
    let mut coded = vec![];
    for pair in found.into_iter().take(64) {
        if !coded.contains(&pair) {
            coded.push(pair);
        }
    }
    let mut added = vec![];
    for (i, (a, n)) in coded.iter().take(target.min(12)).enumerate() {
        for (b, m) in &coded[i + 1..] {
            if n == m {
                if let Some(eq) = same(a, b, n, facts) {
                    if eq.concl() == goal {
                        return Some(eq);
                    }
                    added.push(eq);
                    break;
                }
            }
        }
    }
    if added.is_empty() {
        return None;
    }
    added.extend_from_slice(facts);
    linear_do(goal, &added, deep).ok()
}
