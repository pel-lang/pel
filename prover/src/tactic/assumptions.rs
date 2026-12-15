use pel_hol::term::Term;
use pel_hol::thm::Thm;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

#[derive(Clone, Eq, Hash, Debug)]
pub struct Label(Rc<str>);

impl From<String> for Label {
    fn from(s: String) -> Self {
        Self(s.into())
    }
}

impl Deref for Label {
    type Target = str;

    fn deref(&self) -> &str {
        &self.0
    }
}

impl AsRef<str> for Label {
    fn as_ref(&self) -> &str {
        self
    }
}

impl std::fmt::Display for Label {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl<T: AsRef<str> + ?Sized> PartialEq<T> for Label {
    fn eq(&self, other: &T) -> bool {
        &*self.0 == other.as_ref()
    }
}

impl PartialEq<Label> for String {
    fn eq(&self, other: &Label) -> bool {
        self.as_str() == &*other.0
    }
}

type Fact = (Label, Term);
type Named = (String, Term);

fn share((name, t): Named) -> Fact {
    (name.into(), t)
}

impl Extend<Named> for Assumptions {
    fn extend<T: IntoIterator<Item = Named>>(&mut self, iter: T) {
        Rc::make_mut(&mut self.0).extend(iter.into_iter().map(share))
    }
}

impl FromIterator<Named> for Assumptions {
    fn from_iter<T: IntoIterator<Item = Named>>(iter: T) -> Self {
        Self(Rc::new(iter.into_iter().map(share).collect()))
    }
}

#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub struct Assumptions(Rc<Vec<Fact>>);

#[derive(Default)]
struct View {
    assumed: Vec<Thm>,
    rewrites: Vec<(Term, Thm, u64)>,
    lines: pel_hol::term::FxMap<*const pel_hol::term::Kind, (Term, String)>,
    bytes: usize,
    prefix: Vec<(Term, usize)>,
    free: Vec<Term>,
}

thread_local! {
    static VIEW: std::cell::RefCell<Option<View>> = const { std::cell::RefCell::new(None) };
}

pub(super) fn scoped<T>(run: impl FnOnce() -> T) -> T {
    let prior = VIEW.replace(Some(View::default()));
    let result = run();
    VIEW.set(prior);
    result
}

impl View {
    fn line(&mut self, t: &Term) -> &str {
        if self.lines.len() >= 16_384 || self.bytes >= 4 << 20 {
            self.lines.clear();
            self.bytes = 0;
        }
        &self.lines.entry(std::ptr::from_ref(t.kind())).or_insert_with(|| {
            let text = crate::syntax::show_short(t, 4000);
            self.bytes += text.capacity();
            (t.clone(), text)
        }).1
    }

    fn variables(&mut self, asms: &Assumptions) -> Vec<Term> {
        let keep = self.prefix.iter().zip(asms).take_while(|((old, _), (_, t))| old == t).count();
        self.prefix.truncate(keep);
        self.free.truncate(self.prefix.last().map_or(0, |p| p.1));
        for (_, t) in &asms[keep..] {
            t.free_vars(&mut self.free);
            self.prefix.push((t.clone(), self.free.len()));
        }
        self.free.clone()
    }
}

impl Assumptions {
    pub(super) fn display(&self) -> String {
        VIEW.with_borrow_mut(|view| {
            let mut out = String::new();
            for (name, t) in self {
                out.push_str("    ");
                out.push_str(name);
                out.push_str(": ");
                match view {
                    Some(v) => out.push_str(v.line(t)),
                    None => out.push_str(&crate::syntax::show_short(t, 4000)),
                }
                out.push('\n');
            }
            out
        })
    }

    pub(super) fn assume_into(&self, facts: &mut Vec<Thm>) -> crate::Res<()> {
        if (8..=2048).contains(&self.len()) {
            if let Some(result) = VIEW.with_borrow_mut(|view| {
                let previous = &mut view.as_mut()?.assumed;
                let keep = previous.iter().zip(self).take_while(|(old, (_, t))| std::ptr::eq(old.concl().kind(), t.kind())).count();
                previous.truncate(keep);
                crate::auto::tick(keep as u64);
                for (_, t) in &self[keep..] {
                    match Thm::assume(t) {
                        Ok(th) => previous.push(th),
                        Err(e) => return Some(Err(e)),
                    }
                }
                facts.extend_from_slice(previous);
                Some(Ok(()))
            }) {
                return result;
            }
        }
        for (_, t) in self {
            facts.push(Thm::assume(t)?);
        }
        Ok(())
    }

    pub(super) fn rewrites_into(&self, rules: &mut Vec<Thm>) -> crate::Res<()> {
        fn occurs(x: &Term, t: &Term) -> bool {
            use pel_hol::term::Kind;
            t == x || match t.kind() {
                Kind::App(f, a) => occurs(x, f) || occurs(x, a),
                Kind::Abs(_, b) => occurs(x, b),
                _ => false,
            }
        }
        fn oriented(t: &Term) -> crate::Res<Thm> {
            let th = Thm::assume(t)?;
            if t.dest_eq().is_some_and(|(l, r)| l != r && occurs(l, r)) {
                crate::derive::sym(&th)
            } else {
                Ok(th)
            }
        }
        if (8..=2048).contains(&self.len()) {
            if let Some(result) = VIEW.with_borrow_mut(|view| {
                let previous = &mut view.as_mut()?.rewrites;
                let keep = previous.iter().zip(self).take_while(|((old, _, _), (_, t))| std::ptr::eq(old.kind(), t.kind())).count();
                previous.truncate(keep);
                let saved = previous.last().map_or(0, |(_, _, work)| *work);
                crate::auto::tick(saved);
                let before = pel_hol::thm::made();
                for (_, t) in &self[keep..] {
                    match oriented(t) {
                        Ok(th) => previous.push((t.clone(), th, saved + (pel_hol::thm::made() - before))),
                        Err(e) => return Some(Err(e)),
                    }
                }
                rules.extend(previous.iter().map(|(_, th, _)| th.clone()));
                Some(Ok(()))
            }) {
                return result;
            }
        }
        for (_, t) in self {
            rules.push(oriented(t)?);
        }
        Ok(())
    }

    pub(super) fn variables(&self) -> Vec<Term> {
        if (8..=2048).contains(&self.len()) {
            if let Some(vars) = VIEW.with_borrow_mut(|v| v.as_mut().map(|v| v.variables(self))) {
                return vars;
            }
        }
        let mut out = vec![];
        for (_, t) in self {
            t.free_vars(&mut out);
        }
        out
    }

    pub(super) fn shared(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    pub fn push(&mut self, (name, t): (impl Into<Label>, Term)) {
        let fact = (name.into(), t);
        if let Some(list) = Rc::get_mut(&mut self.0) {
            list.push(fact);
        } else {
            let mut list = Vec::with_capacity(self.len() + 1);
            list.extend_from_slice(&self.0);
            list.push(fact);
            self.0 = Rc::new(list);
        }
    }
}

impl Deref for Assumptions {
    type Target = Vec<Fact>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for Assumptions {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Rc::make_mut(&mut self.0)
    }
}

impl From<Vec<Named>> for Assumptions {
    fn from(value: Vec<Named>) -> Self {
        value.into_iter().collect()
    }
}

impl FromIterator<Fact> for Assumptions {
    fn from_iter<T: IntoIterator<Item = Fact>>(iter: T) -> Self {
        Self(Rc::new(iter.into_iter().collect()))
    }
}

impl IntoIterator for Assumptions {
    type Item = Fact;
    type IntoIter = std::vec::IntoIter<Fact>;

    fn into_iter(self) -> Self::IntoIter {
        Rc::unwrap_or_clone(self.0).into_iter()
    }
}

impl<'a> IntoIterator for &'a Assumptions {
    type Item = &'a Fact;
    type IntoIter = std::slice::Iter<'a, Fact>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tactic::Goal;
    use pel_hol::term::Type;

    #[test]
    fn assumption_proofs_follow_the_exact_prefix_and_preserve_work() -> crate::Res<()> {
        let x = Term::var("x", Type::bool())?;
        let y = Term::var("y", Type::bool())?;
        let fx = Term::abs(&x, &x)?;
        let fy = Term::abs(&y, &y)?;
        let mut first: Assumptions = (0..16).map(|i| (format!("p{i}"), x.clone())).collect();
        first[4].1 = Term::eq(&fx, &fx)?;
        let mut second = first.clone();
        second[4].1 = Term::eq(&fy, &fy)?;
        second[10].1 = y.clone();
        let mut cut = second.clone();
        cut.truncate(8);
        let mut invalid = cut.clone();
        invalid[5].1 = fx.clone();
        let mut full = second.clone();
        full.extend((0..2048).map(|i| (format!("t{i}"), y.clone())));
        scoped(|| -> crate::Res<()> {
            for list in [&first, &first, &second, &cut, &full, &first] {
                let mut output = vec![Thm::assume(&y)?];
                let before = crate::auto::work();
                list.assume_into(&mut output)?;
                assert_eq!(crate::auto::work() - before, list.len() as u64);
                assert_eq!(output.len(), list.len() + 1);
                assert_eq!(output[0].concl(), &y);
                for (th, (_, t)) in output[1..].iter().zip(list) {
                    assert!(std::ptr::eq(th.concl().kind(), t.kind()));
                    assert_eq!(th.hyps(), std::slice::from_ref(t));
                }
            }
            assert!(invalid.assume_into(&mut vec![]).is_err());
            let mut output = vec![];
            cut.assume_into(&mut output)?;
            assert_eq!(output.len(), cut.len());
            assert_eq!(output[5].concl(), &x);
            Ok(())
        })
    }

    #[test]
    fn rewrite_prefix_preserves_orientation_inputs_and_cost() -> crate::Res<()> {
        let x = Term::var("x", Type::bool())?;
        let y = Term::var("y", Type::bool())?;
        let f = Term::var("f", Type::fun(Type::bool(), Type::bool()))?;
        let fx = Term::app(&f, &x)?;
        let mut a: Assumptions = (0..16).map(|i| (format!("p{i}"), x.clone())).collect();
        a[2].1 = Term::eq(&x, &fx)?;
        a[8].1 = Term::eq(&x, &x)?;
        let mut b = a.clone();
        b[2].1 = Term::eq(&y, &fx)?;
        let mut shorter = b.clone();
        shorter.truncate(8);
        let mut invalid = a.clone();
        invalid[5].1 = f.clone();
        let compare = |facts: &Assumptions, reversed: bool| -> crate::Res<()> {
            let mut rules = vec![Thm::assume(&y)?];
            let before = crate::auto::work();
            facts.rewrites_into(&mut rules)?;
            assert_eq!(crate::auto::work() - before, facts.len() as u64 + if reversed { 5 } else { 0 });
            assert_eq!(rules.len(), facts.len() + 1);
            assert_eq!(rules[0].concl(), &y);
            for (i, (th, (_, input))) in rules[1..].iter().zip(facts).enumerate() {
                assert_eq!(th.hyps(), std::slice::from_ref(input));
                if i == 2 && reversed {
                    assert_eq!(th.concl(), &Term::eq(&fx, &x)?);
                } else {
                    assert!(std::ptr::eq(th.concl().kind(), input.kind()));
                }
            }
            Ok(())
        };
        compare(&a, true)?;
        scoped(|| {
            compare(&a, true)?;
            compare(&a, true)?;
            scoped(|| compare(&b, false))?;
            compare(&a, true)?;
            assert!(invalid.rewrites_into(&mut vec![]).is_err());
            compare(&b, false)?;
            compare(&shorter, false)?;
            compare(&a, true)
        })
    }

    #[test]
    fn views_preserve_order_and_follow_changed_or_shorter_prefixes() -> crate::Res<()> {
        let x = Term::var("x", Type::bool())?;
        let y = Term::var("y", Type::bool())?;
        let different = Term::var("x", Type::fun(Type::bool(), Type::bool()))?;
        let first = Term::abs(&x, &x)?;
        let second = Term::abs(&y, &y)?;
        let mut base: Assumptions = (0..30).map(|i| (format!("h{i}"), x.clone())).collect();
        base[22].1 = y.clone();
        base[25].1 = Term::eq(&first, &different)?;
        let mut short = base.clone();
        short.truncate(12);
        let mut changed = base.clone();
        changed[4].1 = Term::eq(&different, &second)?;
        changed[25].1 = Term::eq(&second, &different)?;
        changed.swap(2, 22);
        let verify = |asms: &Assumptions| {
            let mut vars = Vec::new();
            let mut text = String::new();
            for (n, t) in asms {
                t.free_vars(&mut vars);
                text.push_str(&format!("    {n}: {}\n", crate::syntax::show_short(t, 4000)));
            }
            assert_eq!(asms.variables(), vars);
            assert_eq!(asms.display(), text);
        };
        scoped(|| {
            verify(&base);
            verify(&changed);
            scoped(|| verify(&short));
            verify(&changed);
            verify(&short);
            verify(&base);
        });
        assert!(VIEW.with_borrow(Option::is_none));
        verify(&short);
        Ok(())
    }

    #[test]
    fn sibling_branches_share_names_and_isolate_mutations() -> crate::Res<()> {
        let t = Term::var("x", Type::bool())?;
        let mut left: Assumptions = (0..128).map(|i| (format!("h{i}"), t.clone())).collect();
        let mut right = left.clone();
        right.push(("extra".to_string(), t.clone()));
        assert!(!left.shared(&right));
        for (a,b) in left.iter().zip(&right) {
            assert!(Rc::ptr_eq(&a.0.0, &b.0.0));
            assert_eq!(a.0.to_string(), b.0.as_ref());
        }
        right[4].0 = "new".to_string().into();
        left[7].1 = Term::var("z", Type::bool())?;
        right.retain(|(n, _)| n != "h0");
        left.extend([("another".to_string(), t.clone())]);
        assert_eq!(left[4].0, "h4");
        assert_eq!(right[3].0, "new");
        assert_eq!(right[6].1, t);
        assert_eq!(left.len(), 129);
        assert_eq!(right.len(), 128);
        assert_eq!(left.iter().cloned().collect::<Assumptions>().as_slice(), left.as_slice());
        Ok(())
    }

    #[test]
    fn names_are_canonical_and_cloned_goals_are_isolated() -> crate::Res<()> {
        let t = Term::var("hint", Type::bool())?;
        let names = ["h1", "h03", "h0", "h3", "h+2", "h02", "h", "h2_", "h18446744073709551616"];
        let mut goal = Goal {
            asms: names.map(|s| (s.to_string(), t.clone())).into_iter().collect(),
            concl: t.clone(),
        };
        assert_eq!(goal.new_name(), "h2");
        let mut prior = goal.clone();
        goal.asms.push((goal.new_name(), t.clone()));
        assert_eq!(goal.new_name(), "h4");
        assert_eq!(prior.new_name(), "h2");
        prior.asms.remove(0);
        assert_eq!(prior.new_name(), "h1");
        assert_eq!(goal.asms[0].0, "h1");
        let u = Term::var("hint'", Type::bool())?;
        assert_eq!(goal.avoid("hint", &Type::bool(), Some(&u))?, Term::var("hint''", Type::bool())?);
        assert_eq!(goal.fresh_var("hint", &Type::bool())?, u);
        Ok(())
    }
}
