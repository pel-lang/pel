use super::*;
use crate::syntax::strip_app;

#[derive(Default)]
pub(super) struct Marks(pel_hol::term::FxMap<(Term, Assumptions), Thm>);

impl Marks {
    fn add(&mut self, key: (Term, Assumptions), th: &Thm) {
        if key.0 != *th.concl() {
            return;
        }
        if self.0.len() >= 512 {
            self.0.clear();
        }
        self.0.insert(key, th.clone());
    }
}

impl Context {
    pub(super) fn sx_mark(&self, g: &Goal, defs: &[String], first: bool, k: Next) -> Res<Option<Thm>> {
        let Some((_, a)) = super::sep::tri_args(&g.concl) else { return Ok(None) };
        let (c, b) = strip_app(&a[1]);
        if !is_const(&c, "cst") || b.len() != 5 {
            return Ok(None);
        }
        let (sh, sa) = strip_app(&b[4]);
        if !is_const(&sh, "stars") || sa.is_empty() {
            return Ok(None);
        }
        for (n, t) in &g.asms {
            if !n.starts_with("smk") {
                continue;
            }
            let (_, m) = strip_app(t);
            if m.len() != 3 || m[0] != b[0] {
                continue;
            }
            let mut held = Term::app(&Term::app(&m[2], &b[1])?, &sa[0])?;
            if n.starts_with("smkl") {
                let (kh, ka) = strip_app(&a[2]);
                if !(is_const(&kh, "kontx") || is_const(&kh, "kont")) || ka.len() < 4 {
                    continue;
                }
                let mut cur = ka[3].clone();
                let mut parts: Vec<Term> = vec![];
                let mut join: Option<Term> = None;
                for _ in 0..64 {
                    let step = g.asms.iter().find_map(|(_, x)| {
                        let (l, r) = x.dest_eq()?;
                        if *l != cur {
                            return None;
                        }
                        let (h, p) = strip_app(r);
                        (is_const(&h, "eapp") && p.len() == 2).then_some((h, p))
                    });
                    let Some((h, p)) = step else { break };
                    join = Some(h);
                    if !is_const(&p[0], "Enil") {
                        parts.push(p[0].clone());
                    }
                    cur = p[1].clone();
                }
                let seen = match (join, parts.split_last()) {
                    (Some(h), Some((last, init))) => {
                        let mut acc = last.clone();
                        for x in init.iter().rev() {
                            acc = Term::app(&Term::app(&h, x)?, &acc)?;
                        }
                        acc
                    }
                    _ => crate::syntax::term("Enil")?,
                };
                held = Term::app(&held, &seen)?;
            }
            let mut fact = rhs(&beta_norm(&held)?)?;
            let mut names = defs.to_vec();
            names.push("pseq_def".to_string());
            let mut subs = vec![];
            reg_terms(&fact, &b[1], &mut subs);
            for t in subs {
                if let Ok(cv) = self.sx_simp(g, &names, &t) {
                    fact = replace_sub(&fact, &t, &rhs(&cv)?)?;
                }
            }
            let sizes: Vec<String> = if n.starts_with("smkl") {
                ["gread_len", "gwrote_len", "elen_app", "elen_nil", "ecount_app", "ecount_nil", "wlen_app", "wlen_nil", "wcount_app", "wcount_nil"].iter().map(|x| x.to_string()).collect()
            } else {
                vec![]
            };
            if !sizes.is_empty() && dest_binary("==>", &fact).is_none() {
                if let Ok(sized) = self.simplifier(g, &sizes, true, true).and_then(|s| s.conv(&fact)).and_then(|cv| rhs(&cv)) {
                    fact = sized;
                }
            }
            if has_const(&fact, "sq_put") && (is_const(&strip_app(&a[2]).0, "kontx") || g.asms.iter().any(|(name, _)| name.starts_with("smkl"))) {
                let none = Goal { asms: Default::default(), concl: g.concl.clone() };
                let mut reads = vec![];
                super::sepdrive::put_reads(&fact, &mut reads);
                for read in reads {
                    let opened = self.simplifier(&none, &["sq_at_put_if".to_string(), "sq_len_put".to_string(), "sq_len_sub".to_string()], false, false).and_then(|s| s.conv(&read)).and_then(|cv| rhs(&cv));
                    let Ok(opened) = opened else { continue };
                    let plain = self.simplifier(&none, &[], true, false).and_then(|s| s.conv(&opened)).and_then(|cv| rhs(&cv)).unwrap_or(opened);
                    if let Ok(now) = self.ifs_conv(g, &plain, &|_| true).and_then(|cv| rhs(&cv)) {
                        fact = replace_sub(&fact, &read, &now)?;
                    }
                }
            }
            let hold = match strip_app(t).0.kind() {
                Kind::Const(c) => self.thms.get(&c.to_string().replace("_mark", "_hold_def")).cloned(),
                _ => None,
            };
            let held = match (dest_unary("!", &fact), &hold) {
                (Some(_), Some(d)) => spec(&fact, d).ok().and_then(|eq| eq.concl().dest_eq().map(|(l, _)| l.clone())),
                _ => None,
            };
            let folded = match has_sq_of(&fact) {
                true => {
                    let none = Goal { asms: Default::default(), concl: g.concl.clone() };
                    self.simplifier(&none, &["sq_put_fold".to_string()], false, false).and_then(|s| s.conv(&fact)).and_then(|cv| rhs(&cv)).ok()
                }
                false => None,
            };
            if is_const(&fact, "T") || g.asms.iter().any(|(_, x)| *x == fact || held.as_ref() == Some(x) || folded.as_ref() == Some(x)) {
                continue;
            }
            let goal = binary("/\\", &Term::eq(&m[1], &m[1])?, &fact)?;
            let key = (fact.clone(), g.asms.clone());
            let cached = self.marks.borrow().0.get(&key).cloned();
            let th = match cached {
                Some(th) => th,
                None => {
                    let th = conjunct2(&k(&g.to(&goal))?)?;
                    self.marks.borrow_mut().add(key, &th);
                    th
                }
            };
            let mut th = th;
            if let (Some(_), Some(Ok(held))) = (dest_unary("!", &fact), hold.map(|d| spec(&fact, &d).and_then(|eq| Thm::eq_mp(&sym(&eq)?, &th)))) {
                th = held;
            }
            let fold = |t: Thm| -> Thm {
                if !has_sq_of(t.concl()) {
                    return t;
                }
                let none = Goal { asms: Default::default(), concl: g.concl.clone() };
                match self.simplifier(&none, &["sq_put_fold".to_string()], false, false).and_then(|s| s.conv(t.concl())).and_then(|cv| Thm::eq_mp(&cv, &t)) {
                    Ok(u) if !is_const(u.concl(), "T") => u,
                    _ => t,
                }
            };
            let mut sub = g.clone();
            let name = (0..).map(|i| format!("hf{n}x{i}")).find(|x| !g.asms.iter().any(|(y, _)| y == x)).unwrap_or_default();
            let mut more = vec![fold(th.clone())];
            sub.asms.push((name.clone(), more[0].concl().clone()));
            let parts = conjuncts(&th)?;
            if parts.len() > 1 && parts.last().is_some_and(|l| dest_binary("==>", l.concl()).is_none()) && parts[0].concl().dest_eq().is_some_and(|(a, b)| a == b) {
                for (i, c) in parts.into_iter().enumerate() {
                    if c.concl().dest_eq().is_some_and(|(a, b)| a == b) {
                        continue;
                    }
                    let c = fold(c);
                    sub.asms.push((format!("{name}e{i}"), c.concl().clone()));
                    more.push(c);
                }
            }
            let mut open = conjuncts(&th)?.pop();
            for depth in 0..4 {
                let Some(last) = open.take() else { break };
                let Some((pre, _)) = dest_binary("==>", last.concl()) else { break };
                {

                    let none = Goal { asms: Default::default(), concl: g.concl.clone() };
                    let cv = match has_sq_of(&pre) {
                        true => self.simplifier(&none, &["sq_put_fold".to_string()], false, false).and_then(|s| s.conv(&pre)).ok(),
                        false => None,
                    };
                    let want = match &cv {
                        Some(c) => rhs(c)?,
                        None => pre.clone(),
                    };
                    let mut prove = |term: &Term| {
                        let ask = binary("/\\", &Term::eq(&m[1], &m[1])?, term)?;
                        conjunct2(&k(&sub.to(&ask))?)
                    };
                    let got = prove(&want).or_else(|e| {
                        if sizes.is_empty() {
                            return Err(e);
                        }
                        let mut known = sizes.clone();
                        known.extend(["sq_len_sub".to_string(), "diff_none".to_string()]);
                        let eq = self.simplifier(g, &known, false, false)?.conv(&want)?;
                        let next = rhs(&eq)?;
                        if next == want {
                            return Err(e);
                        }
                        Thm::eq_mp(&sym(&eq)?, &prove(&next)?)
                    }).and_then(|t| match &cv {
                        Some(c) => Thm::eq_mp(&sym(c)?, &t),
                        None => Ok(t),
                    });
                    let Ok(pt) = got else { break };
                    for (i, c) in conjuncts(&mp(&last, &pt)?)?.into_iter().enumerate() {
                        open = Some(c.clone());
                        let c = fold(c);
                        let tag = match depth {
                            0 => format!("{name}e{i}"),
                            _ => format!("{name}e{i}n{depth}"),
                        };
                        sub.asms.push((tag, c.concl().clone()));
                        more.push(c);
                    }
                }
            }
            if std::env::var("PEL_SX_TRACE").is_ok() {
                for c in &more {
                    eprintln!("sxf {}", show(c.concl()).chars().take(700).collect::<String>());
                }
            }
            let mut rest = self.sx(&sub, defs, first, k)?;
            for c in more.iter().rev() {
                rest = prove_hyp(c, &rest)?;
            }
            return Ok(Some(rest));
        }
        Ok(None)
    }

    pub(super) fn sx_case(&self, g: &Goal, a: &Term) -> Option<Thm> {
        let cases = g.asms.iter().any(|(_, t)| dest_binary("==>", t).is_some_and(|(p, _)| !head_is_tri(&p)));
        if !cases || std::env::var("PEL_SX_CASE").is_ok_and(|v| v == "0") {
            return None;
        }
        self.script(g, a, "focus [h]; brief { auto }").ok()
    }

    pub(super) fn subst_at(&self, g: &Goal, n: &str, k: Next) -> Res<Thm> {
        let eq = self.lookup(g, n)?;
        let Some((x, _)) = eq.concl().dest_eq() else { return Err("subst_at: not an equation".into()) };
        let s = self.simplifier(g, &[n.to_string()], true, false)?;
        let mut sub = g.clone();
        let mut facts = vec![];
        for (m, t) in &g.asms {
            if m == n || !t.has_free(&x) {
                continue;
            }
            let c = s.conv(t)?;
            if rhs(&c)? != *t {
                facts.push(Thm::eq_mp(&c, &Thm::assume(t)?)?);
            }
        }
        sub.asms.retain(|(m, t)| m == n || !t.has_free(&x));
        let got = self.add_all(&sub, &facts, k)?;
        Ok(got)
    }

    pub(super) fn unhold(&self, g: &Goal, k: Next) -> Res<Thm> {
        let mut facts = vec![];
        for (n, t) in &g.asms {
            let (h, a) = strip_app(t);
            let Kind::Const(c) = h.kind() else { continue };
            let c = c.to_string();
            if a.len() != 1 || !c.ends_with("_hold") || g.asms.iter().any(|(m, _)| *m == format!("{n}u")) {
                continue;
            }
            let Some(d) = self.thms.get(&format!("{c}_def")) else { continue };
            if let Ok(th) = spec(&a[0], d).and_then(|eq| Thm::eq_mp(&eq, &Thm::assume(t)?)) {
                facts.push((format!("{n}u"), th));
            }
        }
        self.add_named(g, &facts, k)
    }

    fn add_named(&self, g: &Goal, facts: &[(String, Thm)], k: Next) -> Res<Thm> {
        match facts.split_first() {
            None => k(g),
            Some(((n, th), rest)) => self.add(g, Some(n), th, &mut |sub| self.add_named(sub, rest, k)),
        }
    }

    pub(super) fn fit(&self, g: &Goal) -> Res<Thm> {
        let (gh, ga) = strip_app(&g.concl);
        if !matches!(gh.kind(), Kind::Const(c) if c.to_string().starts_with("spec_")) || ga.is_empty() {
            return Err("fit: the goal is not an application".into());
        }
        let by = "once { wordsr [] }; close";
        let mut cands = vec![];
        for (_, t) in &g.asms {
            let th = Thm::assume(t)?;
            split(&th, &mut cands)?;
            let head = strip_app(t).0;
            let Kind::Const(c) = head.kind() else { continue };
            if !c.to_string().ends_with("_ensures") {
                continue;
            }
            let Some(d) = self.thms.get(&format!("{c}_def")) else { continue };
            if let Ok(eq) = Simp::new(std::slice::from_ref(d)).and_then(|s| s.conv(t)) {
                if rhs(&eq)? != *t {
                    split(&Thm::eq_mp(&eq, &th)?, &mut cands)?;
                }
            }
        }
        'next: for c in &cands {
            let t = c.concl();
            let mut prem = vec![];
            let mut body = t.clone();
            while let Some((a, b)) = dest_binary("==>", &body) {
                prem.push(a);
                body = b;
            }
            let (h, a) = strip_app(&body);
            if h != gh || a.len() != ga.len() || a == ga && prem.is_empty() {
                continue;
            }
            let mut th = c.clone();
            for p in &prem {
                match self.script(g, p, by) {
                    Ok(pt) => th = mp(&th, &pt)?,
                    Err(_) => continue 'next,
                }
            }
            let mut eq = Thm::refl(&h)?;
            for (x, y) in a.iter().zip(&ga) {
                let e = match x == y {
                    true => Thm::refl(x)?,
                    false => match self.script(g, &Term::eq(x, y)?, by) {
                        Ok(e) => e,
                        Err(_) => continue 'next,
                    },
                };
                eq = Thm::comb(&eq, &e)?;
            }
            return Thm::eq_mp(&eq, &th);
        }
        Err("fit: no assumption fits the goal".into())
    }

    pub(super) fn via(&self, g: &Goal, k: Next) -> Res<Thm> {
        let (gl, gr) = g.concl.dest_eq().ok_or("via: the goal is not an equation")?;
        let mut cands = vec![];
        for (_, t) in &g.asms {
            split(&Thm::assume(t)?, &mut cands)?;
        }
        let side = "{ assumption | arith | { diffs; arith } | { byiff; { assumption | arith } } | { conjs >> { assumption | arith | { diffs; arith } | { byiff; { assumption | arith } } } } }";
        let mut why = String::new();
        let mut tried = 0;
        for c in &cands {
            let mut leaves = vec![];
            akin_open(c.clone(), Leaf::default(), &mut leaves)?;
            'leaf: for leaf in &leaves {
                let Some((bl, br)) = leaf.body.as_ref().and_then(|b| b.dest_eq()) else { continue };
                if bl == br || strip_app(&bl).1.is_empty() {
                    continue;
                }
                let mut found: Vec<Option<Term>> = vec![None; leaf.vars.len()];
                bind(&bl, &gl, &leaf.vars, &mut found, true);
                if !shaped(&bl, &gl, &leaf.vars, &found, true) {
                    continue;
                }
                let Some(found) = found.into_iter().collect::<Option<Vec<Term>>>() else { continue };
                if tried == 4 {
                    break;
                }
                tried += 1;
                let mut th = c.clone();
                let mut next = found.iter();
                for step in &leaf.steps {
                    match step {
                        Step::Spec => th = spec(next.next().ok_or("via: no term")?, &th)?,
                        Step::Left => th = conjunct1(&th)?,
                        Step::Right => th = conjunct2(&th)?,
                        Step::Prem => {
                            let (p, _) = dest_binary("==>", th.concl()).ok_or("via: expected an implication")?;
                            match self.script(g, &p, side) {
                                Ok(proved) => th = mp(&th, &proved)?,
                                Err(_) => {
                                    if why.len() < 400 {
                                        why += &format!("; needs {}", crate::syntax::show(&p).chars().take(120).collect::<String>());
                                    }
                                    continue 'leaf;
                                }
                            }
                        }
                    }
                }
                let Some((l, r)) = th.concl().dest_eq() else { continue };
                if l != gl || r == gl {
                    continue;
                }
                if r == gr {
                    return Ok(th);
                }
                match k(&g.to(&Term::eq(&r, &gr)?)) {
                    Ok(rest) => return Thm::trans(&th, &rest),
                    Err(e) if stops_search(&e) => return Err(e),
                    Err(e) => {
                        if why.len() < 400 {
                            why += &format!("; {}", e.lines().next().unwrap_or("").chars().take(120).collect::<String>());
                        }
                    }
                }
            }
        }
        Err(format!("via: no fact with the left side of the goal leads to it{why}"))
    }

    pub(super) fn akin(&self, g: &Goal, extra: &[Thm], splits: usize) -> Res<Thm> {
        let mut back = vec![];
        for (n, th) in self.thms.iter() {
            if n.starts_with("spec_") && n.ends_with("_next") {
                let (vars, open) = spec_all(th)?;
                if let Ok(turned) = sym(&open) {
                    back.push(gen_all(&vars, &turned)?);
                }
            }
        }
        let mut run = Akin {
            fold: Simp::new(&back)?,
            extra: extra.to_vec(),
            memo: Default::default(),
            left: std::cell::Cell::new(if extra.is_empty() { 160 } else { 40 }),
            base: g.asms.len(),
            exact_premises: true,
            deferred: std::cell::Cell::new(false),
        };
        let first = self.akin_with(g, &run, splits, 1);
        if first.is_ok() || !run.deferred.get() || first.as_ref().is_err_and(|e| stops_search(e)) {
            return first;
        }
        run.exact_premises = false;
        run.memo.get_mut().retain(|(_, depth, _), proof| *depth == 0 || proof.is_some());
        self.akin_with(g, &run, splits, 1)
    }

    fn akin_with(&self, g: &Goal, run: &Akin, splits: usize, depth: usize) -> Res<Thm> {
        let mut cands = vec![];
        for (_, t) in &g.asms {
            split(&Thm::assume(t)?, &mut cands)?;
        }
        let mut facts = vec![];
        for c in &cands {
            conj_terms(c.concl(), &mut facts);
        }
        if !run.extra.is_empty() && depth > 0 {
            cands = run.extra.clone();
        }
        let ge = run.fold.conv(&g.concl)?;
        let goal = rhs(&ge)?;
        let mut open = None;
        let mut why = String::new();
        for c in &cands {
            match self.akin_one(g, run, &facts, c, &ge, &goal, depth) {
                Ok(Ok(th)) => return Ok(th),
                Ok(Err(p)) => {
                    why += &format!("; needs {}", crate::syntax::show(&p).chars().take(120).collect::<String>());
                    if open.is_none() {
                        open = Some(p);
                    }
                }
                Err(e) if !e.contains("another shape") && why.len() < 600 => why += &format!("; {}", e.chars().take(160).collect::<String>()),
                _ => {}
            }
        }
        match open.filter(|_| splits > 0) {
            Some(p) => self.cases(g, &em(&p)?, &mut |sub| self.akin_with(sub, run, splits - 1, depth)),
            None => Err(format!("akin: no assumption is like the goal{why}")),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn akin_one(&self, g: &Goal, run: &Akin, facts: &[Term], c: &Thm, ge: &Thm, goal: &Term, depth: usize) -> Res<Result<Thm, Term>> {
        let mut leaves = vec![];
        akin_open(c.clone(), Leaf::default(), &mut leaves)?;
        let mut last: Res<Result<Thm, Term>> = Err("akin: another shape".into());
        for leaf in &leaves {
            match self.akin_leaf(g, run, facts, c, leaf, ge, goal, depth) {
                Ok(Ok(th)) => return Ok(Ok(th)),
                Ok(Err(p)) => {
                    if !matches!(last, Ok(Err(_))) {
                        last = Ok(Err(p));
                    }
                }
                Err(e) => {
                    if matches!(&last, Err(old) if old.contains("another shape")) {
                        last = Err(e);
                    }
                }
            }
        }
        last
    }

    #[allow(clippy::too_many_arguments)]
    fn akin_leaf(&self, g: &Goal, run: &Akin, facts: &[Term], c: &Thm, leaf: &Leaf, ge: &Thm, goal: &Term, depth: usize) -> Res<Result<Thm, Term>> {
        let fold = &run.fold;
        let (vars, prems) = (&leaf.vars, &leaf.prems);
        let body = rhs(&fold.conv(leaf.body.as_ref().ok_or("akin: no body")?)?)?;
        let (bh, ba) = strip_app(&body);
        let (gh, ga) = strip_app(goal);
        if bh != gh || ba.len() != ga.len() || ga.is_empty() {
            return Err("akin: another shape".into());
        }
        if ba.len() == 2 && (is_const(&bh, "=") || is_const(&bh, "<") || is_const(&bh, "<=")) {
            let other = |x: &Term, y: &Term| {
                let ((hx, ax), (hy, ay)) = (strip_app(x), strip_app(y));
                !ax.is_empty() && !ay.is_empty() && hx != hy
            };
            if ba.iter().zip(&ga).any(|(x, y)| other(x, y)) {
                return Err("akin: another shape".into());
            }
        }
        let mut found: Vec<Option<Term>> = vec![None; vars.len()];
        bind(&body, goal, vars, &mut found, false);
        bind(&body, goal, vars, &mut found, true);
        if !rough(&body, goal, vars, &found) {
            return Err("akin: another shape".into());
        }
        for _ in 0..2 {
            if found.iter().all(|x| x.is_some()) {
                break;
            }
            for p in prems {
                let open = |found: &[Option<Term>]| vars.iter().zip(found).any(|(v, x)| x.is_none() && p.has_free(v));
                if !open(&found) {
                    continue;
                }
                let pattern = rhs(&fold.conv(p)?)?;
                'fixed: for exact in [true, false] {
                    for fact in facts {
                        let mut trial = found.clone();
                        bind(&pattern, fact, vars, &mut trial, false);
                        bind(&pattern, fact, vars, &mut trial, true);
                        if !open(&trial) && shaped(&pattern, fact, vars, &trial, exact) {
                            found = trial;
                            break 'fixed;
                        }
                    }
                }
            }
        }
        if depth == 0 && run.exact_premises && !shaped(&body, goal, vars, &found, true) {
            run.deferred.set(true);
            return Err("akin: another shape".into());
        }
        let Some(found) = found.into_iter().collect::<Option<Vec<Term>>>() else {
            return Err("akin: a variable is not fixed by the goal".into());
        };
        let mut th = c.clone();
        let mut next = found.iter();
        for step in &leaf.steps {
            match step {
                Step::Spec => th = spec(next.next().ok_or("akin: no term")?, &th)?,
                Step::Left => th = conjunct1(&th)?,
                Step::Right => th = conjunct2(&th)?,
                Step::Prem => {
                    let (p, _) = dest_binary("==>", th.concl()).ok_or("akin: expected an implication")?;
                    match self.akin_premise(g, run, &p, depth)? {
                        Ok(proved) => th = mp(&th, &proved)?,
                        Err(part) => return Ok(Err(part)),
                    }
                }
            }
        }
        let th = Thm::eq_mp(&fold.conv(th.concl())?, &th)?;
        let eq = self.akin_eq(g, run, th.concl(), goal)?;
        Ok(Ok(Thm::eq_mp(&sym(ge)?, &Thm::eq_mp(&eq, &th)?)?))
    }

    fn akin_premise(&self, g: &Goal, run: &Akin, p: &Term, depth: usize) -> Res<Result<Thm, Term>> {
        if let Some((a, b)) = dest_binary("/\\", p) {
            let left = match self.akin_premise(g, run, &a, depth)? {
                Ok(x) => x,
                Err(part) => return Ok(Err(part)),
            };
            return Ok(match self.akin_premise(g, run, &b, depth)? {
                Ok(right) => Ok(conj(&left, &right)?),
                Err(part) => Err(part),
            });
        }
        let proof = if p.dest_eq().is_some_and(|(a, b)| crate::arith::dest_numeral(a).is_some() || crate::arith::dest_numeral(b).is_some())
            && g.asms.iter().any(|(_, t)| dest_binary("\\/", t).is_some())
        {
            "assumption | arith | decide | { focus [h]; relevant; auto }"
        } else {
            "assumption | arith | decide"
        };
        self.akin_try(g, run, p, proof, depth)
    }

    fn akin_eq(&self, g: &Goal, run: &Akin, x: &Term, y: &Term) -> Res<Thm> {
        if x == y {
            return Thm::refl(x);
        }
        let (hx, ax) = strip_app(x);
        let (hy, ay) = strip_app(y);
        if hx == hy && ax.len() == ay.len() && !ax.is_empty() {
            let mut eq = Thm::refl(&hx)?;
            let mut whole = true;
            for (a, b) in ax.iter().zip(&ay) {
                match self.akin_eq(g, run, a, b) {
                    Ok(e) => eq = Thm::comb(&eq, &e)?,
                    Err(_) => {
                        whole = false;
                        break;
                    }
                }
            }
            if whole {
                return Ok(eq);
            }
        }
        if !matches!(x.ty(), Type::App(n, args) if &**n == "num" && args.is_empty()) {
            return Err(format!("akin: {} is not {}", crate::syntax::show(x).chars().take(60).collect::<String>(), crate::syntax::show(y).chars().take(60).collect::<String>()));
        }
        self.akin_try(g, run, &Term::eq(x, y)?, "arith | decide", 0)?.map_err(|_| format!("akin: no arithmetic for {} = {}", crate::syntax::show(x).chars().take(70).collect::<String>(), crate::syntax::show(y).chars().take(70).collect::<String>()))
    }

    fn akin_try(&self, g: &Goal, run: &Akin, p: &Term, text: &str, depth: usize) -> Res<Result<Thm, Term>> {
        let key = (g.asms.iter().skip(run.base).map(|x| x.1.clone()).collect::<Vec<Term>>(), depth, p.clone());
        if let Some(known) = run.memo.borrow().get(&key) {
            return Ok(known.clone().ok_or_else(|| p.clone()));
        }
        if run.left.get() == 0 {
            return Err("akin: too many side goals to try".into());
        }
        run.left.set(run.left.get() - 1);
        let mut got = self.script(g, p, text).ok();
        if got.is_none() && depth > 0 {
            let sub = Goal { asms: g.asms.clone(), concl: p.clone() };
            got = self.akin_with(&sub, run, 0, depth - 1).ok();
        }
        run.memo.borrow_mut().insert(key, got.clone());
        Ok(got.ok_or_else(|| p.clone()))
    }

    pub(super) fn cross(&self, g: &Goal, defs: &[String], k: Next) -> Res<Thm> {
        let mut at = vec![];
        for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
            indices(t, &mut at);
        }
        let mut thms = vec![];
        for d in defs {
            thms.push(self.lookup(g, d)?);
        }
        let heads: std::collections::HashSet<_> = defs.iter().map(|d| d.trim_end_matches("_def")).collect();
        let unfold = Simp::new(&thms)?;
        let mut parts = vec![];
        let mut facts: Vec<Thm> = vec![];
        for (_, t) in &g.asms {
            let th = Thm::assume(t)?;
            split(&th, &mut parts)?;
            if heads.is_empty() || !mentions(t, &heads) {
                continue;
            }
            if let Ok(eq) = unfold.conv(t) {
                if rhs(&eq)? != *t {
                    let u = Thm::eq_mp(&eq, &th)?;
                    let mut more = vec![];
                    split(&u, &mut more)?;
                    for m in more {
                        if !g.asms.iter().any(|(_, a)| a == m.concl()) {
                            facts.push(m.clone());
                        }
                        parts.push(m);
                    }
                }
            }
        }
        for p in &parts {
            indices(p.concl(), &mut at);
        }
        let base = facts.len();
        for p in &parts {
            let Some(f) = dest_unary("!", p.concl()) else { continue };
            let mut seen = vec![];
            for (_, x) in &at {
                if seen.contains(x) || !f.ty().dest_fun().is_some_and(|d| d.0 == x.ty()) {
                    continue;
                }
                seen.push(x.clone());
                let th = beta_rule(&spec(x, p)?)?;
                let mut got = vec![];
                indices(th.concl(), &mut got);
                if !got.iter().any(|y| at.contains(y) && y.1 == *x) {
                    continue;
                }
                if !facts.iter().any(|f| f.concl() == th.concl()) && !g.asms.iter().any(|(_, a)| a == th.concl()) {
                    facts.push(th);
                }
            }
        }
        if facts.len() == base || facts.len() - base > 64 {
            return Err(format!("cross: {} instances", facts.len()));
        }
        let Some(num) = at.first().map(|x| x.1.ty().clone()) else { return k(g) };
        self.add_all(g, &facts, &mut |sub| self.congr(sub, &num, k))
    }

    fn congr(&self, g: &Goal, num: &Type, k: Next) -> Res<Thm> {
        let mut apps = vec![];
        for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
            applied(t, &mut apps);
        }
        let mut eqs: Vec<Thm> = vec![];
        let mut tried = vec![];
        for (i, x) in apps.iter().enumerate() {
            let (hx, ax) = strip_app(x);
            for y in &apps[i + 1..] {
                let (hy, ay) = strip_app(y);
                if hx != hy || ax.len() != ay.len() {
                    continue;
                }
                for (p, q) in ax.iter().zip(&ay) {
                    if p == q || p.ty() != num || tried.len() >= 40 || !local(p) && !local(q) {
                        continue;
                    }
                    let eq = Term::eq(p, q)?;
                    if tried.contains(&eq) || g.asms.iter().any(|(_, a)| *a == eq) {
                        continue;
                    }
                    tried.push(eq.clone());
                    if let Ok(th) = self.script(g, &eq, "close") {
                        eqs.push(th);
                    }
                }
            }
        }
        self.add_all(g, &eqs, k)
    }
}

fn applied(t: &Term, out: &mut Vec<Term>) {
    let (h, a) = strip_app(t);
    if let Kind::Const(n) = h.kind() {
        if n.to_string().starts_with("spec_") && !a.is_empty() && closed(t, 0) && !out.contains(t) {
            out.push(t.clone());
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            applied(f, out);
            applied(x, out);
        }
        Kind::Abs(_, b) => applied(b, out),
        _ => {}
    }
}

fn local(t: &Term) -> bool {
    match t.kind() {
        Kind::Var(v) => v.to_string().starts_with("v_"),
        Kind::App(f, x) => local(f) || local(x),
        Kind::Abs(_, b) => local(b),
        _ => false,
    }
}

fn has_sq_of(t: &Term) -> bool {
    match t.kind() {
        Kind::Const(n) => n.as_ref() == "sq_of",
        Kind::App(f, x) => has_sq_of(f) || has_sq_of(x),
        Kind::Abs(_, b) => has_sq_of(b),
        _ => false,
    }
}

fn mentions(t: &Term, heads: &std::collections::HashSet<&str>) -> bool {
    match t.kind() {
        Kind::Const(c) => heads.contains(c.as_ref()),
        Kind::App(f, x) => mentions(f, heads) || mentions(x, heads),
        Kind::Abs(_, b) => mentions(b, heads),
        _ => false,
    }
}

fn split(th: &Thm, out: &mut Vec<Thm>) -> Res<()> {
    if dest_binary("/\\", th.concl()).is_some() {
        split(&conjunct1(th)?, out)?;
        return split(&conjunct2(th)?, out);
    }
    out.push(th.clone());
    Ok(())
}

fn closed(t: &Term, depth: u32) -> bool {
    match t.kind() {
        Kind::Bound(i) => *i < depth,
        Kind::App(f, a) => closed(f, depth) && closed(a, depth),
        Kind::Abs(_, b) => closed(b, depth + 1),
        _ => true,
    }
}

fn indices(t: &Term, out: &mut Vec<(Term, Term)>) {
    let (h, a) = strip_app(t);
    if is_const(&h, "sq_at") && a.len() == 2 && closed(&a[1], 0) && closed(&a[0], 0) {
        let p = (a[0].clone(), a[1].clone());
        if !out.contains(&p) {
            out.push(p);
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            indices(f, out);
            indices(x, out);
        }
        Kind::Abs(_, b) => indices(b, out),
        _ => {}
    }
}
fn head_is_tri(t: &Term) -> bool {
    super::sep::tri_args(t).is_some()
}

fn reg_terms(t: &Term, r: &Term, out: &mut Vec<Term>) {
    let (h, _) = strip_app(t);
    let reg = matches!(t.kind(), Kind::App(f, _) if *f == *r) || is_const(&h, "pseq");
    if reg {
        if !out.contains(t) {
            out.push(t.clone());
        }
        return;
    }
    match t.kind() {
        Kind::App(f, x) => {
            reg_terms(f, r, out);
            reg_terms(x, r, out);
        }
        Kind::Abs(_, b) => reg_terms(b, r, out),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mark_proofs_require_the_same_typed_fact_and_assumptions() -> Res<()> {
        let x = Term::var("x", Type::bool())?;
        let y = Term::var("x", Type::fun(Type::bool(), Type::bool()))?;
        let p = Term::eq(&x, &x)?;
        let q = Term::eq(&y, &y)?;
        let before: Assumptions = vec![("h".into(), p.clone())].into();
        let after: Assumptions = vec![("h".into(), q.clone())].into();
        let wrong = (q.clone(), before.clone());
        let prior = (p.clone(), before.clone());
        let proof = Thm::assume(&p)?;
        let mut marks = Marks::default();
        marks.add(wrong.clone(), &proof);
        marks.add(prior.clone(), &proof);
        assert!(marks.0.get(&prior).is_some_and(|th| th.concl() == &p));
        assert!(!marks.0.contains_key(&wrong));
        assert!(!marks.0.contains_key(&(p, after)));
        Ok(())
    }
}


fn conj_terms(t: &Term, out: &mut Vec<Term>) {
    match dest_binary("/\\", t) {
        Some((a, b)) => {
            conj_terms(&a, out);
            conj_terms(&b, out);
        }
        None => out.push(t.clone()),
    }
}

fn bind(p: &Term, t: &Term, vars: &[Term], found: &mut [Option<Term>], sums: bool) {
    if let Some(i) = vars.iter().position(|v| v == p) {
        if found[i].is_none() && p.ty() == t.ty() {
            found[i] = Some(t.clone());
        }
        return;
    }
    let (hp, ap) = strip_app(p);
    let (ht, at) = strip_app(t);
    if !sums && matches!(hp.kind(), Kind::Const(c) if matches!(c.to_string().as_str(), "+" | "*" | "-" | "DIFF")) {
        return;
    }
    if hp == ht && ap.len() == at.len() {
        for (a, b) in ap.iter().zip(&at) {
            bind(a, b, vars, found, sums);
        }
    }
}

fn rough(p: &Term, t: &Term, vars: &[Term], found: &[Option<Term>]) -> bool {
    shaped(p, t, vars, found, false)
}

fn shaped(p: &Term, t: &Term, vars: &[Term], found: &[Option<Term>], exact: bool) -> bool {
    let num = |x: &Term| !exact && matches!(x.ty(), Type::App(n, args) if &**n == "num" && args.is_empty());
    if let Some(i) = vars.iter().position(|v| v == p) {
        return found[i].as_ref().is_some_and(|b| b == t || num(t));
    }
    if p == t {
        return true;
    }
    let (hp, ap) = strip_app(p);
    let (ht, at) = strip_app(t);
    if hp == ht && ap.len() == at.len() && !ap.is_empty() {
        return ap.iter().zip(&at).all(|(a, b)| shaped(a, b, vars, found, exact));
    }
    num(p)
}

struct Akin {
    fold: Simp,
    extra: Vec<Thm>,
    memo: std::cell::RefCell<std::collections::HashMap<(Vec<Term>, usize, Term), Option<Thm>>>,
    left: std::cell::Cell<usize>,
    base: usize,
    exact_premises: bool,
    deferred: std::cell::Cell<bool>,
}

#[derive(Clone, Copy)]
enum Step {
    Spec,
    Prem,
    Left,
    Right,
}

#[derive(Clone, Default)]
struct Leaf {
    steps: Vec<Step>,
    vars: Vec<Term>,
    prems: Vec<Term>,
    body: Option<Term>,
}

fn akin_open(th: Thm, mut at: Leaf, out: &mut Vec<Leaf>) -> Res<()> {
    if at.steps.len() > 16 || out.len() > 64 {
        return Ok(());
    }
    if let Some(f) = dest_unary("!", th.concl()) {
        let (a, _) = f.ty().dest_fun().ok_or("akin: expected a predicate")?;
        let v = Term::var(&format!("akin_{}", at.vars.len()), a.clone())?;
        at.steps.push(Step::Spec);
        at.vars.push(v.clone());
        return akin_open(spec(&v, &th)?, at, out);
    }
    if let Some((p, _)) = dest_binary("==>", th.concl()) {
        at.steps.push(Step::Prem);
        conj_terms(&p, &mut at.prems);
        return akin_open(mp(&th, &Thm::assume(&p)?)?, at, out);
    }
    if dest_binary("/\\", th.concl()).is_some() {
        let mut left = at.clone();
        left.steps.push(Step::Left);
        akin_open(conjunct1(&th)?, left, out)?;
        at.steps.push(Step::Right);
        return akin_open(conjunct2(&th)?, at, out);
    }
    at.body = Some(th.concl().clone());
    out.push(at);
    Ok(())
}

fn stops_search(e: &str) -> bool {
    e.contains("out of time")
}
