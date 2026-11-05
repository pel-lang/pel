use crate::check::Sequent;
use crate::core::*;
use crate::expand::expand;
use crate::logic::*;
use crate::Res;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone)]
struct State {
    vars: Vec<Option<Term>>,
    arrs: BTreeMap<u32, u32>,
    roots: BTreeMap<u32, BTreeSet<u32>>,
    next: u32,
    arr_tys: Vec<Ty>,
    hyps: Vec<Formula>,
}

#[derive(Default)]
struct Env {
    vars: BTreeMap<u32, Term>,
    arrs: BTreeMap<u32, u32>,
}

impl Subst for Env {
    fn var(&self, v: u32) -> Res<Term> {
        self.vars.get(&v).cloned().ok_or_else(|| format!("slot {v} is not available in this formula"))
    }
    fn arr(&self, a: u32) -> Res<u32> {
        self.arrs.get(&a).copied().ok_or_else(|| format!("array slot {a} is not available in this formula"))
    }
}

impl Subst for State {
    fn var(&self, v: u32) -> Res<Term> {
        match self.vars.get(v as usize) {
            Some(Some(t)) => Ok(t.clone()),
            _ => Err(format!("slot {v} is used before it is set")),
        }
    }
    fn arr(&self, a: u32) -> Res<u32> {
        self.arrs.get(&a).copied().ok_or_else(|| format!("slice in slot {a} is unset or its borrow has ended"))
    }
}

impl State {
    fn fresh(&mut self, ty: Ty) -> Term {
        let t = Term::Var(self.next);
        self.next += 1;
        if let Some((lo, hi)) = ty.range() {
            self.hyps.push(le(lit(lo), t.clone()));
            self.hyps.push(le(t.clone(), lit(hi)));
        }
        t
    }

    fn fresh_arr(&mut self, ty: Ty) -> u32 {
        self.arr_tys.push(ty);
        self.arr_tys.len() as u32 - 1
    }

    fn drop_view(&mut self, slot: u32) {
        self.arrs.remove(&slot);
        self.roots.remove(&slot);
    }

    fn set_view(&mut self, slot: u32, arr: u32, roots: BTreeSet<u32>) {
        self.arrs.insert(slot, arr);
        self.roots.insert(slot, roots);
    }

    fn roots(&self, slot: u32) -> Res<BTreeSet<u32>> {
        self.roots.get(&slot).cloned().ok_or_else(|| format!("slice in slot {slot} has no root"))
    }

    fn replace_arr(&mut self, slot: u32) -> Res<(u32, u32)> {
        let old = self.arr(slot)?;
        let new = self.fresh_arr(self.arr_tys[old as usize]);
        let dead = |(s, r): (&u32, &BTreeSet<u32>)| (*s != slot && r.contains(&slot)).then_some(*s);
        for s in self.roots.iter().filter_map(dead).collect::<Vec<_>>() {
            self.drop_view(s);
        }
        self.hyps.push(eq(Term::Len(new), Term::Len(old)));
        self.arrs.insert(slot, new);
        Ok((old, new))
    }
}

struct Exec<'a> {
    module: &'a Module,
    index: usize,
    func: &'a Func,
    entry: Env,
    line: u32,
    out: Vec<Sequent>,
}

pub fn obligations(module: &Module) -> Res<(Vec<SpecFn>, Vec<Sequent>)> {
    let module = &expand(module)?;
    let mut out = vec![];
    for i in 0..module.specs.len() {
        spec(module, i, &mut out).map_err(|e| format!("spec fn {}: {e}", module.specs[i].name))?;
    }
    for (index, func) in module.funcs.iter().enumerate() {
        let seqs = function(module, index, func).map_err(|e| format!("fn {}: {e}", func.name))?;
        out.extend(seqs);
    }
    for seq in &out {
        let scope = Scope { vars: seq.vars, arrs: &seq.arrs, specs: &module.specs, unfold: seq.unfold };
        for f in seq.hyps.iter().chain([&seq.goal]) {
            scope.formula(f, 0).map_err(|e| format!("{}: {e}", seq.name))?;
        }
    }
    Ok((module.specs.clone(), out))
}

fn calls(t: &Term, out: &mut Vec<(u32, Vec<Arg>)>) {
    match t {
        Term::Lit(_) | Term::Var(_) | Term::Bound(_) | Term::Len(_) => {}
        Term::Add(a, b) | Term::Mul(a, b) => {
            calls(a, out);
            calls(b, out);
        }
        Term::Div(a, _) | Term::Mod(a, _) | Term::Sel(_, a) => calls(a, out),
        Term::App(f, args) => {
            for a in args {
                if let Arg::Int(t) = a {
                    calls(t, out);
                }
            }
            out.push((*f, args.clone()));
        }
    }
}

fn formula_calls(f: &Formula, bound: bool, me: u32, out: &mut Vec<(u32, Vec<Arg>)>) -> Res<()> {
    match f {
        Formula::True | Formula::False => Ok(()),
        Formula::Le(a, b) | Formula::Eq(a, b) => {
            let mark = out.len();
            calls(a, out);
            calls(b, out);
            if bound && out[mark..].iter().any(|c| c.0 == me) {
                return Err("recursive call under a quantifier".into());
            }
            Ok(())
        }
        Formula::Not(a) => formula_calls(a, bound, me, out),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imp(a, b) => {
            formula_calls(a, bound, me, out)?;
            formula_calls(b, bound, me, out)
        }
        Formula::All(a) | Formula::Ex(a) => formula_calls(a, true, me, out),
        Formula::Pred(..) => Err("predicate was not expanded".into()),
    }
}

fn spec(module: &Module, index: usize, out: &mut Vec<Sequent>) -> Res<()> {
    let spec = &module.specs[index];
    let mut env = Env::default();
    let mut arrs = vec![];
    let mut view = vec![];
    for (i, k) in spec.params.iter().enumerate() {
        match k {
            Kind::Int => {
                env.vars.insert(i as u32, Term::Var(i as u32));
                view.push((format!("arg{i}"), Term::Var(i as u32)));
            }
            Kind::Arr(ty) => {
                env.arrs.insert(i as u32, arrs.len() as u32);
                arrs.push(*ty);
            }
        }
    }
    let scope = Scope {
        vars: spec.params.len() as u32,
        arrs: &arrs,
        specs: &module.specs[..=index],
        unfold: index,
    };
    let measure = match &spec.measure {
        Some(m) => {
            let m = m.subst(&env, 0)?;
            Scope { specs: &module.specs[..index], ..scope }.term(&m, 0)?;
            Some(m)
        }
        None => None,
    };
    let mut work = vec![(&spec.body, vec![])];
    while let Some((tree, hyps)) = work.pop() {
        let mut found = vec![];
        match tree {
            Tree::Leaf(t) => {
                let t = t.subst(&env, 0)?;
                scope.term(&t, 0)?;
                calls(&t, &mut found);
            }
            Tree::If(c, a, b) => {
                let c = c.subst(&env, 0)?;
                scope.formula(&c, 0)?;
                formula_calls(&c, false, index as u32, &mut found)?;
                let mut yes = hyps.clone();
                yes.push(c.clone());
                let mut no = hyps.clone();
                no.push(not(c));
                work.push((b, no));
                work.push((a, yes));
            }
        }
        for (f, args) in found {
            if f as usize != index {
                continue;
            }
            let old = measure.clone().ok_or("recursion needs a decreases clause")?;
            let mut inner = Env::default();
            for (i, a) in args.into_iter().enumerate() {
                match a {
                    Arg::Int(t) => inner.vars.insert(i as u32, t).map(|_| ()),
                    Arg::Arr(a) => inner.arrs.insert(i as u32, a).map(|_| ()),
                };
            }
            let new = spec.measure.as_ref().ok_or("recursion needs a decreases clause")?.subst(&inner, 0)?;
            out.push(Sequent {
                name: format!("{}: recursion terminates", spec.name),
                line: 0,
                vars: spec.params.len() as u32,
                arrs: arrs.clone(),
                unfold: index,
                hyps: hyps.clone(),
                goal: and(le(lit(0), old.clone()), lt(new, old)),
                view: view.clone(),
            });
        }
    }
    Ok(())
}

fn function(module: &Module, index: usize, func: &Func) -> Res<Vec<Sequent>> {
    let (np, nr) = (func.params as usize, func.results as usize);
    if func.slots.len() >= OLD as usize || np.checked_add(nr).map_or(true, |n| n > func.slots.len()) {
        return Err("bad slot layout".into());
    }
    if func.regions.len() != np + nr {
        return Err("bad region list".into());
    }
    if func.ghost && nr > 0 {
        return Err("a proof fn returns nothing".into());
    }
    let mut st = State {
        vars: vec![None; func.slots.len()],
        arrs: BTreeMap::new(),
        roots: BTreeMap::new(),
        next: 0,
        arr_tys: vec![],
        hyps: vec![],
    };
    for (i, (_, slot)) in func.slots.iter().enumerate() {
        let ty = match slot {
            Slot::Int(ty) | Slot::Slice(ty) | Slot::MutSlice(ty) => *ty,
        };
        if ty == Ty::Tag(0) || (ty == Ty::Int && !func.ghost) {
            return Err("type is not allowed here".into());
        }
        match slot {
            Slot::Int(ty) if i < np => st.vars[i] = Some(st.fresh(*ty)),
            Slot::Int(_) => {}
            Slot::MutSlice(_) if func.ghost => return Err("a proof fn cannot mutate".into()),
            Slot::MutSlice(_) if i >= np => return Err("mutable slices must be parameters".into()),
            Slot::Slice(_) if i >= np => {}
            _ => {
                let a = st.fresh_arr(ty);
                st.set_view(i as u32, a, BTreeSet::from([i as u32]));
                st.arrs.insert(OLD + i as u32, a);
            }
        }
    }
    let mut entry = Env { vars: BTreeMap::new(), arrs: st.arrs.clone() };
    for i in 0..np {
        if let Some(t) = &st.vars[i] {
            entry.vars.insert(i as u32, t.clone());
        }
    }
    for f in &func.requires {
        st.hyps.push(f.subst(&entry, 0)?);
    }
    let mut ex = Exec { module, index, func, entry, line: func.line, out: vec![] };
    contract(module, func, &st, &ex.entry)?;
    if let Some(m) = &func.measure {
        m.subst(&ex.entry, 0)?;
    }
    if let Body::Code(body) = &func.body {
        for st in ex.block(body, vec![st])? {
            if nr > 0 {
                return Err("a path ends without return".into());
            }
            ex.line = func.line;
            ex.finish(&st, vec![])?;
        }
    }
    Ok(ex.out)
}

pub fn refinement(specs: &[SpecFn], old: &Func, new: &Func) -> Res<Vec<Sequent>> {
    let mut st = State {
        vars: vec![],
        arrs: BTreeMap::new(),
        roots: BTreeMap::new(),
        next: 0,
        arr_tys: vec![],
        hyps: vec![],
    };
    let mut env = Env::default();
    let mut view = vec![];
    for i in 0..old.params {
        let (name, slot) = &old.slots[i as usize];
        match slot {
            Slot::Int(ty) => {
                let t = st.fresh(*ty);
                view.push((name.clone(), t.clone()));
                env.vars.insert(i, t);
            }
            Slot::Slice(ty) | Slot::MutSlice(ty) => {
                let a = st.fresh_arr(*ty);
                view.push((format!("{name}.len()"), Term::Len(a)));
                env.arrs.insert(i, a);
                env.arrs.insert(OLD + i, a);
            }
        }
    }
    let mut out = vec![];
    let mut push = |st: &State, view: &[(String, Term)], goal: Formula, what: String| -> Res<()> {
        let scope = Scope { vars: st.next, arrs: &st.arr_tys, specs, unfold: specs.len() };
        for f in st.hyps.iter().chain([&goal]) {
            scope.formula(f, 0)?;
        }
        out.push(Sequent {
            name: format!("{}: {what}", old.name),
            line: new.line,
            vars: st.next,
            arrs: st.arr_tys.clone(),
            unfold: specs.len(),
            hyps: st.hyps.clone(),
            goal,
            view: view.to_vec(),
        });
        Ok(())
    };
    for f in &old.requires {
        st.hyps.push(f.subst(&env, 0)?);
    }
    for (k, f) in new.requires.iter().enumerate() {
        let what = format!("new requires {} follows from the old contract", k + 1);
        push(&st, &view, f.subst(&env, 0)?, what)?;
    }
    for f in &new.requires {
        st.hyps.push(f.subst(&env, 0)?);
    }
    for i in 0..old.params + old.results {
        let (name, slot) = &old.slots[i as usize];
        match slot {
            Slot::MutSlice(ty) if i < old.params => {
                let a = st.fresh_arr(*ty);
                st.hyps.push(eq(Term::Len(a), Term::Len(env.arr(i)?)));
                env.arrs.insert(i, a);
            }
            _ if i < old.params => {}
            Slot::Int(ty) => {
                let t = st.fresh(*ty);
                view.push((name.clone(), t.clone()));
                env.vars.insert(i, t);
            }
            Slot::Slice(ty) | Slot::MutSlice(ty) => {
                let a = st.fresh_arr(*ty);
                view.push((format!("{name}.len()"), Term::Len(a)));
                env.arrs.insert(i, a);
            }
        }
    }
    for f in &new.ensures {
        st.hyps.push(f.subst(&env, 0)?);
    }
    for (k, f) in old.ensures.iter().enumerate() {
        let what = format!("old ensures {} follows from the new contract", k + 1);
        push(&st, &view, f.subst(&env, 0)?, what)?;
    }
    Ok(out)
}

fn contract(module: &Module, func: &Func, st: &State, entry: &Env) -> Res<()> {
    let mut env = Env { vars: entry.vars.clone(), arrs: entry.arrs.clone() };
    let mut arrs = st.arr_tys.clone();
    for i in func.params..func.params + func.results {
        match func.slots[i as usize].1 {
            Slot::Int(_) => env.vars.insert(i, Term::Var(st.next + i - func.params)).map(|_| ()),
            Slot::Slice(ty) | Slot::MutSlice(ty) => {
                arrs.push(ty);
                env.arrs.insert(i, arrs.len() as u32 - 1).map(|_| ())
            }
        };
    }
    let scope = |vars| Scope { vars, arrs: &arrs, specs: &module.specs, unfold: 0 };
    for f in &func.requires {
        scope(st.next).formula(&f.subst(entry, 0)?, 0)?;
    }
    if let Some(m) = &func.measure {
        scope(st.next).term(&m.subst(entry, 0)?, 0)?;
    }
    for f in &func.ensures {
        scope(st.next + func.results).formula(&f.subst(&env, 0)?, 0)?;
    }
    Ok(())
}

fn targets(body: &[Stmt], module: &Module, out: &mut BTreeSet<u32>) -> Res<()> {
    for s in body {
        match &s.kind {
            StmtKind::Set(v, _) | StmtKind::SetView(v, _) | StmtKind::Store(v, _, _) => {
                out.insert(*v);
            }
            StmtKind::If(_, a, b) | StmtKind::GhostIf(_, a, b) => {
                targets(a, module, out)?;
                targets(b, module, out)?;
            }
            StmtKind::While(_, _, _, b) => targets(b, module, out)?,
            StmtKind::Call(res, f, args) => {
                out.extend(res);
                let callee = module.funcs.get(*f as usize).ok_or("unknown function")?;
                for (a, (_, slot)) in args.iter().zip(&callee.slots) {
                    if let (CallArg::Arr(a), Slot::MutSlice(_)) = (a, slot) {
                        out.insert(*a);
                    }
                }
            }
            StmtKind::Return(_) | StmtKind::Assert(_) | StmtKind::Lemma(..) => {}
        }
    }
    Ok(())
}

impl<'a> Exec<'a> {
    fn prove(&mut self, st: &State, goal: Formula, what: &str) {
        let mut view = vec![];
        for (i, (name, _)) in self.func.slots.iter().enumerate() {
            if let Some(t) = &st.vars[i] {
                view.push((name.clone(), t.clone()));
            }
            if let Some(a) = st.arrs.get(&(i as u32)) {
                view.push((format!("{name}.len()"), Term::Len(*a)));
            }
        }
        self.out.push(Sequent {
            name: format!("{}: {what}", self.func.name),
            line: self.line,
            vars: st.next,
            arrs: st.arr_tys.clone(),
            unfold: self.module.specs.len(),
            hyps: st.hyps.clone(),
            goal,
            view,
        });
    }

    fn fits(&mut self, st: &State, t: &Term, from: Ty, to: Ty, what: &str) {
        let Some((lo, hi)) = to.range() else { return };
        if let Term::Lit(n) = t {
            if lo <= *n && *n <= hi {
                return;
            }
        }
        if let Some((a, b)) = from.range() {
            if lo <= a && b <= hi {
                return;
            }
        }
        self.prove(st, and(le(lit(lo), t.clone()), le(t.clone(), lit(hi))), what);
    }

    fn int_slot(&self, v: u32) -> Res<Ty> {
        match self.func.slots.get(v as usize) {
            Some((_, Slot::Int(ty))) => Ok(*ty),
            _ => Err(format!("slot {v} is not a scalar")),
        }
    }

    fn target(&self, v: u32) -> Res<Ty> {
        if v < self.func.params {
            return Err("parameters cannot be reassigned".into());
        }
        self.int_slot(v)
    }

    fn view_target(&self, v: u32) -> Res<Ty> {
        match self.func.slots.get(v as usize) {
            Some((_, Slot::Slice(ty))) if v >= self.func.params => Ok(*ty),
            _ => Err(format!("slot {v} cannot hold a borrowed slice")),
        }
    }

    fn expr(&mut self, st: &State, e: &Expr) -> Res<(Term, Ty)> {
        Ok(match e {
            Expr::Lit(n) => (lit(*n), Ty::Int),
            Expr::Var(v) => (st.var(*v)?, self.int_slot(*v)?),
            Expr::Len(a) => (Term::Len(self.live(st, *a)?), Ty::Usize),
            Expr::Get(a, i) => {
                let arr = self.live(st, *a)?;
                let (i, _) = self.expr(st, i)?;
                self.bounds(st, arr, &i);
                (Term::Sel(arr, Box::new(i)), st.arr_tys[arr as usize])
            }
            Expr::Cast(ty, e) => {
                let (t, from) = self.expr(st, e)?;
                self.machine(*ty)?;
                self.fits(st, &t, from, *ty, "cast keeps the value");
                (t, *ty)
            }
            Expr::Bin(ty, op, a, b) => {
                self.machine(*ty)?;
                let (a, ta) = self.expr(st, a)?;
                let (b, tb) = self.expr(st, b)?;
                self.fits(st, &a, ta, *ty, "operand is in range");
                self.fits(st, &b, tb, *ty, "operand is in range");
                let t = match op {
                    Op::Add => add(a, b),
                    Op::Sub => sub(a, b),
                    Op::Mul => mul(a, b),
                    Op::Div | Op::Mod => {
                        let Term::Lit(k) = b else { return Err("divisor must be a literal".into()) };
                        if k <= 0 {
                            return Err("divisor must be positive".into());
                        }
                        if ty.range().map_or(true, |r| r.0 < 0) {
                            self.prove(st, le(lit(0), a.clone()), "dividend is not negative");
                        }
                        if *op == Op::Div {
                            return Ok((Term::Div(Box::new(a), k), *ty));
                        }
                        return Ok((Term::Mod(Box::new(a), k), *ty));
                    }
                };
                self.fits(st, &t, Ty::Int, *ty, "arithmetic does not overflow");
                (t, *ty)
            }
        })
    }

    fn machine(&self, ty: Ty) -> Res<()> {
        match ty {
            Ty::Int | Ty::Tag(0) => Err("machine type expected".into()),
            _ => Ok(()),
        }
    }

    fn live(&self, st: &State, a: u32) -> Res<u32> {
        if a >= OLD {
            return Err("old values exist only in specifications".into());
        }
        st.arr(a)
    }

    fn bounds(&mut self, st: &State, arr: u32, i: &Term) {
        let goal = and(le(lit(0), i.clone()), lt(i.clone(), Term::Len(arr)));
        self.prove(st, goal, "index is in bounds");
    }

    fn cond(&mut self, st: &State, c: &Cond) -> Res<Formula> {
        Ok(match c {
            Cond::Const(true) => Formula::True,
            Cond::Const(false) => Formula::False,
            Cond::Cmp(ty, rel, a, b) => {
                self.machine(*ty)?;
                let (a, ta) = self.expr(st, a)?;
                let (b, tb) = self.expr(st, b)?;
                self.fits(st, &a, ta, *ty, "operand is in range");
                self.fits(st, &b, tb, *ty, "operand is in range");
                match rel {
                    Rel::Eq => eq(a, b),
                    Rel::Ne => not(eq(a, b)),
                    Rel::Lt => lt(a, b),
                    Rel::Le => le(a, b),
                }
            }
            Cond::Not(a) => not(self.cond(st, a)?),
            Cond::And(a, b) => {
                let a = self.cond(st, a)?;
                let mut inner = st.clone();
                inner.hyps.push(a.clone());
                and(a, self.cond(&inner, b)?)
            }
            Cond::Or(a, b) => {
                let a = self.cond(st, a)?;
                let mut inner = st.clone();
                inner.hyps.push(not(a.clone()));
                or(a, self.cond(&inner, b)?)
            }
        })
    }

    fn block(&mut self, body: &[Stmt], states: Vec<State>) -> Res<Vec<State>> {
        let mut states = states;
        for s in body {
            let mut next = vec![];
            for st in states {
                next.extend(self.step(s, st)?);
                if next.len() > 4096 {
                    return Err("too many paths".into());
                }
            }
            states = next;
        }
        Ok(states)
    }

    fn step(&mut self, s: &Stmt, mut st: State) -> Res<Vec<State>> {
        self.line = s.line;
        let ghost_ok = matches!(s.kind, StmtKind::Assert(_) | StmtKind::Lemma(..) | StmtKind::GhostIf(..));
        if self.func.ghost && !ghost_ok {
            return Err("statement is not allowed in a proof fn".into());
        }
        match &s.kind {
            StmtKind::Set(v, e) => {
                let ty = self.target(*v)?;
                let (t, from) = self.expr(&st, e)?;
                self.fits(&st, &t, from, ty, "assigned value is in range");
                st.vars[*v as usize] = Some(t);
                Ok(vec![st])
            }
            StmtKind::SetView(v, view) => {
                let ty = self.view_target(*v)?;
                let (arr, roots) = match view {
                    View::Of(a) => (self.live(&st, *a)?, st.roots(*a)?),
                    View::Empty => {
                        let new = st.fresh_arr(ty);
                        st.hyps.push(eq(Term::Len(new), lit(0)));
                        (new, BTreeSet::new())
                    }
                    View::Part(a, lo, hi) => {
                        let (lo, _) = self.expr(&st, lo)?;
                        let (hi, _) = self.expr(&st, hi)?;
                        let old = self.live(&st, *a)?;
                        let ordered = and(le(lit(0), lo.clone()), le(lo.clone(), hi.clone()));
                        let goal = and(ordered, le(hi.clone(), Term::Len(old)));
                        self.prove(&st, goal, "slice range is in bounds");
                        let new = st.fresh_arr(st.arr_tys[old as usize]);
                        let sel = |a, i| Term::Sel(a, Box::new(i));
                        let j = Term::Bound(0);
                        st.hyps.push(eq(Term::Len(new), sub(hi, lo.clone())));
                        let same = eq(sel(new, j.clone()), sel(old, add(lo, j)));
                        st.hyps.push(Formula::All(Box::new(same)));
                        (new, st.roots(*a)?)
                    }
                };
                if st.arr_tys[arr as usize] != ty {
                    return Err("slice element type does not match".into());
                }
                st.set_view(*v, arr, roots);
                Ok(vec![st])
            }
            StmtKind::Store(a, i, e) => {
                let Some((_, Slot::MutSlice(ty))) = self.func.slots.get(*a as usize) else {
                    return Err("slice is not mutable".into());
                };
                let (i, _) = self.expr(&st, i)?;
                let (v, from) = self.expr(&st, e)?;
                let arr = self.live(&st, *a)?;
                self.bounds(&st, arr, &i);
                self.fits(&st, &v, from, *ty, "stored value is in range");
                let (old, new) = st.replace_arr(*a)?;
                let sel = |a, i| Term::Sel(a, Box::new(i));
                let j = Term::Bound(0);
                st.hyps.push(eq(sel(new, i.clone()), v));
                st.hyps.push(Formula::All(Box::new(or(
                    eq(j.clone(), i),
                    eq(sel(new, j.clone()), sel(old, j)),
                ))));
                Ok(vec![st])
            }
            StmtKind::If(c, a, b) => {
                let c = self.cond(&st, c)?;
                self.branch(c, a, b, st)
            }
            StmtKind::GhostIf(c, a, b) => {
                if !self.func.ghost {
                    return Err("ghost if outside a proof fn".into());
                }
                let c = c.subst(&st, 0)?;
                self.branch(c, a, b, st)
            }
            StmtKind::While(c, invs, measure, body) => {
                for (k, inv) in invs.iter().enumerate() {
                    let goal = inv.subst(&st, 0)?;
                    self.prove(&st, goal, &format!("invariant {} holds at entry", k + 1));
                }
                let mut changed = BTreeSet::new();
                targets(body, self.module, &mut changed)?;
                for v in changed {
                    if let Some((_, Slot::Slice(_))) = self.func.slots.get(v as usize) {
                        self.view_target(v)?;
                        st.drop_view(v);
                    } else if st.arrs.contains_key(&v) {
                        st.replace_arr(v)?;
                    } else {
                        let ty = self.target(v)?;
                        if st.vars[v as usize].is_some() {
                            st.vars[v as usize] = Some(st.fresh(ty));
                        }
                    }
                }
                for inv in invs {
                    let f = inv.subst(&st, 0)?;
                    st.hyps.push(f);
                }
                let c = self.cond(&st, c)?;
                let before = measure.subst(&st, 0)?;
                let mut inside = st.clone();
                inside.hyps.push(c.clone());
                self.prove(&inside, le(lit(0), before.clone()), "loop measure is not negative");
                for end in self.block(body, vec![inside])? {
                    self.line = s.line;
                    for (k, inv) in invs.iter().enumerate() {
                        let goal = inv.subst(&end, 0)?;
                        self.prove(&end, goal, &format!("invariant {} is kept", k + 1));
                    }
                    let after = measure.subst(&end, 0)?;
                    self.prove(&end, lt(after, before.clone()), "loop measure decreases");
                }
                self.line = s.line;
                st.hyps.push(not(c));
                Ok(vec![st])
            }
            StmtKind::Call(res, f, args) => {
                let callee = self.callee(*f, false)?;
                if callee.params as usize != args.len() || callee.results as usize != res.len() {
                    return Err(format!("wrong arity in call to {}", callee.name));
                }
                let mut env = Env::default();
                let mut used: Vec<(u32, BTreeSet<u32>, bool)> = vec![];
                for (i, (arg, (_, slot))) in args.iter().zip(&callee.slots).enumerate() {
                    match (arg, slot) {
                        (CallArg::Val(e), Slot::Int(ty)) => {
                            let (t, from) = self.expr(&st, e)?;
                            self.fits(&st, &t, from, *ty, "argument is in range");
                            env.vars.insert(i as u32, t);
                        }
                        (CallArg::Arr(a), Slot::Slice(ty) | Slot::MutSlice(ty)) => {
                            let arr = self.live(&st, *a)?;
                            if st.arr_tys[arr as usize] != *ty {
                                return Err("slice element type does not match".into());
                            }
                            let unique = matches!(slot, Slot::MutSlice(_));
                            if unique && !matches!(self.func.slots[*a as usize].1, Slot::MutSlice(_)) {
                                return Err("slice is not mutable".into());
                            }
                            let roots = st.roots(*a)?;
                            if used.iter().any(|(_, r, u)| (*u || unique) && !r.is_disjoint(&roots)) {
                                return Err("mutable slice is aliased".into());
                            }
                            used.push((callee.regions[i], roots, unique));
                            env.arrs.insert(i as u32, arr);
                            env.arrs.insert(OLD + i as u32, arr);
                        }
                        _ => return Err(format!("wrong argument kind for {}", callee.name)),
                    }
                }
                self.enter(&st, *f, callee, &env)?;
                for (i, (arg, (_, slot))) in args.iter().zip(&callee.slots).enumerate() {
                    if let (CallArg::Arr(a), Slot::MutSlice(_)) = (arg, slot) {
                        let (_, new) = st.replace_arr(*a)?;
                        env.arrs.insert(i as u32, new);
                    }
                }
                for (i, v) in res.iter().enumerate() {
                    let slot = callee.params + i as u32;
                    let from = match callee.slots[slot as usize].1 {
                        Slot::Int(ty) => ty,
                        Slot::Slice(ty) => {
                            if self.view_target(*v)? != ty || res[..i].contains(v) {
                                return Err("bad call result slot".into());
                            }
                            let region = callee.regions[slot as usize];
                            let lent = used.iter().filter(|(r, _, u)| *r == region && !u);
                            let roots = lent.flat_map(|(_, r, _)| r.iter().copied()).collect();
                            let arr = st.fresh_arr(ty);
                            env.arrs.insert(slot, arr);
                            st.set_view(*v, arr, roots);
                            continue;
                        }
                        Slot::MutSlice(_) => return Err("results cannot be mutable slices".into()),
                    };
                    if self.target(*v)? != from || res[..i].contains(v) {
                        return Err("bad call result slot".into());
                    }
                    let t = st.fresh(from);
                    env.vars.insert(callee.params + i as u32, t.clone());
                    st.vars[*v as usize] = Some(t);
                }
                for f in &callee.ensures {
                    st.hyps.push(f.subst(&env, 0)?);
                }
                Ok(vec![st])
            }
            StmtKind::Lemma(f, args) => {
                let callee = self.callee(*f, true)?;
                if callee.params as usize != args.len() {
                    return Err(format!("wrong arity in call to {}", callee.name));
                }
                let mut env = Env::default();
                for (i, (arg, (_, slot))) in args.iter().zip(&callee.slots).enumerate() {
                    match (arg, slot) {
                        (Arg::Int(t), Slot::Int(ty)) => {
                            let t = t.subst(&st, 0)?;
                            self.fits(&st, &t, Ty::Int, *ty, "argument is in range");
                            env.vars.insert(i as u32, t);
                        }
                        (Arg::Arr(a), Slot::Slice(ty)) => {
                            let arr = st.arr(*a)?;
                            if st.arr_tys[arr as usize] != *ty {
                                return Err("slice element type does not match".into());
                            }
                            env.arrs.insert(i as u32, arr);
                            env.arrs.insert(OLD + i as u32, arr);
                        }
                        _ => return Err(format!("wrong argument kind for {}", callee.name)),
                    }
                }
                self.enter(&st, *f, callee, &env)?;
                for f in &callee.ensures {
                    st.hyps.push(f.subst(&env, 0)?);
                }
                Ok(vec![st])
            }
            StmtKind::Return(values) => {
                if values.len() != self.func.results as usize {
                    return Err("wrong number of returned values".into());
                }
                let mut out = vec![];
                for (i, value) in values.iter().enumerate() {
                    let slot = self.func.params as usize + i;
                    match (value, self.func.slots[slot].1) {
                        (CallArg::Val(e), Slot::Int(ty)) => {
                            let (t, from) = self.expr(&st, e)?;
                            self.fits(&st, &t, from, ty, "returned value is in range");
                            out.push(Arg::Int(t));
                        }
                        (CallArg::Arr(a), Slot::Slice(ty)) => {
                            let arr = self.live(&st, *a)?;
                            if st.arr_tys[arr as usize] != ty {
                                return Err("slice element type does not match".into());
                            }
                            for root in st.roots(*a)? {
                                let (_, kind) = &self.func.slots[root as usize];
                                let region = self.func.regions[root as usize];
                                if !matches!(kind, Slot::Slice(_)) || region != self.func.regions[slot] {
                                    return Err("returned slice does not live long enough".into());
                                }
                            }
                            out.push(Arg::Arr(arr));
                        }
                        _ => return Err("wrong kind of returned value".into()),
                    }
                }
                self.finish(&st, out)?;
                Ok(vec![])
            }
            StmtKind::Assert(f) => {
                let f = f.subst(&st, 0)?;
                self.prove(&st, f.clone(), "assertion holds");
                st.hyps.push(f);
                Ok(vec![st])
            }
        }
    }

    fn branch(&mut self, c: Formula, a: &[Stmt], b: &[Stmt], st: State) -> Res<Vec<State>> {
        let mut yes = st.clone();
        yes.hyps.push(c.clone());
        let mut no = st;
        no.hyps.push(not(c));
        let mut out = self.block(a, vec![yes])?;
        out.extend(self.block(b, vec![no])?);
        Ok(out)
    }

    fn callee(&self, f: u32, ghost: bool) -> Res<&'a Func> {
        let module: &'a Module = self.module;
        let callee = module.funcs.get(f as usize).ok_or("unknown function")?;
        if f as usize > self.index {
            return Err(format!("{} is declared later", callee.name));
        }
        if callee.ghost != ghost {
            return Err(format!("{} is called in the wrong mode", callee.name));
        }
        Ok(callee)
    }

    fn enter(&mut self, st: &State, f: u32, callee: &Func, env: &Env) -> Res<()> {
        for (k, r) in callee.requires.iter().enumerate() {
            let goal = r.subst(env, 0)?;
            self.prove(st, goal, &format!("requires {} of {} holds", k + 1, callee.name));
        }
        if f as usize == self.index {
            let m = self.func.measure.as_ref().ok_or("recursion needs a decreases clause")?;
            let old = m.subst(&self.entry, 0)?;
            let new = m.subst(env, 0)?;
            self.prove(st, and(le(lit(0), old.clone()), lt(new, old)), "recursion terminates");
        }
        Ok(())
    }

    fn finish(&mut self, st: &State, results: Vec<Arg>) -> Res<()> {
        let mut env = Env { vars: self.entry.vars.clone(), arrs: st.arrs.clone() };
        for (i, t) in results.into_iter().enumerate() {
            let slot = self.func.params + i as u32;
            match t {
                Arg::Int(t) => env.vars.insert(slot, t).map(|_| ()),
                Arg::Arr(a) => env.arrs.insert(slot, a).map(|_| ()),
            };
        }
        for (k, e) in self.func.ensures.iter().enumerate() {
            let goal = e.subst(&env, 0)?;
            self.prove(st, goal, &format!("ensures {} holds", k + 1));
        }
        Ok(())
    }
}
