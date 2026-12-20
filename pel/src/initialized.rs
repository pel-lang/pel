use super::{fold, own::same_index, Expr, ExprKind, Item, Res, Stmt, StmtKind};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Plan {
    arrays: BTreeSet<String>,
    fixed: BTreeSet<String>,
}

impl Plan {
    fn collect(&mut self, body: &[Stmt], mut origins: BTreeMap<String, String>) {
        use StmtKind::*;
        for s in body {
            match &s.kind {
                Array(n, _, wide) => {
                    if *wide {
                        origins.remove(n);
                    } else {
                        origins.insert(n.clone(), n.clone());
                    }
                    self.fixed.remove(n);
                }
                Let(_, name, ty, e) => {
                    self.fixed.remove(name);
                    let root = match &e.kind {
                        ExprKind::Part(source, ..) => origins.get(source).cloned(),
                        _ => None,
                    };
                    if let Some(root) = root {
                        if ty.as_deref().is_some_and(|t| t.starts_with("#view:")) {
                            self.arrays.insert(root.clone());
                        }
                        origins.insert(name.clone(), root);
                    } else {
                        origins.remove(name);
                    }
                }
                Assign(n, _) => {
                    self.fixed.remove(n);
                }
                If(_, left, right) => {
                    self.collect(left, origins.clone());
                    self.collect(right, origins.clone());
                }
                While(_, _, _, block) => self.collect(block, origins.clone()),
                Match(_, arms) => {
                    for (pat, block) in arms {
                        let mut branch = origins.clone();
                        for x in &pat.binds {
                            self.fixed.remove(x);
                            branch.remove(x);
                        }
                        self.collect(block, branch);
                    }
                }
                _ => {}
            }
        }
    }

    fn stable(&self, e: &Expr) -> bool {
        use ExprKind::*;
        match &e.kind {
            Num(_) => true,
            Var(name) => self.fixed.contains(name),
            Bin(_, a, b) => self.stable(a) && self.stable(b),
            Cast(x, _) => self.stable(x),
            _ => false,
        }
    }
}

pub(super) fn collect(items: &[Item]) -> BTreeMap<String, Plan> {
    let mut plans = BTreeMap::new();
    for item in items {
        if let Item::Fn(f) = item {
            if let Some(body) = &f.body {
                let mut plan = Plan::default();
                plan.fixed
                    .extend(f.params.iter().map(|(name, _)| name.clone()));
                plan.collect(body, BTreeMap::new());
                if !plan.arrays.is_empty() {
                    plans.insert(f.name.clone(), plan);
                }
            }
        }
    }
    plans
}

#[derive(Clone)]
struct Writes {
    slots: Vec<bool>,
    dynamic: Vec<Expr>,
}

impl Writes {
    fn intersection(&mut self, other: &Self) {
        for (slot, written) in self.slots.iter_mut().zip(&other.slots) {
            *slot &= written;
        }
        self.dynamic
            .retain(|i| other.dynamic.iter().any(|j| same_index(i, j)));
    }

    fn covers(&self, index: &Expr) -> bool {
        if let Some(i) = position(index) {
            return self.slots.get(i) == Some(&true);
        }
        self.slots.iter().all(|v| *v) || self.dynamic.iter().any(|i| same_index(i, index))
    }
}

fn position(e: &Expr) -> Option<usize> {
    usize::try_from(fold(e)?).ok()
}

fn missing(line: u32, name: &str) -> String {
    format!("line {line}: initialize all bytes read from local storage {name} before use")
}

#[derive(Clone)]
struct State<'a> {
    plan: &'a Plan,
    bindings: BTreeMap<String, usize>,
    writes: Vec<Writes>,
}

impl State<'_> {
    fn storage(&self, name: &str) -> Option<&Writes> {
        self.bindings.get(name).map(|&i| &self.writes[i])
    }

    fn branch(&self, names: &[String]) -> Self {
        let mut path = self.clone();
        for name in names {
            path.bindings.remove(name);
        }
        path
    }

    fn scoped_expr(&self, names: &[String], e: &Expr) -> Res<()> {
        let masks_index = names.iter().any(|n| self.plan.fixed.contains(n));
        if !masks_index && !names.iter().any(|n| self.bindings.contains_key(n)) {
            return self.expr(e);
        }
        let mut scope = self.branch(names);
        if masks_index {
            for writes in &mut scope.writes {
                writes.dynamic.retain(|index| {
                    let mut used = vec![];
                    crate::alias::names(index, &mut used);
                    !used.iter().any(|n| names.contains(n))
                });
            }
        }
        scope.expr(e)
    }

    fn expr(&self, e: &Expr) -> Res<()> {
        use ExprKind::*;
        let read = |x: &Expr| self.expr(x);
        match &e.kind {
            Var(n) | Old(n) => {
                if self.storage(n).is_some_and(|w| !w.slots.iter().all(|x| *x)) {
                    return Err(missing(e.line, n));
                }
            }
            Len(x) if matches!(x.kind, Var(_)) => (),
            Len(x) | Cast(x, _) | Not(x) | Neg(x) => read(x)?,
            Index(x, i) => {
                read(i)?;
                if let Var(n) = &x.kind {
                    if self.storage(n).is_some_and(|w| !w.covers(i)) {
                        return Err(missing(e.line, n));
                    }
                } else {
                    read(x)?;
                }
            }
            Part(n, lo, hi, _) => {
                read(lo)?;
                read(hi)?;
                if let Some(w) = self.storage(n) {
                    let range = position(lo)
                        .zip(position(hi))
                        .and_then(|(a, b)| w.slots.get(a..b));
                    if !range.unwrap_or(&w.slots).iter().all(|v| *v) {
                        return Err(missing(e.line, n));
                    }
                }
            }
            Bin(_, a, b) => {
                read(a)?;
                read(b)?;
            }
            Quant(_, x, a, b, c) => {
                read(a)?;
                read(b)?;
                self.scoped_expr(std::slice::from_ref(x), c)?;
            }
            If(a, b, c) => {
                read(a)?;
                read(b)?;
                read(c)?;
            }
            Make(_, _, args) | Call(_, args) => self.args(args)?,
            Match(x, arms) => {
                read(x)?;
                for (pat, arm) in arms {
                    self.scoped_expr(&pat.binds, arm)?;
                }
            }
            Bool(_) | Num(_) => (),
        }
        Ok(())
    }

    fn args(&self, args: &[Expr]) -> Res<()> {
        args.iter().try_for_each(|x| self.expr(x))
    }

    fn merge<'a>(
        &mut self,
        blocks: impl IntoIterator<Item = (&'a [String], &'a [Stmt])>,
    ) -> Res<bool> {
        let mut routes = vec![];
        for (bindings, block) in blocks {
            let mut path = self.branch(bindings);
            if path.block(block)? {
                routes.push(path.writes);
            }
        }
        let Some(first) = routes.pop() else {
            return Ok(false);
        };
        for (i, writes) in self.writes.iter_mut().enumerate() {
            *writes = first[i].clone();
            for route in &routes {
                writes.intersection(&route[i]);
            }
        }
        Ok(true)
    }

    fn block(&mut self, body: &[Stmt]) -> Res<bool> {
        use StmtKind::*;
        for s in body {
            match &s.kind {
                Array(n, size, wide) => {
                    self.bindings.remove(n);
                    if !*wide && self.plan.arrays.contains(n) {
                        self.bindings.insert(n.clone(), self.writes.len());
                        self.writes.push(Writes {
                            slots: vec![false; *size],
                            dynamic: vec![],
                        });
                    }
                }
                Let(_, n, _, e) => {
                    self.expr(e)?;
                    self.bindings.remove(n);
                }
                Assign(_, e) | Assert(e) => self.expr(e)?,
                Store(n, i, x) => {
                    self.expr(i)?;
                    self.expr(x)?;
                    if let Some(&id) = self.bindings.get(n) {
                        let w = &mut self.writes[id];
                        if let Some(offset) = position(i) {
                            if let Some(slot) = w.slots.get_mut(offset) {
                                *slot = true;
                            }
                        } else if self.plan.stable(i) && !w.covers(i) {
                            w.dynamic.push(i.clone());
                        }
                    }
                }
                If(e, a, b) => {
                    self.expr(e)?;
                    if !self.merge([a, b].map(|block| (&[][..], block.as_slice())))? {
                        return Ok(false);
                    }
                }
                While(e, invariants, measure, block) => {
                    self.expr(e)?;
                    self.args(invariants)?;
                    self.expr(measure)?;
                    self.clone().block(block)?;
                }
                Match(e, arms) => {
                    self.expr(e)?;
                    let paths = arms.iter().map(|(pat, b)| (pat.binds.as_slice(), b.as_slice()));
                    if !self.merge(paths)? {
                        return Ok(false);
                    }
                }
                Return(e) => {
                    self.expr(e)?;
                    return Ok(false);
                }
                Call(_, args) => self.args(args)?,
                Break | ReturnUnit => return Ok(false),
            }
        }
        Ok(true)
    }
}

pub(super) fn check(items: &[Item], plans: &BTreeMap<String, Plan>) -> Res<()> {
    for item in items {
        if let Item::Fn(f) = item {
            if let (Some(plan), Some(body)) = (plans.get(&f.name), &f.body) {
                State {
                    plan,
                    bindings: BTreeMap::new(),
                    writes: vec![],
                }
                .block(body)?;
            }
        }
    }
    Ok(())
}
