use crate::lower::{spec, Place, Scope};
use crate::syntax::{Expr, ExprKind, FnDef, Step, Steps, Stmt, StmtKind, Type};
use crate::Res;

pub(crate) struct Obligation {
    pub(crate) name: String,
    pub(crate) line: u32,
    pub(crate) what: String,
    pub(crate) binders: usize,
    pub(crate) facts: usize,
    pub(crate) statement: String,
    pub(crate) lemma: Option<String>,
    pub(crate) given: String,
    pub(crate) script: Option<String>,
    pub(crate) quantified: bool,
    pub(crate) vars: Vec<String>,
    pub(crate) live: Vec<(String, String)>,
    pub(crate) skipped: Vec<String>,
    pub(crate) trail: Vec<u32>,
    pub(crate) hyps: Vec<(Vec<String>, String)>,
    pub(crate) goal: String,
}

#[derive(Clone)]
struct State {
    scope: Scope,
    facts: Vec<String>,
    bools: Vec<String>,
    tags: Vec<(usize, String)>,
    trail: Vec<u32>,
}

enum Work<'a> {
    Stmts(&'a [Stmt]),
    EndBody(&'a [Expr], u32, &'a Expr),
}

struct Walk<'a> {
    f: &'a FnDef,
    fns: &'a [&'a FnDef],
    steps: &'a [Steps],
    binders: Vec<String>,
    fresh: usize,
    paths: usize,
    direct: bool,
    bytes: Vec<String>,
    origins: Vec<(String, Origin)>,
    out: Vec<Obligation>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Origin {
    Number(String),
    Length(String),
    View(String),
    Head(u32, String),
    Other,
}

#[derive(Clone, Default)]
pub(crate) struct Link {
    pub(crate) binders: Vec<(String, Origin)>,
    pub(crate) obs: Vec<(String, u32, String, Vec<String>)>,
    pub(crate) proved: Vec<String>,
    pub(crate) types: Vec<String>,
    pub(crate) lives: Vec<Vec<(String, String)>>,
    pub(crate) used: Vec<Vec<bool>>,
    pub(crate) trails: Vec<Vec<u32>>,
}

thread_local! {
    static SKIPPED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

thread_local! {
    static LINKS: std::cell::RefCell<std::collections::HashMap<String, Link>> = Default::default();
}

pub(crate) fn link(name: &str) -> Option<Link> {
    LINKS.with(|l| l.borrow().get(name).cloned())
}

pub(crate) fn proved(name: &str, ob: &str) {
    LINKS.with(|l| {
        if let Some(x) = l.borrow_mut().get_mut(name) {
            x.proved.push(ob.to_string());
        }
    });
}

pub(crate) fn inline() -> bool {
    std::env::var("PEL_LOGIC_INLINE").is_ok() || std::env::var("PEL_LINK").is_ok()
}

thread_local! {
    static RECURSIVE: std::cell::RefCell<std::collections::HashMap<String, usize>> = Default::default();
}

pub(crate) fn recursive(name: &str, at: usize) {
    RECURSIVE.with(|r| r.borrow_mut().insert(name.to_string(), at));
}

fn no<T>(line: u32, what: &str) -> Res<T> {
    Err(format!("line {line}: {what} has no source obligation yet"))
}

fn number(ty: &Type) -> Option<bool> {
    match ty {
        Type::Name(n, None) if ["u8", "u16", "u32", "u64", "usize", "nat"].contains(&n.as_str()) => Some(false),
        Type::Name(n, None) if n == "bool" => Some(true),
        _ => None,
    }
}

fn map(e: &Expr, f: &dyn Fn(&Expr) -> Option<Expr>) -> Expr {
    if let Some(done) = f(e) {
        return done;
    }
    let go = |x: &Expr| Box::new(map(x, f));
    let kind = match &e.kind {
        ExprKind::Len(x) => ExprKind::Len(go(x)),
        ExprKind::Index(x, i) => ExprKind::Index(go(x), go(i)),
        ExprKind::Not(x) => ExprKind::Not(go(x)),
        ExprKind::Neg(x) => ExprKind::Neg(go(x)),
        ExprKind::Bin(op, x, y) => ExprKind::Bin(op, go(x), go(y)),
        ExprKind::Cast(x, t) => ExprKind::Cast(go(x), t.clone()),
        ExprKind::Call(g, args) => ExprKind::Call(g.clone(), args.iter().map(|a| map(a, f)).collect()),
        ExprKind::If(c, x, y) => ExprKind::If(go(c), go(x), go(y)),
        ExprKind::Quant(all, x, lo, hi, body) => ExprKind::Quant(*all, x.clone(), go(lo), go(hi), go(body)),
        other => other.clone(),
    };
    Expr { line: e.line, kind }
}

fn plain(e: &Expr) -> Expr {
    map(e, &|e| match &e.kind {
        ExprKind::Cast(x, t) if t == "u8" && matches!(&x.kind, ExprKind::Bin("%", _, y) if matches!(y.kind, ExprKind::Num(256))) => Some(plain(x)),
        ExprKind::Cast(x, t) if t == "u8" => {
            let by = Expr { line: e.line, kind: ExprKind::Num(256) };
            Some(Expr { line: e.line, kind: ExprKind::Bin("%", Box::new(plain(x)), Box::new(by)) })
        }
        ExprKind::Cast(x, t) if !t.ends_with('!') => Some(plain(x)),
        _ => None,
    })
}

const WORD: &str = "18446744073709551616";

fn below(ty: &Type) -> Option<&'static str> {
    match ty {
        Type::Name(n, None) => match n.as_str() {
            "u8" => Some("256"),
            "u16" => Some("65536"),
            "u32" => Some("4294967296"),
            "u64" | "usize" => Some(WORD),
            _ => None,
        },
        _ => None,
    }
}

fn assigned(body: &[Stmt], fns: &[&FnDef], vars: &mut Vec<String>, slices: &mut Vec<String>) {
    for s in body {
        match &s.kind {
            StmtKind::Assign(x, e) => {
                vars.push(x.clone());
                called(e, fns, slices);
            }
            StmtKind::Let(_, _, _, e) | StmtKind::Return(e) => called(e, fns, slices),
            StmtKind::Store(x, ..) => slices.push(x.clone()),
            StmtKind::If(_, a, b) => {
                assigned(a, fns, vars, slices);
                assigned(b, fns, vars, slices);
            }
            StmtKind::While(_, _, _, b) => assigned(b, fns, vars, slices),
            StmtKind::Call(g, args) => {
                let e = Expr { line: s.line, kind: ExprKind::Call(g.clone(), args.clone()) };
                called(&e, fns, slices);
            }
            _ => {}
        }
    }
}

fn called(e: &Expr, fns: &[&FnDef], slices: &mut Vec<String>) {
    let ExprKind::Call(g, args) = &e.kind else { return };
    let Some(d) = fns.iter().find(|d| d.name == *g) else { return };
    for ((_, ty), a) in d.params.iter().zip(args) {
        if let (Type::Slice(true, ..), ExprKind::Var(x)) = (ty, &a.kind) {
            slices.push(x.clone());
        }
    }
}

impl<'a> Walk<'a> {
    fn var(&mut self, hint: &str, ty: &str) -> String {
        self.fresh += 1;
        let name = format!("{hint}_{}", self.fresh);
        self.binders.push(format!("({name}:{ty})"));
        self.origins.push((name.clone(), Origin::Other));
        name
    }

    fn text(&self, e: &Expr, st: &State) -> Res<String> {
        let e = plain(e);
        let wrong = std::cell::Cell::new(None);
        map(&e, &|x| {
            if let ExprKind::Call(g, _) = &x.kind {
                if self.fns.iter().any(|d| d.name == *g) && wrong.get().is_none() {
                    wrong.set(Some(x.line));
                }
            }
            None
        });
        if let Some(line) = wrong.get() {
            return no(line, "a call inside an expression");
        }
        let names = std::cell::RefCell::new(vec![]);
        map(&e, &|x| {
            if let ExprKind::Quant(_, n, ..) = &x.kind {
                names.borrow_mut().push(n.clone());
            }
            None
        });
        let mut scope = st.scope.clone();
        for n in names.into_inner() {
            if matches!(scope.get(&n), Some(Place::Value(v)) if *v != format!("v_{n}")) {
                scope.remove(&n);
            }
        }
        let mut t = spec(&e, &scope, false)?;
        while let Some(at) = t.find('@') {
            let end = t[at..].find(|c: char| !(c.is_alphanumeric() || c == '@' || c == '_')).map_or(t.len(), |n| at + n);
            t.replace_range(at..end, "");
        }
        while let Some(at) = t.find("(sq_len s_") {
            let end = t[at..].find(')').map_or(t.len(), |n| at + n + 1);
            let name = t[at + 10..end - 1].to_string();
            t.replace_range(at..end, &format!("len_{name}"));
        }
        Ok(t)
    }

    fn reads(&self, e: &Expr, st: &mut State) {
        let found = std::cell::RefCell::new(vec![]);
        fn walk(e: &Expr, bound: &mut Vec<String>, out: &std::cell::RefCell<Vec<Expr>>) {
            match &e.kind {
                ExprKind::Quant(_, x, lo, hi, body) => {
                    walk(lo, bound, out);
                    walk(hi, bound, out);
                    bound.push(x.clone());
                    walk(body, bound, out);
                    bound.pop();
                }
                ExprKind::Index(x, i) => {
                    walk(i, bound, out);
                    let free = std::cell::Cell::new(true);
                    map(i, &|v| {
                        if matches!(&v.kind, ExprKind::Var(n) if bound.contains(n)) {
                            free.set(false);
                        }
                        None
                    });
                    if free.get() && matches!(x.kind, ExprKind::Var(_)) {
                        out.borrow_mut().push(e.clone());
                    }
                }
                ExprKind::Len(x) | ExprKind::Not(x) | ExprKind::Neg(x) | ExprKind::Cast(x, _) => walk(x, bound, out),
                ExprKind::Bin(_, x, y) => {
                    walk(x, bound, out);
                    walk(y, bound, out);
                }
                ExprKind::Call(_, args) => args.iter().for_each(|a| walk(a, bound, out)),
                ExprKind::If(c, x, y) => {
                    walk(c, bound, out);
                    walk(x, bound, out);
                    walk(y, bound, out);
                }
                _ => {}
            }
        }
        walk(e, &mut vec![], &found);
        for r in found.into_inner() {
            let ExprKind::Index(x, _) = &r.kind else { continue };
            let ExprKind::Var(x) = &x.kind else { continue };
            let byte = self.f.params.iter().any(|(p, ty)| p == x && matches!(ty, Type::Slice(_, t, _) if t == "u8"));
            let Ok(text) = self.text(&r, st) else { continue };
            let fact = format!("({text} < {})", if byte { "256" } else { WORD });
            if !st.facts.contains(&fact) {
                st.facts.push(fact);
            }
        }
    }

    fn truth(&self, e: &Expr, st: &State) -> bool {
        match &e.kind {
            ExprKind::Bool(_) | ExprKind::Not(_) | ExprKind::Quant(..) => true,
            ExprKind::Bin(op, ..) => ["<", "<=", ">", ">=", "==", "!=", "&&", "||", "==>", "<==>"].contains(op),
            ExprKind::Var(x) => st.bools.contains(x),
            ExprKind::If(_, x, _) => self.truth(x, st),
            _ => false,
        }
    }

    fn oblige(&mut self, line: u32, what: &str, goal: &Expr, st: &State, lemma: Option<String>) -> Res<()> {
        self.oblige_with(line, what, goal, st, lemma, String::new())
    }

    fn oblige_with(&mut self, line: u32, what: &str, goal: &Expr, st: &State, lemma: Option<String>, given: String) -> Res<()> {
        let goal_text = self.text(goal, st)?;
        let n = self.out.len();
        let facts = match st.facts.is_empty() {
            true => "T".to_string(),
            false => st.facts.join(" ==>\n    "),
        };
        let statement = format!("!{}.\n    {facts}\n  ==> {goal_text}", self.binders.join(" "));
        let roles: String = (0..st.facts.len().max(1)).map(|i| format!("intro_role f{i}; ")).collect();
        let mut script = None;
        let steps = self.steps;
        for entry in steps.iter().filter(|e| e.at == line) {
            let mut inner = st.clone();
            let mut g = goal;
            loop {
                match &g.kind {
                    ExprKind::Quant(true, x, _, _, body) => {
                        inner.scope.insert(x.clone(), Place::Logic);
                        g = body;
                    }
                    ExprKind::Bin("==>", _, body) => g = body,
                    _ => break,
                }
            }
            let made = (|| -> Res<String> {
                let mut text = format!("{roles}intro; ");
                for step in &entry.steps {
                    let mut taken: Vec<String> = vec![];
                    let one = (|| -> Res<String> {
                    let mut text = String::new();
                    match step {
                        Step::Use(tag, args) => {
                            let at = st.tags.iter().rev().find(|t| t.1 == *tag).map(|t| t.0);
                            let at = at.ok_or_else(|| format!("steps line {}: there is no fact `{tag}` at line {line}", entry.line))?;
                            text += &format!("use f{at}_0");
                            for a in args {
                                text += &format!(" \"{}\"", self.text(a, &inner)?);
                            }
                            text += "; ";
                        }
                        Step::Open(name, args, inner_args) => {
                            let mut list = vec![];
                            for a in args {
                                list.push(match crate::lower::slice(a, &inner.scope) {
                                    Ok(view) => format!(" \"{}\"", crate::lower::whole(&format!("len_{}", view.name.split('@').next().unwrap_or_default()), &view.text)),
                                    Err(_) => format!(" \"{}\"", self.text(a, &inner)?),
                                });
                            }
                            match RECURSIVE.with(|r| r.borrow().get(name).copied()) {
                                Some(at) if at < list.len() => {
                                    let n = self.text(&args[at], &inner)?;
                                    list.remove(at);
                                    let rest = list.concat();
                                    text += &format!("use spec_{name}_zero{rest}; use spec_{name}_next{rest} \"(DIFF {n} 1)\"; ");
                                }
                                _ if !inner_args.is_empty() => {
                                    let mut with = String::new();
                                    for a in inner_args {
                                        with += &format!(" \"{}\"", self.text(a, &inner)?);
                                    }
                                    text += &format!("use_in spec_{name}_def{} with{with}; ", list.concat());
                                }
                                _ => text += &format!("use spec_{name}_def{}; ", list.concat()),
                            }
                        }
                        Step::Case(c) => text += &format!("cases \"{}\"; ", self.text(c, &inner)?),
                        Step::Take(name, tag) => {
                            let at = st.tags.iter().rev().find(|t| t.1 == *tag).map(|t| t.0);
                            let at = at.ok_or_else(|| format!("steps line {}: there is no fact `{tag}` at line {line}", entry.line))?;
                            taken.push(name.clone());
                            text += &format!("choose f{at}_0 \"v_{name}\"; ");
                        }
                        Step::Witness(args) => {
                            let list: Vec<String> = args.iter().filter_map(|a| self.text(a, &inner).ok()).map(|t| format!(" \"{t}\"")).collect();
                            if list.is_empty() {
                                return Err(format!("steps line {}: no value of this witness can be read at line {line}", entry.line));
                            }
                            text += &format!("witness{}; ", list.concat());
                        }
                    }
                    Ok(text)
                    })();
                    match one {
                        Ok(one) => text += &one,
                        Err(e) => SKIPPED.with(|k| k.borrow_mut().push(e)),
                    }
                    for name in taken {
                        inner.scope.insert(name, Place::Logic);
                    }
                }
                Ok(text + "close")
            })();
            if let Ok(text) = made {
                script = Some(text);
            }
        }
        self.out.push(Obligation {
            skipped: SKIPPED.with(|k| std::mem::take(&mut *k.borrow_mut())),
            trail: st.trail.clone(),
            hyps: st.facts.iter().enumerate().map(|(i, f)| (st.tags.iter().filter(|t| t.0 == i).map(|t| t.1.clone()).collect(), f.clone())).collect(),
            goal: goal_text.clone(),
            name: format!("ob_{}_{line}_{n}", self.f.name),
            line,
            what: what.to_string(),
            binders: self.binders.len(),
            facts: st.facts.len(),
            statement,
            lemma,
            given,
            script,
            quantified: matches!(goal.kind, ExprKind::Quant(true, ..)),
            vars: {
                let mut vars = vec![];
                let mut g = goal;
                loop {
                    match &g.kind {
                        ExprKind::Quant(true, x, _, _, body) => {
                            vars.push(format!("v_{x}"));
                            g = body;
                        }
                        ExprKind::Bin("==>", _, body) => g = body,
                        _ => break,
                    }
                }
                vars
            },
            live: st
                .scope
                .iter()
                .filter_map(|(x, place)| match place {
                    Place::Value(v) | Place::Slice(_, v) | Place::Unique(_, v) if !x.contains('@') && !x.starts_with('#') => Some((v.clone(), x.clone())),
                    _ => None,
                })
                .collect(),
        });
        Ok(())
    }

    fn safe(&mut self, e: &Expr, st: &State) -> Res<()> {
        if std::env::var("PEL_LOGIC_UNSAFE").is_ok() {
            return Ok(());
        }
        let at = |kind| Expr { line: e.line, kind };
        match &e.kind {
            ExprKind::Len(x) | ExprKind::Not(x) | ExprKind::Neg(x) | ExprKind::Cast(x, _) => self.safe(x, st),
            ExprKind::Index(x, i) => {
                self.safe(i, st)?;
                let goal = at(ExprKind::Bin("<", i.clone(), Box::new(at(ExprKind::Len(x.clone())))));
                self.oblige(e.line, "this index is inside the slice", &goal, st, None)
            }
            ExprKind::Bin(op, a, b) => {
                self.safe(a, st)?;
                self.safe(b, st)?;
                let (what, goal) = match *op {
                    "+" | "*" | "<<" => ("this result fits in 64 bits", at(ExprKind::Bin("<", Box::new(e.clone()), Box::new(at(ExprKind::Num(1 << 64)))))),
                    "-" => ("this subtraction does not go below zero", at(ExprKind::Bin("<=", b.clone(), a.clone()))),
                    "/" | "%" => ("this divisor is not zero", at(ExprKind::Bin("<", Box::new(at(ExprKind::Num(0))), b.clone()))),
                    _ => return Ok(()),
                };
                if matches!((&a.kind, &b.kind), (ExprKind::Num(_), ExprKind::Num(_))) {
                    return Ok(());
                }
                if matches!((*op, &b.kind), ("/" | "%", ExprKind::Num(n)) if *n > 0) {
                    return Ok(());
                }
                self.oblige(e.line, what, &goal, st, None)
            }
            ExprKind::If(c, a, b) => {
                self.safe(c, st)?;
                self.safe(a, st)?;
                self.safe(b, st)
            }
            ExprKind::Call(_, args) => {
                for a in args {
                    self.safe(a, st)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn bind(&mut self, x: &str, e: &Expr, st: &mut State, is_bool: Option<bool>) -> Res<()> {
        self.reads(e, st);
        self.safe(e, st)?;
        let text = self.text(e, st)?;
        let is_bool = is_bool.unwrap_or_else(|| self.truth(e, st));
        if self.direct || inline() || !text.contains(' ') {
            if !is_bool {
                let fact = format!("({text} < {WORD})");
                if !st.facts.contains(&fact) && text.parse::<u128>().is_err() {
                    st.facts.push(fact);
                }
            }
            st.scope.insert(x.to_string(), Place::Value(text));
            st.bools.retain(|b| b != x);
            if is_bool {
                st.bools.push(x.to_string());
            }
            return Ok(());
        }
        let name = self.var(x, if is_bool { "bool" } else { "num" });
        if !is_bool {
            st.facts.push(format!("({name} < {WORD})"));
        }
        st.facts.push(match is_bool {
            true => format!("({name} <=> {text})"),
            false => format!("({name} = {text})"),
        });
        st.scope.insert(x.to_string(), Place::Value(name));
        st.bools.retain(|b| b != x);
        if is_bool {
            st.bools.push(x.to_string());
        }
        Ok(())
    }

    fn call(&mut self, line: u32, g: &str, args: &[Expr], st: &mut State) -> Res<Option<(String, bool)>> {
        let d = *self.fns.iter().find(|d| d.name == g).ok_or_else(|| format!("line {line}: {g} is not a known function"))?;
        if d.params.len() != args.len() {
            return no(line, "a call with a different number of arguments");
        }
        for a in args {
            self.safe(a, st)?;
        }
        let mut pre = st.clone();
        st.trail.push(line);
        let mut post: Vec<(String, String)> = vec![];
        for ((p, ty), a) in d.params.iter().zip(args) {
            match (ty, &a.kind) {
                (Type::Slice(mutable, ..), ExprKind::Var(x)) => {
                    let Some(Place::Slice(_, now) | Place::Unique(_, now)) = st.scope.get(x).cloned() else { return no(line, "this slice argument") };
                    pre.scope.insert(format!("{x}@pre"), Place::Slice(0, now));
                    if *mutable {
                        post.push((p.clone(), x.clone()));
                    }
                }
                (Type::Slice(..), _) => return no(line, "a slice argument that is not a name"),
                _ if number(ty).is_some() => {}
                _ => return no(line, "an argument of this type"),
            }
        }
        let params = &d.params;
        let swap = |e: &Expr, after: bool| -> Expr {
            map(e, &|x| match &x.kind {
                ExprKind::Var(p) | ExprKind::Old(p) => {
                    let at = params.iter().position(|(q, _)| q == p)?;
                    let old = matches!(x.kind, ExprKind::Old(_));
                    match (&params[at].1, &args[at].kind) {
                        (Type::Slice(..), ExprKind::Var(y)) => {
                            let name = if after && !old { y.clone() } else { format!("{y}@pre") };
                            Some(Expr { line: x.line, kind: ExprKind::Var(name) })
                        }
                        _ => Some(Expr { line: x.line, kind: ExprKind::Var(format!("{p}@arg")) }),
                    }
                }
                _ => None,
            })
        };
        for ((p, ty), a) in d.params.iter().zip(args) {
            if number(ty).is_some() {
                let text = self.text(a, st)?;
                pre.scope.insert(format!("{p}@arg"), Place::Value(text));
                if number(ty) == Some(true) {
                    pre.bools.push(format!("{p}@arg"));
                }
            }
        }
        for r in &d.requires {
            self.oblige(line, &format!("the requires of {g} at this call"), &swap(r, false), &pre, None)?;
        }
        let mut then = pre.clone();
        for (_, x) in &post {
            let name = self.var(&format!("v_{x}"), "num -> num");
            let place = Place::Unique(0, name);
            then.scope.insert(x.clone(), place.clone());
            st.scope.insert(x.clone(), place);
        }
        let result = match &d.result {
            Some((r, ty)) => {
                let is_bool = number(ty).ok_or_else(|| format!("line {line}: the result type of {g} has no source obligation yet"))?;
                let name = self.var(&format!("{g}_r"), if is_bool { "bool" } else { "num" });
                if let Some(top) = below(ty) {
                    st.facts.push(format!("({name} < {top})"));
                }
                then.scope.insert(format!("{r}@arg"), Place::Value(name.clone()));
                Some((r.clone(), name, is_bool))
            }
            None => None,
        };
        for (i, e) in d.ensures.iter().enumerate() {
            let e = match &result {
                Some((r, ..)) => map(&swap(e, true), &|x| match &x.kind {
                    ExprKind::Var(p) if p == r => Some(Expr { line: x.line, kind: ExprKind::Var(format!("{r}@arg")) }),
                    _ => None,
                }),
                None => swap(e, true),
            };
            let fact = self.text(&e, &then)?;
            st.tags.push((st.facts.len(), format!("ensures {line} {}", i + 1)));
            if let Some(n) = crate::syntax::label(g, "ensures", 0, i + 1) {
                st.tags.push((st.facts.len(), format!("ensures {line} {n}")));
            }
            st.facts.push(fact);
        }
        Ok(result.map(|(_, name, is_bool)| (name, is_bool)))
    }

    fn value(&mut self, x: &str, e: &Expr, st: &mut State, is_bool: Option<bool>) -> Res<()> {
        if let ExprKind::Call(g, args) = &e.kind {
            if self.fns.iter().any(|d| d.name == *g) {
                let (name, truth) = self.call(e.line, g, args, st)?.ok_or_else(|| format!("line {}: {g} gives no value", e.line))?;
                st.scope.insert(x.to_string(), Place::Value(name));
                st.bools.retain(|b| b != x);
                if truth {
                    st.bools.push(x.to_string());
                }
                return Ok(());
            }
        }
        self.bind(x, e, st, is_bool)
    }

    fn leave(&mut self, line: u32, result: Option<&Expr>, st: &State) -> Res<()> {
        let mut st = st.clone();
        if let (Some((r, ty)), Some(e)) = (&self.f.result, result) {
            let is_bool = number(ty).ok_or_else(|| format!("line {line}: this result type has no source obligation yet"))?;
            self.direct = true;
            let done = self.value(r, e, &mut st, Some(is_bool));
            self.direct = false;
            done?;
        }
        let f = self.f;
        for e in &f.ensures {
            self.oblige(line, &format!("the ensures of {} at this return", f.name), e, &st, None)?;
        }
        Ok(())
    }

    fn go(&mut self, mut todo: Vec<Work<'a>>, mut st: State) -> Res<()> {
        loop {
            let Some(work) = todo.pop() else {
                return match self.f.result {
                    None => self.leave(self.f.line, None, &st),
                    Some(_) => Ok(()),
                };
            };
            let list = match work {
                Work::EndBody(invs, line, measure) => {
                    if !crate::syntax::missing(measure) {
                        let key = format!("#m{line}");
                        if st.scope.contains_key(&key) {
                            let at = |kind| Expr { line, kind };
                            let goal = at(ExprKind::Bin("<", Box::new(measure.clone()), Box::new(at(ExprKind::Var(key)))));
                            self.oblige(line, "the measure of this loop gets smaller", &goal, &st, None)?;
                        }
                    }
                    for inv in invs {
                        self.oblige(line, "this invariant after the body", inv, &st, None)?;
                    }
                    return Ok(());
                }
                Work::Stmts(list) => list,
            };
            let Some((s, rest)) = list.split_first() else { continue };
            todo.push(Work::Stmts(rest));
            match &s.kind {
                StmtKind::Let(_, x, ty, e) => {
                    let is_bool = ty.as_ref().map(|t| t == "bool");
                    self.value(x, e, &mut st, is_bool)?;
                }
                StmtKind::Assign(x, e) => {
                    let is_bool = Some(st.bools.contains(x));
                    self.value(x, e, &mut st, is_bool)?;
                }
                StmtKind::Store(x, i, e) => {
                    let byte = self.bytes.contains(x) || self.f.params.iter().any(|(p, ty)| p == x && matches!(ty, Type::Slice(_, t, _) if t == "u8"));
                    self.reads(i, &mut st);
                    self.reads(e, &mut st);
                    self.safe(i, &st)?;
                    self.safe(e, &st)?;
                    let at = |kind| Expr { line: s.line, kind };
                    let inside = at(ExprKind::Bin("<", Box::new(i.clone()), Box::new(at(ExprKind::Len(Box::new(at(ExprKind::Var(x.clone()))))))));
                    self.oblige(s.line, "this index is inside the slice", &inside, &st, None)?;
                    let (i, v) = (self.text(i, &st)?, self.text(e, &st)?);
                    let v = if byte && !(v.starts_with("(MOD ") && v.ends_with(" 256)")) { format!("(MOD {v} 256)") } else { v };
                    match st.scope.get(x).cloned() {
                        Some(Place::Unique(n, old)) => st.scope.insert(x.clone(), Place::Unique(n, format!("(UPDATE {old} {i} {v})"))),
                        _ => return no(s.line, "a write to this place"),
                    };
                }
                StmtKind::Assert(e) => {
                    let call = crate::lower::called(&self.f.name, s.line);
                    let lemma = call.as_ref().map(|c| c.0.clone());
                    let mut given = String::new();
                    if let Some((_, _, shape)) = &call {
                        let mut marks = vec![];
                        let mut rest = e;
                        while let ExprKind::Bin("&&", a, b) = &rest.kind {
                            match &a.kind {
                                ExprKind::Bin("==", x, y) if format!("{:?}", x.kind) == format!("{:?}", y.kind) => marks.push((**x).clone()),
                                _ => break,
                            }
                            rest = b;
                        }
                        let marked = shape.last().is_some_and(|x| x.as_deref() == Some("+"));
                        let mut marks = marks.into_iter();
                        let mut list = vec![];
                        for slot in shape.iter().filter(|x| x.as_deref() != Some("+")) {
                            let text = match slot {
                                Some(t) => match st.scope.get(t.trim_start_matches("s_")) {
                                    Some(Place::Slice(_, now) | Place::Unique(_, now)) => Some(crate::lower::whole(&format!("len_{}", t.trim_start_matches("s_")), now)),
                                    _ => None,
                                },
                                None if marked => marks.next().and_then(|m| self.text(&m, &st).ok()),
                                None => None,
                            };
                            list.push(text);
                        }
                        if !list.is_empty() && list.iter().all(|x| x.is_some()) {
                            given = list.into_iter().flatten().map(|t| format!(" \"{t}\"")).collect();
                        }
                    }
                    let e = match &lemma {
                        Some(_) => unmarked(e),
                        None => e.clone(),
                    };
                    self.reads(&e, &mut st);
                    self.oblige_with(s.line, if lemma.is_some() { "this lemma call" } else { "this assert" }, &e, &st, lemma, given)?;
                    let fact = self.text(&e, &st)?;
                    st.trail.push(s.line);
                    st.tags.push((st.facts.len(), format!("assert {}", s.line)));
                    if let Some(n) = crate::syntax::label(&self.f.name, "assert", s.line, 0) {
                        st.tags.push((st.facts.len(), n));
                    }
                    st.facts.push(fact);
                }
                StmtKind::Call(g, args) => {
                    self.call(s.line, g, args, &mut st)?;
                }
                StmtKind::Return(e) => return self.leave(s.line, Some(e), &st),
                StmtKind::ReturnUnit => return self.leave(s.line, None, &st),
                StmtKind::If(c, a, b) => {
                    self.paths += 1;
                    if self.paths > 400 {
                        return no(s.line, "a function with this many paths");
                    }
                    self.reads(c, &mut st);
                    self.safe(c, &st)?;
                    let c = self.text(c, &st)?;
                    let mut yes = st.clone();
                    yes.facts.push(c.clone());
                    let mut other: Vec<Work<'a>> = todo.iter().map(|w| match w {
                        Work::Stmts(l) => Work::Stmts(l),
                        Work::EndBody(i, l, m) => Work::EndBody(i, *l, m),
                    }).collect();
                    other.push(Work::Stmts(a));
                    self.go(other, yes)?;
                    st.facts.push(format!("(~{c})"));
                    todo.push(Work::Stmts(b));
                }
                StmtKind::While(c, invs, measure, body) => {
                    for inv in invs {
                        self.oblige(s.line, "this invariant on entry", inv, &st, None)?;
                    }
                    let (mut vars, mut slices) = (vec![], vec![]);
                    assigned(body, self.fns, &mut vars, &mut slices);
                    vars.sort();
                    vars.dedup();
                    slices.sort();
                    slices.dedup();
                    for x in &vars {
                        if !st.scope.contains_key(x) {
                            continue;
                        }
                        let is_bool = st.bools.contains(x);
                        let name = self.var(x, if is_bool { "bool" } else { "num" });
                        if let Some(o) = self.origins.last_mut() {
                            o.1 = Origin::Head(s.line, x.clone());
                        }
                        if !is_bool {
                            st.facts.push(format!("({name} < {WORD})"));
                        }
                        st.scope.insert(x.clone(), Place::Value(name));
                    }
                    for x in &slices {
                        if let Some(Place::Unique(n, _)) = st.scope.get(x).cloned() {
                            let name = self.var(&format!("v_{x}"), "num -> num");
                            if let Some(o) = self.origins.last_mut() {
                                o.1 = Origin::Head(s.line, x.clone());
                            }
                            st.scope.insert(x.clone(), Place::Unique(n, name));
                        }
                    }
                    for (i, inv) in invs.iter().enumerate() {
                        let fact = self.text(inv, &st)?;
                        st.tags.push((st.facts.len(), format!("invariant {} {}", s.line, i + 1)));
                        if let Some(n) = crate::syntax::label(&self.f.name, "invariant", s.line, i + 1) {
                            st.tags.push((st.facts.len(), n));
                        }
                        st.facts.push(fact);
                    }
                    self.reads(c, &mut st);
                    self.safe(c, &st)?;
                    let c = self.text(c, &st)?;
                    st.trail.clear();
                    let mut inside = st.clone();
                    inside.facts.push(c.clone());
                    if !crate::syntax::missing(measure) {
                        if let Ok(m) = self.text(measure, &st) {
                            inside.scope.insert(format!("#m{}", s.line), Place::Value(m));
                        }
                    }
                    self.go(vec![Work::EndBody(invs, s.line, measure), Work::Stmts(body)], inside)?;
                    st.facts.push(format!("(~{c})"));
                }
                StmtKind::Match(..) => return no(s.line, "match"),
                StmtKind::Break => return no(s.line, "break"),
                StmtKind::Array(x, n, wide) => {
                    if st.scope.contains_key(x) || self.f.params.iter().any(|p| p.0 == *x) {
                        return no(s.line, "a local array with a name that is already in use");
                    }
                    let binder = format!("(len_{x}:num) (v_{x}:num -> num)");
                    if !self.binders.contains(&binder) {
                        self.binders.push(binder);
                        self.origins.push((format!("len_{x}"), Origin::Other));
                        self.origins.push((format!("v_{x}"), Origin::Other));
                    }
                    if !*wide && !self.bytes.contains(x) {
                        self.bytes.push(x.clone());
                    }
                    st.scope.insert(x.clone(), Place::Unique(0, format!("v_{x}")));
                    st.facts.push(format!("(len_{x} = {n})"));
                    st.facts.push(format!("(!i. i < len_{x} ==> v_{x} i < {})", if *wide { WORD } else { "256" }));
                }
            }
        }
    }
}

fn unmarked(e: &Expr) -> Expr {
    match &e.kind {
        ExprKind::Bin("&&", a, b) => match &a.kind {
            ExprKind::Bin("==", x, y) if format!("{:?}", x.kind) == format!("{:?}", y.kind) => unmarked(b),
            _ => e.clone(),
        },
        _ => e.clone(),
    }
}

pub(crate) fn obligations(f: &FnDef, fns: &[&FnDef], steps: &[Steps]) -> Res<Vec<Obligation>> {
    let mut st = State { scope: Scope::new(), facts: vec![], bools: vec![], tags: vec![], trail: vec![] };
    let mut binders = vec![];
    let mut origins = vec![];
    for (x, ty) in &f.params {
        match ty {
            Type::Slice(mutable, t, _) if t == "u8" || t == "u64" => {
                binders.push(format!("(len_{x}:num) (s_{x}:seq)"));
                origins.push((format!("len_{x}"), Origin::Length(x.clone())));
                origins.push((format!("s_{x}"), Origin::View(x.clone())));
                let view = crate::lower::sq_at(x);
                let place = if *mutable { Place::Unique(0, view.clone()) } else { Place::Slice(0, view.clone()) };
                st.scope.insert(x.clone(), place);
                st.facts.push(format!("(sq_len s_{x} = len_{x})"));
                st.facts.push(format!("(len_{x} < {WORD})"));
                st.facts.push(format!("(!i. i < len_{x} ==> {view} i < {})", if t == "u8" { "256" } else { WORD }));
            }
            _ => match number(ty) {
                Some(is_bool) => {
                    binders.push(format!("(v_{x}:{})", if is_bool { "bool" } else { "num" }));
                    origins.push((format!("v_{x}"), Origin::Number(x.clone())));
                    if let Some(top) = below(ty) {
                        st.facts.push(format!("(v_{x} < {top})"));
                    }
                    st.scope.insert(x.clone(), Place::Logic);
                    if is_bool {
                        st.bools.push(x.clone());
                    }
                }
                None => return no(f.line, &format!("the type of {x}")),
            },
        }
    }
    let mut w = Walk { f, fns, steps, binders, fresh: 0, paths: 0, direct: false, bytes: vec![], origins, out: vec![] };
    for (i, r) in f.requires.iter().enumerate() {
        let fact = w.text(r, &st)?;
        st.tags.push((st.facts.len(), format!("requires {}", i + 1)));
        if let Some(n) = crate::syntax::label(&f.name, "requires", 0, i + 1) {
            st.tags.push((st.facts.len(), n));
        }
        st.facts.push(fact);
    }
    if f.given.is_some() {
        return Err("its proof is given by hand".into());
    }
    let body = f.body.as_deref().ok_or("no body")?;
    w.go(vec![Work::Stmts(body)], st)?;
    let all = w.binders.join(" ");
    for o in &mut w.out {
        let (_, rest) = o.statement.split_once(".\n").unwrap_or(("", ""));
        o.statement = format!("!{all}.\n{rest}");
        o.binders = w.binders.len();
    }
    let made = Link {
        binders: w.origins.clone(),
        obs: w.out.iter().map(|o| (o.name.clone(), o.line, o.what.clone(), o.vars.clone())).collect(),
        proved: vec![],
        types: {
            let mut kinds = std::collections::HashMap::new();
            for part in all.split('(').skip(1) {
                if let Some((name, ty)) = part.split(')').next().and_then(|inner| inner.split_once(':')) {
                    kinds.insert(name.to_string(), ty.to_string());
                }
            }
            w.origins.iter().map(|(name, _)| kinds.get(name).cloned().unwrap_or_default()).collect()
        },
        lives: w.out.iter().map(|o| o.live.clone()).collect(),
        trails: w.out.iter().map(|o| o.trail.clone()).collect(),
        used: w
            .out
            .iter()
            .map(|o| {
                let rest = o.statement.split_once(".\n").map_or("", |p| p.1);
                let words: std::collections::HashSet<&str> = rest.split(|c: char| !(c.is_alphanumeric() || c == '_')).collect();
                w.origins.iter().map(|(name, _)| words.contains(name.as_str())).collect()
            })
            .collect(),
    };
    LINKS.with(|l| l.borrow_mut().insert(f.name.clone(), made));
    Ok(w.out)
}
