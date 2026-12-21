use crate::lower::{no, spec, Place, Scope};
use crate::syntax::{Expr, ExprKind, FnDef, Item, SpecDef, Stmt, StmtKind, Type, TypeDef};
use crate::Res;
use std::collections::HashMap;

thread_local! {
    static TYPES: std::cell::RefCell<Vec<TypeDef>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn declared() -> Vec<TypeDef> {
    TYPES.with_borrow(Clone::clone)
}

pub(crate) fn restore(types: &[TypeDef]) {
    crate::lower::clear_specs();
    TYPES.with_borrow_mut(|all| {
        all.clear();
        all.extend_from_slice(types);
    });
}

pub fn declare(d: &TypeDef) {
    crate::lower::clear_specs();
    TYPES.with(|all| {
        let mut all = all.borrow_mut();
        all.retain(|t| t.name != d.name);
        all.push(d.clone());
    });
}

pub fn prelude() -> &'static [TypeDef] {
    static P: std::sync::OnceLock<Vec<TypeDef>> = std::sync::OnceLock::new();
    P.get_or_init(|| {
        let variants = vec![("None".to_string(), vec![]), ("Some".to_string(), vec!["'A".to_string()])];
        vec![TypeDef { line: 0, name: "Option".into(), params: vec!["'A".into()], variants }]
    })
}

pub fn forget(name: &str) {
    crate::lower::clear_specs();
    TYPES.with(|all| all.borrow_mut().retain(|t| t.name != name));
}

pub fn find(name: &str) -> Option<TypeDef> {
    TYPES.with(|all| all.borrow().iter().find(|t| t.name == name).cloned()).or_else(|| prelude().iter().find(|t| t.name == name).cloned())
}

fn base(n: &str) -> &str {
    n.split('<').next().unwrap_or(n)
}

pub fn holder(variant: &str) -> Option<String> {
    TYPES.with(|all| all.borrow().iter().find(|t| t.variants.iter().any(|v| v.0 == variant)).map(|t| t.name.clone()))
}

pub fn named(t: &Type) -> Option<String> {
    match t {
        Type::Name(n, _) => find(base(n)).map(|d| d.name),
        Type::Slice(_, n, _) => find(n.trim_start_matches(['&', '[']).trim_end_matches(']')).map(|d| d.name),
    }
}

pub(crate) fn hol(t: &str) -> String {
    match t {
        "int" => "num".into(),
        "bool" => "bool".into(),
        "[u8]" | "[u64]" => "seq".into(),
        t if crate::poly::generic(t) => crate::poly::hol(t),
        t => format!("spec_{t}"),
    }
}

pub(crate) fn value_type(t: &str) -> bool {
    t == "int" || find(t).is_some() || crate::poly::generic(t)
}

pub(crate) fn theory(d: &TypeDef) -> String {
    if prelude().contains(d) {
        return String::new();
    }
    let t = format!("spec_{}", d.name);
    let letter = |n: &str| {
        let at = d.params.iter().position(|p| p.trim_start_matches('\'') == n).unwrap_or(0);
        format!("'{}", (b'a' + at as u8) as char)
    };
    let own = |f: &str| match (f == d.name, d.params.is_empty()) {
        (true, false) => {
            let list: Vec<String> = d.params.iter().map(|p| letter(p.trim_start_matches('\''))).collect();
            match list.len() {
                1 => format!("({} {t})", list[0]),
                _ => format!("(({}) {t})", list.join(", ")),
            }
        }
        _ if d.params.is_empty() => hol(f),
        _ => crate::poly::hol_with(&crate::poly::parse(f), &letter),
    };
    let mut cons = vec![];
    let mut hands = vec![];
    for (v, fields) in &d.variants {
        let types: String = fields.iter().map(|f| format!(" {}", if *f == d.name { t.clone() } else { own(f) })).collect();
        cons.push(format!("{t}_{v}{types}"));
        let arrow: String = fields.iter().map(|f| format!("{} -> ", own(f))).collect();
        hands.push(format!("(on_{v}:{arrow}'r)"));
    }
    let hands = hands.join(" ");
    let mut rules = vec![];
    for (v, fields) in &d.variants {
        let xs: String = (0..fields.len()).map(|j| format!(" a{j}")).collect();
        let names: String = d.variants.iter().map(|w| format!(" on_{}", w.0)).collect();
        let whole = if fields.is_empty() { format!("{t}_{v}") } else { format!("({t}_{v}{xs})") };
        let front = xs.trim_start();
        let gap = if front.is_empty() { "" } else { " " };
        rules.push(format!("(!{front}{gap}{hands}. {t}_case {whole}{names} = on_{v}{xs})"));
    }
    let head = match d.params.len() {
        0 => String::new(),
        1 => format!("{} ", letter(d.params[0].trim_start_matches('\''))),
        _ => format!("({}) ", d.params.iter().map(|p| letter(p.trim_start_matches('\''))).collect::<Vec<_>>().join(", ")),
    };
    format!("datatype {head}{t} = {};\n\nprimrec {t}_case:\n  {};\n\n", cons.join(" | "), rules.join(" /\\\n  "))
}

pub(crate) fn make(t: &str, v: &str, args: &[String]) -> String {
    match args.is_empty() {
        true => format!("spec_{t}_{v}"),
        false => format!("(spec_{t}_{v} {})", args.join(" ")),
    }
}

pub(crate) fn matching(e: &Expr, scope: &Scope, measure: bool) -> Res<String> {
    let ExprKind::Match(s, arms) = &e.kind else { return no(e.line, "this match") };
    let Some(d) = arms.first().and_then(|a| find(&a.0.of)) else { return no(e.line, "a match on something that is not a spec type") };
    let mut out = format!("(spec_{}_case {}", d.name, spec(s, scope, measure)?);
    for (v, _) in &d.variants {
        let Some((p, body)) = arms.iter().find(|a| a.0.variant == *v) else { return no(e.line, &format!("a match without an arm for {v}")) };
        let mut inner = scope.clone();
        let mut names = vec![];
        for (j, b) in p.binds.iter().enumerate() {
            if b == "_" {
                names.push(format!("any{j}"));
                continue;
            }
            if inner.insert(b.clone(), Place::Logic).is_some() {
                return no(e.line, &format!("the name {b} in a pattern, which is already in use here,"));
            }
            names.push(format!("v_{b}"));
            if let Some(t) = d.variants.iter().find(|x| x.0 == *v).and_then(|x| x.1.get(j)) {
                for (k, w) in crate::value::fields(b, t) {
                    inner.insert(k, Place::Value(w));
                }
            }
        }
        let body = spec(body, &inner, measure)?;
        out += &match names.is_empty() {
            true => format!(" {body}"),
            false => format!(" (\\{}. {body})", names.join(" ")),
        };
    }
    Ok(out + ")")
}

pub(crate) fn binder(x: &str, ty: &Type) -> Option<(String, String, String)> {
    match ty {
        Type::Slice(false, t, _) if t == "u8" || t == "u64" => Some((format!("(s_{x}:seq)"), format!("s_{x}"), "seq".into())),
        Type::Name(t, None) if value_type(t) => Some((format!("(v_{x}:{})", hol(t)), format!("v_{x}"), hol(t))),
        _ => None,
    }
}

pub(crate) fn structural(d: &SpecDef, n: &str, t: &TypeDef) -> Res<String> {
    let whole = format!("a spec fn that decreases the {} {n} without `match {n} {{ ... }}` as its whole body", t.name);
    let ExprKind::Match(s, arms) = &d.body.kind else { return no(d.line, &whole) };
    if !matches!(&s.kind, ExprKind::Var(x) if x == n) || arms.iter().any(|a| a.0.of != t.name) {
        return no(d.line, &whole);
    }
    let name = format!("spec_{}", d.name);
    let at = d.params.iter().position(|p| p.0 == n).unwrap_or(0);
    let (mut scope, mut binders, mut args) = (Scope::new(), vec![], vec![]);
    for (i, (x, ty)) in d.params.iter().enumerate() {
        let Some((b, a, _)) = binder(x, ty) else { return no(d.line, &format!("the type of {x}")) };
        if i != at {
            scope.insert(x.clone(), if matches!(ty, Type::Slice(..)) { Place::Slice(0, crate::lower::sq_at(x)) } else { Place::Logic });
            binders.push(b);
            args.push(a);
        }
    }
    if scope.len() + 1 != d.params.len() {
        return no(d.line, "parameter names that clash");
    }
    let all = |x: &str| {
        let mut v = args.clone();
        v.insert(at.min(v.len()), x.to_string());
        v.join(" ")
    };
    let rest: String = args.iter().map(|a| format!(" {a}")).collect();
    let (mut clauses, mut rules) = (vec![], String::new());
    for (v, fields) in &t.variants {
        let Some((p, body)) = arms.iter().find(|a| a.0.variant == *v) else { return no(d.line, &format!("a match without an arm for {v}")) };
        let mut inner = scope.clone();
        let (mut names, mut parts) = (vec![], vec![]);
        for (j, (b, f)) in p.binds.iter().zip(fields).enumerate() {
            if b == "_" {
                names.push(format!("any{j}"));
                continue;
            }
            if b == n || inner.insert(b.clone(), Place::Logic).is_some() {
                return no(body.line, &format!("the name {b} in a pattern, which is already in use here,"));
            }
            names.push(format!("v_{b}"));
            if *f == t.name {
                parts.push(b.clone());
            }
        }
        let shape = make(&t.name, v, &names);
        inner.insert(n.to_string(), Place::Value(shape.clone()));
        let bad = std::cell::Cell::new(None);
        let again = std::cell::Cell::new(true);
        let mut raw = body.clone();
        while again.replace(false) {
            raw = crate::lower::rebuild(&raw, &|e| {
                let ExprKind::Call(f, list) = &e.kind else { return None };
                if *f != d.name {
                    return None;
                }
                let part = list.get(at).filter(|a| matches!(&a.kind, ExprKind::Var(x) if parts.contains(x)));
                let Some(part) = part.filter(|_| list.len() == d.params.len()) else {
                    bad.set(Some(e.line));
                    return None;
                };
                let mut list = list.clone();
                list.remove(at);
                list.insert(0, part.clone());
                again.set(true);
                Some(Expr { line: e.line, kind: ExprKind::Call(format!("{}_raw", d.name), list) })
            });
        }
        if let Some(line) = bad.get() {
            return no(line, &format!("a call of {} to itself that does not pass a part of {n} named in the pattern (structural recursion)", d.name));
        }
        let vars: Vec<String> = names.iter().cloned().chain(binders.iter().cloned()).collect();
        let front = if vars.is_empty() { String::new() } else { format!("!{}. ", vars.join(" ")) };
        clauses.push(format!("({front}{name}_raw {shape}{rest} = {})", spec(&raw, &inner, false)?));
        let vars: Vec<String> = binders.iter().cloned().chain(names.iter().cloned()).collect();
        let (front, intro) = if vars.is_empty() { (String::new(), "") } else { (format!("!{}. ", vars.join(" ")), "intro; ") };
        rules += &format!(
            "theorem {name}_{v} [simp]: {front}{name} {} = {}\nproof {intro}unfold [{name}_def]; simp qed\n\n",
            all(&shape),
            spec(body, &inner, false)?
        );
    }
    let mut full = binders.clone();
    let whole = binder(n, &d.params[at].1).map_or(format!("(v_{n}:spec_{})", t.name), |b| b.0);
    full.insert(at.min(full.len()), whole);
    Ok(format!(
        "primrec {name}_raw:\n  {};\n\ndefine {name} {} = {name}_raw v_{n}{rest};\n\n{rules}",
        clauses.join(" /\\\n  "),
        full.join(" ")
    ))
}

#[derive(Clone, Debug, PartialEq)]
enum Ty {
    Nat,
    Bool,
    Slice(Option<String>),
    Data(String),
    Open,
    Any,
}

fn say(t: &Ty) -> String {
    match t {
        Ty::Nat => "a nat".into(),
        Ty::Bool => "a bool".into(),
        Ty::Slice(Some(t)) => format!("a slice with element type {t}"),
        Ty::Slice(None) => "a slice".into(),
        Ty::Data(t) => format!("a {t}"),
        Ty::Open => "a value of a generic spec type".into(),
        Ty::Any => "a value of code".into(),
    }
}

fn fits(got: &Ty, want: &Ty) -> bool {
    match (got, want) {
        (Ty::Slice(None), Ty::Slice(_)) | (Ty::Slice(_), Ty::Slice(None)) => true,
        (Ty::Open, _) | (_, Ty::Open) => true,
        (Ty::Any, Ty::Data(_)) | (Ty::Data(_), Ty::Any) => false,
        (Ty::Any, _) | (_, Ty::Any) => true,
        _ => got == want,
    }
}

fn at(line: u32, kind: ExprKind) -> Expr {
    Expr { line, kind }
}

fn bin(line: u32, op: &'static str, a: Expr, b: Expr) -> Expr {
    at(line, ExprKind::Bin(op, Box::new(a), Box::new(b)))
}

fn plain(x: &Expr) -> bool {
    matches!(x.kind, ExprKind::Var(_) | ExprKind::Old(_) | ExprKind::Part(..))
}

fn flat(x: Expr) -> Expr {
    match plain(&x) {
        true => at(x.line, ExprKind::Len(Box::new(x))),
        false => x,
    }
}

fn each(body: &[Stmt], see: &mut dyn FnMut(&Expr)) {
    for s in body {
        match &s.kind {
            StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) | StmtKind::Return(e) | StmtKind::Assert(e) => see(e),
            StmtKind::Store(_, i, e) => {
                see(i);
                see(e);
            }
            StmtKind::If(c, a, b) => {
                see(c);
                each(a, see);
                each(b, see);
            }
            StmtKind::While(c, invs, m, b) => {
                see(c);
                invs.iter().for_each(&mut *see);
                see(m);
                each(b, see);
            }
            StmtKind::Match(e, arms) => {
                see(e);
                arms.iter().for_each(|a| each(&a.1, see));
            }
            StmtKind::Call(_, args) => args.iter().for_each(&mut *see),
            _ => {}
        }
    }
}

fn valued(e: &Expr, slices: &[&str]) -> bool {
    let found = std::cell::Cell::new(false);
    let side = |x: &Expr| matches!(&x.kind, ExprKind::Var(n) | ExprKind::Old(n) if slices.contains(&n.as_str()));
    crate::lower::rebuild(e, &|x| {
        match &x.kind {
            ExprKind::Call(f, _) if f.starts_with('#') => found.set(true),
            ExprKind::Bin("==" | "!=", a, b) if side(a) || side(b) => found.set(true),
            _ => {}
        }
        None
    });
    found.get()
}

pub(crate) fn wanted(item: &Item) -> bool {
    let names = |params: &'_ [(String, Type)]| -> Vec<String> {
        params.iter().filter(|p| matches!(&p.1, Type::Slice(_, t, _) if t == "u8" || t == "u64")).map(|p| p.0.clone()).collect()
    };
    match item {
        Item::Type(_) => true,
        Item::Spec(d) => {
            let names = names(&d.params);
            let open = !d.tparams.is_empty() || crate::poly::generic(&d.result) || d.params.iter().any(|p| matches!(&p.1, Type::Name(n, _) if crate::poly::generic(n)));
            open || matches!(d.result.as_str(), "[u8]" | "[u64]") || valued(&d.body, &names.iter().map(String::as_str).collect::<Vec<_>>())
        }
        Item::Fn(f) => {
            let names = names(&f.params);
            let names: Vec<&str> = names.iter().map(String::as_str).collect();
            let mut hit = f.params.iter().any(|p| matches!(&p.1, Type::Name(n, _) if crate::poly::generic(n)));
            let mut see = |e: &Expr| hit |= valued(e, &names);
            f.requires.iter().chain(&f.ensures).chain(&f.measure).for_each(&mut see);
            each(f.body.as_deref().unwrap_or(&[]), &mut see);
            hit
        }
        _ => false,
    }
}

pub(crate) fn sliced(sets: &[&[Item]]) -> bool {
    sets.iter().flat_map(|s| s.iter()).any(|i| match i {
        Item::Type(d) => d.variants.iter().any(|v| v.1.iter().any(|f| matches!(f.as_str(), "[u8]" | "[u64]"))),
        other => wanted(other),
    })
}

fn sum(line: u32, terms: Vec<Expr>) -> Expr {
    terms.into_iter().fold(at(line, ExprKind::Num(0)), |a, b| bin(line, "+", a, b))
}

#[derive(Default)]
struct Check<'a> {
    types: Vec<&'a TypeDef>,
    specs: HashMap<&'a str, &'a SpecDef>,
    lemmas: HashMap<&'a str, &'a FnDef>,
    vars: HashMap<String, (Ty, Option<ExprKind>)>,
    strict: bool,
    code: bool,
    side: Vec<Expr>,
}

pub fn check(known: &[Item], own: &[Item]) -> Res<Vec<Item>> {
    if !known.iter().chain(own).any(wanted) {
        return Ok(own.to_vec());
    }
    normalize(known, own)
}

fn context<'a>(known: impl IntoIterator<Item = &'a Item>) -> Check<'a> {
    let mut c = Check::default();
    c.types.extend(prelude());
    for item in known {
        match item {
            Item::Type(d) if c.data(&d.name).is_none() => c.types.push(d),
            Item::Spec(d) => drop(c.specs.insert(&d.name, d)),
            Item::Fn(f) if f.ghost => drop(c.lemmas.insert(&f.name, f)),
            _ => {}
        }
    }
    c
}

pub(crate) struct ProofArguments<'a>(std::cell::RefCell<Check<'a>>);

impl<'a> ProofArguments<'a> {
    pub(crate) fn new(known: &[&'a [Item]], params: &[(String, Type)]) -> Self {
        let mut check = context(known.iter().flat_map(|items| items.iter()));
        for (name, ty) in params {
            check.vars.insert(name.clone(), (check.ty(ty), None));
        }
        Self(std::cell::RefCell::new(check))
    }

    pub(crate) fn with_pattern(mut self, names: &[String], fields: &[String]) -> Self {
        self.0.get_mut().bind_pattern(names, fields);
        self
    }

    pub(crate) fn check(&self, expr: &Expr, expected: &Type) -> Res<()> {
        let mut check = self.0.borrow_mut();
        let (got, _) = check.walk(expr)?;
        check.side.clear();
        check.proof_argument(expr, &got, &check.ty(expected))
    }
}

pub(crate) fn normalize(known: &[Item], own: &[Item]) -> Res<Vec<Item>> {
    let mut c = context(known);
    let mut out = vec![];
    for item in own {
        match item {
            Item::Type(d) => c.declare(d)?,
            Item::Spec(d) => out.push(Item::Spec(c.spec_fn(d)?)),
            Item::Fn(f) => {
                out.push(Item::Fn(c.function(f)?));
                if f.ghost {
                    c.lemmas.insert(&f.name, f);
                }
            }
            other => out.push(other.clone()),
        }
    }
    Ok(out)
}

impl<'a> Check<'a> {
    fn data(&self, name: &str) -> Option<&'a TypeDef> {
        self.types.iter().find(|t| t.name == name).copied()
    }

    fn ty(&self, t: &Type) -> Ty {
        match t {
            Type::Slice(_, elem, _) => Ty::Slice(Some(elem.clone())),
            Type::Name(n, _) if n == "bool" => Ty::Bool,
            Type::Name(n, _) if matches!(n.as_str(), "[u8]" | "[u64]") => Ty::Slice(Some(n[1..n.len()-1].into())),
            Type::Name(n, _) if self.data(n).is_some() => Ty::Data(n.clone()),
            Type::Name(n, _) if crate::poly::generic(n) => Ty::Open,
            Type::Name(n, _) if ["int", "u8", "u16", "u32", "u64", "usize"].contains(&n.as_str()) => Ty::Nat,
            Type::Name(..) => Ty::Any,
        }
    }

    fn result(&self, t: &str) -> Ty {
        self.ty(&Type::Name(t.into(), None))
    }

    fn plain(&self, t: &Type) -> Type {
        match t {
            Type::Name(n, _) if self.data(n).is_some() || crate::poly::generic(n) => Type::Name("int".into(), None),
            other => other.clone(),
        }
    }

    fn declare(&mut self, d: &'a TypeDef) -> Res<()> {
        let line = d.line;
        match self.data(&d.name) {
            Some(old) if old.variants == d.variants => return Ok(()),
            Some(_) => return Err(format!("line {line}: the spec type {} is declared twice", d.name)),
            None => {}
        }
        if d.variants.is_empty() {
            return Err(format!("line {line}: the spec type {} needs at least one variant", d.name));
        }
        for (i, (v, fields)) in d.variants.iter().enumerate() {
            if d.variants[..i].iter().any(|w| w.0 == *v) {
                return Err(format!("line {line}: the variant {v} of {} appears twice", d.name));
            }
            for f in fields {
                if f != "int" && f != "bool" && f != "[u8]" && f != "[u64]" && *f != d.name && self.data(f).is_none() && !crate::poly::generic(f) {
                    return Err(format!("line {line}: a value of {}::{v} is a nat, a bool, a slice ([u8] or [u64]), a {} or an earlier spec type, and {f} is none of these", d.name, d.name));
                }
            }
        }
        if d.variants.iter().all(|v| v.1.contains(&d.name)) {
            return Err(format!("line {line}: every variant of {} holds a {}, so the type has no values; add a variant without one", d.name, d.name));
        }
        if let Some(f) = self.specs.keys().find(|f| f.starts_with(&format!("{}_", d.name))) {
            return Err(format!("line {line}: the spec type {} and the spec fn {f} would get the same name in the logic; rename one", d.name));
        }
        self.types.push(d);
        Ok(())
    }

    fn touched(&self, d: &SpecDef) -> bool {
        d.params.iter().any(|p| matches!(self.ty(&p.1), Ty::Data(_) | Ty::Open)) || matches!(self.result(&d.result), Ty::Data(_) | Ty::Slice(_) | Ty::Open)
    }

    fn mentions(&self, e: &Expr) -> bool {
        let any = |list: &[&Expr]| list.iter().any(|x| self.mentions(x));
        match &e.kind {
            ExprKind::Make(t, _, args) => self.data(t).is_some() || args.iter().any(|a| self.mentions(a)),
            ExprKind::Match(s, arms) => arms.iter().any(|a| self.data(&a.0.of).is_some() || self.mentions(&a.1)) || self.mentions(s),
            ExprKind::Call(f, args) => f.starts_with('#') || self.specs.get(f.as_str()).is_some_and(|d| self.touched(d)) || args.iter().any(|a| self.mentions(a)),
            ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => self.mentions(a),
            ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) | ExprKind::Part(_, a, b, _) => any(&[a, b]),
            ExprKind::If(a, b, c) | ExprKind::Quant(_, _, a, b, c) => any(&[a, b, c]),
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Var(_) | ExprKind::Old(_) => false,
        }
    }

    fn calls(&self, e: &Expr, f: &str) -> bool {
        let found = std::cell::Cell::new(false);
        crate::lower::rebuild(e, &|x| {
            if matches!(&x.kind, ExprKind::Call(g, _) if g == f) {
                found.set(true);
            }
            None
        });
        found.get()
    }

    fn spec_fn(&mut self, d: &'a SpecDef) -> Res<SpecDef> {
        let line = d.line;
        if let Some(t) = self.types.iter().find(|t| d.name.starts_with(&format!("{}_", t.name))) {
            return Err(format!("line {line}: the spec fn {} and the spec type {} would get the same name in the logic; rename one", d.name, t.name));
        }
        let slices: Vec<&str> = d.params.iter().filter(|p| matches!(p.1, Type::Slice(..))).map(|p| p.0.as_str()).collect();
        if !self.touched(d) && !self.mentions(&d.body) && !valued(&d.body, &slices) {
            self.specs.insert(&d.name, d);
            return Ok(d.clone());
        }
        self.vars.clear();
        for (x, t) in &d.params {
            let fine = match t {
                Type::Slice(false, ..) => true,
                Type::Name(n, None) => n == "int" || self.data(n).is_some() || crate::poly::generic(n),
                _ => false,
            };
            if !fine {
                return Err(format!("line {line}: the parameter {x} of the spec fn {} must be a nat, a slice (&[u8] or &[u64]) or a spec type", d.name));
            }
            if self.vars.insert(x.clone(), (self.ty(t), None)).is_some() {
                return Err(format!("line {line}: the spec fn {} has two parameters named {x}", d.name));
            }
        }
        let want = self.result(&d.result);
        if !matches!(want, Ty::Nat | Ty::Bool | Ty::Data(_) | Ty::Slice(_) | Ty::Open) || d.result.starts_with('u') {
            return Err(format!("line {line}: the result of the spec fn {} must be nat, bool, a slice ([u8] or [u64]) or a spec type, not {}", d.name, d.result));
        }
        if d.measure.is_none() && self.calls(&d.body, &d.name) {
            return Err(format!("line {line}: the spec fn {} calls itself, so it needs `decreases` with one of its parameters", d.name));
        }
        if let Some(m) = &d.measure {
            if !matches!(&m.kind, ExprKind::Var(x) if d.params.iter().any(|p| p.0 == *x)) {
                return Err(format!("line {}: `decreases` of the spec fn {} must name one of its parameters", m.line, d.name));
            }
        }
        self.specs.insert(&d.name, d);
        (self.strict, self.code) = (true, false);
        let (got, _) = self.walk(&d.body)?;
        self.side.clear();
        self.strict = false;
        if !fits(&got, &want) {
            return Err(format!("line {}: the body of {} is {}, but its result is {}", d.body.line, d.name, say(&got), say(&want)));
        }
        let body = match want {
            Ty::Bool => ExprKind::Bool(true),
            _ => ExprKind::Num(0),
        };
        Ok(SpecDef {
            params: d.params.iter().map(|(x, t)| (x.clone(), self.plain(t))).collect(),
            result: if matches!(want, Ty::Bool | Ty::Slice(_)) { d.result.clone() } else { "int".into() },
            measure: None,
            body: at(line, body),
            ..d.clone()
        })
    }

    fn function(&mut self, f: &'a FnDef) -> Res<FnDef> {
        let line = f.line;
        self.vars.clear();
        (self.strict, self.code) = (false, false);
        for (x, t) in &f.params {
            if let (false, Some(n)) = (f.ghost, named(t).filter(|n| self.data(n).is_some())) {
                return Err(format!(
                    "line {line}: a spec type cannot be the type of a parameter of code ({x}: {n} in {}); it lives only in specifications",
                    f.name
                ));
            }
            self.vars.insert(x.clone(), (self.ty(t), None));
        }
        if let Some((x, t)) = &f.result {
            if let Some(n) = named(t).filter(|n| self.data(n).is_some()) {
                return Err(format!("line {line}: a spec type cannot be the result of code ({x}: {n} in {}); it lives only in specifications", f.name));
            }
        }
        if let Some(m) = &f.measure {
            if matches!(self.walk(m)?.0, Ty::Data(_) | Ty::Open) && !f.ghost {
                return Err(format!("line {}: a fn can count down a number only, not a spec type, for now", m.line));
            }
            self.side.clear();
        }
        let requires = self.clauses(&f.requires)?;
        let body = f.body.as_ref().map(|b| self.block(b, f)).transpose()?;
        if let Some((x, t)) = &f.result {
            self.vars.insert(x.clone(), (self.ty(t), None));
        }
        let ensures = self.clauses(&f.ensures)?;
        let params = f.params.iter().map(|(x, t)| (x.clone(), self.plain(t))).collect();
        Ok(FnDef { params, requires, ensures, body, ..f.clone() })
    }

    fn clauses(&mut self, list: &[Expr]) -> Res<Vec<Expr>> {
        list.iter().map(|e| self.clause(e)).collect()
    }

    fn clause(&mut self, e: &Expr) -> Res<Expr> {
        let from = self.side.len();
        let (t, x) = self.walk(e)?;
        if !fits(&t, &Ty::Bool) {
            return Err(format!("line {}: {} where a condition is wanted", e.line, say(&t)));
        }
        Ok(self.side.split_off(from).into_iter().fold(x, |x, s| bin(e.line, "&&", x, s)))
    }

    fn value(&mut self, e: &Expr) -> Res<Expr> {
        let code = std::mem::replace(&mut self.code, true);
        let got = self.walk(e);
        self.code = code;
        let (t, x) = got?;
        match t {
            Ty::Data(t) => Err(format!("line {}: a {t} is a value of a spec type, and code cannot hold one", e.line)),
            Ty::Open => Err(format!("line {}: this is a value of a generic spec type, and code cannot hold one", e.line)),
            _ => Ok(x),
        }
    }

    fn bind_pattern(&mut self, names: &[String], fields: &[String]) {
        for (name, field) in names.iter().zip(fields) {
            if name != "_" {
                self.vars.insert(name.clone(), (self.result(field), None));
            }
        }
    }

    fn block(&mut self, body: &[Stmt], f: &FnDef) -> Res<Vec<Stmt>> {
        let mut out = vec![];
        let mut locals = vec![];
        for s in body {
            let line = s.line;
            let kind = match &s.kind {
                StmtKind::Let(m, x, ty, e) => {
                    if let Some(t) = ty.as_ref().filter(|t| !f.ghost && self.data(t).is_some()) {
                        return Err(format!("line {line}: a spec type cannot be the type of a local of code ({x}: {t}); it lives only in specifications"));
                    }
                    if f.ghost {
                        let (t, v) = self.walk(e)?;
                        self.side.clear();
                        let v = if matches!(t, Ty::Slice(_)) {
                            if ty.is_some() || *m {
                                return Err(format!("line {line}: bind a logical sequence with let and omit the type annotation"));
                            }
                            e.clone()
                        } else {
                            v
                        };
                        locals.push((x, self.vars.insert(x.clone(), (t, None))));
                        StmtKind::Let(*m, x.clone(), ty.clone(), v)
                    } else {
                        StmtKind::Let(*m, x.clone(), ty.clone(), self.value(e)?)
                    }
                }
                StmtKind::Assign(x, e) => StmtKind::Assign(x.clone(), self.value(e)?),
                StmtKind::Store(x, i, e) => StmtKind::Store(x.clone(), self.value(i)?, self.value(e)?),
                StmtKind::Return(e) => StmtKind::Return(self.value(e)?),
                StmtKind::If(c, a, b) => {
                    let c = if f.ghost { self.clause(c)? } else { self.value(c)? };
                    StmtKind::If(c, self.block(a, f)?, self.block(b, f)?)
                }
                StmtKind::While(c, invs, m, b) => {
                    let c = self.value(c)?;
                    let invs = self.clauses(invs)?;
                    let (t, m) = self.walk(m)?;
                    self.side.clear();
                    if matches!(t, Ty::Data(_)) {
                        return Err(format!("line {line}: a loop can count down a number only, not a spec type"));
                    }
                    StmtKind::While(c, invs, m, self.block(b, f)?)
                }
                StmtKind::Assert(e) => StmtKind::Assert(self.clause(e)?),
                StmtKind::Call(g, args) if f.ghost => {
                    let target = if *g == f.name { Some(f) } else { self.lemmas.get(g.as_str()).copied() };
                    let mut list = vec![];
                    if self.specs.contains_key(g.as_str()) {
                        self.walk(&at(line, ExprKind::Call(g.clone(), args.clone())))?;
                    }
                    for (i, a) in args.iter().enumerate() {
                        let (t, mut x) = self.walk(a)?;
                        if let Some((_, ty)) = target.and_then(|d| d.params.get(i)) {
                            let want = self.ty(ty);
                            self.proof_argument(a, &t, &want)?;
                            if matches!(want, Ty::Slice(_)) {
                                x = a.clone();
                            }
                        }
                        list.push(if matches!(t, Ty::Data(_) | Ty::Open) { at(a.line, ExprKind::Num(0)) } else { x });
                    }
                    self.side.clear();
                    StmtKind::Call(g.clone(), list)
                }
                StmtKind::Call(g, args) => StmtKind::Call(g.clone(), args.iter().map(|a| self.value(a)).collect::<Res<_>>()?),
                StmtKind::Match(_, arms) if f.ghost && arms.iter().any(|a| self.data(&a.0.of).is_some()) => {
                    let outer = self.vars.clone();
                    for (p, body) in arms {
                        if let Some((_, fields)) = self.data(&p.of).and_then(|d| d.variants.iter().find(|v| v.0 == p.variant)) {
                            self.bind_pattern(&p.binds, fields);
                            self.block(body, f)?;
                            self.vars.clone_from(&outer);
                        }
                    }
                    continue;
                }
                other => other.clone(),
            };
            out.push(Stmt { line, kind });
        }
        for (name, previous) in locals.into_iter().rev() {
            match previous {
                Some(old) => self.vars.insert(name.clone(), old),
                None => self.vars.remove(name),
            };
        }
        Ok(out)
    }

    fn join(&self, line: u32, a: Ty, b: Ty) -> Res<Ty> {
        match (a, b) {
            (a, b) if a == b => Ok(a),
            (Ty::Slice(None), t @ Ty::Slice(_)) | (t @ Ty::Slice(_), Ty::Slice(None)) => Ok(t),
            (Ty::Open, _) | (_, Ty::Open) => Ok(Ty::Open),
            (Ty::Any, t) | (t, Ty::Any) if !matches!(t, Ty::Data(_)) => Ok(t),
            (a, b) => Err(format!("line {line}: one case gives {} and another gives {}", say(&a), say(&b))),
        }
    }

    fn proof_argument(&self, e: &Expr, got: &Ty, want: &Ty) -> Res<()> {
        if !fits(got, want) || matches!(want, Ty::Slice(_)) && !matches!(got, Ty::Slice(_)) {
            return Err(format!("line {}: the proof argument is {}, expected {}", e.line, say(got), say(want)));
        }
        Ok(())
    }

    fn want(&mut self, e: &Expr, want: &Ty, what: &str) -> Res<Expr> {
        let (t, x) = self.walk(e)?;
        match fits(&t, want) {
            true => Ok(x),
            false => Err(format!("line {}: {what} is {}, where {} is wanted", e.line, say(&t), say(want))),
        }
    }

    fn spec_only<T>(&self, line: u32) -> Res<T> {
        Err(format!("line {line}: a spec type can be used only in a specification (requires, ensures, invariant, assert, spec fn), not in code"))
    }

    fn walk(&mut self, e: &Expr) -> Res<(Ty, Expr)> {
        let line = e.line;
        let same = |kind| at(line, kind);
        Ok(match &e.kind {
            ExprKind::Num(_) => (Ty::Nat, e.clone()),
            ExprKind::Bool(_) => (Ty::Bool, e.clone()),
            ExprKind::Var(x) => match self.vars.get(x) {
                Some((t, None)) => (t.clone(), e.clone()),
                Some((t, Some(kind))) => (t.clone(), same(kind.clone())),
                None if self.strict => return Err(format!("line {line}: unknown name {x}")),
                None => (Ty::Any, e.clone()),
            },
            ExprKind::Old(x) => match self.vars.get(x) {
                Some((t @ Ty::Slice(_), None)) => (t.clone(), e.clone()),
                _ => (Ty::Any, e.clone()),
            },
            ExprKind::Len(a) => {
                let (t, a) = self.walk(a)?;
                if !fits(&t, &Ty::Slice(None)) {
                    return Err(format!("line {}: what .len() is taken of is {}, where a slice is wanted", a.line, say(&t)));
                }
                match matches!(t, Ty::Slice(_)) && !plain(&a) {
                    true => (Ty::Nat, a),
                    false => (Ty::Nat, same(ExprKind::Len(Box::new(a)))),
                }
            }
            ExprKind::Index(a, i) => {
                let (t, a) = self.walk(a)?;
                if !fits(&t, &Ty::Slice(None)) {
                    return Err(format!("line {}: what is indexed is {}, where a slice is wanted", a.line, say(&t)));
                }
                let i = self.want(i, &Ty::Nat, "an index")?;
                match matches!(t, Ty::Slice(_)) && !plain(&a) {
                    true => (Ty::Nat, bin(line, "+", a, i)),
                    false => (if self.strict { Ty::Nat } else { Ty::Any }, same(ExprKind::Index(Box::new(a), Box::new(i)))),
                }
            }
            ExprKind::Not(a) => {
                let a = self.want(a, &Ty::Bool, "what ! is applied to")?;
                (Ty::Bool, same(ExprKind::Not(Box::new(a))))
            }
            ExprKind::Neg(a) => {
                let a = self.want(a, &Ty::Nat, "what - is applied to")?;
                (Ty::Nat, same(ExprKind::Neg(Box::new(a))))
            }
            ExprKind::Cast(a, t) => {
                let a = self.want(a, &Ty::Nat, "what is cast")?;
                (Ty::Nat, same(ExprKind::Cast(Box::new(a), t.clone())))
            }
            ExprKind::Part(x, a, b, write) => {
                let a = self.want(a, &Ty::Nat, "a bound")?;
                let b = self.want(b, &Ty::Nat, "a bound")?;
                let t = self.vars.get(x).map(|v| v.0.clone()).unwrap_or(Ty::Any);
                (t, same(ExprKind::Part(x.clone(), Box::new(a), Box::new(b), *write)))
            }
            ExprKind::Bin(op, a, b) if ["==", "!="].contains(op) => {
                let (ta, xa) = self.walk(a)?;
                let (tb, xb) = self.walk(b)?;
                if !fits(&ta, &tb) {
                    return Err(format!("line {line}: {op} between {} and {}", say(&ta), say(&tb)));
                }
                let (xa, xb) = match matches!(ta, Ty::Slice(_)) || matches!(tb, Ty::Slice(_)) {
                    true if self.code => return Err(format!("line {line}: two slices can be compared with {op} only in a specification, not in code")),
                    true => (flat(xa), flat(xb)),
                    false => (xa, xb),
                };
                (Ty::Bool, same(ExprKind::Bin(op, Box::new(xa), Box::new(xb))))
            }
            ExprKind::Bin(op, a, b) => {
                let (side, out) = match *op {
                    "&&" | "||" | "==>" | "<==>" => (Ty::Bool, Ty::Bool),
                    "<" | "<=" | ">" | ">=" => (Ty::Nat, Ty::Bool),
                    _ => (Ty::Nat, Ty::Nat),
                };
                let what = format!("a side of {op}");
                let (a, b) = (self.want(a, &side, &what)?, self.want(b, &side, &what)?);
                (out, same(ExprKind::Bin(op, Box::new(a), Box::new(b))))
            }
            ExprKind::If(c, a, b) => {
                let c = self.want(c, &Ty::Bool, "the condition of if")?;
                let (ta, xa) = self.walk(a)?;
                let (tb, xb) = self.walk(b)?;
                let t = self.join(line, ta, tb)?;
                if matches!(t, Ty::Data(_) | Ty::Slice(_) | Ty::Open) {
                    self.side.push(c);
                    match t {
                        Ty::Slice(_) => (t, sum(line, vec![flat(xa), flat(xb)])),
                        _ => (t, sum(line, vec![xa, xb])),
                    }
                } else {
                    (t, same(ExprKind::If(Box::new(c), Box::new(xa), Box::new(xb))))
                }
            }
            ExprKind::Quant(_, _, lo, hi, _) if matches!(&lo.kind, ExprKind::Call(f, _) if f.starts_with("#ty:")) => {
                if self.code {
                    return self.spec_only(line);
                }
                match (&lo.kind, &hi.kind) {
                    (ExprKind::Call(f, _), ExprKind::Num(1)) => (self.result(&f[4..]), same(ExprKind::Num(0))),
                    _ => (Ty::Bool, same(ExprKind::Bool(true))),
                }
            }
            ExprKind::Quant(all, x, lo, hi, body) => {
                let lo = self.want(lo, &Ty::Nat, "a bound")?;
                let hi = self.want(hi, &Ty::Nat, "a bound")?;
                let old = self.vars.insert(x.clone(), (Ty::Nat, None));
                let body = self.clause(body);
                match old {
                    Some(v) => self.vars.insert(x.clone(), v),
                    None => self.vars.remove(x),
                };
                (Ty::Bool, same(ExprKind::Quant(*all, x.clone(), Box::new(lo), Box::new(hi), Box::new(body?))))
            }
            ExprKind::Call(f, _) if f.starts_with('#') && !["#nil", "#push", "#cat", "#sub", "#put"].contains(&f.as_str()) => {
                if self.code {
                    return Err(format!("line {line}: sets, maps, Seq values and functions are for specifications only (requires, ensures, invariant, assert, spec fn), not code"));
                }
                match f.as_str() {
                    "#set_in" | "#set_subset" | "#set_eq" | "#map_eq" | "#gs_eq" => (Ty::Bool, same(ExprKind::Bool(true))),
                    "#gs_len" => (Ty::Nat, same(ExprKind::Num(0))),
                    _ => (Ty::Open, same(ExprKind::Num(0))),
                }
            }
            ExprKind::Call(f, args) if f.starts_with('#') => {
                if self.code {
                    return Err(format!("line {line}: a slice can be built only in a specification (requires, ensures, invariant, assert, spec fn), not in code"));
                }
                let (what, count) = match f.as_str() {
                    "#nil" => ("[]", 0),
                    "#push" => (".push(x)", 2),
                    "#cat" => (".concat(t)", 2),
                    "#put" => (".put(i, x)", 3),
                    _ => ("[a..b]", 3),
                };
                if args.len() != count {
                    return Err(format!("line {line}: {what} takes {count} arguments"));
                }
                let mut ty = Ty::Slice(None);
                let mut terms = vec![];
                for (i, a) in args.iter().enumerate() {
                    if i == 0 || f == "#cat" {
                        let (t, value) = self.walk(a)?;
                        if !fits(&t, &ty) {
                            return Err(format!("line {}: part {} of {what} is {}, expected {}", a.line, i + 1, say(&t), say(&ty)));
                        }
                        ty = self.join(line, ty, t)?;
                        terms.push(flat(value));
                    } else {
                        let part = match (f.as_str(), i) {
                            ("#sub", 1) => "range start".into(),
                            ("#sub", 2) => "range end".into(),
                            _ => format!("part {} of {what}", i + 1),
                        };
                        terms.push(self.want(a, &Ty::Nat, &part)?);
                    }
                }
                (ty, sum(line, terms))
            }
            ExprKind::Call(f, args) => {
                let Some(d) = self.specs.get(f.as_str()).copied() else {
                    if self.strict {
                        return Err(format!("line {line}: {f} is not a spec fn declared before this line"));
                    }
                    let mut list = vec![];
                    for a in args {
                        let (t, x) = self.walk(a)?;
                        if let Ty::Data(t) = t {
                            return Err(format!("line {}: a {t} cannot be passed to {f}, which is not a spec fn", a.line));
                        }
                        list.push(x);
                    }
                    return Ok((Ty::Any, same(ExprKind::Call(f.clone(), list))));
                };
                let touched = self.touched(d);
                if touched && self.code {
                    return self.spec_only(line);
                }
                if (touched || self.strict) && args.len() != d.params.len() {
                    return Err(format!("line {line}: {f} takes {} arguments, not {}", d.params.len(), args.len()));
                }
                let (mut list, mut built) = (vec![], false);
                for (i, a) in args.iter().enumerate() {
                    let want = d.params.get(i).map_or(Ty::Any, |p| self.ty(&p.1));
                    let x = self.want(a, &want, &format!("argument {} of {f}", i + 1))?;
                    built |= matches!(want, Ty::Slice(_)) && !plain(&x);
                    list.push(x);
                }
                let out = self.result(&d.result);
                if !built && !matches!(out, Ty::Slice(_)) {
                    return Ok((out, same(ExprKind::Call(f.clone(), list))));
                }
                if args.len() != d.params.len() {
                    return Err(format!("line {line}: {f} takes {} arguments, not {}", d.params.len(), args.len()));
                }
                let mut terms = vec![];
                for (x, p) in list.into_iter().zip(&d.params) {
                    match self.ty(&p.1) {
                        Ty::Slice(_) => terms.push(flat(x)),
                        _ => terms.push(x),
                    }
                }
                match out {
                    Ty::Bool => (out, terms.into_iter().fold(same(ExprKind::Bool(true)), |x, n| bin(line, "&&", x, bin(line, "==", n.clone(), n)))),
                    _ => (out, sum(line, terms)),
                }
            }
            ExprKind::Make(t, v, args) => {
                let Some(d) = self.data(t) else {
                    if self.strict && t != "{}" {
                        return Err(format!("line {line}: {t} is not a spec type declared before this line"));
                    }
                    let mut list = vec![];
                    for a in args {
                        let (got, x) = self.walk(a)?;
                        if let Ty::Data(got) = got {
                            return Err(format!("line {}: a {got} is a value of a spec type, and code cannot hold one", a.line));
                        }
                        list.push(x);
                    }
                    return Ok((Ty::Any, same(ExprKind::Make(t.clone(), v.clone(), list))));
                };
                if self.code {
                    return self.spec_only(line);
                }
                let Some((_, fields)) = d.variants.iter().find(|w| w.0 == *v) else {
                    return Err(format!("line {line}: the spec type {t} has no variant {v}"));
                };
                if fields.len() != args.len() {
                    return Err(format!("line {line}: {t}::{v} holds {} value(s), and {} are given", fields.len(), args.len()));
                }
                let mut terms = vec![];
                for (i, (a, f)) in args.iter().zip(fields).enumerate() {
                    let want = self.result(f);
                    let x = self.want(a, &want, &format!("value {} of {t}::{v}", i + 1))?;
                    match want {
                        Ty::Bool => self.side.push(x),
                        Ty::Slice(_) => terms.push(flat(x)),
                        _ => terms.push(x),
                    }
                }
                (Ty::Data(t.clone()), sum(line, terms))
            }
            ExprKind::Match(s, arms) => {
                let Some(d) = arms.iter().find_map(|a| self.data(&a.0.of)) else {
                    if self.strict {
                        return Err(format!("line {line}: this match is not on a spec type; write the patterns as Type::Variant(..)"));
                    }
                    let (_, s) = self.walk(s)?;
                    let mut list = vec![];
                    for (p, body) in arms {
                        list.push((p.clone(), self.walk(body)?.1));
                    }
                    return Ok((Ty::Any, same(ExprKind::Match(Box::new(s), list))));
                };
                if self.code {
                    return self.spec_only(line);
                }
                let s = self.want(s, &Ty::Data(d.name.clone()), "what is matched")?;
                let mut seen: Vec<&str> = vec![];
                let mut result: Option<Ty> = None;
                let mut parts = vec![];
                for (p, body) in arms {
                    if p.of != d.name {
                        return Err(format!("line {}: the pattern {} is not written as {}::{}", body.line, p.variant, d.name, p.variant));
                    }
                    let Some((v, fields)) = d.variants.iter().find(|w| w.0 == p.variant) else {
                        return Err(format!("line {}: the spec type {} has no variant {}", body.line, d.name, p.variant));
                    };
                    if seen.contains(&v.as_str()) {
                        return Err(format!("line {}: the variant {v} has two arms", body.line));
                    }
                    seen.push(v);
                    if fields.len() != p.binds.len() {
                        return Err(format!("line {}: {}::{v} holds {} value(s), and the pattern names {}", body.line, d.name, fields.len(), p.binds.len()));
                    }
                    let mut saved = vec![];
                    for (b, f) in p.binds.iter().zip(fields).filter(|(b, _)| *b != "_") {
                        if saved.iter().any(|(x, _)| x == b) || self.vars.contains_key(b) {
                            return Err(format!("line {}: the name {b} in the pattern is already in use", body.line));
                        }
                        let t = self.result(f);
                        let stand = if t == Ty::Bool { ExprKind::Bool(true) } else { ExprKind::Num(0) };
                        saved.push((b.clone(), self.vars.insert(b.clone(), (t, Some(stand)))));
                    }
                    let got = self.walk(body);
                    for (b, _) in saved {
                        self.vars.remove(&b);
                    }
                    let (t, x) = got?;
                    result = Some(match result {
                        Some(r) => self.join(body.line, r, t)?,
                        None => t,
                    });
                    parts.push(x);
                }
                if let Some((v, _)) = d.variants.iter().find(|w| !seen.contains(&w.0.as_str())) {
                    return Err(format!("line {line}: this match has no arm for {}::{v}", d.name));
                }
                let t = result.unwrap_or(Ty::Any);
                let x = match t {
                    Ty::Bool => parts.into_iter().fold(bin(line, "==", s.clone(), s), |x, p| bin(line, "&&", x, p)),
                    _ => sum(line, std::iter::once(s).chain(parts.into_iter().map(|p| if matches!(t, Ty::Slice(_)) { flat(p) } else { p })).collect()),
                };
                (t, x)
            }
        })
    }
}
