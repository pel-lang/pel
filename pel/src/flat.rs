use crate::syntax::{Expr, ExprKind, FnDef, Item, Passing, SpecDef, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::HashMap;

pub type Structs = Vec<(String, Vec<(String, Type)>)>;
type Env = HashMap<String, String>;

thread_local! {
    static SHOWN: std::cell::RefCell<HashMap<String, String>> = std::cell::RefCell::new(HashMap::new());
    static SHAPES: std::cell::RefCell<HashMap<String, Vec<Option<String>>>> = std::cell::RefCell::new(HashMap::new());
    static MODES: std::cell::RefCell<HashMap<String, Vec<Passing>>> = std::cell::RefCell::new(HashMap::new());
    static RETURNS: std::cell::RefCell<HashMap<String, String>> = std::cell::RefCell::new(HashMap::new());
    static ARRAYS: std::cell::RefCell<HashMap<(u32, String), (String, usize)>> = std::cell::RefCell::new(HashMap::new());
}

pub(crate) fn reset() {
    SHOWN.with_borrow_mut(HashMap::clear);
    SHAPES.with_borrow_mut(HashMap::clear);
    MODES.with_borrow_mut(HashMap::clear);
    RETURNS.with_borrow_mut(HashMap::clear);
    ARRAYS.with_borrow_mut(HashMap::clear);
}

pub fn array(line: u32, name: &str, elem: &str, n: usize) {
    ARRAYS.with(|m| m.borrow_mut().insert((line, name.to_string()), (elem.to_string(), n)));
}

pub fn shown(name: &str) -> String {
    SHOWN.with(|m| m.borrow().get(name).cloned()).unwrap_or_else(|| name.to_string())
}

enum Found {
    Plain(String),
    Leaf(String),
    Whole(String, String),
    Cell(String, usize),
    Ref(String, String),
    Many(String, String, Option<usize>),
    Column(String, String, usize),
    Sub(String, String, usize, String, bool),
    Packed(String, String, usize, String),
    Bits(String, String, usize),
}

struct Flat<'a> {
    structs: &'a Structs,
    shapes: HashMap<String, Vec<Option<String>>>,
    modes: HashMap<String, Vec<Passing>>,
    memory: std::cell::RefCell<Vec<String>>,
    returns: HashMap<String, String>,
    ret: std::cell::RefCell<Option<(String, String)>>,
    logic: std::cell::Cell<bool>,
    alias: std::cell::RefCell<HashMap<String, String>>,
    temps: std::cell::Cell<usize>,
}

fn is_seq(t: &Type) -> bool {
    matches!(t, Type::Slice(_, e, _) if !e.starts_with('&') && !e.starts_with('['))
}

fn zero(line: u32) -> StmtKind {
    StmtKind::Return(Expr { line, kind: ExprKind::Num(0) })
}

fn filled(body: Vec<Stmt>) -> Vec<Stmt> {
    body.into_iter()
        .map(|s| {
            let kind = match s.kind {
                StmtKind::ReturnUnit => zero(s.line),
                StmtKind::If(c, a, b) => StmtKind::If(c, filled(a), filled(b)),
                StmtKind::While(c, i, m, b) => StmtKind::While(c, i, m, filled(b)),
                other => other,
            };
            Stmt { line: s.line, kind }
        })
        .collect()
}

pub fn unit(items: Vec<Item>) -> Vec<Item> {
    items
        .into_iter()
        .map(|item| match item {
            Item::Fn(f) if f.result.is_none() && !f.ghost => {
                let body = f.body.map(|b| {
                    let mut b = filled(b);
                    if !crate::lower::must_return(&b) {
                        let line = b.last().map(|s| s.line).unwrap_or(f.line);
                        b.push(Stmt { line, kind: zero(line) });
                    }
                    b
                });
                let result = Some(("pel__r".to_string(), Type::Name("u64".into(), None)));
                Item::Fn(FnDef { result, body, ..f })
            }
            other => other,
        })
        .collect()
}

pub fn flatten(items: Vec<Item>, structs: &Structs) -> Res<Vec<Item>> {
    if structs.is_empty() {
        return Ok(items);
    }
    let mut flat = Flat { structs, shapes: HashMap::new(), modes: HashMap::new(), memory: Default::default(), returns: HashMap::new(), ret: Default::default(), logic: Default::default(), alias: Default::default(), temps: Default::default() };
    for item in &items {
        let Item::Fn(f) = item else { continue };
        let Some((_, Type::Name(t, _))) = &f.result else { continue };
        if structs.iter().any(|d| d.0 == *t) {
            RETURNS.with(|all| all.borrow_mut().insert(f.name.clone(), t.clone()));
        }
    }
    flat.returns = RETURNS.with(|all| all.borrow().clone());
    for item in &items {
        let (name, params) = match item {
            Item::Fn(f) => (&f.name, &f.params),
            Item::Spec(s) => (&s.name, &s.params),
            _ => continue,
        };
        flat.shapes.insert(name.clone(), params.iter().map(|(_, t)| flat.named(t)).collect());
        let modes = params.iter().map(|(_, t)| match t {
            Type::Slice(write, ..) => Passing::Slice(*write),
            Type::Name(..) => Passing::Value,
        }).collect();
        MODES.with_borrow_mut(|all| all.insert(name.clone(), modes));
    }
    flat.modes = MODES.with_borrow(Clone::clone);
    SHAPES.with(|all| {
        let mut all = all.borrow_mut();
        for (name, shape) in &flat.shapes {
            all.insert(name.clone(), shape.clone());
        }
        for (name, shape) in all.iter() {
            if !flat.shapes.contains_key(name) && shape.iter().any(|s| s.as_ref().is_some_and(|s| s.starts_with('&') || s.starts_with('['))) {
                flat.shapes.insert(name.clone(), shape.clone());
            }
        }
    });
    items
        .into_iter()
        .map(|item| match item {
            Item::Fn(f) => Ok(Item::Fn(flat.function(f)?)),
            Item::Spec(s) => Ok(Item::Spec(flat.spec(s)?)),
            other => Ok(other),
        })
        .collect()
}

impl Flat<'_> {
    fn named(&self, t: &Type) -> Option<String> {
        match t {
            Type::Name(s, _) if self.structs.iter().any(|d| d.0 == *s) => Some(s.clone()),
            Type::Slice(_, s, _) if s.starts_with('&') || s.starts_with('[') => Some(s.clone()),
            _ => None,
        }
    }

    fn flat(&self, s: &str) -> Vec<(String, Type)> {
        let mut out = vec![];
        for (f, t) in self.fields(s) {
            if is_seq(t) {
                continue;
            }
            match self.named(t).filter(|n| !n.starts_with('&') && !n.starts_with('[')) {
                Some(inner) => out.extend(self.flat(&inner).into_iter().map(|(g, u)| (format!("{f}.{g}"), u))),
                None => out.push((f.clone(), t.clone())),
            }
        }
        out
    }

    fn order(&self, s: &str) -> Vec<(String, bool)> {
        let mut out = vec![];
        for (f, t) in self.fields(s) {
            match self.named(t).filter(|n| !n.starts_with('&') && !n.starts_with('[')) {
                Some(inner) => out.extend(self.order(&inner).into_iter().map(|(g, b)| (format!("{f}.{g}"), b))),
                None => out.push((f.clone(), is_seq(t))),
            }
        }
        out
    }

    fn seqs(&self, s: &str) -> Vec<String> {
        self.order(s).into_iter().filter(|o| o.1).map(|o| o.0).collect()
    }

    fn seq_type(&self, s: &str, path: &str) -> Option<Type> {
        let (head, rest) = match path.split_once('.') {
            Some((h, r)) => (h, Some(r)),
            None => (path, None),
        };
        let (_, t) = self.fields(s).iter().find(|(g, _)| g == head)?;
        match rest {
            None => Some(t.clone()).filter(is_seq),
            Some(r) => self.seq_type(&self.named(t)?, r),
        }
    }

    fn seqname(&self, base: &str, path: &str) -> String {
        let n = format!("{base}_{}", path.replace('.', "_"));
        self.alias.borrow().get(&n).cloned().unwrap_or(n)
    }

    pub fn packed(&self, s: &str) -> Option<Vec<(u32, u32)>> {
        if !self.seqs(s).is_empty() {
            return None;
        }
        let mut out = vec![];
        let mut at = 0u32;
        for j in 0..self.flat(s).len() {
            let bits = match self.small(s, j) {
                Some((_, l)) => (128 - (l - 1).leading_zeros()).max(1),
                None => 64,
            };
            out.push((at, bits));
            at += bits;
        }
        (at <= 64 && !out.is_empty()).then_some(out)
    }

    fn unpack(&self, s: &str, t: Expr, j: usize) -> Expr {
        let line = t.line;
        let Some(bits) = self.packed(s) else { return t };
        let (o, b) = bits[j];
        let num = |n: i128| Box::new(Expr { line, kind: ExprKind::Num(n) });
        let mut e = t;
        if o > 0 {
            e = Expr { line, kind: ExprKind::Bin("/", Box::new(e), num(1i128 << o)) };
        }
        if j + 1 < bits.len() {
            e = Expr { line, kind: ExprKind::Bin("%", Box::new(e), num(1i128 << b)) };
        }
        self.read(s, j, e)
    }

    fn pack(&self, s: &str, list: Vec<Expr>, line: u32, out: &mut Vec<Stmt>) -> Expr {
        let bits = self.packed(s).unwrap_or_default();
        let num = |n: i128| Box::new(Expr { line, kind: ExprKind::Num(n) });
        let mut acc: Option<Expr> = None;
        for (j, value) in list.into_iter().enumerate() {
            let value = match (self.small(s, j), value.kind) {
                (Some((t, _)), ExprKind::Bool(b)) if t == "bool" => Expr { line, kind: ExprKind::Num(b as i128) },
                (Some((t, _)), kind) if t == "bool" => {
                    let k = self.temps.replace(self.temps.get() + 1);
                    let name = format!("pel__b{k}");
                    out.push(Stmt { line, kind: StmtKind::Let(true, name.clone(), Some("u64".into()), *num(0)) });
                    let set = Stmt { line, kind: StmtKind::Assign(name.clone(), *num(1)) };
                    out.push(Stmt { line, kind: StmtKind::If(Expr { line, kind }, vec![set], vec![]) });
                    Expr { line, kind: ExprKind::Var(name) }
                }
                (_, kind) => self.write(s, j, Expr { line, kind }),
            };
            let (o, _) = bits[j];
            let term = match o {
                0 => value,
                _ => Expr { line, kind: ExprKind::Bin("*", Box::new(value), num(1i128 << o)) },
            };
            acc = Some(match acc {
                None => term,
                Some(a) => Expr { line, kind: ExprKind::Bin("+", Box::new(a), Box::new(term)) },
            });
        }
        acc.unwrap_or(*num(0))
    }

    fn aliased(&self, n: String) -> String {
        self.alias.borrow().get(&n).cloned().unwrap_or(n)
    }

    fn bind(&self, name: String, value: &Expr, line: u32) -> Res<()> {
        let ExprKind::Var(v) = &value.kind else {
            return Err(format!("line {line}: the slice field {} needs the name of a slice", shown(&name)));
        };
        if v.contains('.') {
            return Err(format!("line {line}: the slice field {} needs the name of a slice", shown(&name)));
        }
        self.alias.borrow_mut().insert(name, v.clone());
        Ok(())
    }

    fn mixed(&self, s: &str, base: &str, prefix: &str, old: bool, read: &dyn Fn(usize) -> Expr, line: u32) -> Vec<Expr> {
        let mut out = vec![];
        let mut j = 0;
        for (p, seq) in self.order(s) {
            if seq {
                let path = if prefix.is_empty() { p } else { format!("{prefix}.{p}") };
                let n = self.seqname(base, &path);
                out.push(Expr { line, kind: if old { ExprKind::Old(n) } else { ExprKind::Var(n) } });
            } else {
                out.push(read(j));
                j += 1;
            }
        }
        out
    }

    fn equal(&self, s: &str, a: Vec<Expr>, b: Vec<Expr>, line: u32) -> Expr {
        let and = |x: Expr, y: Expr| Expr { line, kind: ExprKind::Bin("&&", Box::new(x), Box::new(y)) };
        let eq = |x: &Expr, y: &Expr| Expr { line, kind: ExprKind::Bin("==", Box::new(x.clone()), Box::new(y.clone())) };
        let pairs: Vec<Expr> = a.iter().zip(&b).map(|(x, y)| eq(x, y)).collect();
        let Some(arity) = crate::tags::arities(s) else {
            return pairs.into_iter().reduce(and).unwrap_or(Expr { line, kind: ExprKind::Bool(true) });
        };
        let slot = |p: &str| p.split('.').next().and_then(|h| h.strip_prefix("pel__p")).and_then(|n| n.parse::<usize>().ok());
        let leaves: Vec<Option<usize>> = self.order(s).iter().map(|(p, _)| slot(p)).collect();
        let tag = leaves.iter().position(|l| l.is_none()).unwrap_or(0);
        let mut out = pairs[tag].clone();
        for (v, k) in arity.iter().enumerate() {
            let used: Vec<Expr> = leaves.iter().enumerate().filter(|(_, l)| l.is_some_and(|j| j < *k)).map(|(i, _)| pairs[i].clone()).collect();
            let Some(same) = used.into_iter().reduce(and) else { continue };
            let other = Expr { line, kind: ExprKind::Bin("!=", Box::new(a[tag].clone()), Box::new(Expr { line, kind: ExprKind::Num(v as i128) })) };
            out = and(out, Expr { line, kind: ExprKind::Bin("||", Box::new(other), Box::new(same)) });
        }
        out
    }

    fn part(&self, s: &str, path: &str) -> Option<(usize, String)> {
        let at = self.flat(s).iter().position(|(g, _)| g.starts_with(&format!("{path}.")))?;
        let mut inner = s.to_string();
        for f in path.split('.') {
            let (_, t) = self.fields(&inner).iter().find(|(g, _)| g == f)?;
            inner = self.named(t)?;
        }
        Some((at, inner))
    }

    fn place(&self, base: &str, s: &str, path: &str, column: bool, line: u32) -> Res<Found> {
        if self.seqs(s).iter().any(|g| g == path) {
            if column {
                return Err(format!("line {line}: {s} has a slice field, so a slice of {s} is not supported"));
            }
            return Ok(Found::Plain(self.seqname(base, path)));
        }
        if let Some(i) = self.flat(s).iter().position(|(g, _)| g == path) {
            return Ok(match column {
                true => Found::Column(base.to_string(), s.to_string(), i),
                false => Found::Cell(base.to_string(), i),
            });
        }
        match self.part(s, path) {
            Some((at, inner)) => Ok(Found::Sub(base.to_string(), s.to_string(), at, inner, column)),
            None => Err(format!("line {line}: {s} has no field {path}")),
        }
    }

    fn words(&self, s: &str, line: u32) -> Res<usize> {
        let fields = self.flat(s);
        for (f, t) in &fields {
            if !matches!(t, Type::Name(n, _) if ["bool", "u8", "u16", "u32", "u64", "usize"].contains(&n.as_str())) {
                return Err(format!("line {line}: the field {f} of {s} is not a bool or an unsigned number; a struct in memory needs such fields for now"));
            }
        }
        Ok(fields.len())
    }

    fn small(&self, s: &str, j: usize) -> Option<(String, i128)> {
        let flat = self.flat(s);
        let Some((name, Type::Name(t, _))) = flat.get(j) else { return None };
        if let Some(n) = crate::tags::limit(name.rsplit('.').next().unwrap_or(name)) {
            return Some((t.clone(), n));
        }
        let limit = match t.as_str() {
            "bool" => 2,
            "u8" => 1 << 8,
            "u16" => 1 << 16,
            "u32" => 1i128 << 32,
            _ => return None,
        };
        Some((t.clone(), limit))
    }

    fn read(&self, s: &str, j: usize, e: Expr) -> Expr {
        let line = e.line;
        match self.small(s, j) {
            Some((t, _)) if t == "bool" => {
                Expr { line, kind: ExprKind::Bin("!=", Box::new(e), Box::new(Expr { line, kind: ExprKind::Num(0) })) }
            }
            Some((t, _)) if !self.logic.get() => Expr { line: e.line, kind: ExprKind::Cast(Box::new(e), format!("{t}!")) },
            _ => e,
        }
    }

    fn write(&self, s: &str, j: usize, e: Expr) -> Expr {
        match self.small(s, j) {
            Some(_) => Expr { line: e.line, kind: ExprKind::Cast(Box::new(e), "u64".into()) },
            None => e,
        }
    }

    fn put(&self, s: &str, j: usize, x: String, at: Expr, value: Expr) -> StmtKind {
        let line = value.line;
        if !self.small(s, j).is_some_and(|(t, _)| t == "bool") {
            return StmtKind::Store(x, at, self.write(s, j, value));
        }
        let num = |n: i128| Expr { line, kind: ExprKind::Num(n) };
        match value.kind {
            ExprKind::Bool(b) => StmtKind::Store(x, at, num(b as i128)),
            _ => {
                let yes = Stmt { line, kind: StmtKind::Store(x.clone(), at.clone(), num(1)) };
                let no = Stmt { line, kind: StmtKind::Store(x, at, num(0)) };
                StmtKind::If(value, vec![yes], vec![no])
            }
        }
    }

    fn inside<T>(&self, run: impl FnOnce() -> T) -> T {
        let old = self.logic.replace(true);
        let out = run();
        self.logic.set(old);
        out
    }

    fn limits(&self, x: &str, t: &Type, line: u32, out: &mut Vec<Expr>) -> Res<()> {
        let Some(s) = self.named(t) else { return Ok(()) };
        let var = |n: &str| Box::new(Expr { line, kind: ExprKind::Var(n.to_string()) });
        let num = |n: i128| Box::new(Expr { line, kind: ExprKind::Num(n) });
        let below = |at: Expr, limit: i128| Expr {
            line,
            kind: ExprKind::Bin("<", Box::new(Expr { line, kind: ExprKind::Index(var(x), Box::new(at)) }), num(limit)),
        };
        if let Some(inner) = s.strip_prefix('&') {
            for j in 0..self.words(inner, line)? {
                if let Some((_, limit)) = self.small(inner, j) {
                    out.push(below(Expr { line, kind: ExprKind::Num(j as i128) }, limit));
                }
            }
        }
        if let Some(inner) = s.strip_prefix('[') {
            let inner = inner.trim_end_matches(']');
            let k = self.words(inner, line)?;
            for j in 0..k {
                if let Some((_, limit)) = self.small(inner, j) {
                    let at = Self::scaled(line, k, *var("pel__j"), j);
                    let kind = ExprKind::Quant(true, "pel__j".into(), num(0), var(&format!("{x}__n")), Box::new(below(at, limit)));
                    out.push(Expr { line, kind });
                }
            }
        }
        Ok(())
    }

    fn cell(line: u32, base: Expr, i: usize) -> Expr {
        Expr { line, kind: ExprKind::Index(Box::new(base), Box::new(Expr { line, kind: ExprKind::Num(i as i128) })) }
    }

    fn scaled(line: u32, k: usize, i: Expr, j: usize) -> Expr {
        let num = |n: usize| Box::new(Expr { line, kind: ExprKind::Num(n as i128) });
        if let ExprKind::Num(n) = i.kind {
            return Expr { line, kind: ExprKind::Num(k as i128 * n + j as i128) };
        }
        let base = match k {
            1 => i,
            _ => Expr { line, kind: ExprKind::Bin("*", num(k), Box::new(i)) },
        };
        match j {
            0 => base,
            _ => Expr { line, kind: ExprKind::Bin("+", Box::new(base), num(j)) },
        }
    }

    fn count(line: u32, base: &str, n: Option<usize>) -> Expr {
        match n {
            Some(n) => Expr { line, kind: ExprKind::Num(n as i128) },
            None => Expr { line, kind: ExprKind::Var(format!("{base}__n")) },
        }
    }

    fn note(&self, f: &str, args: &[Expr], out: &mut Vec<String>) {
        let Some(shape) = self.shapes.get(f) else { return };
        for (want, arg) in shape.iter().zip(args) {
            if let (Some(w), ExprKind::Var(x)) = (want, &arg.kind) {
                if w.starts_with('&') && !x.contains('.') && !out.contains(x) {
                    out.push(x.clone());
                }
            }
        }
    }

    fn seen(&self, e: &Expr, out: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Var(_) | ExprKind::Old(_) => {}
            ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => self.seen(a, out),
            ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) | ExprKind::Part(_, a, b, _) => {
                self.seen(a, out);
                self.seen(b, out);
            }
            ExprKind::Call(f, args) => {
                self.note(f, args, out);
                args.iter().for_each(|a| self.seen(a, out));
            }
            ExprKind::Make(_, _, args) => args.iter().for_each(|a| self.seen(a, out)),
            ExprKind::If(c, a, b) => [c, a, b].iter().for_each(|x| self.seen(x, out)),
            ExprKind::Match(a, arms) => {
                self.seen(a, out);
                arms.iter().for_each(|(_, b)| self.seen(b, out));
            }
            ExprKind::Quant(_, _, lo, hi, body) => [lo, hi, body].iter().for_each(|x| self.seen(x, out)),
        }
    }

    fn lift(&self, body: &[Stmt], n: &mut usize) -> Res<Vec<Stmt>> {
        let mut out = vec![];
        for s in body {
            let line = s.line;
            let kind = match &s.kind {
                StmtKind::If(c, yes, no) => StmtKind::If(c.clone(), self.lift(yes, n)?, self.lift(no, n)?),
                StmtKind::While(c, invs, m, inner) => StmtKind::While(c.clone(), invs.clone(), m.clone(), self.lift(inner, n)?),
                StmtKind::Match(e, arms) => {
                    let mut list = vec![];
                    for (p, b) in arms {
                        list.push((p.clone(), self.lift(b, n)?));
                    }
                    StmtKind::Match(e.clone(), list)
                }
                other => other.clone(),
            };
            let (f, args, target) = match &kind {
                StmtKind::Call(f, args) => (f.clone(), args.clone(), None),
                StmtKind::Let(_, x, _, Expr { kind: ExprKind::Call(f, args), .. }) | StmtKind::Assign(x, Expr { kind: ExprKind::Call(f, args), .. }) => {
                    (f.clone(), args.clone(), Some(x.clone()))
                }
                _ => {
                    out.push(Stmt { line, kind });
                    continue;
                }
            };
            let Some(shape) = self.shapes.get(&f) else {
                out.push(Stmt { line, kind });
                continue;
            };
            let mut list = args.clone();
            let mut after = vec![];
            for (i, arg) in args.iter().enumerate() {
                let Some(want) = shape.get(i).and_then(|w| w.as_ref()).and_then(|w| w.strip_prefix('&')) else { continue };
                let ExprKind::Index(a, at) = &arg.kind else { continue };
                let ExprKind::Var(a) = &a.kind else { continue };
                match &at.kind {
                    ExprKind::Num(_) => {}
                    ExprKind::Var(j) if target.as_ref() != Some(j) => {}
                    _ => return Err(format!("line {}: argument {} of {f}: the index must be a name or a number", arg.line, i + 1)),
                }
                let tmp = format!("pel__e{n}");
                *n += 1;
                out.push(Stmt { line, kind: StmtKind::Let(true, tmp.clone(), Some(want.to_string()), arg.clone()) });
                list[i] = Expr { line: arg.line, kind: ExprKind::Var(tmp.clone()) };
                if self.modes.get(&f).and_then(|m| m.get(i)) == Some(&Passing::Slice(true)) {
                    after.push(Stmt { line, kind: StmtKind::Store(a.clone(), (**at).clone(), Expr { line, kind: ExprKind::Var(tmp) }) });
                }
            }
            let call = |list: Vec<Expr>| Expr { line, kind: ExprKind::Call(f.clone(), list) };
            out.push(Stmt {
                line,
                kind: match kind {
                    StmtKind::Call(..) => StmtKind::Call(f.clone(), list),
                    StmtKind::Let(m, x, t, _) => StmtKind::Let(m, x, t, call(list)),
                    StmtKind::Assign(x, _) => StmtKind::Assign(x, call(list)),
                    other => other,
                },
            });
            out.extend(after);
        }
        Ok(out)
    }

    fn passed(&self, body: &[Stmt], out: &mut Vec<String>) {
        for s in body {
            match &s.kind {
                StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) | StmtKind::Return(e) | StmtKind::Assert(e) => self.seen(e, out),
                StmtKind::Store(_, i, v) => {
                    self.seen(i, out);
                    self.seen(v, out);
                }
                StmtKind::If(c, yes, no) => {
                    self.seen(c, out);
                    self.passed(yes, out);
                    self.passed(no, out);
                }
                StmtKind::While(c, _, _, inner) => {
                    self.seen(c, out);
                    self.passed(inner, out);
                }
                StmtKind::Match(e, arms) => {
                    self.seen(e, out);
                    arms.iter().for_each(|(_, b)| self.passed(b, out));
                }
                StmtKind::Call(f, args) => {
                    self.note(f, args, out);
                    args.iter().for_each(|a| self.seen(a, out));
                }
                StmtKind::ReturnUnit | StmtKind::Break | StmtKind::Array(..) => {}
            }
        }
    }

    fn fields(&self, s: &str) -> &[(String, Type)] {
        self.structs.iter().find(|d| d.0 == s).map(|d| d.1.as_slice()).unwrap_or(&[])
    }

    fn leaves(&self, prefix: &str, s: &str) -> Vec<(String, Type)> {
        let mut out = vec![];
        for (f, t) in self.fields(s) {
            let name = format!("{prefix}_{f}");
            let dotted = format!("{}.{f}", shown(prefix));
            SHOWN.with(|m| m.borrow_mut().insert(name.clone(), dotted));
            match self.named(t) {
                Some(inner) => out.extend(self.leaves(&name, &inner)),
                None => out.push((name, t.clone())),
            }
        }
        out
    }

    fn params(&self, params: Vec<(String, Type)>, env: &mut Env) -> Vec<(String, Type)> {
        let mut out = vec![];
        for (x, t) in params {
            match self.named(&t) {
                Some(s) if s.starts_with('&') => {
                    let Type::Slice(unique, _, life) = t else { continue };
                    out.push((x.clone(), Type::Slice(unique, "u64".into(), life.clone())));
                    for p in self.seqs(&s[1..]) {
                        let Some(Type::Slice(fu, e, _)) = self.seq_type(&s[1..], &p) else { continue };
                        let name = format!("{x}_{}", p.replace('.', "_"));
                        SHOWN.with(|m| m.borrow_mut().insert(name.clone(), format!("{x}.{p}")));
                        out.push((name, Type::Slice(unique && fu, e, life.clone())));
                    }
                    env.insert(x, s);
                }
                Some(s) if s.starts_with('[') => {
                    let Type::Slice(unique, _, life) = t else { continue };
                    out.push((x.clone(), Type::Slice(unique, "u64".into(), life)));
                    out.push((format!("{x}__n"), Type::Name("usize".into(), None)));
                    env.insert(x, s);
                }
                Some(s) => {
                    out.extend(self.leaves(&x, &s));
                    env.insert(x, s);
                }
                None => out.push((x, t)),
            }
        }
        out
    }

    fn function(&self, f: FnDef) -> Res<FnDef> {
        self.alias.borrow_mut().clear();
        let mut env = Env::new();
        let mut f = f;
        for reference in std::mem::take(&mut f.call_refs) {
            if let Some(&mode) = self.modes.get(&reference.function).and_then(|m| m.get(reference.index)) {
                reference.check(mode)?;
            } else {
                f.call_refs.push(reference);
            }
        }
        let mut ret = None;
        if let Some((x, t)) = &f.result {
            if let Some(s) = self.named(t) {
                if s.starts_with('&') {
                    return Err(format!("line {}: a function cannot return a reference to a struct", f.line));
                }
                if !self.seqs(&s).is_empty() {
                    return Err(format!("line {}: a struct with a slice field cannot be a result yet", f.line));
                }
                self.words(&s, f.line)?;
                ret = Some((x.clone(), s.clone()));
            }
        }
        let packed = ret.as_ref().filter(|(_, s)| self.packed(s).is_some()).cloned();
        if let Some((x, _)) = &packed {
            f.result = Some((x.clone(), Type::Name("u64".into(), None)));
        } else if let Some((x, s)) = &ret {
            f.params.push((x.clone(), Type::Slice(true, format!("&{s}"), None)));
            f.result = Some(("pel__r".to_string(), Type::Name("u64".into(), None)));
        }
        let (mut given, mut kept) = (vec![], vec![]);
        for (x, t) in &f.params {
            let result = ret.as_ref().is_some_and(|r| r.0 == *x);
            if !result {
                self.limits(x, t, f.line, &mut given)?;
            }
            if matches!(t, Type::Slice(true, ..)) {
                self.limits(x, t, f.line, &mut kept)?;
            }
        }
        *self.ret.borrow_mut() = ret;
        let mut sizes = vec![];
        for (x, t) in &f.params {
            if let Some(s) = self.named(t).filter(|s| s.starts_with('[')) {
                if !self.seqs(s.trim_matches(['[', ']'])).is_empty() {
                    return Err(format!("line {}: {} has a slice field, so a slice of it is not supported", f.line, s.trim_matches(['[', ']'])));
                }
                let k = self.words(s.trim_matches(['[', ']']), f.line)?;
                let line = f.line;
                let len = Expr { line, kind: ExprKind::Len(Box::new(Expr { line, kind: ExprKind::Var(x.clone()) })) };
                let count = Expr { line, kind: ExprKind::Var(format!("{x}__n")) };
                sizes.push(Expr { line, kind: ExprKind::Bin("==", Box::new(len), Box::new(Self::scaled(line, k, count, 0))) });
            }
            if let Some(s) = self.named(t).filter(|s| s.starts_with('&')) {
                let n = self.words(&s[1..], f.line)?;
                let line = f.line;
                let len = Expr { line, kind: ExprKind::Len(Box::new(Expr { line, kind: ExprKind::Var(x.clone()) })) };
                let num = Expr { line, kind: ExprKind::Num(n as i128) };
                sizes.push(Expr { line, kind: ExprKind::Bin("==", Box::new(len), Box::new(num)) });
            }
        }
        let mut memory = vec![];
        if let Some(body) = f.body.take() {
            let mut n = 0;
            f.body = Some(self.lift(&body, &mut n)?);
        }
        if let Some(body) = &f.body {
            self.passed(body, &mut memory);
        }
        *self.memory.borrow_mut() = memory;
        let params = self.params(f.params, &mut env);
        if let Some((x, s)) = &packed {
            env.insert(x.clone(), format!("#{s}"));
            let line = f.line;
            for j in 0..self.flat(s).len() {
                if let Some((_, l)) = self.small(s, j).filter(|(_, l)| l & (l - 1) != 0) {
                    let e = self.inside(|| self.unpack(s, Expr { line, kind: ExprKind::Var(x.clone()) }, j));
                    kept.push(Expr { line, kind: ExprKind::Bin("<", Box::new(e), Box::new(Expr { line, kind: ExprKind::Num(l) })) });
                }
            }
        }
        let mut requires = sizes;
        requires.extend(given);
        for (x, _) in &params {
            let Some(n) = x.rsplit_once("_pel__tag").and_then(|p| p.1.parse::<i128>().ok()) else { continue };
            let line = f.line;
            let var = Box::new(Expr { line, kind: ExprKind::Var(x.clone()) });
            requires.push(Expr { line, kind: ExprKind::Bin("<", var, Box::new(Expr { line, kind: ExprKind::Num(n) })) });
        }
        requires.extend(self.inside(|| self.all(&f.requires, &env))?);
        let mut ensures = self.inside(|| self.all(&f.ensures, &env))?;
        ensures.extend(kept);
        let measure = self.inside(|| f.measure.map(|m| self.expr(&m, &env)).transpose())?;
        let body = f.body.map(|b| self.block(&b, &env)).transpose()?;
        Ok(FnDef { params, requires, ensures, measure, body, ..f })
    }

    fn spec(&self, s: SpecDef) -> Res<SpecDef> {
        let mut env = Env::new();
        if self.structs.iter().any(|d| d.0 == s.result) {
            return Err(format!("line {}: a function that returns a struct is not supported yet", s.line));
        }
        let wide = |t: Type| match t {
            Type::Name(n, _) if n != "bool" && !matches!(n.as_str(), "int" | "nat") && n.starts_with(['u', 'i']) => Type::Name("int".into(), None),
            other => other,
        };
        if s.params.iter().any(|(_, t)| self.named(t).is_some_and(|n| n.starts_with('&'))) {
            return Err(format!("line {}: a spec fn cannot take a reference to a struct yet", s.line));
        }
        let plain: Vec<bool> = s.params.iter().map(|(_, t)| self.named(t).is_none()).collect();
        let mut params = vec![];
        for ((x, t), keep) in s.params.into_iter().zip(plain) {
            let list = self.params(vec![(x, t)], &mut env);
            params.extend(list.into_iter().map(|(n, t)| (n, if keep { t } else { wide(t) })));
        }
        let measure = s.measure.map(|m| self.expr(&m, &env)).transpose()?;
        let body = self.expr(&s.body, &env)?;
        Ok(SpecDef { params, measure, body, ..s })
    }

    fn all(&self, list: &[Expr], env: &Env) -> Res<Vec<Expr>> {
        list.iter().map(|e| self.expr(e, env)).collect()
    }

    fn find(&self, name: &str, env: &Env, line: u32) -> Res<Found> {
        let mut parts = name.split('.');
        let base = parts.next().unwrap_or("");
        let Some(mut s) = env.get(base).cloned() else {
            return Ok(Found::Plain(name.to_string()));
        };
        if let Some(inner) = s.strip_prefix('[') {
            let (inner, n) = match inner.trim_end_matches(']').split_once(';') {
                Some((a, n)) => (a.to_string(), n.parse::<usize>().ok()),
                None => (inner.trim_end_matches(']').to_string(), None),
            };
            let path = parts.collect::<Vec<_>>().join(".");
            if path.is_empty() {
                return Ok(Found::Many(base.to_string(), inner, n));
            }
            return self.place(base, &inner, &path, true, line);
        }
        if let Some(inner) = s.strip_prefix('&') {
            let inner = inner.to_string();
            let path = parts.collect::<Vec<_>>().join(".");
            if path.is_empty() {
                return Ok(Found::Ref(base.to_string(), inner));
            }
            return self.place(base, &inner, &path, false, line);
        }
        if let Some(inner) = s.strip_prefix('#') {
            let inner = inner.to_string();
            let path = parts.collect::<Vec<_>>().join(".");
            if path.is_empty() {
                return Ok(Found::Packed(base.to_string(), inner.clone(), 0, inner));
            }
            if let Some(j) = self.flat(&inner).iter().position(|(g, _)| *g == path) {
                return Ok(Found::Bits(base.to_string(), inner, j));
            }
            return match self.part(&inner, &path) {
                Some((at, sub)) => Ok(Found::Packed(base.to_string(), inner, at, sub)),
                None => Err(format!("line {line}: {inner} has no field {path}")),
            };
        }
        let mut at = base.to_string();
        let mut leaf = false;
        for f in parts {
            if leaf {
                return Err(format!("line {line}: {at} has no field {f}"));
            }
            let Some((_, t)) = self.fields(&s).iter().find(|(g, _)| g == f) else {
                return Err(format!("line {line}: {s} has no field {f}"));
            };
            at = format!("{at}_{f}");
            match self.named(t) {
                Some(inner) => s = inner,
                None => leaf = true,
            }
        }
        Ok(if leaf { Found::Leaf(self.aliased(at)) } else { Found::Whole(at, s) })
    }

    fn seq_path(&self, name: &str, env: &Env) -> bool {
        let Some((base, path)) = name.split_once('.') else { return false };
        let Some(s) = env.get(base) else { return false };
        self.seq_type(s.trim_start_matches('&'), path).is_some()
    }

    fn scalar(&self, name: &str, env: &Env, line: u32) -> Res<String> {
        match self.find(name, env, line)? {
            Found::Plain(n) | Found::Leaf(n) => Ok(n),
            Found::Cell(..) => Err(format!("line {line}: the field {name} of a struct behind a reference cannot be used here")),
            Found::Whole(..) | Found::Ref(..) | Found::Sub(..) | Found::Packed(..) => Err(format!("line {line}: the struct {name} is used where one value is needed")),
            Found::Bits(..) => Err(format!("line {line}: the field {name} of a struct returned in a register cannot be used here")),
            Found::Many(..) | Found::Column(..) => Err(format!("line {line}: {name} is a slice of structs; use {name}[i].field")),
        }
    }

    fn whole(&self, e: &Expr, env: &Env) -> Res<Option<(String, Vec<Expr>)>> {
        let line = e.line;
        match &e.kind {
            ExprKind::Var(x) | ExprKind::Old(x) => {
                let old = matches!(e.kind, ExprKind::Old(_));
                let found = self.find(x, env, line)?;
                if let Found::Ref(base, s) = found {
                    self.words(&s, line)?;
                    let kind = if old { ExprKind::Old(base.clone()) } else { ExprKind::Var(base.clone()) };
                    let list = self.mixed(&s, &base, "", old, &|i| self.read(&s, i, Self::cell(line, Expr { line, kind: kind.clone() }, i)), line);
                    return Ok(Some((s, list)));
                }
                if let Found::Sub(base, outer, at, inner, false) = &found {
                    self.words(inner, line)?;
                    let kind = if old { ExprKind::Old(base.clone()) } else { ExprKind::Var(base.clone()) };
                    let prefix = x.split_once('.').map(|p| p.1).unwrap_or("");
                    let list = self.mixed(inner, base, prefix, old, &|i| self.read(outer, at + i, Self::cell(line, Expr { line, kind: kind.clone() }, at + i)), line);
                    return Ok(Some((inner.clone(), list)));
                }
                if let Found::Packed(base, outer, at, inner) = &found {
                    let n = self.words(inner, line)?;
                    let list = (*at..at + n).map(|j| self.unpack(outer, Expr { line, kind: ExprKind::Var(base.clone()) }, j)).collect();
                    return Ok(Some((inner.clone(), list)));
                }
                let Found::Whole(prefix, s) = found else { return Ok(None) };
                let list: Vec<(String, Type)> = self.leaves(&prefix, &s).into_iter().map(|(n, t)| (self.aliased(n), t)).collect();
                let kind = |n: String| if old { ExprKind::Old(n) } else { ExprKind::Var(n) };
                Ok(Some((s, list.into_iter().map(|(n, _)| Expr { line, kind: kind(n) }).collect())))
            }
            ExprKind::Index(a, i) => {
                let (ExprKind::Var(x) | ExprKind::Old(x)) = &a.kind else { return Ok(None) };
                let (base, s, lo, hi, got) = match self.find(x, env, line)? {
                    Found::Many(base, s, _) => {
                        let k = self.words(&s, line)?;
                        (base, s.clone(), 0, k, s)
                    }
                    Found::Sub(base, outer, at, inner, true) => {
                        let n = self.words(&inner, line)?;
                        (base, outer, at, at + n, inner)
                    }
                    _ => return Ok(None),
                };
                let k = self.words(&s, line)?;
                let i = self.expr(i, env)?;
                let kind = if matches!(a.kind, ExprKind::Old(_)) { ExprKind::Old(base) } else { ExprKind::Var(base) };
                let list = (lo..hi)
                    .map(|j| {
                        let at = Box::new(Self::scaled(line, k, i.clone(), j));
                        self.read(&s, j, Expr { line, kind: ExprKind::Index(Box::new(Expr { line, kind: kind.clone() }), at) })
                    })
                    .collect();
                Ok(Some((got, list)))
            }
            ExprKind::Make(tag, s, args) if tag == "{}" => {
                let mut out = vec![];
                for ((f, t), arg) in self.fields(s).iter().zip(args) {
                    match (self.named(t), self.whole(arg, env)?) {
                        (Some(want), Some((got, list))) if want == got => out.extend(list),
                        (Some(want), None) if matches!(arg.kind, ExprKind::Num(0)) && !want.starts_with(['&', '[']) && self.seqs(&want).is_empty() => {
                            out.extend(self.flat(&want).iter().map(|_| Expr { line, kind: ExprKind::Num(0) }))
                        }
                        (None, None) => out.push(self.expr(arg, env)?),
                        _ => return Err(format!("line {line}: the field {f} of {s} has another type")),
                    }
                }
                Ok(Some((s.clone(), out)))
            }
            _ => Ok(None),
        }
    }

    fn args(&self, f: &str, args: &[Expr], env: &Env, line: u32) -> Res<Vec<Expr>> {
        let shape = self.shapes.get(f);
        if let Some(shape) = shape {
            if shape.len() != args.len() {
                return Err(format!("line {line}: {f} takes {} arguments", shape.len()));
            }
        }
        let mut out = vec![];
        for (i, arg) in args.iter().enumerate() {
            if let Some(want) = shape.and_then(|s| s[i].as_ref()).filter(|w| w.starts_with('[')) {
                let ExprKind::Var(x) = &arg.kind else {
                    return Err(format!("line {}: argument {} of {f} needs a slice or an array of structs", arg.line, i + 1));
                };
                match self.find(x, env, arg.line)? {
                    Found::Many(base, s, n) if format!("[{s}]") == *want => {
                        out.push(Expr { line: arg.line, kind: ExprKind::Var(base.clone()) });
                        out.push(Self::count(arg.line, &base, n));
                    }
                    _ => return Err(format!("line {}: argument {} of {f} has another type", arg.line, i + 1)),
                }
                continue;
            }
            if let Some(want) = shape.and_then(|s| s[i].as_ref()).and_then(|w| w.strip_prefix('&')) {
                let ExprKind::Var(x) = &arg.kind else {
                    return Err(format!("line {}: argument {} of {f} needs a {want} that is a local or a parameter", arg.line, i + 1));
                };
                match self.find(x, env, arg.line)? {
                    Found::Ref(base, s) if s == want => {
                        out.push(Expr { line: arg.line, kind: ExprKind::Var(base.clone()) });
                        for p in self.seqs(&s) {
                            out.push(Expr { line: arg.line, kind: ExprKind::Var(self.seqname(&base, &p)) });
                        }
                    }
                    _ => return Err(format!("line {}: argument {} of {f} has another type", arg.line, i + 1)),
                }
                continue;
            }
            let got = self.whole(arg, env)?;
            if let Some(shape) = shape {
                if shape[i] != got.as_ref().map(|g| g.0.clone()) {
                    return Err(format!("line {}: argument {} of {f} has another type", arg.line, i + 1));
                }
            }
            match got {
                Some((_, list)) => out.extend(list),
                None => out.push(self.expr(arg, env)?),
            }
        }
        Ok(out)
    }

    fn expr(&self, e: &Expr, env: &Env) -> Res<Expr> {
        let line = e.line;
        let go = |x: &Expr| -> Res<Box<Expr>> { Ok(Box::new(self.expr(x, env)?)) };
        let kind = match &e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) => e.kind.clone(),
            ExprKind::Var(x) | ExprKind::Old(x) if matches!(self.find(x, env, line)?, Found::Bits(..)) => {
                let Found::Bits(base, s, j) = self.find(x, env, line)? else { return Err("flat: lost a field".into()) };
                return Ok(self.unpack(&s, Expr { line, kind: ExprKind::Var(base) }, j));
            }
            ExprKind::Var(x) | ExprKind::Old(x) if matches!(self.find(x, env, line)?, Found::Cell(..)) => {
                let Found::Cell(base, i) = self.find(x, env, line)? else { return Err("flat: lost a field".into()) };
                let s = env.get(&base).map(|s| s.trim_start_matches('&').to_string()).unwrap_or_default();
                let kind = if matches!(e.kind, ExprKind::Old(_)) { ExprKind::Old(base) } else { ExprKind::Var(base) };
                return Ok(self.read(&s, i, Self::cell(line, Expr { line, kind }, i)));
            }
            ExprKind::Var(x) => ExprKind::Var(self.scalar(x, env, line)?),
            ExprKind::Old(x) => ExprKind::Old(self.scalar(x, env, line)?),
            ExprKind::Len(a) => {
                if let ExprKind::Var(x) = &a.kind {
                    if let Found::Many(base, _, n) = self.find(x, env, line)? {
                        return Ok(Self::count(line, &base, n));
                    }
                }
                ExprKind::Len(go(a)?)
            }
            ExprKind::Index(a, i) => {
                if let ExprKind::Var(x) | ExprKind::Old(x) = &a.kind {
                    if let Found::Column(base, s, j) = self.find(x, env, line)? {
                        let k = self.words(&s, line)?;
                        let kind = if matches!(a.kind, ExprKind::Old(_)) { ExprKind::Old(base) } else { ExprKind::Var(base) };
                        let at = Self::scaled(line, k, self.expr(i, env)?, j);
                        return Ok(self.read(&s, j, Expr { line, kind: ExprKind::Index(Box::new(Expr { line, kind }), Box::new(at)) }));
                    }
                }
                ExprKind::Index(go(a)?, go(i)?)
            }
            ExprKind::Not(a) => ExprKind::Not(go(a)?),
            ExprKind::Neg(a) => ExprKind::Neg(go(a)?),
            ExprKind::Bin(op, a, b) if *op == "==" || *op == "!=" => match (self.whole(a, env)?, self.whole(b, env)?) {
                (Some((sa, la)), Some((sb, lb))) => {
                    if sa != sb {
                        return Err(format!("line {line}: this compares a {sa} with a {sb}"));
                    }
                    let e = self.equal(&sa, la, lb, line);
                    return Ok(match *op {
                        "!=" => Expr { line, kind: ExprKind::Not(Box::new(e)) },
                        _ => e,
                    });
                }
                _ => ExprKind::Bin(op, go(a)?, go(b)?),
            },
            ExprKind::Bin(op, a, b) => ExprKind::Bin(op, go(a)?, go(b)?),
            ExprKind::Cast(a, t) => ExprKind::Cast(go(a)?, t.clone()),
            ExprKind::Part(x, lo, hi, write) => ExprKind::Part(self.scalar(x, env, line)?, go(lo)?, go(hi)?, *write),
            ExprKind::Call(f, _) if self.returns.contains_key(f) => {
                return Err(format!("line {line}: {f} returns a {}; bind its result with let", self.returns[f]));
            }
            ExprKind::Call(f, args) => ExprKind::Call(f.clone(), self.args(f, args, env, line)?),
            ExprKind::Make(tag, s, _) if tag == "{}" => {
                return Err(format!("line {line}: a {s} value is used where one value is needed"));
            }
            ExprKind::Make(a, b, args) => ExprKind::Make(a.clone(), b.clone(), self.all(args, env)?),
            ExprKind::If(c, a, b) => ExprKind::If(go(c)?, go(a)?, go(b)?),
            ExprKind::Match(a, arms) => {
                let mut out = vec![];
                for (p, body) in arms {
                    let mut inner = env.clone();
                    p.binds.iter().for_each(|b| drop(inner.remove(b)));
                    out.push((p.clone(), self.expr(body, &inner)?));
                }
                ExprKind::Match(go(a)?, out)
            }
            ExprKind::Quant(u, x, lo, hi, body) => {
                let mut inner = env.clone();
                inner.remove(x);
                ExprKind::Quant(*u, x.clone(), go(lo)?, go(hi)?, Box::new(self.expr(body, &inner)?))
            }
        };
        Ok(Expr { line, kind })
    }

    fn block(&self, body: &[Stmt], env: &Env) -> Res<Vec<Stmt>> {
        let mut env = env.clone();
        let mut out = vec![];
        for s in body {
            self.stmt(s, &mut env, &mut out)?;
        }
        Ok(out)
    }

    fn stmt(&self, s: &Stmt, env: &mut Env, out: &mut Vec<Stmt>) -> Res<()> {
        let line = s.line;
        let mut push = |kind: StmtKind| out.push(Stmt { line, kind });
        if let StmtKind::Let(_, x, ty, Expr { kind: ExprKind::Call(f, args), .. }) = &s.kind {
            if let Some(got) = self.returns.get(f) {
                if ty.as_ref().is_some_and(|t| t != got) {
                    return Err(format!("line {line}: {x} has another type"));
                }
                if self.packed(got).is_some() {
                    let call = Expr { line, kind: ExprKind::Call(f.clone(), self.args(f, args, env, line)?) };
                    if !self.memory.borrow().contains(x) {
                        push(StmtKind::Let(true, x.clone(), Some("u64".into()), call));
                        env.insert(x.clone(), format!("#{got}"));
                        return Ok(());
                    }
                    let k = self.temps.replace(self.temps.get() + 1);
                    let tmp = format!("pel__k{k}");
                    push(StmtKind::Let(false, tmp.clone(), Some("u64".into()), call));
                    let n = self.words(got, line)?;
                    push(StmtKind::Array(x.clone(), n, true));
                    for j in 0..n {
                        let value = self.unpack(got, Expr { line, kind: ExprKind::Var(tmp.clone()) }, j);
                        push(self.put(got, j, x.clone(), Expr { line, kind: ExprKind::Num(j as i128) }, value));
                    }
                    env.insert(x.clone(), format!("&{got}"));
                    return Ok(());
                }
                let n = self.words(got, line)?;
                let mut list = self.args(f, args, env, line)?;
                list.push(Expr { line, kind: ExprKind::Var(x.clone()) });
                push(StmtKind::Array(x.clone(), n, true));
                push(StmtKind::Call(f.clone(), list));
                env.insert(x.clone(), format!("&{got}"));
                return Ok(());
            }
        }
        match &s.kind {
            StmtKind::Let(m, x, ty, e) => match self.whole(e, env)? {
                Some((got, list)) if self.memory.borrow().contains(x) => {
                    if ty.as_ref().is_some_and(|t| *t != got) {
                        return Err(format!("line {line}: {x} has another type"));
                    }
                    let n = self.words(&got, line)?;
                    push(StmtKind::Array(x.clone(), n, true));
                    let mut i = 0;
                    for ((p, seq), value) in self.order(&got).into_iter().zip(list) {
                        if seq {
                            self.bind(format!("{x}_{}", p.replace('.', "_")), &value, line)?;
                            continue;
                        }
                        push(self.put(&got, i, x.clone(), Expr { line, kind: ExprKind::Num(i as i128) }, value));
                        i += 1;
                    }
                    env.insert(x.clone(), format!("&{got}"));
                }
                Some((got, list)) => {
                    if ty.as_ref().is_some_and(|t| *t != got) {
                        return Err(format!("line {line}: {x} has another type"));
                    }
                    for ((name, t), value) in self.leaves(x, &got).into_iter().zip(list) {
                        let Type::Name(t, _) = t else {
                            self.bind(name, &value, line)?;
                            continue;
                        };
                        push(StmtKind::Let(*m, name, Some(t), value));
                    }
                    env.insert(x.clone(), got);
                }
                None => {
                    if ty.as_ref().is_some_and(|t| self.structs.iter().any(|d| d.0 == *t)) {
                        return Err(format!("line {line}: {x} needs a struct value"));
                    }
                    let value = self.expr(e, env)?;
                    env.remove(x);
                    push(StmtKind::Let(*m, x.clone(), ty.clone(), value));
                }
            },
            StmtKind::Assign(x, e) => match self.find(x, env, line)? {
                Found::Packed(base, outer, 0, inner) if outer == inner && !x.contains('.') => match &e.kind {
                    ExprKind::Call(f, args) if self.returns.get(f) == Some(&inner) => {
                        push(StmtKind::Assign(base, Expr { line, kind: ExprKind::Call(f.clone(), self.args(f, args, env, line)?) }))
                    }
                    _ => {
                        let Some((got, list)) = self.whole(e, env)? else {
                            return Err(format!("line {line}: {x} needs a {inner} value"));
                        };
                        if got != inner {
                            return Err(format!("line {line}: {x} has another type"));
                        }
                        let mut pre = vec![];
                        let value = self.pack(&inner, list, line, &mut pre);
                        out.extend(pre);
                        out.push(Stmt { line, kind: StmtKind::Assign(base, value) });
                    }
                },
                Found::Packed(..) | Found::Bits(..) => {
                    return Err(format!("line {line}: {x} holds a struct returned in a register; copy it with let to change a field"));
                }
                Found::Whole(prefix, want) => {
                    let Some((got, list)) = self.whole(e, env)? else {
                        return Err(format!("line {line}: {x} needs a struct value"));
                    };
                    if got != want {
                        return Err(format!("line {line}: {x} has another type"));
                    }
                    let all = self.leaves(&prefix, &want);
                    let mut names: Vec<String> = vec![];
                    let mut values = vec![];
                    for ((n, t), value) in all.into_iter().zip(list) {
                        if is_seq(&t) {
                            if !matches!(&value.kind, ExprKind::Var(v) if *v == self.aliased(n.clone())) {
                                return Err(format!("line {line}: the slice field {} cannot be changed", shown(&n)));
                            }
                            continue;
                        }
                        names.push(n);
                        values.push(value);
                    }
                    let list = values;
                    for (i, value) in list.iter().enumerate() {
                        let text = format!("{value:?}");
                        if names.iter().enumerate().any(|(j, n)| j < i && text.contains(&format!("Var(\"{n}\")"))) {
                            return Err(format!("line {line}: this assignment reads a field it has already changed; assign the fields one at a time"));
                        }
                    }
                    for (name, value) in names.into_iter().zip(list) {
                        push(StmtKind::Assign(name, value));
                    }
                }
                Found::Cell(base, i) => {
                    let s = env.get(&base).map(|s| s.trim_start_matches('&').to_string()).unwrap_or_default();
                    push(self.put(&s, i, base, Expr { line, kind: ExprKind::Num(i as i128) }, self.expr(e, env)?))
                }
                Found::Ref(..) => {
                    return Err(format!("line {line}: assign the fields of {x} one at a time; it is a struct in memory"));
                }
                Found::Sub(_, _, _, inner, false) if !self.seqs(&inner).is_empty() => {
                    return Err(format!("line {line}: assign the fields of {x} one at a time"));
                }
                Found::Sub(base, outer, at, inner, false) => {
                    let Some((got, list)) = self.whole(e, env)? else {
                        return Err(format!("line {line}: {x} needs a {inner} value"));
                    };
                    if got != inner {
                        return Err(format!("line {line}: {x} has another type"));
                    }
                    for (i, value) in list.into_iter().enumerate() {
                        push(self.put(&outer, at + i, base.clone(), Expr { line, kind: ExprKind::Num((at + i) as i128) }, value));
                    }
                }
                Found::Sub(..) => {
                    return Err(format!("line {line}: assign the fields of {x} one at a time"));
                }
                Found::Many(..) | Found::Column(..) => {
                    return Err(format!("line {line}: {x} is a slice of structs; assign to {x}[i].field"));
                }
                Found::Plain(_) | Found::Leaf(_) if x.contains('.') && self.seq_path(x, env) => {
                    return Err(format!("line {line}: the slice field {x} cannot be assigned"));
                }
                Found::Plain(n) | Found::Leaf(n) => push(StmtKind::Assign(n, self.expr(e, env)?)),
            },
            StmtKind::Store(x, i, v) => match self.find(x, env, line)? {
                Found::Column(base, s, j) => {
                    let k = self.words(&s, line)?;
                    push(self.put(&s, j, base, Self::scaled(line, k, self.expr(i, env)?, j), self.expr(v, env)?));
                }
                Found::Many(base, s, _) => {
                    let k = self.words(&s, line)?;
                    let at = self.expr(i, env)?;
                    match self.whole(v, env)? {
                        Some((got, list)) if got == s => {
                            for (j, value) in list.into_iter().enumerate() {
                                push(self.put(&s, j, base.clone(), Self::scaled(line, k, at.clone(), j), value));
                            }
                        }
                        _ => return Err(format!("line {line}: {x}[..] needs a {s} value")),
                    }
                }
                _ => push(StmtKind::Store(self.scalar(x, env, line)?, self.expr(i, env)?, self.expr(v, env)?)),
            },
            StmtKind::If(c, yes, no) => push(StmtKind::If(self.expr(c, env)?, self.block(yes, env)?, self.block(no, env)?)),
            StmtKind::While(c, invs, m, body) => {
                let invs = self.inside(|| self.all(invs, env))?;
                let m = self.inside(|| self.expr(m, env))?;
                push(StmtKind::While(self.expr(c, env)?, invs, m, self.block(body, env)?))
            }
            StmtKind::Match(e, arms) => {
                let mut list = vec![];
                for (p, body) in arms {
                    let mut inner = env.clone();
                    p.binds.iter().for_each(|b| drop(inner.remove(b)));
                    list.push((p.clone(), self.block(body, &inner)?));
                }
                push(StmtKind::Match(self.expr(e, env)?, list));
            }
            StmtKind::Return(e) => match self.ret.borrow().clone() {
                Some((_, want)) if self.packed(&want).is_some() => {
                    let Some((got, list)) = self.whole(e, env)? else {
                        return Err(format!("line {line}: this return needs a {want} value"));
                    };
                    if got != want {
                        return Err(format!("line {line}: this return needs a {want} value"));
                    }
                    let mut pre = vec![];
                    let value = self.pack(&want, list, line, &mut pre);
                    out.extend(pre);
                    out.push(Stmt { line, kind: StmtKind::Return(value) });
                }
                Some((x, want)) => {
                    let Some((got, list)) = self.whole(e, env)? else {
                        return Err(format!("line {line}: this return needs a {want} value"));
                    };
                    if got != want {
                        return Err(format!("line {line}: this return needs a {want} value"));
                    }
                    for (i, value) in list.into_iter().enumerate() {
                        push(self.put(&want, i, x.clone(), Expr { line, kind: ExprKind::Num(i as i128) }, value));
                    }
                    push(StmtKind::Return(Expr { line, kind: ExprKind::Num(0) }));
                }
                None => push(StmtKind::Return(self.expr(e, env)?)),
            },
            StmtKind::Assert(e) => push(StmtKind::Assert(self.inside(|| self.expr(e, env))?)),
            StmtKind::Call(f, args) => push(StmtKind::Call(f.clone(), self.args(f, args, env, line)?)),
            StmtKind::Array(x, _, _) => match ARRAYS.with(|m| m.borrow().get(&(line, x.clone())).cloned()) {
                Some((elem, n)) if self.structs.iter().any(|d| d.0 == elem) => {
                    let k = self.words(&elem, line)?;
                    push(StmtKind::Array(x.clone(), k * n, true));
                    env.insert(x.clone(), format!("[{elem};{n}]"));
                }
                _ => {
                    env.remove(x);
                    push(s.kind.clone());
                }
            },
            StmtKind::ReturnUnit | StmtKind::Break => push(s.kind.clone()),
        }
        Ok(())
    }
}
