use crate::Res;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

pub type Name = Rc<str>;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Type {
    Var(Name),
    App(Name, Rc<[Type]>),
}

#[derive(Debug)]
pub enum Kind {
    Var(Name),
    Const(Name),
    Bound(u32),
    App(Term, Term),
    Abs(Name, Term),
}

#[derive(Debug)]
struct Node {
    kind: Kind,
    ty: Type,
    hash: u64,
    loose: u32,
}

#[derive(Clone, Debug)]
pub struct Term(Rc<Node>);

pub(crate) struct Signature {
    pub types: FxMap<Name, usize>,
    pub consts: FxMap<Name, Type>,
}

thread_local! {
    pub(crate) static SIG: RefCell<Signature> = RefCell::new(initial());
}

fn initial() -> Signature {
    let a = Type::Var("'a".into());
    let pred = raw_fun(a.clone(), raw_bool());
    Signature {
        types: [("bool".into(), 0), ("ind".into(), 0), ("fun".into(), 2)].into_iter().collect(),
        consts: [("=".into(), raw_fun(a.clone(), pred.clone())), ("@".into(), raw_fun(pred, a))].into_iter().collect(),
    }
}

fn raw_bool() -> Type {
    Type::App("bool".into(), Rc::new([]))
}

fn raw_fun(a: Type, b: Type) -> Type {
    Type::App("fun".into(), Rc::new([a, b]))
}

impl Type {
    pub fn bool() -> Type {
        raw_bool()
    }

    pub fn fun(a: Type, b: Type) -> Type {
        raw_fun(a, b)
    }

    pub fn dest_fun(&self) -> Option<(&Type, &Type)> {
        match self {
            Type::App(n, args) if &**n == "fun" && args.len() == 2 => Some((&args[0], &args[1])),
            _ => None,
        }
    }

    pub fn check(&self) -> Res<()> {
        match self {
            Type::Var(_) => Ok(()),
            Type::App(n, args) => {
                if type_arity(n) != Some(args.len()) {
                    return Err(format!("bad use of type {n}"));
                }
                args.iter().try_for_each(Type::check)
            }
        }
    }

    pub fn vars(&self, out: &mut BTreeSet<Name>) {
        match self {
            Type::Var(n) => {
                out.insert(n.clone());
            }
            Type::App(_, args) => args.iter().for_each(|a| a.vars(out)),
        }
    }

    pub fn subst(&self, map: &[(Name, Type)]) -> Type {
        match self {
            Type::Var(n) => match map.iter().find(|(m, _)| m == n) {
                Some((_, t)) => t.clone(),
                None => self.clone(),
            },
            Type::App(n, args) => Type::App(n.clone(), args.iter().map(|a| a.subst(map)).collect()),
        }
    }

    pub fn matches(&self, other: &Type, map: &mut Vec<(Name, Type)>) -> bool {
        match (self, other) {
            (Type::Var(n), t) => match map.iter().find(|(m, _)| m == n) {
                Some((_, old)) => old == t,
                None => {
                    map.push((n.clone(), t.clone()));
                    true
                }
            },
            (Type::App(n, xs), Type::App(m, ys)) => {
                n == m && xs.len() == ys.len() && xs.iter().zip(&ys[..]).all(|(x, y)| x.matches(y, map))
            }
            _ => false,
        }
    }
}

pub fn type_arity(name: &str) -> Option<usize> {
    SIG.with(|s| s.borrow().types.get(name).copied())
}

pub fn const_type(name: &str) -> Option<Type> {
    SIG.with(|s| s.borrow().consts.get(name).cloned())
}

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.0.hash != other.0.hash || self.0.ty != other.0.ty {
            return false;
        }
        match (&self.0.kind, &other.0.kind) {
            (Kind::Var(a), Kind::Var(b)) | (Kind::Const(a), Kind::Const(b)) => a == b,
            (Kind::Bound(a), Kind::Bound(b)) => a == b,
            (Kind::App(f, x), Kind::App(g, y)) => f == g && x == y,
            (Kind::Abs(_, a), Kind::Abs(_, b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Term {}

impl Hash for Term {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.0.hash.hash(h);
    }
}

#[derive(Default, Clone, Copy)]
pub struct Fx(u64);

impl Hasher for Fx {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(n as u64);
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(n as u64);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

pub type FxBuild = std::hash::BuildHasherDefault<Fx>;
pub type FxMap<K, V> = HashMap<K, V, FxBuild>;

fn make(kind: Kind, ty: Type) -> Term {
    let mut h = Fx::default();
    let loose = match &kind {
        Kind::Var(n) => {
            (0u8, n, &ty).hash(&mut h);
            0
        }
        Kind::Const(n) => {
            (1u8, n, &ty).hash(&mut h);
            0
        }
        Kind::Bound(i) => {
            (2u8, i).hash(&mut h);
            i + 1
        }
        Kind::App(f, x) => {
            (3u8, f.0.hash, x.0.hash).hash(&mut h);
            f.0.loose.max(x.0.loose)
        }
        Kind::Abs(_, b) => {
            (4u8, b.0.hash).hash(&mut h);
            b.0.loose.saturating_sub(1)
        }
    };
    Term(Rc::new(Node { kind, ty, hash: h.finish(), loose }))
}

fn raw_app(f: Term, x: Term) -> Term {
    let ty = match f.ty().dest_fun() {
        Some((_, r)) => r.clone(),
        None => unreachable!("application was checked when it was built"),
    };
    make(Kind::App(f, x), ty)
}

fn raw_abs(hint: Name, arg: &Type, body: Term) -> Term {
    let ty = Type::fun(arg.clone(), body.ty().clone());
    make(Kind::Abs(hint, body), ty)
}

impl Term {
    pub fn kind(&self) -> &Kind {
        &self.0.kind
    }

    pub fn ty(&self) -> &Type {
        &self.0.ty
    }

    pub fn is_closed(&self) -> bool {
        self.0.loose == 0
    }

    pub(crate) fn closed(&self) -> Res<()> {
        match self.is_closed() {
            true => Ok(()),
            false => Err("the term has a loose bound variable".into()),
        }
    }

    pub(crate) fn key(&self) -> *const () {
        Rc::as_ptr(&self.0) as *const ()
    }

    pub fn var(name: &str, ty: Type) -> Res<Term> {
        ty.check()?;
        Ok(make(Kind::Var(name.into()), ty))
    }

    pub fn constant(name: &str, ty: Type) -> Res<Term> {
        ty.check()?;
        let general = const_type(name).ok_or_else(|| format!("unknown constant {name}"))?;
        if !general.matches(&ty, &mut vec![]) {
            return Err(format!("bad type for constant {name}"));
        }
        Ok(make(Kind::Const(name.into()), ty))
    }

    pub fn app(f: &Term, x: &Term) -> Res<Term> {
        f.closed()?;
        x.closed()?;
        match f.ty().dest_fun() {
            Some((a, _)) if a == x.ty() => Ok(raw_app(f.clone(), x.clone())),
            _ => Err("ill-typed application".into()),
        }
    }

    pub fn abs(x: &Term, body: &Term) -> Res<Term> {
        x.closed()?;
        body.closed()?;
        let Kind::Var(name) = x.kind() else { return Err("can only abstract a variable".into()) };
        Ok(raw_abs(name.clone(), x.ty(), body.bind(x, 0)))
    }

    pub fn eq(a: &Term, b: &Term) -> Res<Term> {
        let ty = Type::fun(a.ty().clone(), Type::fun(a.ty().clone(), Type::bool()));
        Term::app(&Term::app(&Term::constant("=", ty)?, a)?, b)
    }

    pub fn dest_eq(&self) -> Option<(&Term, &Term)> {
        let Kind::App(fa, b) = self.kind() else { return None };
        let Kind::App(f, a) = fa.kind() else { return None };
        match f.kind() {
            Kind::Const(n) if &**n == "=" => Some((a, b)),
            _ => None,
        }
    }

    pub fn open(&self, x: &Term) -> Res<Term> {
        self.closed()?;
        x.closed()?;
        match (self.kind(), self.ty().dest_fun()) {
            (Kind::Abs(_, body), Some((a, _))) if a == x.ty() => Ok(body.fill(x, 0)),
            _ => Err("expected an abstraction of the right type".into()),
        }
    }

    fn bind(&self, x: &Term, depth: u32) -> Term {
        match self.kind() {
            Kind::Var(_) if self == x => make(Kind::Bound(depth), x.ty().clone()),
            Kind::Var(_) | Kind::Const(_) | Kind::Bound(_) => self.clone(),
            Kind::App(f, a) => {
                let (g, b) = (f.bind(x, depth), a.bind(x, depth));
                self.rebuild_app(f, a, g, b)
            }
            Kind::Abs(n, body) => self.rebuild_abs(n, body, body.bind(x, depth + 1)),
        }
    }

    fn fill(&self, x: &Term, depth: u32) -> Term {
        if self.0.loose <= depth {
            return self.clone();
        }
        match self.kind() {
            Kind::Bound(i) if *i == depth => x.clone(),
            Kind::Var(_) | Kind::Const(_) | Kind::Bound(_) => self.clone(),
            Kind::App(f, a) => raw_app(f.fill(x, depth), a.fill(x, depth)),
            Kind::Abs(n, body) => self.rebuild_abs(n, body, body.fill(x, depth + 1)),
        }
    }

    fn rebuild_app(&self, f: &Term, a: &Term, g: Term, b: Term) -> Term {
        if Rc::ptr_eq(&f.0, &g.0) && Rc::ptr_eq(&a.0, &b.0) {
            return self.clone();
        }
        raw_app(g, b)
    }

    fn rebuild_abs(&self, name: &Name, old: &Term, new: Term) -> Term {
        match self.ty().dest_fun() {
            Some((arg, _)) if !Rc::ptr_eq(&old.0, &new.0) => raw_abs(name.clone(), arg, new),
            _ => self.clone(),
        }
    }

    pub(crate) fn replace(&self, map: &[(Term, Term)]) -> Term {
        match self.kind() {
            Kind::Var(_) => match map.iter().find(|(x, _)| x == self) {
                Some((_, t)) => t.clone(),
                None => self.clone(),
            },
            Kind::Const(_) | Kind::Bound(_) => self.clone(),
            Kind::App(f, a) => {
                let (g, b) = (f.replace(map), a.replace(map));
                self.rebuild_app(f, a, g, b)
            }
            Kind::Abs(n, body) => self.rebuild_abs(n, body, body.replace(map)),
        }
    }

    pub(crate) fn retype(&self, map: &[(Name, Type)]) -> Term {
        match self.kind() {
            Kind::Var(n) => make(Kind::Var(n.clone()), self.ty().subst(map)),
            Kind::Const(n) => make(Kind::Const(n.clone()), self.ty().subst(map)),
            Kind::Bound(i) => make(Kind::Bound(*i), self.ty().subst(map)),
            Kind::App(f, a) => raw_app(f.retype(map), a.retype(map)),
            Kind::Abs(n, body) => {
                make(Kind::Abs(n.clone(), body.retype(map)), self.ty().subst(map))
            }
        }
    }

    pub fn has_free(&self, x: &Term) -> bool {
        match self.kind() {
            Kind::Var(_) => self == x,
            Kind::Const(_) | Kind::Bound(_) => false,
            Kind::App(f, a) => f.has_free(x) || a.has_free(x),
            Kind::Abs(_, body) => body.has_free(x),
        }
    }

    pub fn free_vars(&self, out: &mut Vec<Term>) {
        match self.kind() {
            Kind::Var(_) if !out.contains(self) => out.push(self.clone()),
            Kind::Var(_) | Kind::Const(_) | Kind::Bound(_) => {}
            Kind::App(f, a) => {
                f.free_vars(out);
                a.free_vars(out);
            }
            Kind::Abs(_, body) => body.free_vars(out),
        }
    }

    pub fn type_vars(&self, out: &mut BTreeSet<Name>) {
        self.ty().vars(out);
        match self.kind() {
            Kind::Var(_) | Kind::Const(_) | Kind::Bound(_) => {}
            Kind::App(f, a) => {
                f.type_vars(out);
                a.type_vars(out);
            }
            Kind::Abs(_, body) => body.type_vars(out),
        }
    }
}
