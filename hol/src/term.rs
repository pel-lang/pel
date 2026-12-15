use crate::Res;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::hash::{Hash, Hasher};
use std::rc::{Rc, Weak};

pub mod table;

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
    free: bool,
    redex: bool,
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
    thread_local! {
        static BOOL: Type = Type::App("bool".into(), Rc::new([]));
    }
    BOOL.with(Clone::clone)
}

fn raw_fun(a: Type, b: Type) -> Type {
    thread_local! {
        static FUN: Name = "fun".into();
    }
    Type::App(FUN.with(Clone::clone), Rc::new([a, b]))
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
        self.substitution(map).unwrap_or_else(|| self.clone())
    }

    fn substitution(&self, map: &[(Name, Type)]) -> Option<Type> {
        match self {
            Type::Var(n) => map.iter().find(|(m, _)| m == n).map(|(_, t)| t.clone()),
            Type::App(n, args) => {
                let mut new = None;
                for (i, a) in args.iter().enumerate() {
                    if let Some(b) = a.substitution(map) {
                        new.get_or_insert_with(|| args.to_vec())[i] = b;
                    }
                }
                new.map(|updated| Type::App(n.clone(), updated.into()))
            }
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
    #[inline]
    fn eq(&self, other: &Term) -> bool {
        Rc::ptr_eq(&self.0, &other.0) || self.0.hash == other.0.hash && self.same_structure(other)
    }
}

impl Term {
    fn same_structure(&self, other: &Term) -> bool {
        if self.0.ty != other.0.ty {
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

const SHARE_BYTES: usize = 64 << 20;

thread_local! {
    static NODES: RefCell<Box<[Weak<Node>]>> = RefCell::new(vec![Weak::new(); 8192].into_boxed_slice());
}

fn identical(kind: &Kind, ty: &Type, old: &Node) -> bool {
    match (kind, &old.kind) {
        (Kind::App(f, x), Kind::App(g, y)) => Rc::ptr_eq(&f.0, &g.0) && Rc::ptr_eq(&x.0, &y.0),
        (Kind::Abs(a, x), Kind::Abs(b, y)) => Rc::ptr_eq(&x.0, &y.0) && a == b && ty == &old.ty,
        (Kind::Var(a), Kind::Var(b)) | (Kind::Const(a), Kind::Const(b)) => a == b && ty == &old.ty,
        (Kind::Bound(a), Kind::Bound(b)) => a == b && ty == &old.ty,
        _ => false,
    }
}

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
    let free = match &kind {
        Kind::Var(_) => true,
        Kind::Const(_) | Kind::Bound(_) => false,
        Kind::App(f, x) => f.0.free || x.0.free,
        Kind::Abs(_, b) => b.0.free,
    };
    let redex = match &kind {
        Kind::App(f, x) => matches!(f.kind(), Kind::Abs(..)) || f.has_redex() || x.has_redex(),
        Kind::Abs(_, b) => b.has_redex(),
        _ => false,
    };
    let hash = h.finish();
    if crate::node_bytes() < SHARE_BYTES && matches!(kind, Kind::App(..) | Kind::Abs(..)) {
        return Term(crate::allocate(Node { kind, ty, hash, loose, free, redex }));
    }
    NODES.with_borrow_mut(|cache| {
        let index = (hash >> 32) as usize & (cache.len() - 1);
        let slot = &mut cache[index];
        if let Some(found) = slot.upgrade() {
            if found.hash == hash && identical(&kind, &ty, &found) {
                return Term(found);
            }
        }
        let new = crate::allocate(Node { kind, ty, hash, loose, free, redex });
        *slot = Rc::downgrade(&new);
        Term(new)
    })
}

#[derive(Debug)]
pub(crate) struct Equation {
    head: Term,
    left: Term,
    right: Term,
    whole: std::cell::OnceCell<Term>,
}

impl Equation {
    pub(crate) fn new(left: &Term, right: &Term) -> Res<Self> {
        Ok(Self {
            head: Term::equality_head(left, right)?,
            left: left.clone(),
            right: right.clone(),
            whole: Default::default(),
        })
    }

    pub(crate) fn sides(&self) -> (&Term, &Term) {
        (&self.left, &self.right)
    }

    pub(crate) fn term(&self) -> &Term {
        self.whole.get_or_init(|| raw_app(raw_app(self.head.clone(), self.left.clone()), self.right.clone()))
    }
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

    pub fn has_redex(&self) -> bool {
        self.0.redex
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
        Self::checked_app(f.clone(), x.clone())
    }

    fn checked_app(f: Term, x: Term) -> Res<Term> {
        let Some((input, output)) = f.ty().dest_fun() else {
            return Err("ill-typed application".into());
        };
        if input != x.ty() {
            return Err("ill-typed application".into());
        }
        let ty = output.clone();
        Ok(make(Kind::App(f, x), ty))
    }

    pub fn abs(x: &Term, body: &Term) -> Res<Term> {
        x.closed()?;
        body.closed()?;
        let Kind::Var(name) = x.kind() else { return Err("can only abstract a variable".into()) };
        Ok(raw_abs(name.clone(), x.ty(), body.bind(x, 0)))
    }

    fn equality_head(a: &Term, b: &Term) -> Res<Term> {
        thread_local! {
            static EQUALS: RefCell<FxMap<Type, Term>> = RefCell::new(Default::default());
        }
        let head = EQUALS.with_borrow_mut(|table| -> Res<Term> {
            if let Some(t) = table.get(a.ty()) {
                return Ok(t.clone());
            }
            let ty = Type::fun(a.ty().clone(), Type::fun(a.ty().clone(), Type::bool()));
            let t = Term::constant("=", ty)?;
            if table.len() >= 1024 {
                table.clear();
            }
            table.insert(a.ty().clone(), t.clone());
            Ok(t)
        })?;
        a.closed()?;
        b.closed()?;
        if a.ty() != b.ty() {
            return Err("ill-typed application".into());
        }
        Ok(head)
    }

    pub fn eq(a: &Term, b: &Term) -> Res<Term> {
        let head = Self::equality_head(a, b)?;
        Ok(raw_app(raw_app(head, a.clone()), b.clone()))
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
        if !self.0.free {
            return self.clone();
        }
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
        if !self.0.free {
            return self.clone();
        }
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
            Kind::Var(n) => self.ty().substitution(map)
                .map_or_else(|| self.clone(), |t| make(Kind::Var(n.clone()), t)),
            Kind::Const(n) => self.ty().substitution(map)
                .map_or_else(|| self.clone(), |t| make(Kind::Const(n.clone()), t)),
            Kind::Bound(i) => self.ty().substitution(map)
                .map_or_else(|| self.clone(), |t| make(Kind::Bound(*i), t)),
            Kind::App(f, a) => self.rebuild_app(f, a, f.retype(map), a.retype(map)),
            Kind::Abs(n, body) => {
                let b = body.retype(map);
                match self.ty().substitution(map) {
                    Some(ty) => make(Kind::Abs(n.clone(), b), ty),
                    None => self.rebuild_abs(n, body, b),
                }
            }
        }
    }

    pub fn has_free(&self, x: &Term) -> bool {
        if !self.0.free {
            return false;
        }
        match self.kind() {
            Kind::Var(_) => self == x,
            Kind::Const(_) | Kind::Bound(_) => false,
            Kind::App(f, a) => f.has_free(x) || a.has_free(x),
            Kind::Abs(_, body) => body.has_free(x),
        }
    }

    pub fn free_vars(&self, out: &mut Vec<Term>) {
        if !self.0.free {
            return;
        }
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

impl Drop for Node {
    fn drop(&mut self) {
        crate::release::<Self>();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::thm::Thm;

    #[test]
    fn matching_hashes_still_compare_structure_and_types() -> Res<()> {
        let x = Term::var("x", Type::bool())?;
        let y = Term::var("y", Type::bool())?;
        let collision = |name: &str, ty| Term(crate::allocate(Node {
            kind: Kind::Var(name.into()),
            ty,
            hash: x.0.hash,
            loose: 0,
            free: true,
            redex: false,
        }));
        let mismatch = collision("y", Type::bool());
        assert_ne!(x, mismatch);
        assert_ne!(x, collision("x", Type::fun(Type::bool(), Type::bool())));
        let f = Term::abs(&x, &x)?;
        let g = Term::abs(&y, &y)?;
        assert_eq!(f, g);
        assert_ne!(Term::app(&f, &x)?, Term::app(&g, &mismatch)?);
        Ok(())
    }

    #[test]
    fn equation_sides_and_conclusions_agree() -> Res<()> {
        let x = Term::var("x", Type::bool())?;
        let y = Term::var("y", Type::bool())?;
        let f = Term::abs(&x, &x)?;
        assert!(Equation::new(&x, &f).is_err());
        let Kind::Abs(_, bound) = f.kind() else { unreachable!() };
        assert!(Equation::new(bound, &x).is_err());
        assert!(Equation::new(&x, bound).is_err());
        assert!(Thm::refl(bound).is_err());
        let eq = Equation::new(&x, &y)?;
        assert_eq!(eq.sides(), (&x, &y));
        assert!(eq.whole.get().is_none());
        assert_eq!(eq.term(), &Term::eq(&x, &y)?);
        assert_eq!(eq.term().key(), eq.term().key());
        let h = Thm::assume(&x)?;
        assert!(h.dest_eq().is_none());
        let arg = Term::app(&f, &x)?;
        let beta = Thm::beta(&arg)?;
        let reverse = Thm::assume(&Term::eq(&x, &arg)?)?;
        let trans = Thm::trans(&reverse, &beta)?;
        assert!(Thm::trans(&beta, &beta).is_err());
        assert!(Thm::eq_mp(&beta, &h).is_err());
        let comb = Thm::comb(&Thm::refl(&f)?, &beta)?;
        assert!(Thm::abs(&x, &reverse).is_err());
        let abs = Thm::abs(&y, &reverse)?;
        let deduct = Thm::deduct(&h, &Thm::assume(&y)?)?;
        for th in [Thm::refl(&x)?, beta, reverse, trans, comb, abs, deduct] {
            let (a, b) = th.dest_eq().unwrap();
            assert_eq!(th.concl(), &Term::eq(a, b)?);
            assert_eq!(th.concl().dest_eq(), Some((a, b)));
            assert_eq!(th.statement().0, *th.concl());
            assert_eq!(th.clone().concl().key(), th.concl().key());
        }
        Ok(())
    }

    #[test]
    fn redex_summary_tracks_substitution_and_beta_reduction() -> Res<()> {
        fn check(t: &Term) -> bool {
            let found = match t.kind() {
                Kind::App(f, x) => {
                    let (a, b) = (check(f), check(x));
                    matches!(f.kind(), Kind::Abs(..)) || a || b
                }
                Kind::Abs(_, b) => check(b),
                _ => false,
            };
            assert_eq!(t.has_redex(), found);
            found
        }
        let x = Term::var("x", Type::bool())?;
        let id = Term::abs(&x, &x)?;
        let f = Term::var("f", id.ty().clone())?;
        let app = Term::app(&f, &x)?;
        assert!(!check(&app));
        let substituted = app.replace(&[(f.clone(), id.clone())]);
        assert!(check(&substituted));
        assert!(check(&Term::abs(&x, &substituted)?));
        let closed = Term::abs(&f, &app)?;
        assert!(!check(&closed));
        let expanded = Term::app(&closed, &id)?;
        assert!(check(&expanded));
        let inner = Thm::beta(&expanded)?;
        let inner = inner.concl().dest_eq().unwrap().1;
        assert!(check(inner));
        let reduced = Thm::beta(inner)?;
        assert!(!check(reduced.concl().dest_eq().unwrap().1));
        assert!(check(&Term::app(&id, inner)?));
        Ok(())
    }

    #[test]
    fn sharing_requires_exact_types_and_binders() {
        let before = crate::LIVE.replace(SHARE_BYTES);
        {
            let p = Term::var("p", Type::bool()).unwrap();
            let q = Term::var("q", Type::bool()).unwrap();
            let id = Term::abs(&p, &p).unwrap();
            let again = Term::abs(&p, &p).unwrap();
            assert!(Rc::ptr_eq(&id.0, &again.0));
            let renamed = Term::abs(&q, &q).unwrap();
            assert_eq!(id, renamed);
            assert!(matches!(renamed.kind(), Kind::Abs(name, _) if &**name == "q"));
            let t = Type::Var("'t".into());
            let other = Term::var("p", t.clone()).unwrap();
            let poly = Term::abs(&other, &other).unwrap();
            assert_eq!(id.0.hash, poly.0.hash);
            assert_ne!(id, poly);
            assert_eq!(poly.ty(), &Type::fun(t.clone(), t));
            assert_eq!(Term::app(&poly, &other).unwrap().ty(), other.ty());
            assert!(Term::app(&poly, &p).is_err());
            let weak = Rc::downgrade(&poly.0);
            drop(poly);
            assert!(weak.upgrade().is_none());
            let nodes = crate::node_bytes();
            let th = Thm::assume(&p).unwrap();
            let also = th.clone();
            assert!(crate::node_bytes() > nodes);
            drop(th);
            assert!(crate::node_bytes() > nodes);
            drop(also);
            assert_eq!(crate::node_bytes(), nodes);
        }
        assert_eq!(crate::LIVE.replace(before), SHARE_BYTES);
    }

    #[test]
    fn equality_keeps_application_checks_after_hits_and_eviction() {
        let p = Term::var("p", Type::bool()).unwrap();
        let id = Term::abs(&p, &p).unwrap();
        let Kind::Abs(_, loose) = id.kind() else { unreachable!() };
        for i in 0..=1024 {
            let t = Type::Var(format!("'t{i}").into());
            let x = Term::var("x", t).unwrap();
            assert!(Term::eq(&x, &x).is_ok());
            assert!(Term::eq(&x, &p).is_err());
        }
        assert!(Term::eq(&p, &p).is_ok());
        assert!(Term::eq(&p, loose).is_err());
        assert!(Term::eq(loose, &p).is_err());
    }

    #[test]
    fn type_substitution_visits_hidden_types_and_shares_untouched_terms() {
        let v = Type::Var("'a".into());
        let x = Term::var("x", v.clone()).unwrap();
        let p = Term::var("p", Type::bool()).unwrap();
        let f = Term::abs(&x, &p).unwrap();
        let t = Term::app(&f, &x).unwrap();
        let a = Term::abs(&p, &t).unwrap();
        let same = a.retype(&[("'b".into(), Type::bool())]);
        assert!(Rc::ptr_eq(&same.0, &a.0));
        let changed = a.retype(&[("'a".into(), Type::bool())]);
        assert_eq!(a.ty(), changed.ty());
        assert_ne!(a, changed);
        let y = Term::var("x", Type::bool()).unwrap();
        let applied = Term::app(&Term::abs(&y, &p).unwrap(), &y).unwrap();
        assert_eq!(changed, Term::abs(&p, &applied).unwrap());
        let replacement = Type::fun(v.clone(), Type::bool());
        let map = [("'a".into(), replacement.clone()), ("'a".into(), Type::bool())];
        assert_eq!(Type::fun(v.clone(), v).subst(&map), Type::fun(replacement.clone(), replacement));
    }
}
