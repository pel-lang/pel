use crate::check::{check, Axiom, Proof};
use crate::core::*;
use crate::interface::{check_import, compat_goals, hash};
use crate::logic::*;
use crate::semantics::obligations;
use crate::sexpr::Sx;
use crate::Res;
use std::collections::BTreeSet;

pub const FORMAT: &str = "pel-package-4";

pub const COMPAT: &str = "pel-compat-1";

pub trait Wire: Sized {
    fn put(&self) -> Sx;
    fn get(x: &Sx) -> Res<Self>;
}

macro_rules! number {
    ($($t:ty),*) => {$(
        impl Wire for $t {
            fn put(&self) -> Sx { Sx::Atom(self.to_string()) }
            fn get(x: &Sx) -> Res<Self> { x.num() }
        }
    )*};
}
number!(u8, u32, usize, i128, bool);

impl Wire for String {
    fn put(&self) -> Sx {
        Sx::Atom(self.clone())
    }
    fn get(x: &Sx) -> Res<Self> {
        let a = x.atom()?;
        let ok = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.';
        if a.starts_with(|c: char| c.is_ascii_digit()) || !a.chars().all(ok) {
            return Err(format!("bad name {a}"));
        }
        Ok(a.into())
    }
}

impl Wire for Hash {
    fn put(&self) -> Sx {
        Sx::Atom(self.0.clone())
    }
    fn get(x: &Sx) -> Res<Self> {
        let a = x.atom()?;
        let hex = |c: char| c.is_ascii_digit() || ('a'..='f').contains(&c);
        if a.len() != 64 || !a.chars().all(hex) {
            return Err(format!("bad hash {a}"));
        }
        Ok(Hash(a.into()))
    }
}

impl<T: Wire> Wire for Box<T> {
    fn put(&self) -> Sx {
        (**self).put()
    }
    fn get(x: &Sx) -> Res<Self> {
        T::get(x).map(Box::new)
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn put(&self) -> Sx {
        Sx::List(self.iter().map(T::put).collect())
    }
    fn get(x: &Sx) -> Res<Self> {
        x.list()?.iter().map(T::get).collect()
    }
}

impl<T: Wire> Wire for Option<T> {
    fn put(&self) -> Sx {
        Sx::List(self.iter().map(T::put).collect())
    }
    fn get(x: &Sx) -> Res<Self> {
        match x.list()? {
            [] => Ok(None),
            [x] => Ok(Some(T::get(x)?)),
            _ => Err("bad option".into()),
        }
    }
}

impl<A: Wire, B: Wire> Wire for (A, B) {
    fn put(&self) -> Sx {
        Sx::List(vec![self.0.put(), self.1.put()])
    }
    fn get(x: &Sx) -> Res<Self> {
        match x.list()? {
            [a, b] => Ok((A::get(a)?, B::get(b)?)),
            _ => Err("bad pair".into()),
        }
    }
}

macro_rules! variants {
    ($t:ident { $($name:ident $(( $($f:ident),+ ))? = $tag:literal),* $(,)? }) => {
        impl Wire for $t {
            fn put(&self) -> Sx {
                match self {
                    $($t::$name $(( $($f),+ ))? => Sx::List(vec![Sx::Atom($tag.into()) $($(, $f.put())+)?]),)*
                }
            }
            fn get(x: &Sx) -> Res<Self> {
                let (tag, rest) = x.list()?.split_first().ok_or("empty node")?;
                match (tag.atom()?, rest) {
                    $(($tag, [$($($f),+)?]) => Ok($t::$name $(( $(Wire::get($f)?),+ ))?),)*
                    (tag, _) => Err(format!("bad node {tag}")),
                }
            }
        }
    };
}

macro_rules! record {
    ($t:ident { $($f:ident),* }) => {
        impl Wire for $t {
            fn put(&self) -> Sx {
                Sx::List(vec![$(self.$f.put()),*])
            }
            fn get(x: &Sx) -> Res<Self> {
                match x.list()? {
                    [$($f),*] => Ok($t { $($f: Wire::get($f)?),* }),
                    _ => Err(concat!("bad ", stringify!($t)).into()),
                }
            }
        }
    };
}

variants!(Ty {
    U8 = "u8", U16 = "u16", U32 = "u32", U64 = "u64", Usize = "usize", I64 = "i64",
    Tag(n) = "tag", Int = "int",
});
variants!(Slot { Int(t) = "val", Slice(t) = "ref", MutSlice(t) = "mut" });
variants!(Op { Add = "+", Sub = "-", Mul = "*", Div = "/", Mod = "%" });
variants!(Rel { Eq = "=", Ne = "!=", Lt = "<", Le = "<=" });
variants!(Kind { Int = "int", Arr(t) = "arr" });
variants!(Arg { Int(t) = "i", Arr(a) = "a" });
variants!(Term {
    Lit(n) = "n", Var(v) = "v", Bound(i) = "b", Len(a) = "len", Add(a, b) = "+", Mul(a, b) = "*",
    Div(a, k) = "/", Mod(a, k) = "%", Sel(a, i) = "@", App(f, args) = "app",
});
variants!(Formula {
    True = "true", False = "false", Le(a, b) = "<=", Eq(a, b) = "=", Not(a) = "not",
    And(a, b) = "and", Or(a, b) = "or", Imp(a, b) = "imp", All(a) = "all", Ex(a) = "ex",
    Pred(p, args) = "pred",
});
variants!(Tree { Leaf(t) = "leaf", If(c, a, b) = "if" });
variants!(Expr {
    Lit(n) = "n", Var(v) = "v", Len(a) = "len", Get(a, i) = "@", Cast(t, e) = "as",
    Bin(t, op, a, b) = "bin",
});
variants!(Cond {
    Const(b) = "const", Cmp(t, r, a, b) = "cmp", Not(a) = "not", And(a, b) = "and", Or(a, b) = "or",
});
variants!(CallArg { Val(e) = "val", Arr(a) = "arr" });
variants!(View { Of(a) = "of", Part(a, i, j) = "part", Empty = "empty" });
variants!(StmtKind {
    Set(v, e) = "set", SetView(v, x) = "view", Store(a, i, e) = "store", If(c, a, b) = "if", While(c, i, m, b) = "while",
    Call(r, f, a) = "call", Return(v) = "return", Assert(f) = "assert", Lemma(f, a) = "lemma",
    GhostIf(c, a, b) = "ghost-if",
});
variants!(Axiom {
    Unfold(t) = "unfold", Divide(t) = "divide", Elem(t) = "elem", Length(a) = "length",
    Cong(t, u) = "cong",
});
variants!(Proof {
    Absurd(h) = "absurd", Linear(p) = "lin", And(h, n) = "and", Or(h, a, b) = "or",
    Inst(h, t, n) = "inst", Witness(h, v, n) = "wit", Axiom(a, n) = "ax",
});
variants!(Body { Code(b) = "code", Trusted = "trusted", Import(i) = "import" });
record!(Enum { name, variants });
record!(Pred { name, params, body });
record!(SpecFn { name, params, measure, body });
record!(Stmt { line, kind });
record!(Func { name, line, public, ghost, slots, params, results, regions, returns, requires, ensures, measure, body });
record!(Module { name, imports, enums, preds, specs, funcs });

#[derive(Clone, Debug, PartialEq)]
pub struct Package {
    pub format: String,
    pub module: Module,
    pub proofs: Vec<Proof>,
}

impl Package {
    pub fn encode(&self) -> String {
        let parts = vec![Sx::Atom(self.format.clone()), self.module.put(), self.proofs.put()];
        let mut out = String::new();
        Sx::List(parts).write(&mut out);
        out
    }

    pub fn decode(text: &str) -> Res<Package> {
        match Sx::parse(text)?.list()? {
            [f, m, p] if f.atom()? == FORMAT => Ok(Package {
                format: FORMAT.into(),
                module: Wire::get(m)?,
                proofs: Wire::get(p)?,
            }),
            _ => Err("unknown package format".into()),
        }
    }

    pub fn verify(&self) -> Res<usize> {
        let mut names = BTreeSet::new();
        for f in &self.module.funcs {
            if !names.insert(&f.name) {
                return Err(format!("duplicate function {}", f.name));
            }
        }
        for f in &self.module.funcs {
            if let Body::Import(i) = f.body {
                if f.public || i as usize >= self.module.imports.len() {
                    return Err(format!("{} is a bad import", f.name));
                }
            }
        }
        let (specs, goals) = obligations(&self.module)?;
        if goals.len() != self.proofs.len() {
            return Err(format!("{} obligations but {} proofs", goals.len(), self.proofs.len()));
        }
        for (goal, proof) in goals.iter().zip(&self.proofs) {
            check(goal, &specs, proof)
                .map_err(|e| format!("line {}: {}: {e}", goal.line, goal.name))?;
        }
        Ok(goals.len())
    }
}

pub fn encode_compat(proofs: &Vec<Proof>) -> String {
    let mut out = String::new();
    Sx::List(vec![Sx::Atom(COMPAT.into()), proofs.put()]).write(&mut out);
    out
}

pub fn verify_link(packages: &[Package]) -> Res<usize> {
    let mut count = 0;
    let mut used = BTreeSet::new();
    for (n, package) in packages.iter().enumerate() {
        let module = &package.module;
        let fail = |e: String| format!("{}: {e}", module.name);
        let earlier = &packages[..n];
        if earlier.iter().any(|p| p.module.name == module.name) {
            return Err(fail("the package is listed twice".into()));
        }
        for (i, (name, Hash(want))) in module.imports.iter().enumerate() {
            let Some(dep) = earlier.iter().find(|p| p.module.name == *name) else {
                return Err(fail(format!("import {name} must be listed before it")));
            };
            let found = hash(&dep.module)?;
            if found != *want {
                return Err(fail(format!("import {name} has interface {found}, expected {want}")));
            }
            check_import(module, i, &dep.module).map_err(fail)?;
            used.insert(name);
        }
        count += package.verify().map_err(fail)?;
    }
    let unused = packages.iter().rev().skip(1).find(|p| !used.contains(&p.module.name));
    match (packages.is_empty(), unused) {
        (true, _) => Err("no packages".into()),
        (_, Some(p)) => Err(format!("{} is not imported by any package", p.module.name)),
        _ => Ok(count),
    }
}

pub fn modules(packages: &[Package]) -> Vec<&Module> {
    packages.iter().map(|p| &p.module).collect()
}

pub fn verify_compat(old: &[Package], new: &[Package], text: &str) -> Res<usize> {
    verify_link(old).map_err(|e| format!("old package: {e}"))?;
    verify_link(new).map_err(|e| format!("new package: {e}"))?;
    let proofs: Vec<Proof> = match Sx::parse(text)?.list()? {
        [f, p] if f.atom()? == COMPAT => Wire::get(p)?,
        _ => return Err("unknown compatibility proof format".into()),
    };
    let (specs, goals) = compat_goals(&modules(old), &modules(new))?;
    if goals.len() != proofs.len() {
        return Err(format!("{} obligations but {} proofs", goals.len(), proofs.len()));
    }
    for (goal, proof) in goals.iter().zip(&proofs) {
        check(goal, &specs, proof).map_err(|e| format!("{}: {e}", goal.name))?;
    }
    Ok(goals.len())
}

pub fn ledger(modules: &[&Module]) -> Vec<String> {
    let mut out = vec![
        "pel kernel: logic, program semantics, package reader, linker, interface printer".to_string(),
        "rustc and hardware that run the checker".to_string(),
        "slices hold at most 2^63-1 elements".to_string(),
        "stack space and running time are not modelled".to_string(),
    ];
    for m in modules {
        for (name, Hash(hash)) in &m.imports {
            if !modules.iter().any(|d| d.name == *name) {
                out.push(format!("{}: unchecked import {name} {hash}", m.name));
            }
        }
        for f in m.funcs.iter().filter(|f| f.body == Body::Trusted) {
            let kind = if f.ghost { "proof fn" } else { "fn" };
            out.push(format!("{}: trust {kind} {}", m.name, f.name));
        }
    }
    out
}

pub fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    let worker = std::thread::Builder::new().stack_size(1 << 30).spawn(f);
    match worker.map(|w| w.join()) {
        Ok(Ok(v)) => v,
        _ => std::process::exit(101),
    }
}
