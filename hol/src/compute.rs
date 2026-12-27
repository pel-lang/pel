use crate::term::{const_type, Kind, Name, Term, Type};
use crate::thm::Thm;
use crate::Res;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

pub const FUEL: u64 = 20_000_000;
pub const CELLS: u64 = 2_000_000;
pub const DEPTH: u32 = 1_000;

pub const RULES: [(&str, &str); 31] = [
    ("suc_0", "(= (SUC 0) (BIT1 0))"),
    ("suc_b0", "(= (SUC (BIT0 n)) (BIT1 n))"),
    ("suc_b1", "(= (SUC (BIT1 n)) (BIT0 (SUC n)))"),
    ("b0_0", "(= (BIT0 0) 0)"),
    ("add_0l", "(= (+ 0 n) n)"),
    ("add_0r", "(= (+ n 0) n)"),
    ("add_00", "(= (+ (BIT0 m) (BIT0 n)) (BIT0 (+ m n)))"),
    ("add_01", "(= (+ (BIT0 m) (BIT1 n)) (BIT1 (+ m n)))"),
    ("add_10", "(= (+ (BIT1 m) (BIT0 n)) (BIT1 (+ m n)))"),
    ("add_11", "(= (+ (BIT1 m) (BIT1 n)) (BIT0 (SUC (+ m n))))"),
    ("mult_0l", "(= (* 0 n) 0)"),
    ("mult_00", "(= (* (BIT0 m) n) (BIT0 (* m n)))"),
    ("mult_11", "(= (* (BIT1 m) n) (+ n (BIT0 (* m n))))"),
    ("lt_true", "(==> (= (+ a (SUC d)) b) (<=> (< a b) T))"),
    ("lt_false", "(==> (= (+ b d) a) (<=> (< a b) F))"),
    ("le_true", "(==> (= (+ a d) b) (<=> (<= a b) T))"),
    ("le_false", "(==> (= (+ b (SUC d)) a) (<=> (<= a b) F))"),
    ("eq_lt", "(==> (= (+ a (SUC d)) b) (<=> (= a b) F))"),
    ("eq_gt", "(==> (= (+ b (SUC d)) a) (<=> (= a b) F))"),
    ("eq_refl", "(<=> (= n n) T)"),
    ("diff", "(==> (= (+ b d) a) (= (DIFF a b) d))"),
    ("div", "(==> (= (+ (* q b) r) a) (==> (< r b) (= (DIV a b) q)))"),
    ("mod", "(==> (= (+ (* q b) r) a) (==> (< r b) (= (MOD a b) r)))"),
    ("cond_t", "(= (COND T a:a b:a) a:a)"),
    ("cond_f", "(= (COND F a:a b:a) b:a)"),
    ("and_t", "(<=> (/\\ T p:b) p:b)"),
    ("and_f", "(<=> (/\\ F p:b) F)"),
    ("or_t", "(<=> (\\/ T p:b) T)"),
    ("or_f", "(<=> (\\/ F p:b) p:b)"),
    ("not_t", "(<=> (~ T) F)"),
    ("not_f", "(<=> (~ F) T)"),
];

const SUC: &[&str] = &["suc_0", "suc_b0", "suc_b1"];
const ADD: &[&str] = &["add_0l", "add_0r", "add_00", "add_01", "add_10", "add_11"];
const MUL: &[&str] = &["b0_0", "mult_0l", "mult_00", "mult_11"];
const CMP: &[&str] = &["lt_true", "lt_false", "le_true", "le_false", "eq_lt", "eq_gt", "eq_refl"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Suc,
    Add,
    Mul,
    Diff,
    Div,
    Mod,
    Lt,
    Le,
    Eq,
    Cond,
    And,
    Or,
    Not,
}

impl Op {
    fn of(name: &str) -> Option<(Op, usize)> {
        Some(match name {
            "SUC" => (Op::Suc, 1),
            "+" => (Op::Add, 2),
            "*" => (Op::Mul, 2),
            "DIFF" => (Op::Diff, 2),
            "DIV" => (Op::Div, 2),
            "MOD" => (Op::Mod, 2),
            "<" => (Op::Lt, 2),
            "<=" => (Op::Le, 2),
            "=" => (Op::Eq, 2),
            "COND" => (Op::Cond, 3),
            "/\\" => (Op::And, 2),
            "\\/" => (Op::Or, 2),
            "~" => (Op::Not, 1),
            _ => return None,
        })
    }

    fn needs(self) -> Vec<&'static str> {
        let groups: &[&[&str]] = match self {
            Op::Suc => &[SUC],
            Op::Add => &[SUC, ADD],
            Op::Mul => &[SUC, ADD, MUL],
            Op::Lt | Op::Le | Op::Eq => &[SUC, ADD, CMP],
            Op::Diff => &[SUC, ADD, &["diff"]],
            Op::Div => &[SUC, ADD, MUL, CMP, &["div"]],
            Op::Mod => &[SUC, ADD, MUL, CMP, &["mod"]],
            Op::Cond => &[&["cond_t", "cond_f"]],
            Op::And => &[&["and_t", "and_f"]],
            Op::Or => &[&["or_t", "or_f"]],
            Op::Not => &[&["not_t", "not_f"]],
        };
        groups.iter().flat_map(|g| g.iter().copied()).collect()
    }
}

fn reserved(name: &str) -> bool {
    Op::of(name).is_some() || ["0", "BIT0", "BIT1", "T", "F"].contains(&name)
}

fn num() -> Type {
    Type::App("num".into(), Rc::new([]))
}

fn read(text: &str) -> Res<Term> {
    let spaced = text.replace('(', " ( ").replace(')', " ) ");
    let toks: Vec<&str> = spaced.split_whitespace().collect();
    let mut at = 0;
    let t = read_at(&toks, &mut at)?;
    match at == toks.len() {
        true => Ok(t),
        false => Err("compute: bad rule text".into()),
    }
}

fn read_at(toks: &[&str], at: &mut usize) -> Res<Term> {
    let tok = *toks.get(*at).ok_or("compute: bad rule text")?;
    *at += 1;
    if tok != "(" {
        return atom(tok, None);
    }
    let head = *toks.get(*at).ok_or("compute: bad rule text")?;
    *at += 1;
    let mut args = vec![];
    while toks.get(*at) != Some(&")") {
        args.push(read_at(toks, at)?);
    }
    *at += 1;
    let mut f = atom(head, args.first().map(|a| a.ty().clone()))?;
    for a in &args {
        f = Term::app(&f, a)?;
    }
    Ok(f)
}

const BUILTIN: [&str; 17] = ["0", "SUC", "BIT0", "BIT1", "+", "*", "DIFF", "DIV", "MOD", "<", "<=", "T", "F", "/\\", "\\/", "~", "COND"];

fn builtin_type(name: &str) -> Option<Type> {
    let (b, n, a) = (Type::bool(), num(), Type::Var("'a".into()));
    let f = |x: &Type, y: &Type| Type::fun(x.clone(), y.clone());
    Some(match name {
        "0" => n,
        "T" | "F" => b,
        "SUC" | "BIT0" | "BIT1" => f(&n, &n),
        "+" | "*" | "DIFF" | "DIV" | "MOD" => f(&n, &f(&n, &n)),
        "<" | "<=" => f(&n, &f(&n, &b)),
        "/\\" | "\\/" => f(&b, &f(&b, &b)),
        "~" => f(&b, &b),
        "COND" => f(&b, &f(&a, &f(&a, &a))),
        _ => return None,
    })
}

fn check_builtin_types() -> Res<()> {
    for name in BUILTIN {
        let Some(general) = const_type(name) else { continue };
        let ty = builtin_type(name).ok_or("compute: bad rule text")?;
        if !general.matches(&ty, &mut vec![]) || !ty.matches(&general, &mut vec![]) {
            return Err(format!("compute: {name} has another type than its laws"));
        }
    }
    Ok(())
}

fn atom(tok: &str, first: Option<Type>) -> Res<Term> {
    let (b, n, a) = (Type::bool(), num(), Type::Var("'a".into()));
    let f = |x: &Type, y: &Type| Type::fun(x.clone(), y.clone());
    let ty = match tok {
        "=" => {
            let x = first.ok_or("compute: bad rule text")?;
            f(&x, &f(&x, &b))
        }
        "<=>" | "==>" => f(&b, &f(&b, &b)),
        _ if builtin_type(tok).is_some() => builtin_type(tok).ok_or("compute: bad rule text")?,
        _ => {
            let (name, ty) = match tok.split_once(':') {
                Some((x, "b")) => (x, b),
                Some((x, "a")) => (x, a),
                _ => (tok, n),
            };
            return Term::var(name, ty);
        }
    };
    let name = if tok == "<=>" { "=" } else { tok };
    Term::constant(name, ty)
}

fn strip(t: &Term) -> (Term, Vec<Term>) {
    let mut args = vec![];
    let mut t = t.clone();
    while let Kind::App(f, x) = t.kind() {
        args.push(x.clone());
        let f = f.clone();
        t = f;
    }
    args.reverse();
    (t, args)
}

fn arity(ty: &Type) -> usize {
    match ty.dest_fun() {
        Some((_, r)) => 1 + arity(r),
        None => 0,
    }
}

fn result(ty: &Type) -> &Type {
    match ty.dest_fun() {
        Some((_, r)) => result(r),
        None => ty,
    }
}

fn mono(t: &Term) -> bool {
    let mut vars = BTreeSet::new();
    t.type_vars(&mut vars);
    vars.is_empty()
}

pub fn numeral(t: &Term) -> Res<Option<u128>> {
    match t.kind() {
        Kind::Const(n) if &**n == "0" => Ok(Some(0)),
        Kind::App(f, x) => {
            let bit = match f.kind() {
                Kind::Const(n) if &**n == "BIT0" => 0,
                Kind::Const(n) if &**n == "BIT1" => 1,
                _ => return Ok(None),
            };
            let Some(v) = numeral(x)? else { return Err("compute: BIT0 or BIT1 outside a numeral".into()) };
            if bit == 0 && v == 0 {
                return Err("compute: the numeral is not normal".into());
            }
            v.checked_mul(2).and_then(|v| v.checked_add(bit)).map(Some).ok_or_else(|| "compute: the numeral is too large".into())
        }
        _ => Ok(None),
    }
}

#[derive(Debug)]
enum E {
    Var(usize),
    Num(u128),
    Bool(bool),
    Op(Op, Vec<E>),
    Call(usize, Vec<E>),
    Data(usize, Vec<E>),
}

#[derive(Debug)]
struct Fun {
    arity: usize,
    body: E,
}

#[derive(Debug)]
enum Head {
    Fun(usize),
    Ctor(usize),
}

#[derive(Debug)]
pub struct Code {
    rules: Vec<Thm>,
    eqs: Vec<Thm>,
    ctors: Vec<Term>,
    have: BTreeSet<&'static str>,
    funs: Vec<Fun>,
    heads: HashMap<Name, Head>,
}

#[derive(Clone, Debug)]
enum V {
    N(u128),
    B(bool),
    D(usize, Rc<[V]>),
}

struct Run<'a> {
    code: &'a Code,
    fuel: u64,
    cells: u64,
}

impl Code {
    pub fn new(rules: &[Thm], eqs: &[Thm], ctors: &[Term]) -> Res<Code> {
        let mut have = BTreeSet::new();
        let mut expected = vec![];
        for (name, text) in RULES {
            if let Ok(t) = read(text) {
                expected.push((name, t));
            }
        }
        for (i, th) in rules.iter().enumerate() {
            if !th.hyps().is_empty() {
                return Err("compute: a characteristic theorem has hypotheses".into());
            }
            let Some((name, _)) = expected.iter().find(|(_, t)| t == th.concl()) else {
                return Err(format!("compute: theorem {i} is not a characteristic theorem"));
            };
            have.insert(*name);
        }
        let mut heads: HashMap<Name, Head> = HashMap::new();
        for (i, c) in ctors.iter().enumerate() {
            let Kind::Const(name) = c.kind() else { return Err("compute: a constructor must be a constant".into()) };
            if reserved(name) || !mono(c) {
                return Err(format!("compute: {name} cannot be a constructor"));
            }
            let r = result(c.ty());
            if *r == num() || *r == Type::bool() {
                return Err(format!("compute: the constructor {name} makes a number or a truth value"));
            }
            if heads.insert(name.clone(), Head::Ctor(i)).is_some() {
                return Err(format!("compute: {name} is given twice"));
            }
        }
        let mut shapes = vec![];
        for (i, th) in eqs.iter().enumerate() {
            if !th.hyps().is_empty() {
                return Err("compute: a code equation has hypotheses".into());
            }
            let (l, r) = th.concl().dest_eq().ok_or("compute: a code equation must be an equation")?;
            if !mono(l) || !mono(r) {
                return Err("compute: a code equation has type variables".into());
            }
            let (f, params) = strip(l);
            let Kind::Const(name) = f.kind() else { return Err("compute: a code equation must define a constant".into()) };
            if reserved(name) {
                return Err(format!("compute: {name} is built in"));
            }
            for (j, x) in params.iter().enumerate() {
                if !matches!(x.kind(), Kind::Var(_)) {
                    return Err(format!("compute: the equation of {name} has an argument that is not a variable"));
                }
                if params[..j].contains(x) {
                    return Err(format!("compute: the equation of {name} repeats a variable"));
                }
                if x.ty().dest_fun().is_some() {
                    return Err(format!("compute: the equation of {name} has a function argument"));
                }
            }
            if r.ty().dest_fun().is_some() {
                return Err(format!("compute: {name} gives a function"));
            }
            if heads.insert(name.clone(), Head::Fun(i)).is_some() {
                return Err(format!("compute: {name} is given twice"));
            }
            shapes.push((params, r.clone()));
        }
        let mut code = Code { rules: rules.to_vec(), eqs: eqs.to_vec(), ctors: ctors.to_vec(), have, funs: vec![], heads };
        for (params, r) in shapes {
            let body = code.compile(&r, &params)?;
            code.funs.push(Fun { arity: params.len(), body });
        }
        Ok(code)
    }

    pub fn rules(&self) -> &[Thm] {
        &self.rules
    }

    pub fn eqs(&self) -> &[Thm] {
        &self.eqs
    }

    pub fn ctors(&self) -> &[Term] {
        &self.ctors
    }

    fn compile(&self, t: &Term, params: &[Term]) -> Res<E> {
        if let Some(n) = numeral(t)? {
            return Ok(E::Num(n));
        }
        let (head, args) = strip(t);
        let all = |code: &Code| args.iter().map(|a| code.compile(a, params)).collect::<Res<Vec<E>>>();
        match head.kind() {
            Kind::Var(name) => match params.iter().position(|p| *p == head) {
                Some(i) if args.is_empty() => Ok(E::Var(i)),
                Some(_) => Err(format!("compute: the variable {name} is applied")),
                None => Err(format!("compute: free variable {name}")),
            },
            Kind::Const(name) if &**name == "T" || &**name == "F" => Ok(E::Bool(&**name == "T")),
            Kind::Const(name) => {
                if let Some((op, n)) = Op::of(name) {
                    if args.len() != n {
                        return Err(format!("compute: {name} needs {n} arguments"));
                    }
                    if op == Op::Eq && *args[0].ty() != num() {
                        return Err("compute: equality is built in only on numbers".into());
                    }
                    if let Some(miss) = op.needs().into_iter().find(|r| !self.have.contains(r)) {
                        return Err(format!("compute: {name} needs the characteristic theorem {miss}"));
                    }
                    return Ok(E::Op(op, all(self)?));
                }
                match self.heads.get(name) {
                    Some(Head::Fun(i)) => {
                        let (l, _) = self.eqs[*i].concl().dest_eq().ok_or("compute: bad equation")?;
                        let (f, params) = strip(l);
                        if f.ty() != head.ty() {
                            return Err(format!("compute: {name} is used at another type"));
                        }
                        if params.len() != args.len() {
                            return Err(format!("compute: {name} is not fully applied"));
                        }
                        Ok(E::Call(*i, all(self)?))
                    }
                    Some(Head::Ctor(i)) => {
                        if self.ctors[*i].ty() != head.ty() {
                            return Err(format!("compute: {name} is used at another type"));
                        }
                        if arity(head.ty()) != args.len() {
                            return Err(format!("compute: {name} is not fully applied"));
                        }
                        Ok(E::Data(*i, all(self)?))
                    }
                    _ => Err(format!("compute: {name} is neither built in nor given")),
                }
            }
            _ => Err("compute: abstractions are not computed".into()),
        }
    }

    pub(crate) fn eval(&self, t: &Term) -> Res<Term> {
        check_builtin_types()?;
        t.closed()?;
        let e = self.compile(t, &[])?;
        let mut run = Run { code: self, fuel: FUEL, cells: CELLS };
        let v = run.eval(&e, &[], 0)?;
        self.term(&v)
    }

    fn term(&self, v: &V) -> Res<Term> {
        match v {
            V::N(n) => {
                let bits: Vec<bool> = (0..128 - n.leading_zeros()).map(|i| n >> i & 1 == 1).collect();
                let mut t = Term::constant("0", num())?;
                for b in bits.iter().rev() {
                    let f = Term::constant(if *b { "BIT1" } else { "BIT0" }, Type::fun(num(), num()))?;
                    t = Term::app(&f, &t)?;
                }
                Ok(t)
            }
            V::B(b) => Term::constant(if *b { "T" } else { "F" }, Type::bool()),
            V::D(c, args) => args.iter().try_fold(self.ctors[*c].clone(), |f, a| Term::app(&f, &self.term(a)?)),
        }
    }
}

impl<'a> Run<'a> {
    fn eval<'e>(&mut self, mut e: &'e E, input: &[V], mut depth: u32) -> Res<V> where 'a: 'e {
        let mut frame: Option<Vec<V>> = None;
        loop {
            if self.fuel == 0 {
                return Err("compute: out of fuel".into());
            }
            self.fuel -= 1;
            if depth > DEPTH {
                return Err("compute: too deep".into());
            }
            let d = depth + 1;
            let env = frame.as_deref().unwrap_or(input);
            return Ok(match e {
                E::Var(i) => env[*i].clone(),
                E::Num(n) => V::N(*n),
                E::Bool(b) => V::B(*b),
                E::Data(c, args) => {
                    let vals = args.iter().map(|a| self.eval(a, env, d)).collect::<Res<Vec<V>>>()?;
                    let size = 1 + vals.len() as u64;
                    if self.cells < size {
                        return Err("compute: out of memory".into());
                    }
                    self.cells -= size;
                    V::D(*c, vals.into())
                }
                E::Call(f, args) => {
                    let vals = args.iter().map(|a| self.eval(a, env, d)).collect::<Res<Vec<V>>>()?;
                    let fun = &self.code.funs[*f];
                    if vals.len() != fun.arity {
                        return Err("compute: wrong number of arguments".into());
                    }
                    frame = Some(vals);
                    e = &fun.body;
                    depth = d;
                    continue;
                }
                E::Op(Op::Cond, args) => {
                    e = match self.eval(&args[0], env, d)? {
                        V::B(true) => &args[1],
                        V::B(false) => &args[2],
                        _ => return Err("compute: a condition is not a truth value".into()),
                    };
                    depth = d;
                    continue;
                }
                E::Op(Op::And, args) => match self.truth(&args[0], env, d)? {
                    true => V::B(self.truth(&args[1], env, d)?),
                    false => V::B(false),
                },
                E::Op(Op::Or, args) => match self.truth(&args[0], env, d)? {
                    true => V::B(true),
                    false => V::B(self.truth(&args[1], env, d)?),
                },
                E::Op(Op::Not, args) => V::B(!self.truth(&args[0], env, d)?),
                E::Op(Op::Suc, args) => V::N(self.number(&args[0], env, d)?.checked_add(1).ok_or("compute: overflow")?),
                E::Op(op, args) => {
                    let (a, b) = (self.number(&args[0], env, d)?, self.number(&args[1], env, d)?);
                    match op {
                        Op::Add => V::N(a.checked_add(b).ok_or("compute: overflow")?),
                        Op::Mul => V::N(a.checked_mul(b).ok_or("compute: overflow")?),
                        Op::Diff if a >= b => V::N(a - b),
                        Op::Diff => return Err("compute: DIFF below zero is not known".into()),
                        Op::Div | Op::Mod if b == 0 => return Err("compute: division by zero is not known".into()),
                        Op::Div => V::N(a / b),
                        Op::Mod => V::N(a % b),
                        Op::Lt => V::B(a < b),
                        Op::Le => V::B(a <= b),
                        Op::Eq => V::B(a == b),
                        _ => return Err("compute: bad operation".into()),
                    }
                }
            });
        }
    }

    fn truth(&mut self, e: &E, env: &[V], depth: u32) -> Res<bool> {
        match self.eval(e, env, depth)? {
            V::B(b) => Ok(b),
            _ => Err("compute: expected a truth value".into()),
        }
    }

    fn number(&mut self, e: &E, env: &[V], depth: u32) -> Res<u128> {
        match self.eval(e, env, depth)? {
            V::N(n) => Ok(n),
            _ => Err("compute: expected a number".into()),
        }
    }
}
