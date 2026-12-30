use crate::derive::*;
use crate::Res;
use pel_hol::compute::{numeral, Code};
use pel_hol::term::{FxBuild, Kind, Term};
use pel_hol::thm::Thm;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

const NAMES: [&str; 31] = [
    "arith_suc_0",
    "arith_suc_b0",
    "arith_suc_b1",
    "arith_b0_0",
    "arith_add_0l",
    "arith_add_0r",
    "arith_add_00",
    "arith_add_01",
    "arith_add_10",
    "arith_add_11",
    "arith_mult_0l",
    "arith_mult_00",
    "arith_mult_11",
    "arith_lt_true",
    "arith_lt_false",
    "arith_le_true",
    "arith_le_false",
    "arith_eq_lt",
    "arith_eq_gt",
    "compute_eq_refl",
    "arith_diff",
    "arith_div",
    "arith_mod",
    "cond_true",
    "cond_false",
    "compute_and_t",
    "compute_and_f",
    "compute_or_t",
    "compute_or_f",
    "compute_not_t",
    "compute_not_f",
];

type Constants = HashSet<Term, FxBuild>;

struct Program {
    code: Rc<Code>,
    equations: Vec<Thm>,
    constants: Constants,
}

impl Program {
    fn fits(&self, eqs: &[Thm], goal: &Term) -> bool {
        self.equations.len() == eqs.len()
            && self.equations.iter().zip(eqs).all(|(a, b)| a.concl() == b.concl() && a.hyps() == b.hyps())
            && covered(goal, &self.constants)
    }
}

struct Arithmetic {
    code: Rc<Code>,
    values: RefCell<pel_hol::term::FxMap<Term, Thm>>,
}

thread_local! {
    static GIVEN: RefCell<Vec<Thm>> = const { RefCell::new(vec![]) };
    static OPENED: RefCell<Vec<Thm>> = const { RefCell::new(vec![]) };
    static ARITH: RefCell<Option<Option<Rc<Arithmetic>>>> = const { RefCell::new(None) };
    static CODES: RefCell<HashMap<Vec<String>, Program>> = RefCell::new(HashMap::new());
    static CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub fn on() -> bool {
    thread_local! {
        static ENV: bool = std::env::var("PEL_COMPUTE").map_or(true, |v| v != "0");
    }
    !OFF.with(|o| o.get()) && ENV.with(|e| *e)
}

pub fn without<T>(f: impl FnOnce() -> T) -> T {
    let old = OFF.with(|o| o.replace(true));
    let out = f();
    OFF.with(|o| o.set(old));
    out
}

pub fn calls() -> u64 {
    CALLS.with(|c| c.get())
}

pub(crate) fn registered(name: &str) -> bool {
    NAMES.contains(&name)
}

pub fn register(name: &str, th: &Thm) {
    if registered(name) {
        GIVEN.with(|g| g.borrow_mut().push(th.clone()));
    }
}

fn basis() -> Res<Vec<Thm>> {
    let (given, done) = (GIVEN.with(|g| g.borrow().len()), OPENED.with(|o| o.borrow().len()));
    if done < given {
        let fresh: Vec<Thm> = GIVEN.with(|g| g.borrow()[done..].to_vec());
        for th in &fresh {
            let open = pel_hol::trace::seal(&named(th)?)?;
            OPENED.with(|o| o.borrow_mut().push(open));
        }
        ARITH.with(|a| *a.borrow_mut() = None);
        CODES.with(|c| c.borrow_mut().clear());
    }
    Ok(OPENED.with(|o| o.borrow().clone()))
}

fn current() -> bool {
    GIVEN.with(|g| g.borrow().len()) == OPENED.with(|o| o.borrow().len())
}

fn named(th: &Thm) -> Res<Thm> {
    let mut th = th.clone();
    loop {
        let Kind::App(f, lam) = th.concl().kind() else { return Ok(th) };
        let (Kind::Const(q), Kind::Abs(name, _)) = (f.kind(), lam.kind()) else { return Ok(th) };
        let Some((ty, _)) = lam.ty().dest_fun() else { return Ok(th) };
        if &**q != "!" {
            return Ok(th);
        }
        let x = Term::var(name.split('%').next().unwrap_or(name), ty.clone())?;
        th = spec(&x, &th)?;
    }
}

fn arith() -> Option<Rc<Arithmetic>> {
    if current() {
        if let Some(code) = ARITH.with(|a| a.borrow().clone()) {
            return code;
        }
    }
    let rules = basis().ok()?;
    let code = Code::new(&rules, &[], &[]);
    if let Err(e) = &code {
        if std::env::var("PEL_COMPUTE_DEBUG").is_ok() {
            eprintln!("{e}");
        }
    }
    let code = code.ok().map(|code| Rc::new(Arithmetic { code: Rc::new(code), values: Default::default() }));
    ARITH.with(|a| *a.borrow_mut() = Some(code.clone()));
    code
}

fn run(code: &Rc<Code>, t: &Term) -> Res<Thm> {
    CALLS.with(|c| c.set(c.get() + 1));
    Thm::compute(code, t)
}

pub(crate) fn forget_closed() {
    ARITH.with_borrow(|a| {
        if let Some(Some(program)) = a {
            program.values.borrow_mut().clear();
        }
    });
}

pub fn numbers(t: &Term) -> Option<Thm> {
    if !on() {
        return None;
    }
    let program = arith()?;
    if let Some(th) = program.values.borrow().get(t) {
        crate::stats::count("compute numbers cached");
        return Some(th.clone());
    }
    let start = crate::stats::on().then(std::time::Instant::now);
    let th = run(&program.code, t).ok();
    if let Some(start) = start {
        crate::stats::add("compute numbers", start.elapsed());
    }
    let th = th?;
    let mut values = program.values.borrow_mut();
    if values.len() >= 4096 {
        values.clear();
    }
    values.insert(t.clone(), th.clone());
    Some(th)
}

pub fn closed(t: &Term) -> Option<Thm> {
    let Kind::App(f, b) = t.kind() else { return None };
    match f.kind() {
        Kind::Const(name) if &**name == "SUC" => {}
        Kind::App(head, a) => {
            let Kind::Const(name) = head.kind() else { return None };
            if !matches!(&**name, "+" | "*" | "<" | "<=" | "=" | "DIV" | "MOD" | "DIFF")
                || (&**name == "=" && a == b) || !matches!(numeral(a), Ok(Some(_))) {
                return None;
            }
        }
        _ => return None,
    }
    numeral(b).ok()??;
    numbers(t)
}

fn covered(t: &Term, known: &Constants) -> bool {
    match t.kind() {
        Kind::Const(_) => known.contains(t),
        Kind::App(f, x) => covered(f, known) && covered(x, known),
        Kind::Abs(_, b) => covered(b, known),
        Kind::Bound(_) | Kind::Var(_) => true,
    }
}

fn consts(t: &Term, out: &mut Constants, keep: &mut Vec<Term>) {
    match t.kind() {
        Kind::Const(_) => {
            if out.insert(t.clone()) {
                keep.push(t.clone());
            }
        }
        Kind::App(f, x) => {
            consts(f, out, keep);
            consts(x, out, keep);
        }
        Kind::Abs(_, b) => consts(b, out, keep),
        _ => {}
    }
}

fn builtin(name: &str) -> bool {
    ["0", "BIT0", "BIT1", "T", "F", "SUC", "+", "*", "DIFF", "DIV", "MOD", "<", "<=", "=", "COND", "/\\", "\\/", "~"].contains(&name)
}

fn code_for(names: &[String], eqs: &[Thm], goal: &Term) -> Res<Rc<Code>> {
    if current() {
        if let Some(code) = CODES.with_borrow(|c| {
            let cached = c.get(names)?;
            cached.fits(eqs, goal).then(|| cached.code.clone())
        }) {
            crate::stats::count("compute program hit");
            return Ok(code);
        }
    }
    crate::stats::count("compute program miss");
    let rules = basis()?;
    let (mut seen, mut all) = (Constants::default(), vec![]);
    consts(goal, &mut seen, &mut all);
    let mut opened = vec![];
    let mut defined = BTreeSet::new();
    for th in eqs {
        let (_, open) = spec_all(th)?;
        let (l, r) = open.concl().dest_eq().ok_or("compute: a code equation must be an equation")?;
        if let Kind::Const(n) = crate::syntax::strip_app(l).0.kind() {
            defined.insert(n.clone());
        }
        consts(r, &mut seen, &mut all);
        opened.push(pel_hol::trace::seal(&open)?);
    }
    let ctors: Vec<Term> = all.into_iter().filter(|c| matches!(c.kind(), Kind::Const(n) if !builtin(n) && !defined.contains(n))).collect();
    let code = Rc::new(Code::new(&rules, &opened, &ctors)?);
    CODES.with_borrow_mut(|c| c.insert(names.to_vec(), Program {
        code: code.clone(),
        equations: eqs.to_vec(),
        constants: seen,
    }));
    Ok(code)
}

pub fn code(t: &Term, names: &[String], eqs: &[Thm]) -> Res<Rc<Code>> {
    code_for(names, eqs, t)
}

pub fn eval(code: &Rc<Code>, t: &Term) -> Res<Thm> {
    run(code, t)
}

pub fn reductions(goal: &Term, names: &[String], eqs: &[Thm]) -> Res<Vec<Thm>> {
    if !on() {
        return Err("reduce: compute is off".into());
    }
    let mut heads = Constants::default();
    for eq in eqs {
        let (_, open) = spec_all(eq)?;
        let (left, _) = open.concl().dest_eq().ok_or("reduce: expected a code equation")?;
        heads.insert(crate::syntax::strip_app(left).0);
    }
    let mut todo = vec![goal];
    let mut seen = Constants::default();
    let mut rules = vec![];
    while let Some(t) = todo.pop() {
        if !seen.insert(t.clone()) {
            continue;
        }
        match t.kind() {
            Kind::App(f, x) => {
                if t.is_closed() {
                    let (head, args) = crate::syntax::strip_app(t);
                    if heads.contains(&head) && args.iter().all(|a| matches!(numeral(a), Ok(Some(_)))) {
                        let code = code_for(names, eqs, t)?;
                        if let Ok(th) = run(&code, t) {
                            let value = rhs(&th)?;
                            if t != &value && (numeral(&value)?.is_some() || crate::syntax::is_const(&value, "T") || crate::syntax::is_const(&value, "F")) {
                                rules.push(th);
                                continue;
                            }
                        }
                    }
                }
                todo.push(f);
                todo.push(x);
            }
            Kind::Abs(_, body) => todo.push(body),
            _ => {}
        }
    }
    Ok(rules)
}

pub fn prove(goal: &Term, names: &[String], eqs: &[Thm]) -> Res<Thm> {
    if !on() {
        return Err("compute: off".into());
    }
    let start = std::time::Instant::now();
    let code = code_for(names, eqs, goal)?;
    let out = match goal.dest_eq() {
        Some((l, r)) if *l.ty() != pel_hol::term::Type::bool() => {
            let (a, b) = (run(&code, l)?, run(&code, r)?);
            if rhs(&a)? != rhs(&b)? {
                return Err(format!("compute: the sides have different values {} and {}", crate::syntax::show(&rhs(&a)?), crate::syntax::show(&rhs(&b)?)));
            }
            Thm::trans(&a, &sym(&b)?)?
        }
        _ => {
            let th = run(&code, goal)?;
            match crate::syntax::is_const(&rhs(&th)?, "T") {
                true => eqt_elim(&th)?,
                false => return Err("compute: the goal is false".into()),
            }
        }
    };
    crate::stats::add("compute goal", start.elapsed());
    Ok(out)
}
