use super::sep::{pieces, premises, tri_parts};
use crate::fragments::Modified as Mods;
use super::*;
use crate::syntax::strip_app;
use super::sepregs::at as lab;

#[derive(Default)]
struct Drv {
    guarded: bool,
    owner: usize,
    code: pel_hol::term::FxMap<Term, Term>,
    rules: std::rc::Rc<std::cell::RefCell<super::sep::Equations>>,
    name: String,
    sp: String,
    loops: Vec<(u128, Term, Term)>,
    saved: Option<String>,
    arrays: Vec<(u128, i128, i128)>,
    marks: Vec<Mark>,
    lemmas: Vec<String>,
    joins: Vec<(u128, u128)>,
    rets: Vec<u128>,
    back: std::cell::OnceCell<BackScripts>,
}

struct Mark {
    pc: u128,
    index: usize,
    term: Term,
    entries: Option<Vec<u128>>,
}

struct BackScripts {
    base: String,
    alts: String,
    returning: std::cell::OnceCell<String>,
    regular: std::cell::OnceCell<String>,
    join: std::cell::OnceCell<String>,
}

#[derive(Clone)]
struct Arr {
    regs: Vec<Term>,
    stack: String,
    list: Vec<Pt>,
    cells: Vec<Option<Vec<Term>>>,
    seqs: Vec<Term>,
    asms: Vec<Term>,
    goal: Goal,
}

impl Mods {
    fn merge(&mut self, o: &Mods) -> bool {
        let before = self.clone();
        self.regs.extend(o.regs.iter().copied());
        self.whole.extend(o.whole.iter().cloned());
        for (k, v) in &o.cells {
            self.cells.entry(k.clone()).or_default().extend(v.iter().copied());
        }
        for k in &self.whole {
            self.cells.remove(k);
        }
        *self != before
    }
}

struct Dry {
    pc: u128,
    lo: u128,
    hi: u128,
    found: Mods,
    join: bool,
    arrs: Vec<Arr>,
}

struct Cut {
    ctr: Option<Term>,
    all: String,
    prems: Vec<String>,
    mes: String,
    goal: String,
    list: Vec<Pt>,
    bytes: Vec<Step>,
    cands: Vec<Term>,
}

thread_local! {
    static DRV: std::cell::RefCell<Vec<std::rc::Rc<Drv>>> = const { std::cell::RefCell::new(vec![]) };
    static DRY: std::cell::RefCell<Vec<Dry>> = const { std::cell::RefCell::new(vec![]) };
    static SKIP: std::cell::Cell<Option<u128>> = const { std::cell::Cell::new(None) };
    static ENCL: std::cell::RefCell<Vec<(u128, u128, Term)>> = const { std::cell::RefCell::new(vec![]) };
    static CUTS: std::cell::RefCell<Vec<(u128, Vec<Pt>, Mods)>> = const { std::cell::RefCell::new(vec![]) };
    static SPLITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static NOJ: std::cell::RefCell<Vec<u128>> = const { std::cell::RefCell::new(vec![]) };
    static RETFAIL: std::cell::RefCell<Option<(u128, String)>> = const { std::cell::RefCell::new(None) };
}

pub(super) fn dry() -> bool {
    DRY.with(|d| !d.borrow().is_empty())
}

fn ifwrap(t: String) -> String {
    if t.starts_with("if ") { format!("({t})") } else { t }
}

fn indices(text: &str, which: char) -> Vec<u128> {
    let b: Vec<char> = text.chars().collect();
    let mut out = vec![];
    for i in 0..b.len() {
        let before = i == 0 || !(b[i - 1].is_alphanumeric() || b[i - 1] == '_');
        if before && b[i] == which && i + 2 < b.len() && b[i + 1] == ' ' && b[i + 2].is_ascii_digit() {
            let d: String = b[i + 2..].iter().take_while(|c| c.is_ascii_digit()).collect();
            if let Ok(n) = d.parse::<u128>() {
                if !out.contains(&n) {
                    out.push(n);
                }
            }
        }
    }
    out
}

thread_local! {
    static OBS: std::cell::RefCell<(bool, Option<String>)> = const { std::cell::RefCell::new((false, None)) };
    static CTRS: std::cell::RefCell<Vec<(u128, Term)>> = const { std::cell::RefCell::new(vec![]) };
    static LEAKIN: std::cell::RefCell<Vec<(u128, String)>> = const { std::cell::RefCell::new(vec![]) };
    static WRO: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
    static PATH: std::cell::RefCell<Vec<(Term, bool, Thm)>> = const { std::cell::RefCell::new(vec![]) };
    static SEG: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(vec![]) };
}

pub(super) fn path_pop(pushed: bool) {
    if pushed {
        PATH.with(|p| p.borrow_mut().pop());
    }
}

fn seg_push() {
    let n = PATH.with(|p| p.borrow().len());
    SEG.with(|s| s.borrow_mut().push(n));
}

fn seg_pop() {
    SEG.with(|s| s.borrow_mut().pop());
}

pub(super) fn counters() -> Vec<(u128, Term)> {
    CTRS.with(|c| c.borrow().clone())
}

fn has_sub(t: &Term, x: &Term) -> bool {
    t == x
        || match t.kind() {
            Kind::App(f, a) => has_sub(f, x) || has_sub(a, x),
            Kind::Abs(_, b) => has_sub(b, x),
            _ => false,
        }
}

fn cut_atoms(t: &Term, n: u128, out: &mut Vec<Term>) {
    let named = |v: &Term, p: &str| matches!(v.kind(), Kind::Var(x) if x.as_ref() == p || x.starts_with(&format!("{p}_")));
    let (h, a) = strip_app(t);
    let num = |x: &Term| crate::arith::dest_numeral(x).is_some();
    let hit = a.len() == 1 && named(&h, &format!("rg{n}")) && num(&a[0]) || a.len() == 2 && is_const(&h, "sq_at") && named(&a[0], &format!("tl{n}")) && num(&a[1]);
    if hit {
        if !out.contains(t) {
            out.push(t.clone());
        }
        return;
    }
    match t.kind() {
        Kind::App(f, x) => {
            cut_atoms(f, n, out);
            cut_atoms(x, n, out);
        }
        Kind::Abs(_, b) => cut_atoms(b, n, out),
        _ => {}
    }
}

fn is_obvar(t: &Term) -> bool {
    matches!(t.kind(), Kind::Var(x) if x.strip_prefix("ob").is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit())))
}

pub(super) fn obs() -> bool {
    OBS.with(|o| o.borrow().0)
}

pub(super) fn guarded() -> bool {
    DRV.with_borrow(|stack| stack.last().is_some_and(|d| d.guarded))
}

pub(super) fn on(name: &str) -> String {
    if obs() {
        format!("{name}_o")
    } else if guarded() {
        format!("{name}_r")
    } else {
        name.to_string()
    }
}

pub(super) fn leak_out() -> Option<String> {
    OBS.with(|o| o.borrow().1.clone())
}

pub(super) fn leak_line(kind: &str, text: &str) -> Res<()> {
    use std::io::Write;
    let Some(path) = leak_out() else { return Ok(()) };
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&path).map_err(|e| format!("leak: {path}: {e}"))?;
    writeln!(f, "{kind}\t{text}").map_err(|e| format!("leak: {path}: {e}"))
}

fn viewed(name: &str) -> bool {
    name.strip_prefix("cv").is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()) && rest.contains('x'))
}

impl Context {
    pub(super) fn obs_resolve(&self, g: &Goal, t: &Term) -> Res<Option<Thm>> {
        for (n, c) in counters() {
            let inside = has_sub(t, &c);
            let after = leak_out().is_some() && has_sub(t, &Term::var(&format!("ob{n}"), t.ty().clone())?);
            if !inside && !after {
                continue;
            }
            let mut cands: Vec<Term> = vec![];
            for (_, a) in &g.asms {
                let a = dest_unary("~", a).unwrap_or_else(|| a.clone());
                for op in ["<", "<=", "="] {
                    let Some((x, y)) = dest_binary(op, &a) else { continue };
                    for (p, o) in [(&x, &y), (&y, &x)] {
                        if *p != c {
                            continue;
                        }
                        let o = self.sx_simp(g, &[], o).and_then(|e| rhs(&e)).unwrap_or_else(|_| o.clone());
                        let mut inner = vec![];
                        cut_atoms(&o, n, &mut inner);
                        if inner.is_empty() && !cands.contains(&o) {
                            cands.push(o);
                        }
                    }
                }
            }
            for x in cands {
                let Ok(eq) = self.lscript(g, &Term::eq(&c, &x)?, "arith") else { continue };
                leak_line(&format!("end {n}"), &show(&x))?;
                if inside {
                    return Ok(Some(Simp::new(&[eq])?.conv(t)?));
                }
                break;
            }
        }
        Ok(None)
    }

    pub(super) fn path_push(&self, g: &Goal, defs: &[String], c: &Term) -> Res<bool> {
        if !obs() || dry() {
            return Ok(false);
        }
        let (inner, pos) = match dest_unary("~", c) {
            Some(i) => (i, false),
            None => (c.clone(), true),
        };
        let cv = self.sx_simp(g, defs, &inner)?;
        let now = rhs(&cv)?;
        if is_const(&now, "T") || is_const(&now, "F") {
            return Ok(false);
        }
        let th = match pos {
            true => eqt_intro(&Thm::eq_mp(&cv, &Thm::assume(c)?)?)?,
            false => {
                let (not, _) = strip_app(c);
                eqf_intro(&Thm::eq_mp(&ap_term(&not, &cv)?, &Thm::assume(c)?)?)?
            }
        };
        PATH.with(|p| p.borrow_mut().push((now, pos, th)));
        Ok(true)
    }

    pub(super) fn obs_pick(&self, g: &Goal, t: &Term) -> Res<Thm> {
        let mut th = Thm::refl(t)?;
        loop {
            let cur = rhs(&th)?;
            let (h, a) = strip_app(&cur);
            if !is_const(&h, "COND") || a.len() != 3 {
                return Ok(th);
            }
            let mut found = PATH.with(|p| p.borrow().iter().rev().find(|x| x.0 == a[0]).cloned()).map(|x| (x.1, x.2));
            if found.is_none() {
                for (c, pos, eq) in PATH.with(|p| p.borrow().clone()).into_iter().rev() {
                    let n = self.obs_norm(g, &c, false)?;
                    if rhs(&n)? == a[0] {
                        found = Some((pos, Thm::trans(&sym(&n)?, &eq)?));
                        break;
                    }
                }
            }
            let Some((pos, eq)) = found else {
                return Err(format!("sep: the observation depends on a condition that is not decided on this path: {}", show(&a[0]).chars().take(300).collect::<String>()));
            };
            let (va, vb) = (Term::var("obs%a", a[1].ty().clone())?, Term::var("obs%b", a[2].ty().clone())?);
            let tf = rhs(&eq)?;
            let gen = Term::app(&Term::app(&Term::app(&h, &tf)?, &va)?, &vb)?;
            let red = self.simplifier(&Goal { asms: Default::default(), concl: g.concl.clone() }, &[], true, false)?.conv(&gen)?;
            if rhs(&red)? != if pos { va.clone() } else { vb.clone() } {
                return Err("sep: a conditional observation does not reduce".into());
            }
            let red = Thm::inst(&[(va, a[1].clone()), (vb, a[2].clone())], &red)?;
            let first = Thm::comb(&Thm::comb(&ap_term(&h, &eq)?, &Thm::refl(&a[1])?)?, &Thm::refl(&a[2])?)?;
            th = Thm::trans(&th, &Thm::trans(&first, &red)?)?;
        }
    }

    pub(super) fn obs_close(&self, g: &Goal, t: &Term) -> Res<Thm> {
        self.obs_norm(g, t, true)
    }

    pub(super) fn obs_norm(&self, g: &Goal, t: &Term, vars: bool) -> Res<Thm> {
        let result = |l: &Term| {
            let (h, a) = strip_app(l);
            a.len() == 1 && crate::arith::dest_numeral(&a[0]).is_some() && matches!(h.kind(), Kind::Var(x) if x.strip_prefix('k').is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit())))
        };
        let mut th = Thm::refl(t)?;
        for _ in 0..64 {
            let cur = rhs(&th)?;
            let mut eqs = vec![];
            for (_, a) in &g.asms {
                if a.dest_eq().is_some_and(|(l, r)| (vars && is_obvar(l) || result(l) && !has_sub(r, l)) && has_sub(&cur, l)) {
                    eqs.push(Thm::assume(a)?);
                }
            }
            if !eqs.is_empty() {
                th = Thm::trans(&th, &Simp::new(&eqs)?.conv(&cur)?)?;
                continue;
            }
            match self.obs_resolve(g, &cur)? {
                Some(more) => th = Thm::trans(&th, &more)?,
                None => break,
            }
        }
        Ok(th)
    }

    pub(super) fn leak_put(&self, g: &Goal, kind: &str, t: &Term) -> Res<()> {
        if leak_out().is_none() || dry() {
            return Ok(());
        }
        if std::env::var("PEL_LEAK_DEBUG").is_ok() {
            for (n, a) in &g.asms {
                let text = show(a);
                if text.len() < 400 && a.dest_eq().is_some() && (text.contains("k1 0") || text.contains("spec_le")) {
                    eprintln!("leak: {kind}: {n}: {text}");
                }
            }
        }
        let from = SEG.with(|s| s.borrow().last().copied().unwrap_or(0));
        let path: Vec<(Term, bool)> = PATH.with(|p| p.borrow().iter().skip(from).map(|x| (x.0.clone(), x.1)).collect());
        let mut line = String::new();
        for (i, (t, pos)) in std::iter::once((t.clone(), true)).chain(path).enumerate() {
            let mut cur = rhs(&self.obs_norm(g, &t, false)?)?;
            for (n, c) in counters() {
                if has_sub(&cur, &c) {
                    let v = Term::var(&format!("cj{n}"), c.ty().clone())?;
                    cur = rhs(&Simp::new(&[Thm::assume(&Term::eq(&c, &v)?)?])?.conv(&cur)?)?;
                }
            }
            match i {
                0 => line = show(&cur),
                _ => line += &format!("\t{}{}", if pos { '+' } else { '-' }, show(&cur)),
            }
        }
        leak_line(kind, &line)
    }

    fn obs_cut(&self, g: &Goal, defs: &[String], l: &Term, r: &Term) -> Res<Thm> {
        let (_, ra) = strip_app(r);
        let el = self.obs_close(g, l)?;
        let tv = self.sx_simp(g, defs, &ra[1])?;
        let count = rhs(&tv)?;
        let head = Term::app(&strip_app(r).0, &ra[0])?;
        let er = Thm::comb(&ap_term(&head, &tv)?, &Thm::refl(&ra[2])?)?;
        let cut = |t: &Term| show(t).chars().take(500).collect::<String>();
        let step = match crate::arith::dest_numeral(&count) {
            Some(0) => spec(&ra[2], &spec(&ra[0], &self.lookup(g, "oiter_zero")?)?)?,
            _ => {
                let k = dest_binary("+", &count).filter(|(_, one)| crate::arith::dest_numeral(one) == Some(1)).map(|(k, _)| k).ok_or_else(|| format!("sep: the loop counter is not seen to go up by one: {}", cut(&count)))?;
                let st = spec(&ra[2], &spec(&k, &spec(&ra[0], &self.lookup(g, "oiter_step")?)?)?)?;
                Thm::trans(&st, &beta_norm(&rhs(&st)?)?)?
            }
        };
        let er = Thm::trans(&er, &step)?;
        let er = Thm::trans(&er, &self.obs_pick(g, &rhs(&er)?)?)?;
        if rhs(&el)? != rhs(&er)? {
            return Err(format!("sep: what the code lets be observed in the loop is not the same in every round\n  code: {}\n  loop: {}", cut(&rhs(&el)?), cut(&rhs(&er)?)));
        }
        Thm::trans(&el, &sym(&er)?)
    }
}

pub(super) fn driving() -> bool {
    DRV.with(|d| !d.borrow().is_empty())
}

pub(super) fn equations(ctx: &Context) -> Option<std::rc::Rc<std::cell::RefCell<super::sep::Equations>>> {
    DRV.with_borrow(|d| d.last().filter(|d| d.owner == std::ptr::from_ref(ctx) as usize).map(|d| d.rules.clone()))
}

fn extract_code(g: &mut Goal, f: &Term) -> pel_hol::term::FxMap<Term, Term> {
    let mut code = pel_hol::term::FxMap::default();
    for (_, t) in &g.asms {
        let Some((l, r)) = t.dest_eq() else { continue };
        if matches!(l.kind(), Kind::App(h, _) if h == f) && code.insert(l.clone(), r.clone()).is_some() {
            return Default::default();
        }
    }
    if !code.is_empty() {
        g.asms.retain(|(_, t)| !t.dest_eq().is_some_and(|(l, _)| code.contains_key(l)));
    }
    code
}

impl Context {
    fn indexed(&self, at: &Term) -> Option<Term> {
        DRV.with_borrow(|d| {
            let entry = d.last().filter(|d| d.owner == std::ptr::from_ref(self) as usize)?;
            entry.code.get(at).cloned()
        })
    }

    pub(super) fn instruction_at(&self, g: &Goal, at: &Term) -> Option<Term> {
        self.indexed(at).or_else(|| g.asms.iter().find_map(|(_, t)| {
            t.dest_eq().filter(|(l, _)| *l == at).map(|(_, r)| r.clone())
        }))
    }

    pub(super) fn instruction_premise(&self, t: &Term) -> bool {
        t.dest_eq().is_some_and(|(l, r)| self.indexed(l).as_ref() == Some(r))
    }
}

fn drv() -> std::rc::Rc<Drv> {
    DRV.with(|d| d.borrow().last().cloned().unwrap_or_default())
}

const UPD: &str = "UPDATE_def, kregs_def, clob_def";
const LE: &str = "arith | { diffs; arith } | { simp [UPDATE_def, kregs_def, clob_def]; arith } | { simp [UPDATE_def, kregs_def, clob_def]; diffs; arith } | { diffs; close }";
const PULL: &str = "{ simp [pcount_def] } | { simp [pnth_def, pdel_def] } | { simp [pnth_def] } | { simp [pdel_def] }";

#[derive(Clone, PartialEq, Debug, Default)]
struct Lin {
    atoms: Vec<(String, i128)>,
    c: i128,
}

impl Lin {
    fn num(c: i128) -> Lin {
        Lin { atoms: vec![], c }
    }
    fn atom(a: &str) -> Lin {
        Lin { atoms: vec![(a.to_string(), 1)], c: 0 }
    }
    fn add(&self, o: &Lin, k: i128) -> Lin {
        let mut out = self.clone();
        for (a, x) in &o.atoms {
            match out.atoms.iter_mut().find(|(b, _)| b == a) {
                Some(e) => e.1 += k * x,
                None => out.atoms.push((a.clone(), k * x)),
            }
        }
        out.atoms.retain(|(_, x)| *x != 0);
        out.atoms.sort();
        out.c += k * o.c;
        out
    }
    fn scaled(mut self, k: i128) -> Option<Lin> {
        if k == 0 {
            return Some(Lin::num(0));
        }
        self.c = self.c.checked_mul(k)?;
        for (_, coefficient) in &mut self.atoms {
            *coefficient = coefficient.checked_mul(k)?;
        }
        Some(self)
    }
    fn as_num(&self) -> Option<i128> {
        self.atoms.is_empty().then_some(self.c)
    }
    fn nonneg(&self) -> bool {
        self.atoms.iter().all(|(_, x)| *x > 0) && self.c >= 0
    }
    fn word_offset(&self) -> Option<Lin> {
        if !self.nonneg() || self.c % 8 != 0 || self.atoms.iter().any(|(_, k)| k % 8 != 0) {
            return None;
        }
        Some(Lin { atoms: self.atoms.iter().map(|(s, k)| (s.clone(), k / 8)).collect(), c: self.c / 8 })
    }
    fn dominates(&self, rhs: &Lin) -> bool {
        self.c >= rhs.c && self.nonneg() && rhs.nonneg() && rhs.atoms.iter().all(|(a, n)| {
            self.atoms.iter().any(|(b, m)| a == b && n <= m)
        })
    }
    fn text(&self) -> String {
        let mut t: Vec<String> = vec![];
        for (a, x) in &self.atoms {
            t.push(match x {
                1 => wrap(a),
                k => format!("{k} * {}", wrap(a)),
            });
        }
        if self.c != 0 || t.is_empty() {
            t.push(self.c.to_string());
        }
        t.join(" + ")
    }
}

fn wrap(t: &str) -> String {
    match t.contains(' ') && !(t.starts_with('(') && t.ends_with(')') && close_of(t, 0) == Some(t.len() - 1)) {
        true => format!("({t})"),
        false => t.to_string(),
    }
}

fn close_of(t: &str, open: usize) -> Option<usize> {
    let mut d = 0;
    for (i, ch) in t.char_indices().skip(open) {
        match ch {
            '(' => d += 1,
            ')' => {
                d -= 1;
                if d == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn top_split<'a>(t: &'a str, op: &str) -> Vec<&'a str> {
    let mut out = vec![];
    let (mut d, mut last) = (0, 0);
    let b = t.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'(' => d += 1,
            b')' => d -= 1,
            _ => {}
        }
        if d == 0 && t[i..].starts_with(op) {
            out.push(t[last..i].trim());
            i += op.len();
            last = i;
            continue;
        }
        i += 1;
    }
    out.push(t[last..].trim());
    out
}

fn lin(t: &str) -> Lin {
    let t = t.trim();
    if t.starts_with('(') && close_of(t, 0) == Some(t.len() - 1) {
        return lin(&t[1..t.len() - 1]);
    }
    let terms = top_split(t, " + ");
    if terms.len() > 1 {
        return terms.iter().fold(Lin::num(0), |acc, x| acc.add(&lin(x), 1));
    }
    let f = top_split(t, " * ");
    if f.len() >= 2 {
        let mut scale = 1i128;
        let mut variable = None;
        for factor in f {
            if let Ok(k) = factor.parse::<i128>() {
                let Some(next) = scale.checked_mul(k) else { return Lin::atom(t) };
                scale = next;
            } else if variable.replace(factor).is_some() {
                return Lin::atom(t);
            }
        }
        return variable.map_or_else(|| Lin::num(scale), |x| lin(x).scaled(scale).unwrap_or_else(|| Lin::atom(t)));
    }
    if let Ok(k) = t.parse::<i128>() {
        return Lin::num(k);
    }
    Lin::atom(t)
}

fn same(a: &str, b: &str) -> bool {
    a == b || lin(a) == lin(b)
}

fn segment_end(start: &str, len: &str) -> String {
    let base = lin(start);
    if let Some(n) = base.add(&lin(len), 1).as_num() {
        return n.to_string();
    }
    let mut core = len.trim();
    while core.starts_with('(') && close_of(core, 0) == Some(core.len() - 1) {
        core = &core[1..core.len() - 1];
    }
    if let Some(diff) = core.strip_prefix("DIFF ") {
        if let [end, offset] = top_split(diff, " ").as_slice() {
            if same(start, offset) && lin(end).dominates(&base) {
                return end.to_string();
            }
        }
    }
    format!("{} + {}", wrap(start), wrap(len))
}

#[test]
fn segment_end_keeps_natural_subtraction() {
    assert_eq!(segment_end("2", "9"), "11");
    assert_eq!(segment_end("r 2", "(DIFF (r 2 + r 3) (r 2))"), "(r 2 + r 3)");
    assert_eq!(segment_end("r 2", "DIFF (r 3) (r 2)"), "(r 2) + (DIFF (r 3) (r 2))");
    assert_eq!(segment_end("4", "DIFF 2 4"), "4 + (DIFF 2 4)");
    assert_eq!(segment_end("4", "DIFF 7 2"), "4 + (DIFF 7 2)");
}

#[derive(Clone, Debug)]
struct Pt {
    kind: String,
    base: String,
    len: String,
    seq: String,
}

impl Pt {
    fn text(&self) -> String {
        format!("{} {} {} {}", self.kind, wrap(&self.base), wrap(&self.len), wrap(&self.seq))
    }
    fn of(t: &Term) -> Option<Pt> {
        let (h, a) = strip_app(t);
        let Kind::Const(k) = h.kind() else { return None };
        (a.len() == 3).then(|| Pt { kind: k.to_string(), base: show(&a[0]), len: show(&a[1]), seq: show(&a[2]) })
    }
    fn wide(&self) -> bool {
        self.kind.starts_with('W')
    }
    fn mutable(&self) -> bool {
        self.kind == "Mu" || self.kind == "Wmu"
    }
}

fn list_text(xs: &[Pt]) -> String {
    xs.iter().rev().fold("Pend".to_string(), |acc, p| format!("Pcons ({}) {}", p.text(), if acc == "Pend" { acc.clone() } else { format!("({acc})") }))
}

struct Step {
    lemma: String,
    args: Vec<String>,
    side: String,
}

fn straight(op: &str, last: Option<u128>) -> Option<u128> {
    match op {
        "Ret" => Some(0),
        "Branch" => last.filter(|k| *k != 0 && k % 4 == 0),
        "Undefined" => None,
        op if op.starts_with('B') || op.starts_with("Cb") || op.starts_with("Tb") || op == "Svc" => None,
        _ => Some(4),
    }
}

fn partition_order(bases: &[Lin]) -> Vec<usize> {
    let mut order: Vec<_> = (0..bases.len()).collect();
    let symbolic = bases.iter().any(|a| bases.iter().any(|b| a.atoms != b.atoms && a.dominates(b)));
    if symbolic {
        order.sort_by_cached_key(|&i| {
            std::cmp::Reverse(bases.iter().filter(|base| bases[i] != **base && bases[i].dominates(base)).count())
        });
    }
    order
}

struct Split {
    kind: String,
    x: String,
    n: String,
    a: String,
    l: String,
    mid: String,
    right: String,
    orig: Pt,
}

fn pull(list: &mut Vec<Pt>, k: usize, pre: &mut Vec<Step>) {
    if k == 0 {
        return;
    }
    let t = list.remove(k);
    pre.push(Step { lemma: "cs_pull".into(), args: vec![k.to_string(), t.text(), list_text(list)], side: PULL.into() });
    list.insert(0, t);
}

fn rebase(list: &mut [Pt], to: &str, pre: &mut Vec<Step>) {
    let from = list[0].base.clone();
    if from == to {
        return;
    }
    let y = Pt { base: to.to_string(), ..list[0].clone() };
    let k = &list[0].kind;
    let side = format!("{{ simp [] }} | {{ rewrite [sp0] }} | {{ rewrite [sp0, piece_{k}_inj]; conjs >> {{ arith | simp [] }} }} | {{ have e \"{from} = {to}\" {{ arith | {{ diffs; arith }} | {{ simp []; arith }} | {{ simp [{UPD}]; {{ arith | {{ diffs; arith }} }} }} }}; rewrite [e] }}");
    pre.push(Step { lemma: "cs_rebase".into(), args: vec![y.text()], side });
    list[0] = y;
}

fn lens(list: &[Pt], k: usize, pre: &mut Vec<Step>) {
    for (i, p) in list.iter().take(k).enumerate() {
        let lem = if p.wide() { "cs_wlen" } else { "cs_bound" };
        pre.push(Step {
            lemma: lem.into(),
            args: vec![(i + 1).to_string(), p.base.clone(), p.len.clone(), p.seq.clone()],
            side: "{ left; simp [pnth_def] } | { right; simp [pnth_def] }".into(),
        });
    }
}

#[allow(clippy::too_many_arguments)]
fn pick(list: &mut Vec<Pt>, wide: bool, mutable: bool, bt: &str, lt: &str, c: &str, pre: &mut Vec<Step>, splits: &mut Vec<Split>, used: &[String]) -> Res<Pt> {
    let kind_ok = |x: &Pt| x.wide() == wide && (!mutable || x.mutable()) && !used.contains(&x.text());
    if let Some(k) = list.iter().position(|x| kind_ok(x) && same(&x.base, bt) && same(&x.len, lt)) {
        return Ok(list[k].clone());
    }
    let bl = lin(bt);
    let (k, off) = (0..list.len())
        .filter(|k| kind_ok(&list[*k]))
        .filter_map(|k| {
            let d = bl.add(&lin(&list[k].base), -1);
            let a = if wide { d.word_offset()? } else if d.nonneg() { d } else { return None };
            Some((k, a))
        })
        .min_by_key(|(_, d)| (d.atoms.len(), d.c))
        .ok_or_else(|| format!("sep: no piece for an argument of {c}: a slice at {bt} of length {lt}"))?;
    pull(list, k, pre);
    let p = list[0].clone();
    let (x, n, s) = (p.base.clone(), p.len.clone(), p.seq.clone());
    if wide {
        let a = off.text();
        let e = segment_end(&a, lt);
        let lemma = match p.kind.as_str() {
            "Wro" => WRO.with(|w| format!("{}wro_split3e", w.borrow())),
            _ => "cs_wmu_split3e".into(),
        };
        pre.push(Step { lemma, args: vec![x.clone(), n.clone(), s.clone(), a.clone(), lt.to_string(), e.clone()], side: LE.into() });
        let mid = Pt { kind: p.kind.clone(), base: format!("{} + 8 * {}", wrap(&x), wrap(&a)), len: lt.to_string(), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&a), wrap(&e)) };
        let left = Pt { kind: p.kind.clone(), base: x.clone(), len: a.clone(), seq: format!("sq_sub {} 0 {}", wrap(&s), wrap(&a)) };
        let right = Pt { kind: p.kind.clone(), base: format!("{} + 8 * {}", wrap(&x), wrap(&e)), len: format!("DIFF {} {}", wrap(&n), wrap(&e)), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&e), wrap(&n)) };
        list.remove(0);
        list.insert(0, right.clone());
        list.insert(0, left);
        list.insert(0, mid);
        rebase(list, bt, pre);
        splits.push(Split { kind: p.kind.clone(), x, n, a, l: lt.to_string(), mid: bt.to_string(), right: right.base, orig: p });
        return Ok(list[0].clone());
    }
    let a = off.text();
    let lem = match p.kind.as_str() {
        "Mu" => "cs_mu_split3",
        "Ro" => "cs_ro_split3",
        _ => return Err(format!("sep: no piece for an argument of {c}")),
    };
    if a == "0" {
        pre.push(Step { lemma: lem.replace("split3", "split2"), args: vec![x.clone(), n.clone(), s.clone(), lt.to_string()], side: LE.into() });
        let mid = Pt { kind: p.kind.clone(), base: x.clone(), len: lt.to_string(), seq: format!("sq_sub {} 0 {}", wrap(&s), wrap(lt)) };
        let right = Pt { kind: p.kind.clone(), base: format!("{} + {}", wrap(&x), wrap(lt)), len: format!("DIFF {} {}", wrap(&n), wrap(lt)), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(lt), wrap(&n)) };
        list.remove(0);
        list.insert(0, right.clone());
        list.insert(0, mid);
        rebase(list, bt, pre);
        splits.push(Split { kind: p.kind.clone(), x, n, a, l: lt.to_string(), mid: bt.to_string(), right: right.base, orig: p });
        return Ok(list[0].clone());
    }
    let al = segment_end(&a, lt);
    pre.push(Step { lemma: format!("{lem}e"), args: vec![x.clone(), n.clone(), s.clone(), a.clone(), lt.to_string(), al.clone()], side: LE.into() });
    let mid = Pt { kind: p.kind.clone(), base: format!("{} + {}", wrap(&x), wrap(&a)), len: lt.to_string(), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&a), wrap(&al)) };
    let left = Pt { kind: p.kind.clone(), base: x.clone(), len: a.clone(), seq: format!("sq_sub {} 0 {}", wrap(&s), wrap(&a)) };
    let right = Pt { kind: p.kind.clone(), base: format!("{} + {}", wrap(&x), wrap(&al)), len: format!("DIFF {} {}", wrap(&n), wrap(&al)), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&al), wrap(&n)) };
    list.remove(0);
    list.insert(0, right.clone());
    list.insert(0, left);
    list.insert(0, mid);
    rebase(list, bt, pre);
    splits.push(Split { kind: p.kind.clone(), x, n, a, l: lt.to_string(), mid: bt.to_string(), right: right.base, orig: p });
    Ok(list[0].clone())
}

fn unsplit(list: &mut Vec<Pt>, splits: &[Split]) -> Res<Vec<Step>> {
    let mut pre = vec![];
    for sp in splits.iter().rev() {
        let find = |list: &[Pt], b: &str, len: Option<&str>| list.iter().position(|x| x.kind == sp.kind && x.base == b && len.is_none_or(|l| x.len == l));
        let r = find(list, &sp.right, None).ok_or("sep: a split piece is lost")?;
        pull(list, r, &mut pre);
        let s = &sp.orig.seq;
        let sub = |a: &str, b: &str| format!("sq_sub {} {} {}", wrap(s), wrap(a), wrap(b));
        if sp.a == "0" && sp.kind != "Wmu" && sp.kind != "Wro" {
            let m = find(list, &sp.mid, Some(&sp.l)).ok_or("sep: a split piece is lost")?;
            pull(list, m, &mut pre);
            rebase(list, &sp.x, &mut pre);
            lens(list, 1, &mut pre);
            let lem = if sp.kind == "Mu" { "cs_mu_join2" } else { "cs_ro_join2" };
            if list[0].seq == sub("0", &sp.l) && list[1].seq == sub(&sp.l, &sp.orig.len) {
                pre.push(Step { lemma: format!("{lem}s"), args: vec![sp.x.clone(), sp.n.clone(), sp.orig.seq.clone(), sp.l.clone()], side: format!("assumption | {LE}") });
                let _ = (list.remove(0), list.remove(0));
                list.insert(0, sp.orig.clone());
                continue;
            }
            pre.push(Step { lemma: lem.into(), args: vec![sp.x.clone(), sp.n.clone(), sp.l.clone()], side: LE.into() });
            let (m, r) = (list.remove(0), list.remove(0));
            list.insert(0, Pt { seq: format!("sq_cat {} {}", wrap(&m.seq), wrap(&r.seq)), ..sp.orig.clone() });
            continue;
        }
        let l = find(list, &sp.x, Some(&sp.a)).ok_or("sep: a split piece is lost")?;
        pull(list, l, &mut pre);
        let m = find(list, &sp.mid, Some(&sp.l)).ok_or("sep: a split piece is lost")?;
        pull(list, m, &mut pre);
        let wide = sp.kind.starts_with('W');
        let mb = match wide {
            true => format!("{} + 8 * {}", wrap(&sp.x), wrap(&sp.a)),
            false => format!("{} + {}", wrap(&sp.x), wrap(&sp.a)),
        };
        rebase(list, &mb, &mut pre);
        lens(list, 2, &mut pre);
        let lem = match sp.kind.as_str() {
            "Mu" => "cs_mu_join3".to_string(),
            "Wmu" => "cs_wmu_join3".to_string(),
            "Wro" => WRO.with(|w| format!("{}wro_join3", w.borrow())),
            _ => "cs_ro_join3".to_string(),
        };
        let al = segment_end(&sp.a, &sp.l);
        if list[0].seq == sub(&sp.a, &al) && list[1].seq == sub("0", &sp.a) && list[2].seq == sub(&al, &sp.orig.len) {
            pre.push(Step { lemma: format!("{lem}s"), args: vec![sp.x.clone(), sp.n.clone(), sp.orig.seq.clone(), sp.a.clone(), sp.l.clone(), al], side: format!("assumption | {LE}") });
            let _ = (list.remove(0), list.remove(0), list.remove(0));
            list.insert(0, sp.orig.clone());
            continue;
        }
        pre.push(Step { lemma: format!("{lem}e"), args: vec![sp.x.clone(), sp.n.clone(), sp.a.clone(), sp.l.clone(), al], side: LE.into() });
        let (m, l, r) = (list.remove(0), list.remove(0), list.remove(0));
        list.insert(0, Pt { seq: format!("sq_cat {} (sq_cat {} {})", wrap(&l.seq), wrap(&m.seq), wrap(&r.seq)), ..sp.orig.clone() });
    }
    Ok(pre)
}

fn reg_apps(t: &Term, r: &Term, out: &mut Vec<Term>) {
    if let Kind::App(f, x) = t.kind() {
        if f == r && crate::arith::dest_numeral(x).is_some() {
            if !out.contains(t) {
                out.push(t.clone());
            }
            return;
        }
        reg_apps(f, r, out);
        reg_apps(x, r, out);
    }
    if let Kind::Abs(_, b) = t.kind() {
        reg_apps(b, r, out);
    }
}

fn wrapped(t: &Term, out: &mut Vec<(Term, Term)>) {
    let (h, a) = strip_app(t);
    if is_const(&h, "sq_of") && a.len() == 2 {
        let (lh, la) = strip_app(&a[0]);
        let (ah, aa) = strip_app(&a[1]);
        if is_const(&lh, "sq_len") && la.len() == 1 && is_const(&ah, "sq_at") && aa.len() == 1 {
            out.push((t.clone(), aa[0].clone()));
            return;
        }
    }
    match t.kind() {
        Kind::App(f, x) => {
            wrapped(f, out);
            wrapped(x, out);
        }
        Kind::Abs(_, b) => wrapped(b, out),
        _ => {}
    }
}

fn lean(g: &Goal) -> Goal {
    let code = |t: &Term| {
        t.dest_eq().is_some_and(|(l, _)| match l.kind() {
            Kind::App(f, _) => matches!(f.kind(), Kind::Var(n) if &**n == "f"),
            _ => false,
        })
    };
    let Some(first) = g.asms.iter().position(|(_, t)| code(t)) else { return g.clone() };
    let (head, tail) = g.asms.split_at(first);
    Goal { asms: head.iter().chain(tail[1..].iter().filter(|(_, t)| !code(t))).cloned().collect(), concl: g.concl.clone() }
}

fn has_const(t: &Term, name: &str) -> bool {
    match t.kind() {
        Kind::Const(n) => &**n == name,
        Kind::App(f, x) => has_const(f, name) || has_const(x, name),
        Kind::Abs(_, b) => has_const(b, name),
        _ => false,
    }
}

fn reads_view(t: &Term) -> bool {
    let Kind::App(f, x) = t.kind() else { return false };
    if is_const(f, "sq_len") && is_const(&strip_app(x).0, "sq_sub") {
        return true;
    }
    if let Kind::App(h, s) = f.kind() {
        if is_const(h, "sq_at") {
            let (head, args) = strip_app(s);
            if is_const(&head, "sq_sub") && args.first().is_some_and(|a| is_const(&strip_app(a).0, "sq_put")) {
                return true;
            }
        }
    }
    reads_view(f) || reads_view(x)
}

fn has_spec(t: &Term) -> bool {
    match t.kind() {
        Kind::Const(n) => n.starts_with("spec_"),
        Kind::App(f, x) => has_spec(f) || has_spec(x),
        Kind::Abs(_, b) => has_spec(b),
        _ => false,
    }
}

fn find_app(t: &Term, name: &str) -> Option<Term> {
    let (h, a) = strip_app(t);
    if is_const(&h, name) && !a.is_empty() {
        return Some(t.clone());
    }
    match t.kind() {
        Kind::App(f, x) => find_app(f, name).or_else(|| find_app(x, name)),
        Kind::Abs(_, b) => find_app(b, name),
        _ => None,
    }
}

fn small(t: &Term, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match t.kind() {
        Kind::App(f, a) => small(f, left) && small(a, left),
        Kind::Abs(_, b) => small(b, left),
        _ => true,
    }
}

fn expanded_projection(l: &Term, r: &Term) -> bool {
    let Some((base, _)) = dest_binary("sq_at", l) else { return false };
    let Some((joined, _)) = dest_binary("sq_at", r) else { return false };
    matches!(base.kind(), Kind::Var(_)) && dest_binary("sq_cat", &joined).is_some() && joined.has_free(&base)
}

fn contains(t: &Term, x: &Term) -> bool {
    if t == x {
        return true;
    }
    match t.kind() {
        Kind::App(f, a) => contains(f, x) || contains(a, x),
        Kind::Abs(_, b) => contains(b, x),
        _ => false,
    }
}

pub(super) fn put_reads(t: &Term, out: &mut Vec<Term>) {
    if let Kind::App(f, x) = t.kind() {
        if let Kind::App(h, s) = f.kind() {
            if is_const(h, "sq_at") && crate::arith::dest_numeral(x).is_some() && is_const(&strip_app(s).0, "sq_put") {
                if !out.contains(t) {
                    out.push(t.clone());
                }
                return;
            }
        }
        put_reads(f, out);
        put_reads(x, out);
    }
    if let Kind::Abs(_, b) = t.kind() {
        put_reads(b, out);
    }
}

fn cb_ty(concl: &Term) -> Res<Type> {
    let (_, ta) = strip_app(concl);
    let (_, cb) = strip_app(ta.get(1).ok_or("sep: not a state")?);
    Ok(cb.get(1).ok_or("sep: not a state")?.ty().clone())
}

pub(super) fn fake(t: &Term) -> Res<Thm> {
    spec(t, &Thm::assume(&crate::syntax::term("!dry:bool. dry")?)?)
}

fn replace_word(text: &str, word: &str, with: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(word) {
        let before = rest[..i].chars().last().is_some_and(|c| c.is_alphanumeric() || c == '_');
        let after = rest[i + word.len()..].chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_');
        out.push_str(&rest[..i]);
        out.push_str(if before || after { word } else { with });
        rest = &rest[i + word.len()..];
    }
    out.push_str(rest);
    out
}

fn tri_core(t: &Term) -> bool {
    let mut t = t.clone();
    loop {
        if let Some((_, b)) = open_quant("!", &t) {
            t = b;
        } else if let Some((_, b)) = dest_binary("==>", &t) {
            t = b;
        } else {
            return tri_parts(&t).is_some();
        }
    }
}

fn select(i: usize, m: usize, inner: &str) -> String {
    match (m, i) {
        (1, _) => inner.to_string(),
        (_, 0) => format!("left; split {{ simp [{UPD}] }} {{ {inner} }}"),
        _ => format!("right; split {{ simp [{UPD}] }} {{ {} }}", select(i - 1, m - 1, inner)),
    }
}

fn descriptor_slot(address: &Term) -> Option<(u128, u128)> {
    let (plus, parts) = strip_app(address);
    let [base, offset] = parts.as_slice() else { return None };
    let offset = crate::arith::dest_numeral(offset)?;
    if !is_const(&plus, "+") || offset % 8 != 0 {
        return None;
    }
    let (_, args) = strip_app(base);
    let [index] = args.as_slice() else { return None };
    Some((crate::arith::dest_numeral(index)?, offset / 8))
}

fn descriptor_lengths(t: &Term, out: &mut Vec<(u128, u128)>) {
    match t.kind() {
        Kind::App(f, x) => {
            if matches!(f.kind(), Kind::App(g, _) if matches!(g.kind(), Kind::App(c, _) if is_const(c, "load"))) {
                out.extend(descriptor_slot(x));
                return;
            }
            descriptor_lengths(f, out);
            descriptor_lengths(x, out);
        }
        Kind::Abs(_, b) => descriptor_lengths(b, out),
        _ => {}
    }
}

fn spec_name(t: &Term) -> Option<String> {
    let (h, _) = strip_app(t);
    let Kind::Const(n) = h.kind() else { return None };
    let n = n.strip_prefix("pel_")?;
    n.strip_suffix("_specd").or_else(|| n.strip_suffix("_spec")).map(String::from)
}

fn all_true(p: &Term) -> Res<Thm> {
    match dest_binary("/\\", p) {
        Some((a, b)) => crate::derive::conj(&all_true(&a)?, &all_true(&b)?),
        None if is_const(p, "T") => crate::derive::truth(),
        None => Err("not true".into()),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum MarkPhase {
    Basic,
    Close,
    Full,
}

fn mark_lemma(name: &str, specs: &str, phase: MarkPhase) -> String {
    let expand = match phase {
        MarkPhase::Basic => String::new(),
        MarkPhase::Close => format!(" | {{ unfold [{specs}]; assumption }}"),
        MarkPhase::Full => format!(" | {{ unfold [{specs}]; assumption }} | {{ focus [h]; brief {{ auto [sq_at_put_if, sq_len_put, {specs}] }} }}"),
    };
    let close = if phase == MarkPhase::Basic { "" } else { " | close" };
    let infer = format!("{{ intro; apply_given lemma_{name} >> {{ assumption | arith | {{ conjs >> {{ assumption | arith | hfrw }} }}{close} | {{ intro; insts }} }} }} | ");
    format!(concat!(
        "{{ apply lemma_{name} }} | ",
        "{{ intro; apply lemma_{name} >> {{ assumption | arith | {{ simp [] }} | ",
        "{{ conjs >> {{ assumption | arith | hfrw | {{ simp [] }} }} }}{expand} }} }} | ",
        "{{ intro1; apply lemma_{name} >> {{ assumption | arith | {{ simp [sq_len_put] }} | ",
        "{{ conjs >> {{ assumption | arith | hfrw | {{ simp [sq_len_put] }}{close} }} }}{close} }} }} | ",
        "{infer}"
    ), name = name, expand = expand, close = close, infer = infer)
}

impl Context {
    pub(super) fn lscript(&self, g: &Goal, concl: &Term, text: &str) -> Res<Thm> {
        let fuel = crate::simp::fuel(400_000);
        let part = super::brief_part(480);
        let sub = lean(g);
        let mut eqs = vec![];
        for (_, t) in &sub.asms {
            let Some((l, r)) = t.dest_eq() else { continue };
            let (Kind::Var(a), Kind::Var(b)) = (l.kind(), r.kind()) else { continue };
            if l == r || tri_core(concl) || text.contains(&**a) || text.contains(&**b) {
                continue;
            }
            let th = match (a.starts_with("tl"), b.starts_with("tl")) {
                (true, _) => Thm::assume(t),
                (_, true) => Thm::assume(t).and_then(|x| sym(&x)),
                _ => continue,
            };
            eqs.extend(th.ok());
        }
        let r = match eqs.is_empty() {
            true => self.script(&sub, concl, text),
            false => Simp::new(&eqs).and_then(|s| {
                let cv = s.conv(concl)?;
                let new = rhs(&cv)?;
                let th = self.rewrite_all(&sub.to(&new), &s, 0, &mut |g2| self.script(g2, &g2.concl, text))?;
                Thm::eq_mp(&sym(&cv)?, &th)
            }),
        };
        super::brief_part(part);
        crate::simp::fuel(fuel);
        r
    }

    pub(super) fn dr_chain(&self, g: &Goal) -> Vec<Thm> {
        let sub = lean(g);
        crate::fragments::derive(&sub, "chain", &self.thms, || self.dr_chain_from(&sub))
    }

    fn dr_chain_from(&self, input: &Goal) -> Vec<Thm> {
        let mut sub = input.clone();
        let mut out: Vec<Thm> = vec![];
        let cells = std::cell::OnceCell::new();
        for (_, t) in &input.asms {
            if !reads_view(t) {
                continue;
            }
            let Ok(simp) = cells.get_or_init(|| {
                let names = ["sq_at_sub", "sq_len_sub", "sq_at_put_if", "sq_len_put"].map(String::from);
                self.simplifier(input, &names, true, false)
            }) else { continue };
            let Ok(cv) = simp.conv(t) else { continue };
            let Ok(fact) = Thm::assume(t).and_then(|th| Thm::eq_mp(&cv, &th)) else { continue };
            if !has_const(fact.concl(), "COND") && !has_const(fact.concl(), "sq_put")
                && !sub.asms.iter().any(|(_, x)| x == fact.concl()) {
                sub.asms.push((sub.new_name(), fact.concl().clone()));
                out.push(fact);
            }
        }
        let defer = crate::fragments::defer_implications();
        let plain = |t: &Term| !show(t).contains('!') && !show(t).contains('?');
        for _ in 0..3 {
            let mut grew = false;
            for (_, t) in sub.asms.clone() {
                let mut vars = vec![];
                let mut body = t.clone();
                while let Some((v, b)) = open_quant("!", &body) {
                    vars.push(v);
                    body = b;
                }
                if vars.is_empty() || vars.len() > 2 {
                    continue;
                }
                let Some((p, _)) = dest_binary("==>", &body) else { continue };
                let mut cs = vec![];
                super::sep::conj_parts(&p, &mut cs);
                let pats: Vec<Term> = cs.into_iter().filter(|c| vars.iter().any(|v| c.has_free(v))).collect();
                if pats.is_empty() || !pats.iter().all(|c| plain(c) && has_spec(c)) {
                    continue;
                }
                let mut found = vec![crate::simp::Match::default()];
                for c in &pats {
                    let mut next = vec![];
                    for m in &found {
                        for (_, x) in &sub.asms {
                            let mut m2 = m.clone();
                            if next.len() < 8 && crate::simp::match_term(c, x, &vars, &mut vec![], &mut m2) && m2.types.is_empty() {
                                next.push(m2);
                            }
                        }
                    }
                    found = next;
                }
                for m in found {
                    let Ok(mut th) = Thm::assume(&t) else { continue };
                    let Some(vals) = vars.iter().map(|v| m.get(v).cloned()).collect::<Option<Vec<Term>>>() else { continue };
                    if vals.iter().any(|a| spec(a, &th).map(|n| th = n).is_err()) {
                        continue;
                    }
                    if !sub.asms.iter().any(|(_, x)| x == th.concl()) {
                        sub.asms.push((sub.new_name(), th.concl().clone()));
                        out.push(th);
                        grew = true;
                    }
                }
            }
            for (_, t) in sub.asms.clone() {
                let Some((p, q)) = dest_binary("==>", &t) else { continue };
                let held = |p: &Term| {
                    let mut cs = vec![];
                    super::sep::conj_parts(p, &mut cs);
                    cs.iter().all(|c| plain(c) || sub.asms.iter().any(|(_, x)| x == c))
                };
                if !plain(&p) && !held(&p) || tri_core(&q) {
                    continue;
                }
                let mut qs = vec![];
                super::sep::conj_parts(&q, &mut qs);
                if qs.iter().all(|c| sub.asms.iter().any(|(_, x)| x == c)) {
                    continue;
                }
                let Ok(imp) = Thm::assume(&t) else { continue };
                let premise = all_true(&p).or_else(|_| {
                    if defer {
                        if sub.asms.iter().any(|(_, t)| t == &p) {
                            return Thm::assume(&p);
                        }
                        return Err("premise not given".into());
                    }
                    let proof = self.script(&sub, &p, "{ assumption | arith | { conjs >> { assumption | arith | { diffs; arith } } } }");
                    if proof.is_ok() || !has_const(&p, "sq_sub") || !small(&p, &mut 256) {
                        return proof;
                    }
                    self.script(&sub, &p, "simp [sq_at_sub, sq_len_sub, arith_add_0l, diff_cancel, diff_cancel2]; conjs >> { assumption | arith | { diffs; arith } | { ifs >> { arith | { diffs; arith } } } }")
                });
                if let Ok(pt) = premise {
                    let Ok(th) = mp(&imp, &pt) else { continue };
                    for c in conjuncts(&th).unwrap_or_default() {
                        if !sub.asms.iter().any(|(_, x)| x == c.concl()) {
                            sub.asms.push((sub.new_name(), c.concl().clone()));
                            out.push(c);
                            grew = true;
                        }
                    }
                    continue;
                }
                if defer {
                    crate::cert::used_hint();
                    continue;
                }
                if !plain(&q) {
                    continue;
                }
                let Ok(np) = unary("~", &p) else { continue };
                if sub.asms.iter().any(|(_, x)| *x == np) {
                    continue;
                }
                if small(&p, &mut 120) && self.script(&sub, &np, "{ assumption | arith_linear }").is_ok() {
                    continue;
                }
                let refute = "{ assumption | arith_linear | { intro; arith_linear } | { simp [sq_at_put_if, sq_len_put]; { assumption | arith_linear | { ifs; arith_linear } | { ifs >> { arith_linear | simp } } | { diffs; arith_linear } } } | { diffs; arith_linear } }";
                let found = qs.iter().find_map(|c| {
                    let nc = unary("~", c).ok()?;
                    let how = match has_spec(c) {
                        true => "{ assumption | arith_linear | { intro; arith_linear } }",
                        false => refute,
                    };
                    self.script(&sub, &nc, how).ok().map(|t| (c.clone(), t))
                });
                if found.is_none() && std::env::var("PEL_DR_DEBUG").is_ok() {
                    for c in &qs {
                        if let Ok(nc) = unary("~", c) {
                            eprintln!("chain: cannot refute {}: {}", show(c), self.script(&sub, &nc, refute).err().unwrap_or_default().lines().take(6).collect::<Vec<_>>().join(" / "));
                        }
                    }
                }
                let Some((bad, nct)) = found else { continue };
                let made = (|| -> Res<Thm> {
                    let qth = mp(&imp, &Thm::assume(&p)?)?;
                    let cth = conjuncts(&qth)?.into_iter().find(|c| *c.concl() == bad).ok_or("chain: no conjunct")?;
                    let f = mp(&not_elim(&nct)?, &cth)?;
                    not_intro(&disch(&p, &f)?)
                })();
                if let Ok(th) = made {
                    sub.asms.push((sub.new_name(), th.concl().clone()));
                    out.push(th);
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        out
    }

    pub(super) fn norms(&self, g: &Goal, mode: u8, k: Next) -> Res<Thm> {
        if mode == 0 {
            if let Some(step) = self.canonical_views(g)? {
                if let Ok(th) = self.norm_facts(&g.to(&rhs(&step)?), mode, k) {
                    return Thm::eq_mp(&sym(&step)?, &th);
                }
            }
        }
        let split = |t: &Term| small(t, &mut 768) && has_const(t, "sq_at") &&
            (has_const(t, "sq_cat") || (has_const(t, "sq_sub") && has_const(t, "sq_put")));
        if mode == 0 && small(&g.concl, &mut 2048) && has_const(&g.concl, "sq_at")
            && (has_const(&g.concl, "sq_cat") || g.asms.iter().rev().any(|(_, t)| split(t))) {
            let rules = ["sq_at_cat", "sq_at_sub", "sq_len_sub", "sq_len_cat", "sq_at_put_if", "sq_len_put"];
            if rules.iter().all(|r| self.thms.contains_key(*r)) {
                let mut names: Vec<String> = rules.iter().map(|s| s.to_string()).collect();
                names.extend(g.asms.iter().filter_map(|(n, t)| {
                    let (l, r) = t.dest_eq()?;
                    let len = matches!(l.kind(), Kind::App(f, x) if is_const(f, "sq_len") && matches!(x.kind(), Kind::Var(_)));
                    (len && crate::arith::dest_numeral(r).is_some()).then(|| n.to_string())
                }));
                let sim = self.simplifier(g, &names, true, false)?;
                let mut sub = g.clone();
                let mut changed = vec![];
                for (i, (_, t)) in g.asms.iter().enumerate() {
                    if small(t, &mut 768) && has_const(t, "sq_at") && (has_const(t, "sq_sub") || has_const(t, "sq_cat")) {
                        if let Ok(cv) = sim.conv(t) {
                            if rhs(&cv)? != *t {
                                let fact = Thm::eq_mp(&cv, &Thm::assume(t)?)?;
                                sub.asms[i].1 = fact.concl().clone();
                                changed.push(fact);
                            }
                        }
                    }
                }
                let cv = sim.conv(&g.concl)?;
                sub.concl = rhs(&cv)?;
                let mut th = Thm::eq_mp(&sym(&cv)?, &self.norm_facts(&sub, mode, k)?)?;
                for fact in changed.iter().rev() {
                    th = prove_hyp(fact, &th)?;
                }
                return Ok(th);
            }
        }
        self.norm_facts(g, mode, k)
    }

    fn norm_facts(&self, g: &Goal, mode: u8, k: Next) -> Res<Thm> {
        let cells = mode == 1;
        let atom = |l: &Term| match l.kind() {
            Kind::App(f, x) if !cells => matches!(f.kind(), Kind::Var(n) if n.starts_with("rg") || n.strip_prefix('k').is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()))) && crate::arith::dest_numeral(x).is_some(),
            Kind::App(f, _) => matches!(f.kind(), Kind::App(h, v) if is_const(h, "sq_at") && matches!(v.kind(), Kind::Var(..))),
            Kind::Var(v) if cells => v.strip_prefix('o').and_then(|d| d.split_once('_')).is_some_and(|(a, b)| a.parse::<u32>().is_ok() && b.parse::<u32>().is_ok()),
            _ => false,
        };
        let mut eqs: Vec<Thm> = vec![];
        let mut used: Vec<Term> = vec![];
        for (_, t) in &g.asms {
            let Some((l, r)) = t.dest_eq() else { continue };
            if atom(l) && !contains(r, l) && !used.iter().any(|u| u == l) && (matches!(l.kind(), Kind::Var(..)) || l.ty() == &crate::arith::mk_numeral(0)?.ty().clone()) {
                let th = Thm::assume(t)?;
                let more = match used.iter().any(|u| contains(r, u)) {
                    true => Simp::over(&eqs, &[]).and_then(|sp| sp.conv(r)).ok().filter(|e| rhs(e).is_ok_and(|x| x != *r)),
                    false => None,
                };
                let th = match more {
                    Some(e) => Thm::trans(&th, &e)?,
                    None => th,
                };
                if th.concl().dest_eq().is_some_and(|(_, r2)| contains(r2, l) || used.iter().any(|u| contains(r2, u)) || (has_const(r2, "sq_put") && !(cells && matches!(l.kind(), Kind::Var(..))))) {
                    continue;
                }
                eqs.push(th);
                used.push(l.clone());
            }
        }
        if eqs.is_empty() {
            return k(g);
        }
        let dbg = std::env::var("PEL_DR_DEBUG").is_ok();
        if dbg {
            eprintln!("norms: {} |- {}", eqs.iter().map(|e| show(e.concl())).collect::<Vec<_>>().join(" ; "), show(&g.concl).chars().take(300).collect::<String>());
        }
        let simp = Simp::over(&eqs, &[])?;
        let mut sub = Goal { asms: Default::default(), concl: g.concl.clone() };
        let mut moved: Vec<(Thm, Term)> = vec![];
        for (n, t) in &g.asms {
            let shaped = mode == 0 && (dest_binary("==>", t).is_some() || dest_binary("\\/", t).is_some() || open_quant("!", t).is_some() || open_quant("?", t).is_some());
            if shaped || eqs.iter().any(|e| e.concl() == t) || t.dest_eq().is_some_and(|(l, _)| used.contains(l)) || !small(t, &mut 400) || !used.iter().any(|u| contains(t, u)) {
                sub.asms.push((n.clone(), t.clone()));
                continue;
            }
            match simp.conv(t).ok().filter(|e| rhs(e).is_ok_and(|x| x != *t)) {
                Some(e) => {
                    let new = rhs(&e)?;
                    sub.asms.push((n.clone(), new));
                    moved.push((e, t.clone()));
                }
                None => sub.asms.push((n.clone(), t.clone())),
            }
        }
        let ge = simp.conv(&g.concl).ok().filter(|e| rhs(e).is_ok_and(|x| x != g.concl));
        if let Some(e) = &ge {
            sub.concl = rhs(e)?;
        }
        if dbg {
            eprintln!("norms: done, now |- {}", show(&sub.concl).chars().take(300).collect::<String>());
        }
        let mut th = k(&sub)?;
        if let Some(e) = &ge {
            th = Thm::eq_mp(&sym(e)?, &th)?;
        }
        for (e, old) in moved.iter().rev() {
            th = prove_hyp(&Thm::eq_mp(e, &Thm::assume(old)?)?, &th)?;
        }
        Ok(th)
    }

    fn chain_eq(&self, sub: &Goal, l: &Term, r: &Term, depth: usize) -> Res<Thm> {
        if l == r {
            return Thm::refl(l);
        }
        if depth == 0 {
            return Err("insts: the chain of facts is too long".into());
        }
        thread_local! {
            static BEEN: std::cell::RefCell<Vec<Term>> = const { std::cell::RefCell::new(Vec::new()) };
        }
        if depth == 40 {
            BEEN.with(|f| f.borrow_mut().clear());
        }
        if BEEN.with(|f| f.borrow().contains(l)) {
            return Err("insts: the chain of facts comes back".into());
        }
        BEEN.with(|f| f.borrow_mut().push(l.clone()));
        let side = "{ assumption | arith | { conjs >> { assumption | arith } } | { left; arith } | { right; arith } | { simp []; { assumption | arith } } }";
        if let Ok(th) = self.script(sub, &Term::eq(l, r)?, "{ assumption | arith }") {
            return Ok(th);
        }
        if let Some((x, _)) = dest_binary("MOD", l) {
            if is_const(&strip_app(&x).0, "sq_at") {
                if let Ok(step) = self.script(sub, &Term::eq(l, &x)?, "apply al_mod_lt; { assumption | arith | insts }") {
                    if let Ok(rest) = self.chain_eq(sub, &x, r, depth - 1) {
                        return Thm::trans(&step, &rest);
                    }
                }
            }
        }
        let spec_head = |t: &Term| matches!(strip_app(t).0.kind(), Kind::Const(c) if c.starts_with("spec_"));
        if spec_head(l) {
            if let Ok(th) = self.script(sub, &Term::eq(l, r)?, "{ hfrw | { hfrw; assumption } | { simp []; { assumption | arith | hfrw | { hfrw; assumption } } } }") {
                return Ok(th);
            }
            for (_, t) in sub.asms.iter().rev() {
                let Some((cl, cr)) = t.dest_eq() else { continue };
                for (from, to) in [(cl, cr), (cr, cl)] {
                    if from == l || !spec_head(from) || strip_app(from).0 != strip_app(l).0 || to == l {
                        continue;
                    }
                    let Ok(step) = self.script(sub, &Term::eq(l, from)?, "{ near | alike_num }") else { continue };
                    let hyp = Thm::assume(t)?;
                    let hyp = if from == cl { hyp } else { sym(&hyp)? };
                    let step = Thm::trans(&step, &hyp)?;
                    if let Ok(rest) = self.chain_eq(sub, to, r, depth.min(4) - 1) {
                        return Thm::trans(&step, &rest);
                    }
                }
            }
        }
        if let (Kind::App(f, a), Kind::App(h, b)) = (l.kind(), r.kind()) {
            if f == h && a.ty() == b.ty() && a.ty() == crate::arith::mk_numeral(0)?.ty() {
                if let Ok(e) = self.script(sub, &Term::eq(a, b)?, "{ assumption | arith }") {
                    return ap_term(f, &e);
                }
            }
        }
        for (_, t) in sub.asms.iter().rev() {
            if open_quant("!", t).is_none() {
                continue;
            }
            let Ok((vars, body)) = Thm::assume(t).and_then(|h| spec_all(&h)) else { continue };
            let (prems, concl) = premises(body.concl());
            let Some((cl, cr)) = concl.dest_eq() else { continue };
            for from in [cl, cr] {
                let mut m = Match::default();
                if !match_term(from, l, &vars, &mut vec![], &mut m) || vars.iter().any(|v| m.get(v).is_none()) {
                    continue;
                }
                let Ok(mut th) = m.instantiate(&body) else { continue };
                let mut ok = true;
                for _ in 0..prems.len() {
                    let Some((a, _)) = dest_binary("==>", th.concl()) else { break };
                    match self.script(sub, &a, side) {
                        Ok(pt) => th = mp(&th, &pt)?,
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                let step = if from == cl { th } else { sym(&th)? };
                let Some((_, mid)) = step.concl().dest_eq().map(|(a, b)| (a.clone(), b.clone())) else { continue };
                if mid == *l {
                    continue;
                }
                if let Ok(rest) = self.chain_eq(sub, &mid, r, depth - 1) {
                    return Thm::trans(&step, &rest);
                }
            }
        }
        Err("insts: no chain of facts gives this".into())
    }

    fn split_eqs(&self, sub: &Goal, l: &Term) -> Vec<Term> {
        let mut out: Vec<Term> = vec![];
        for (_, t) in sub.asms.iter().rev() {
            if open_quant("!", t).is_none() {
                continue;
            }
            let Ok((vars, body)) = Thm::assume(t).and_then(|h| spec_all(&h)) else { continue };
            let (prems, concl) = premises(body.concl());
            let Some((cl, cr)) = concl.dest_eq() else { continue };
            for from in [cl, cr] {
                let mut m = Match::default();
                if !match_term(from, l, &vars, &mut vec![], &mut m) || vars.iter().any(|v| m.get(v).is_none()) {
                    continue;
                }
                let Ok(th) = m.instantiate(&body) else { continue };
                let (ps, _) = premises(th.concl());
                for p in ps.iter().take(prems.len()) {
                    let Some(e) = dest_unary("~", p).filter(|e| e.dest_eq().is_some()) else { continue };
                    let known = sub.asms.iter().any(|(_, x)| *x == e || x == p);
                    if !known && !out.contains(&e) {
                        out.push(e);
                    }
                }
            }
        }
        out
    }

    pub(super) fn frames(&self, g: &Goal) -> Res<Thm> {
        thread_local! {
            static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        thread_local! {
            static FAILED: std::cell::RefCell<Vec<Term>> = const { std::cell::RefCell::new(Vec::new()) };
        }
        if DEPTH.with(|d| d.get()) == 0 {
            FAILED.with(|f| f.borrow_mut().clear());
        }
        if DEPTH.with(|d| d.get()) >= 4 || FAILED.with(|f| f.borrow().contains(&g.concl)) {
            return Err("frames: too deep".into());
        }
        let mut got = self.frames_in(g, &DEPTH);
        if got.is_err() {
            if let Some((l, r)) = g.concl.dest_eq() {
                if !matches!(r.kind(), Kind::Var(..)) && strip_app(r).1.len() > 0 {
                    let back = Goal { asms: g.asms.clone(), concl: Term::eq(r, l)? };
                    if let Ok(th) = self.frames_in(&back, &DEPTH) {
                        got = sym(&th);
                    }
                }
            }
        }
        if got.is_err() {
            FAILED.with(|f| f.borrow_mut().push(g.concl.clone()));
        }
        got
    }

    fn frames_in(&self, g: &Goal, depth: &'static std::thread::LocalKey<std::cell::Cell<u32>>) -> Res<Thm> {
        for (_, t) in g.asms.iter().rev() {
            if open_quant("!", t).is_none() {
                continue;
            }
            let (vars, body) = spec_all(&Thm::assume(t)?)?;
            let Some((_, concl)) = dest_binary("==>", body.concl()) else { continue };
            let mut m = Match::default();
            let mut half = false;
            if !match_term(&concl, &g.concl, &vars, &mut vec![], &mut m) || vars.iter().any(|v| m.get(v).is_none()) {
                m = Match::default();
                let (Some((cl, _)), Some((gl, _))) = (concl.dest_eq(), g.concl.dest_eq()) else { continue };
                if matches!(cl.kind(), Kind::Var(..)) || !match_term(cl, gl, &vars, &mut vec![], &mut m) || vars.iter().any(|v| m.get(v).is_none()) {
                    continue;
                }
                half = true;
            }
            let Ok(inst) = m.instantiate(&body).and_then(|x| beta_rule(&x)) else { continue };
            let Some((pre, _)) = dest_binary("==>", inst.concl()) else { continue };
            depth.with(|d| d.set(d.get() + 1));
            let got = self.script(g, &pre, "conjs >> { assumption | arith | hfrw | { hfrw; assumption } | { hfrw; arith } | frames }");
            depth.with(|d| d.set(d.get() - 1));
            let Ok(pt) = got else { continue };
            let step = mp(&inst, &pt)?;
            if !half {
                return Ok(step);
            }
            let (Some((_, mid)), Some((_, want))) = (step.concl().dest_eq(), g.concl.dest_eq()) else { continue };
            if mid == want {
                return Ok(step);
            }
            depth.with(|d| d.set(d.get() + 1));
            let sp = drv().sp.trim_end().trim_end_matches(',').trim().to_string();
            let opened = match sp.is_empty() {
                true => String::new(),
                false => format!(" | {{ unfold [{sp}]; ifs >> {{ assumption | arith | {{ apply al_mod_lt; arith }} | {{ simp []; {{ assumption | arith }} }} }} }}"),
            };
            let rest = self.script(g, &Term::eq(mid, want)?, &format!("assumption | arith | {{ simp [sq_at_put_if, sq_len_put]; {{ assumption | arith | {{ ifs >> {{ assumption | arith | simp [] }} }} | casearith | {{ hfrw; arith }} | hfrw }} }} | hfrw | frames{opened}"));
            depth.with(|d| d.set(d.get() - 1));
            let Ok(rest) = rest else { continue };
            return Thm::trans(&step, &rest);
        }
        Err("frames: no fact with a forall gives the goal".into())
    }

    pub(super) fn insts(&self, g: &Goal) -> Res<Thm> {
        let sub = lean(g);
        if let Some((l, r)) = g.concl.dest_eq() {
            if let Ok(th) = self.chain_eq(&sub, l, r, 40) {
                return Ok(th);
            }
        }
        if SPLITS.with(|x| x.get()) < 2 {
            let pick = sub.asms.iter().rev().find_map(|(_, t)| {
                let (v, b) = dest_binary("<", t)?;
                let (top, one) = dest_binary("+", &b)?;
                let fresh = matches!(v.kind(), Kind::Var(..)) && crate::arith::dest_numeral(&one) == Some(1) && g.concl.has_free(&v) && !top.has_free(&v);
                let lt = !sub.asms.iter().any(|(_, x)| dest_binary("<", x).is_some_and(|(a, c)| a == v && c == top) || x.dest_eq().is_some_and(|(a, c)| *a == v && *c == top));
                (fresh && lt).then(|| (show(&v), show(&top)))
            });
            if let Some((v, top)) = pick {
                let text = format!("cases \"{v} < {top}\" {{ assumption | arith | insts }} {{ have spv \"{v} = {top}\" {{ arith }}; rewrite [spv]; {{ assumption | arith | insts }} }}");
                SPLITS.with(|x| x.set(x.get() + 1));
                let got = self.script(&sub, &g.concl, &text);
                SPLITS.with(|x| x.set(x.get() - 1));
                if let Ok(th) = got {
                    return Ok(th);
                }
            }
        }
        if SPLITS.with(|x| x.get()) < 2 {
            let has = |t: &Term| sub.asms.iter().any(|(_, x)| x == t);
            let dj = sub.asms.iter().rev().find(|(n, t)| !n.is_empty() && dest_binary("\\/", t).is_some_and(|(a, b)| !has(&a) && !has(&b) && small(t, &mut 60)));
            if let Some((name, _)) = dj {
                let text = format!("cases {name} {{ assumption | arith | insts }} {{ assumption | arith | insts }}");
                SPLITS.with(|x| x.set(x.get() + 1));
                let got = self.script(&sub, &g.concl, &text);
                SPLITS.with(|x| x.set(x.get() - 1));
                if let Ok(th) = got {
                    return Ok(th);
                }
            }
        }
        if SPLITS.with(|x| x.get()) < 2 {
            let mut cs = vec![];
            super::sepfast::conds(&g.concl, &mut cs);
            let pick = cs.iter().find_map(|c| {
                let mut parts = vec![];
                super::sep::conj_parts(c, &mut parts);
                parts.into_iter().find(|p| p.dest_eq().is_some() && !sub.asms.iter().any(|(_, x)| x == p || unary("~", p).is_ok_and(|n| n == *x)))
            });
            if let Some(e) = pick {
                let c = show(&e);
                let arm = if has_const(&g.concl, "MOD") && has_const(&g.concl, "sq_at") {
                    "{ ifs >> { assumption | arith | { diffs; insts } | insts } } | insts"
                } else {
                    "{ ifs >> { assumption | arith | simp | insts } } | insts"
                };
                let text = format!("cases \"{c}\" {{ {arm} }} {{ {arm} }}");
                SPLITS.with(|x| x.set(x.get() + 1));
                let got = self.script(&sub, &g.concl, &text).or_else(|failure| {
                    if !driving() {
                        return Err(failure);
                    }
                    let guards = self.open_specs(&sub, true);
                    if guards.is_empty() {
                        return Err(failure);
                    }
                    self.dr_add(&sub, guards, &mut |expanded| {
                        let mut dismiss = "clash".to_string();
                        for (name, fact) in expanded.asms.iter().skip(sub.asms.len()) {
                            if !name.is_empty() && dest_binary("\\/", fact).is_some() && small(fact, &mut 60) {
                                dismiss.push_str(&format!(" | {{ cases {name} {{ clash }} {{ clash }} }}"));
                            }
                        }
                        let split = format!("cases \"{c}\" {{ substs; {{ {dismiss} }} }} {{ {arm} }}");
                        self.script(expanded, &g.concl, &split)
                    })
                });
                SPLITS.with(|x| x.set(x.get() - 1));
                if let Ok(th) = got {
                    return Ok(th);
                }
            }
        }
        if let (Some((l, r)), true) = (g.concl.dest_eq(), SPLITS.with(|x| x.get()) < 2) {
            let mut cands = self.split_eqs(&sub, l);
            cands.extend(self.split_eqs(&sub, r));
            for c in cands.iter().take(4) {
                let c = show(c);
                let text = format!("cases \"{c}\" {{ have spq \"{c}\" {{ assumption }}; rewrite [spq]; {{ assumption | arith | insts }} }} {{ insts }}");
                SPLITS.with(|x| x.set(x.get() + 1));
                let got = self.script(&sub, &g.concl, &text);
                SPLITS.with(|x| x.set(x.get() - 1));
                if let Ok(th) = got {
                    return Ok(th);
                }
            }
        }
        for (name, t) in sub.asms.iter().rev() {
            if open_quant("!", t).is_none() || name.is_empty() {
                continue;
            }
            let text = format!("apply {name} >> {{ assumption | arith | {{ conjs >> {{ assumption | arith }} }} | {{ left; arith }} | {{ right; arith }} }}");
            if let Ok(th) = self.script(&sub, &g.concl, &text) {
                return Ok(th);
            }
        }
        Err("insts: no fact with forall gives this".into())
    }

    fn dr_abi(&self, reg: &Term) -> String {
        let d = drv();
        let put = format!("{{ simp [clob_def, sq_at_put_if, sq_len_put] }} | {{ right; left; diffs; arith }} | {{ right; left; simp [{UPD}, sq_at_put_if, sq_len_put]; {{ assumption | arith | {{ diffs; arith }} }} }}");
        let mut out = String::new();
        let mut t = reg.clone();
        loop {
            let (h, a) = strip_app(&t);
            if is_const(&h, "UPDATE") && a.len() == 3 {
                match crate::arith::dest_numeral(&a[1]) {
                    Some(d @ (0..16 | 64..192)) if crate::request::search().open => {
                        out += &format!("abi_temp \"{d}\"\n");
                    }
                    _ => out += &format!("apply abi_on_put {{ {{ {put} }} }}\n"),
                }
                t = a[0].clone();
            } else if is_const(&h, "kregs") && a.len() == 2 {
                out += "apply abi_on_kregs\n";
                t = a[0].clone();
            } else if is_const(&h, "fclob") && a.len() == 4 {
                out += "apply abi_on_fclob\n";
                t = a[0].clone();
            } else {
                break;
            }
        }
        match (show(&t) == "r", &d.saved) {
            (true, _) => out + "apply abi_on_end",
            (false, Some(sv)) => out + &format!("apply abi_on_mono \"{sv}\" >> {{ assumption | {{ alone; intro; simp []; brief {{ auto }} }} | {{ intro; simp []; brief {{ auto }} }} }}"),
            (false, None) => out + "assumption",
        }
    }

    fn each(&self) -> String {
        self.each_with(MarkPhase::Full)
    }

    fn each_with(&self, phase: MarkPhase) -> String {
        let search = phase == MarkPhase::Full;
        let d = drv();
        let sp = d.sp.trim_end().trim_end_matches(',').trim().to_string();
        let up = format!("{UPD}, sq_at_put_if, sq_len_put");
        let tail = "assumption | arith | { diffs; arith } | hfrw | { hfrw; arith }";
        let no = std::env::var("PEL_DR_NO").unwrap_or_default();
        let tail = match no.contains("hfrw") {
            true => "assumption | arith | { diffs; arith }",
            false => tail,
        };
        let next: Vec<String> = self.thms.keys().filter(|n| n.starts_with("spec_") && n.ends_with("_next")).cloned().collect();
        let open_next = match next.is_empty() {
            true => String::new(),
            false => format!(" | {{ unfold [{}]; once {{ hfrw }}; {{ {tail} | {{ simp []; {{ {tail} }} }} }} }}", next.join(", ")),
        };
        let nm = match no.contains("norms") {
            true => String::new(),
            false => format!(" | {{ norms; {{ {tail}{open_next} | {{ intro; conjs >> {{ {tail}{open_next} }} }} }} }}"),
        };
        let quick = format!("assumption | {{ simp [] }} | {tail} | {{ simp [{up}]; {{ {tail} }} }}{nm}");
        let equalities = "{ intro; { congruent | { openhead; congruent } } }";
        let auto = if search { format!(" | brief {{ auto [{sp}] }}") } else { String::new() };
        let first = phase == MarkPhase::Basic;
        let all = if first {
            format!("{{ intro; conjs >> {{ {quick} | insts | frames }} }}")
        } else {
            let opened = match sp.is_empty() {
                true => String::new(),
                false => format!(" | {{ unfold [{sp}]; ifs >> {{ assumption | arith | {{ apply al_mod_lt; arith }} }} }}"),
            };
            format!("{{ intro; conjs >> {{ {quick} | insts | frames | {{ cross [{sp}]; once {{ wordsr [] }}; close }} | {{ simp [{up}]; ifcase >> {{ {quick} | insts | frames{opened} }} }}{auto} }} }}")
        };
        let open = match sp.is_empty() {
            true => String::new(),
            false => format!(" | {{ unfold [{sp}]; once {{ simp [{up}] }}; conjs >> {{ {quick} | {all} }} }}"),
        };
        if let Ok(t) = std::env::var("PEL_DR_TRY") {
            let open = match sp.is_empty() {
                true => String::new(),
                false => format!(" | {{ unfold [{sp}]; once {{ simp [{up}] }}; conjs >> {{ {quick} | {{ intro; {{ {quick} | insts }} }} }} }}"),
            };
            return format!("assumption | {{ {t} }} | {quick} | {{ intro; arith }}{open} | {{ intro; conjs >> {{ {quick} | insts }} }}");
        }
        let ca = match sp.is_empty() {
            true => " | casearith".to_string(),
            false => format!(" | casearith | {{ unfold [{sp}]; casearith }}"),
        };
        let sq = match sp.is_empty() || !self.thms.contains_key("cs_low") {
            true => String::new(),
            false => format!(" | {{ focus [h]; unfold [{sp}]; rewrite [sq_put_fold]; simp [sq_at_put_if, sq_len_put]; {{ {{ ifs; simp [] }} | {{ simp [] }} }} }} | {{ intro; bound }}"),
        };
        let focus = if search { format!(" | {{ focus [h]; brief {{ auto [{sp}] }} }}") } else { String::new() };
        let close = if first { "" } else { " | close" };
        let views = if search { " | slice_reads" } else { "" };
        format!("assumption | {equalities}{sq} | {quick} | frames | {{ intro; arith }}{ca}{open} | {all}{close} | {{ apply al_mod_bd; arith }}{focus}{views}")
    }

    pub(super) fn slice_reads(&self, g: &Goal) -> Res<Thm> {
        if !has_const(&g.concl, "sq_at") {
            return Err("slice_reads: no element observation".into());
        }
        let inputs: Vec<_> = g.asms.iter().rev()
            .filter(|(_, h)| dest_unary("!", h).is_some() && has_const(h, "sq_at") && has_const(h, "sq_sub"))
            .map(|(_, h)| h).collect();
        if !inputs.is_empty() {
            let rules: Vec<_> = g.asms.iter().filter_map(|(label, fact)| {
                let (a, b) = fact.dest_eq()?;
                if has_sub(&g.concl, b) && !has_sub(&g.concl, a) && !has_sub(b, a)
                    && crate::arith::dest_numeral(b).is_none() && inputs.iter().any(|h| has_sub(h, a)) {
                    Some(&**label)
                } else { None }
            }).take(8).collect();
            if !rules.is_empty() {
                let path = format!("simp_all [{}, sq_at_sub, sq_len_sub, arith_add_0l, diff_cancel, diff_cancel2]; {{ assumption | {{ intro; brief {{ auto }} }} }}", rules.join(", "));
                if let Ok(proof) = self.script(g, &g.concl, &path) {
                    return Ok(proof);
                }
            }
        }
        if !has_const(&g.concl, "DIFF") || !g.asms.iter().rev().any(|(_, h)| has_const(h, "sq_sub")) {
            return Err("slice_reads: no indexed subview".into());
        }
        let rule = r#"intro; have origin "!j. DIFF j 0 = j" { intro; apply arith_diff; arith }; simp_all [sq_at_sub, sq_len_sub, arith_add_0l, origin, diff_cancel, diff_cancel2]; brief { auto }"#;
        let proof = self.script(g, &g.concl, rule);
        if proof.is_ok() || dest_unary("!", &g.concl).is_none() {
            return proof;
        }
        self.script(g, &g.concl, "each h; intro; simp_all [sq_at_sub, sq_len_sub, arith_add_0l, diff_cancel, diff_cancel2]; close")
    }

    fn dr_which(&self, g: &Goal, goal: &Term, open: &str) -> Option<String> {
        let script = format!("{open}conjs >> {{ {} | assumption }}", self.each());
        let e = self.lscript(g, goal, &script).err()?;
        let line = e.lines().rev().find(|l| l.trim_start().starts_with("|- "))?;
        Some(line.trim_start().trim_start_matches("|- ").chars().take(700).collect())
    }

    fn seq_k(&self, g: &Goal, text: &str, k: Next) -> Res<Thm> {
        let toks = crate::syntax::lex(&format!("{text}\nqed"))?;
        let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
        self.chain(g, &cmds, k)
    }

    fn steps(&self, g: &Goal, steps: &[Step], what: &str, k: Next) -> Res<Thm> {
        let Some((s, rest)) = steps.split_first() else { return k(g) };
        let args: Vec<Arg> = s.args.iter().map(|a| Arg::Str(a.clone())).collect();
        lab(None, &s.lemma, || {
        self.apply_named(g, &on(&s.lemma), &args, &mut |sub| match tri_core(&sub.concl) {
            true if tri_parts(&sub.concl).is_some() => self.steps(sub, rest, what, k),
            true => self.seq_k(sub, "intro", &mut |s2| self.steps(s2, rest, what, k)),
            false if dry() => fake(&sub.concl),
            false => lab(None, &format!("{}:side", s.lemma), || self.lscript(sub, &sub.concl, &format!("{{ {} }}", s.side))).map_err(|e| format!("sep: {what}: a side condition of {} does not follow\n  condition: {}\n  {e}", s.lemma, show(&sub.concl))),
        })
        })
        .map_err(|e| if e.starts_with("sep:") { e } else { format!("sep: {what}: {} does not apply ({}): {e}", s.lemma, s.args.join(" | ")) })
    }

    pub(super) fn drive(&self, g: &Goal, args: &[Arg], k: Next) -> Res<Thm> {
        let mut names = vec![];
        let mut arrays = vec![];
        let mut lemmas = vec![];
        let mut rets: Vec<u128> = vec![];
        let mut joins = vec![];
        let mut leak = None;
        for a in args {
            match a {
                Arg::List(l) => names.extend(l.iter().cloned()),
                Arg::Id(n) => names.push(n.clone()),
                Arg::Str(t) => {
                    for part in t.strip_prefix("arr=").unwrap_or_default().split(',').filter(|p| !p.is_empty()) {
                        let v: Vec<i128> = part.split(':').filter_map(|x| x.parse().ok()).collect();
                        if let [id, off, len] = v[..] {
                            arrays.push((id as u128, off, len));
                        }
                    }
                    lemmas.extend(t.strip_prefix("lem=").unwrap_or_default().split(',').filter(|p| !p.is_empty()).map(String::from));
                    if let Some(p) = t.strip_prefix("leak=").filter(|p| !p.is_empty()) {
                        leak = Some(p.to_string());
                    }
                    if let Some(p) = t.strip_prefix("leakin=").filter(|p| !p.is_empty()) {
                        let text = std::fs::read_to_string(p).map_err(|e| format!("drive: {p}: {e}"))?;
                        let got: Vec<(u128, String)> = text.lines().filter_map(|l| l.strip_prefix("loop ")?.split_once('\t')).filter_map(|(n, b)| Some((n.trim().parse().ok()?, b.to_string()))).collect();
                        LEAKIN.with(|l| *l.borrow_mut() = got);
                    }
                    rets.extend(t.strip_prefix("ret=").unwrap_or_default().split(',').filter_map(|p| p.parse::<u128>().ok()));
                    for part in t.strip_prefix("join=").unwrap_or_default().split(',').filter(|p| !p.is_empty()) {
                        if let Some((j, b)) = part.split_once('@').and_then(|(j, b)| Some((j.parse::<u128>().ok()?, b.parse::<u128>().ok()?))) {
                            joins.push((j, b));
                        }
                    }
                }
            }
        }
        let Some((name, sp)) = names.split_first() else { return Err("drive: expected [pel_F, spec definitions]".into()) };
        WRO.with(|w| *w.borrow_mut() = format!("{name}_"));
        let sp: String = sp.iter().map(|s| format!("{s}, ")).collect();
        let mut sub = g.clone();
        let mut loops: Vec<(u128, Term, Term)> = vec![];
        let mut saved = None;
        let mut marks = vec![];
        for (n, t) in &g.asms {
            let Some((l, _)) = t.dest_eq() else { continue };
            if let Some((pc, tail)) = n.strip_prefix("dm").and_then(|d| d.split_once('_')) {
                let (idx, entries) = match tail.split_once('e') {
                    Some((idx, edges)) => {
                        let entries = edges.split_terminator('e').map(str::parse::<u128>).collect::<Result<Vec<_>, _>>().map_err(|_| "drive: invalid assertion edges")?;
                        (idx, Some(entries))
                    }
                    None => (tail, None),
                };
                if let (Ok(pc), Ok(index)) = (pc.parse(), idx.parse()) {
                    marks.push(Mark { pc, index, term: l.clone(), entries });
                }
            }
            if let Some(pc) = n.strip_prefix("li").and_then(|d| d.parse::<u128>().ok()) {
                let m = g.asms.iter().find(|(x, _)| *x == format!("lm{pc}")).and_then(|(_, y)| y.dest_eq().map(|e| e.0.clone())).ok_or("drive: a loop without a measure")?;
                loops.push((pc, l.clone(), m));
            }
            if n == "sv" {
                saved = Some(show(l));
            }
        }
        sub.asms.retain(|(n, _)| !(n == "sv" || ["li", "lm", "dm"].iter().any(|p| n.strip_prefix(p).is_some_and(|d| !d.is_empty() && d.trim_end_matches('e').chars().all(|c| c.is_ascii_digit() || c == '_')))));
        joins.retain(|j| !loops.iter().any(|l| l.0 == j.0));
        let watched = super::sep::tri_args(&g.concl).is_some_and(|x| x.0.is_some());
        if watched {
            joins.clear();
        }
        let mut code = pel_hol::term::FxMap::default();
        if !watched && crate::fragments::defer_implications()
            && crate::request::search().codemap
        {
            if let Some((f, _, _)) = tri_parts(&sub.concl) {
                code = extract_code(&mut sub, &f);
            }
            if !code.is_empty() {
                crate::stats::count("indexed instructions");
                crate::cert::used_hint();
            }
        }
        DRV.with(|d| d.borrow_mut().push(std::rc::Rc::new(Drv {
            guarded: super::sep::read_bound(&g.concl).is_some(),
            code, name: name.clone(), sp, loops, saved, arrays, marks, lemmas, joins, rets,
            owner: std::ptr::from_ref(self) as usize, back: Default::default(), rules: Default::default(),
        })));
        let before = NOJ.with(|x| std::mem::take(&mut *x.borrow_mut()));
        RETFAIL.with(|x| *x.borrow_mut() = None);
        CTRS.with(|c| c.borrow_mut().clear());
        PATH.with(|c| c.borrow_mut().clear());
        SEG.with(|c| c.borrow_mut().clear());
        let was = OBS.with(|o| std::mem::replace(&mut *o.borrow_mut(), (watched, leak)));
        let given = self.dr_given(&sub);
        let r = self.dr_cases(&sub, &given, &mut |leaf| self.dr_finish(leaf, k));
        OBS.with(|o| *o.borrow_mut() = was);
        NOJ.with(|x| *x.borrow_mut() = before);
        DRV.with(|d| d.borrow_mut().pop());
        r
    }

    fn dr_given(&self, g: &Goal) -> Vec<Term> {
        if crate::request::var("PEL_GIVEN").is_ok_and(|v| v == "0") {
            return vec![];
        }
        let ens = format!("{}_ensures", drv().name);
        let Some(app) = g.asms.iter().find_map(|(_, t)| find_app(t, &ens)) else { return vec![] };
        let Some(def) = self.thms.get(&format!("{ens}_def")) else { return vec![] };
        let mut th = def.clone();
        for a in strip_app(&app).1 {
            let own = open_quant("!", th.concl()).map(|x| x.0);
            let Ok(next) = spec(&a, &th).or_else(|e| own.ok_or(e).and_then(|v| spec(&v, &th))) else { return vec![] };
            th = next;
        }
        let Ok(body) = rhs(&th) else { return vec![] };
        let mut known = vec![];
        for (_, t) in &g.asms {
            t.free_vars(&mut known);
        }
        let mut parts = vec![];
        super::sep::conj_parts(&body, &mut parts);
        let mut out: Vec<Term> = vec![];
        for c in parts {
            let Some((a, _)) = dest_binary("==>", &c) else { continue };
            let mut fv = vec![];
            a.free_vars(&mut fv);
            if fv.iter().all(|v| known.contains(v)) && !out.contains(&a) && has_spec(&a) {
                out.push(a);
            }
        }
        out.truncate(2);
        out
    }

    fn dr_guard_cases(&self, g: &Goal, guard: &Term, k: Next) -> Res<Thm> {
        let mut branch = g.clone();
        let name = g.new_name();
        branch.asms.push((name.clone(), guard.clone()));
        let yes = k(&branch)?;
        branch.asms.pop();
        branch.asms.push((name, unary("~", guard)?));
        let no = k(&branch)?;
        disj_cases(&em(guard)?, &yes, &no)
    }

    fn dr_cases(&self, g: &Goal, given: &[Term], k: Next) -> Res<Thm> {
        let Some((a, rest)) = given.split_first() else { return self.dr_go(g, k) };
        if g.asms.iter().any(|(_, t)| t == a) {
            return self.dr_cases(g, rest, k);
        }
        let no = unary("~", a)?;
        self.cases(g, &em(a)?, &mut |sub| match sub.asms.iter().any(|(_, t)| *t == no) {
            true => self.dr_cases(sub, rest, k),
            false => {
                let parts = conjuncts(&Thm::assume(a)?)?;
                self.dr_add(sub, parts, &mut |s2| self.dr_add(s2, self.dr_opened(s2), &mut |s3| self.dr_cases(s3, rest, k)))
            }
        })
    }

    pub(super) fn dr_jump(&self, g: &Goal, pc: &Term, premise: &Term, k: Next) -> Res<Thm> {
        let d = drv();
        if d.marks.is_empty() {
            return k(g);
        }
        let body = dest_binary("==>", premise).map(|(_, t)| t);
        let (_, dest, _) = tri_parts(body.as_ref().unwrap_or(premise)).ok_or("drive: missing branch destination")?;
        let (_, to) = super::sep::split_pc(&dest);
        if !d.marks.iter().any(|m| m.pc == to && m.entries.is_some()) {
            return k(g);
        }
        let (_, from) = super::sep::split_pc(pc);
        let mut sub = g.clone();
        let prefix = format!("pe{to}_");
        sub.asms.retain(|(label, _)| !label.starts_with(&prefix));
        let mut facts = vec![];
        for mark in &d.marks {
            if mark.pc == to && mark.entries.as_ref().is_some_and(|edges| edges.contains(&from)) {
                let flag = Thm::refl(&crate::arith::mk_numeral(to * 1000 + mark.index as u128)?)?;
                sub.asms.push((format!("{prefix}{}", mark.index), flag.concl().clone()));
                facts.push(flag);
            }
        }
        let mut th = k(&sub)?;
        for flag in facts {
            th = prove_hyp(&flag, &th)?;
        }
        Ok(th)
    }

    pub(super) fn dr_head(&self, g: &Goal, defs: &[String], k: Next) -> Res<Option<Thm>> {
        let Some((_, pc, _)) = tri_parts(&g.concl) else { return Ok(None) };
        let (_, n) = super::sep::split_pc(&pc);
        let cut = format!("cut{n}");
        if DRY.with(|d| d.borrow().last().is_some_and(|d| n < d.lo || n > d.hi)) {
            if g.asms.iter().any(|(m, _)| *m == cut) {
                self.dr_note(g, defs, n)?;
            }
            return Ok(Some(fake(&g.concl)?));
        }
        if drv().rets.contains(&n) && !g.asms.iter().any(|(y, _)| *y == format!("pr{n}")) {
            let flag = Thm::refl(&crate::arith::mk_numeral(7_000_000 + n)?)?;
            let mut sub = g.clone();
            sub.asms.push((format!("pr{n}"), flag.concl().clone()));
            let th = self.sx(&sub, defs, true, k)?;
            return prove_hyp(&flag, &th).map(Some);
        }
        let skip = SKIP.with(|s| s.get()) == Some(n);
        if skip {
            SKIP.with(|s| s.set(None));
        }
        if !skip {
            let back = g.asms.iter().any(|(m, _)| *m == cut);
            if back || drv().loops.iter().any(|l| l.0 == n) {
                let mut resume = |s: &Goal| match back {
                    true => self.dr_back(s, defs, &cut, n, true),
                    false => self.dr_loop(s, defs, n, k),
                };
                if let Some(th) = self.dr_mark(g, defs, n, back, &mut resume)? {
                    return Ok(Some(th));
                }
                return resume(g).map(Some);
            }
        }
        let pending = drv().joins.iter().filter(|j| j.1 == n && !NOJ.with(|x| x.borrow().contains(&j.0)) && !g.asms.iter().any(|(m, _)| *m == format!("cut{}", j.0))).map(|j| j.0).max();
        if let Some(j) = pending {
            return self.dr_join(g, defs, j, skip, k).map(Some);
        }
        let d = drv();
        if d.marks.iter().any(|m| m.entries.is_some() && m.pc == n + 4) {
            let mut sub = g.clone();
            let mut flags = vec![];
            for mark in d.marks.iter().filter(|m| m.entries.is_some() && m.pc == n + 4) {
                let name = format!("pe{}_{}", mark.pc, mark.index);
                if g.asms.iter().any(|(y, _)| *y == name) {
                    continue;
                }
                let flag = Thm::refl(&crate::arith::mk_numeral(mark.pc * 1000 + mark.index as u128)?)?;
                sub.asms.push((name, flag.concl().clone()));
                flags.push(flag);
            }
            if !flags.is_empty() {
                if skip {
                    SKIP.with(|x| x.set(Some(n)));
                }
                let mut th = self.sx(&sub, defs, true, k)?;
                for flag in flags {
                    th = prove_hyp(&flag, &th)?;
                }
                return Ok(Some(th));
            }
        }
        if skip && !d.joins.iter().any(|j| j.0 == n) {
            return Ok(None);
        }
        self.dr_mark(g, defs, n, false, &mut |s| {
            SKIP.with(|x| x.set(Some(n)));
            self.sx(s, defs, true, k)
        })
    }

    fn dr_mark(&self, g: &Goal, defs: &[String], n: u128, back: bool, k: Next) -> Res<Option<Thm>> {
        lab(None, "mark", || self.dr_mark_in(g, defs, n, back, k))
    }

    fn dr_mark_in(&self, g: &Goal, defs: &[String], n: u128, back: bool, k: Next) -> Res<Option<Thm>> {
        let d = drv();
        let live = |m: &Mark| m.pc == n && match &m.entries {
            Some(_) => g.asms.iter().any(|(y, _)| *y == format!("pe{}_{}", m.pc, m.index)) && !g.asms.iter().any(|(y, _)| *y == format!("hf{n}x{}", m.index)),
            None => !back,
        };
        let assume = dry() && !back;
        if assume && !DRY.with(|x| x.borrow().last().is_some_and(|x| x.join)) || !d.marks.iter().any(live) {
            return Ok(None);
        }
        let (_, pc, mem) = tri_parts(&g.concl).ok_or("sep: not a state")?;
        let here = show(&pc);
        let ta = super::sep::tri_args(&g.concl).map(|x| x.1).ok_or("sep: not a state")?;
        let (_, cb) = strip_app(&ta[1]);
        let r = cb[1].clone();
        let (_, ma) = strip_app(&mem);
        let list: Vec<Pt> = pieces(&ma[0]).iter().skip(1).filter_map(Pt::of).collect();
        let none = Goal { asms: Default::default(), concl: g.concl.clone() };
        let fold = |t: &Term| -> Option<Thm> { self.simplifier(&none, &["sq_put_fold".to_string()], false, false).and_then(|s| s.conv(t)).ok().filter(|e| rhs(e).is_ok_and(|x| x != *t && !is_const(&x, "T"))) };
        let sp = d.sp.trim_end().trim_end_matches(',').trim().to_string();
        let staged = super::pruning();
        let mut seen = std::collections::BTreeSet::new();
        let mut early = String::new();
        let mut middle = String::new();
        let mut lemmas = String::new();
        let mut decisions = String::new();
        for l in &d.lemmas {
            let l = l.trim_end_matches('~');
            if staged && !seen.insert(l) {
                continue;
            }
            match l.strip_prefix('=') {
                Some(x) => {
                    let def = format!("{{ simp [spec_{x}_def] }} | {{ unfold [spec_{x}_def]; arith }} | ");
                    if staged {
                        early += &def;
                        middle += &def;
                    }
                    lemmas += &def;
                    decisions += &format!(" | {{ unfold [spec_{x}_def]; decide }}");
                }
                None => {
                    if staged {
                        early += &mark_lemma(l, &sp, MarkPhase::Basic);
                        middle += &mark_lemma(l, &sp, MarkPhase::Close);
                    }
                    lemmas += &mark_lemma(l, &sp, MarkPhase::Full);
                }
            }
        }
        let (initial, phase) = if staged { (&early, MarkPhase::Basic) } else { (&lemmas, MarkPhase::Close) };
        let each = format!("assumption | arith | hfrw | {{ hfrw; arith }} | {initial}{}", self.each_with(phase));
        let direct = format!("{{ conjs >> {{ {each} }} }} | {{ {each} }}");
        let last = format!("{lemmas}{}{decisions}", self.each());
        let deep = self.deep();
        let mut proof = format!("{direct} | {{ conjs >> {{ {deep} }} }}");
        if staged {
            middle += &self.each_with(MarkPhase::Close);
            proof += &format!(" | {{ conjs >> {{ {middle} }} }} | {{ {middle} }}");
        }
        proof += &format!(" | {{ conjs >> {{ {last} }} }} | {{ {last} }}");
        let named: Vec<String> = d.lemmas.iter().map(|l| l.trim_end_matches('~')).filter(|l| !l.starts_with('=')).map(|l| format!("lemma_{l}")).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
        if !named.is_empty() {
            let named = named.join(", ");
            proof += &format!(" | {{ intro; conjs >> {{ akin [{named}] | {{ intro; akin [{named}] }} }} }}");
        }
        let optional = staged && !assume && d.lemmas.iter().all(|l| l.ends_with('~'));
        let mut sub = g.clone();
        let mut made: Vec<Thm> = vec![];
        for Mark { index: j, term: lam, .. } in d.marks.iter().filter(|m| live(m)) {
            let lams = [lam];
            let maps = self.dr_maps(&sub, defs, &r, &list, &lams)?;
            let mut fact = self.dr_inst(&sub, lam, &r, &maps)?;
            let mut subs = vec![];
            reg_apps(&fact, &r, &mut subs);
            for t in subs {
                if let Ok(cv) = self.sx_simp(&sub, defs, &t) {
                    fact = replace_sub(&fact, &t, &rhs(&cv)?)?;
                }
            }
            let mut cellr = vec![];
            put_reads(&fact, &mut cellr);
            for t in cellr {
                if let Ok(cv) = self.sx_simp(&sub, defs, &t) {
                    fact = replace_sub(&fact, &t, &rhs(&cv)?)?;
                }
            }
            for (_, t) in &sub.asms {
                let Some((l, v)) = t.dest_eq() else { continue };
                let cell = match l.kind() {
                    Kind::App(f, i) => crate::arith::dest_numeral(i).is_some() && matches!(f.kind(), Kind::App(h, x) if is_const(h, "sq_at") && matches!(x.kind(), Kind::Var(n) if n.starts_with("tl"))),
                    _ => false,
                };
                if cell && !has_const(v, "sq_at") && !has_const(v, "sq_put") && small(v, &mut 12) && contains(&fact, l) {
                    fact = replace_sub(&fact, l, v)?;
                }
            }
            let (head, arms) = strip_app(&fact);
            if is_const(&head, "COND") && arms.len() == 3 && is_const(&arms[2], "T") {
                let guard = &arms[0];
                let no = unary("~", guard)?;
                fn known(g: &Goal, t: &Term) -> bool {
                    is_const(t, "T") || g.asms.iter().any(|(_, a)| a == t)
                        || dest_binary("/\\", t).is_some_and(|(l, r)| known(g, &l) && known(g, &r))
                }
                if known(&sub, guard) {
                    fact = arms[1].clone();
                } else if sub.asms.iter().any(|(_, cond)| cond == &no) {
                    let eq = eqf_intro(&Thm::assume(&no)?)?;
                    let first = ap_thm(&ap_thm(&ap_term(&head, &eq)?, &arms[1])?, &arms[2])?;
                    let reduce = self.thms.get("cond_false").ok_or("missing cond_false theorem")?;
                    let (variable, _) = open_quant("!", reduce.concl()).ok_or("bad cond_false theorem")?;
                    let mut types = vec![];
                    if !variable.ty().matches(arms[1].ty(), &mut types) {
                        return Err("bad conditional assertion type".into());
                    }
                    let rule = spec(&arms[2], &spec(&arms[1], &Thm::inst_type(&types, reduce)?)?)?;
                    let checked = eqt_elim(&Thm::trans(&first, &rule)?)?;
                    let name = format!("hf{n}x{j}");
                    sub.asms.push((name, checked.concl().clone()));
                    made.push(checked);
                    continue;
                } else {
                    return self.dr_guard_cases(g, guard, &mut |branch| {
                        if let Some(th) = self.dr_mark_in(branch, defs, n, back, k)? {
                            return Ok(th);
                        }
                        k(branch)
                    }).map(Some);
                }
            }
            if is_const(&fact, "T") || sub.asms.iter().any(|(_, x)| *x == fact) {
                continue;
            }
            let occurrence = d.marks.iter().filter(|m| m.pc == n && m.index < *j).count();
            let line = crate::labels::line_of(n, 'a', occurrence);
            let label = line.map(|l| format!("line {l}: this assert")).unwrap_or_else(|| format!("this assert at q + {n}"));
            let mut target = fact.clone();
            let mut depth = 0;
            while let Some((prefix, rest)) = dest_binary("/\\", &target) {
                if !prefix.dest_eq().is_some_and(|(x, y)| x == y) {
                    break;
                }
                target = rest;
                depth += 1;
            }
            let mut declared = String::new();
            if depth != 0 && !named.is_empty() {
                let choices = named.iter().map(|name| format!("{{ apply {name} }}")).collect::<Vec<_>>().join(" | ");
                declared = format!("{}{}{} | ", "{ split { simp [] } { ".repeat(depth), choices, " } }".repeat(depth));
                declared.push_str(&proof);
            }
            let proof = if declared.is_empty() { &proof } else { &declared };
            let th = match assume {
                true => fake(&fact)?,
                false => match self.oblige_as(&sub, &fact, &proof, &label) {
                    Ok(th) => th,
                    Err(e) if e.contains("[given: ") => return Err(e),
                    Err(e) => {
                        let which = self.dr_which(&sub, &fact, "").unwrap_or_else(|| show(&fact).chars().take(600).collect::<String>());
                        return Err(format!("sep: at {here}: this is asserted here and does not follow from what is known\n  condition: {which}\n  where: {label}\n  {e}"));
                    }
                },
            };
            let th = match fold(th.concl()) {
                Some(e) => Thm::eq_mp(&e, &th)?,
                None => th,
            };
            let th = match th.concl().dest_eq() {
                Some((l, r)) if expanded_projection(l, r) => sym(&th)?,
                _ => th,
            };
            let name = format!("hf{n}x{j}");
            if !sub.asms.iter().any(|(_, x)| x == th.concl()) {
                sub.asms.push((name.clone(), th.concl().clone()));
                made.push(th.clone());
            }
            let Some(last) = conjuncts(&th)?.pop() else { continue };
            let given: Vec<Term> = conjuncts(&th)?.iter().map(|c| c.concl().clone()).filter(|c| !c.dest_eq().is_some_and(|(a, b)| a == b)).collect();
            let asked = |pre: &Term| {
                let mut parts = Vec::new();
                let mut todo = vec![pre.clone()];
                while let Some(x) = todo.pop() {
                    match dest_binary("/\\", &x) {
                        Some((l, r)) => {
                            todo.push(r.clone());
                            todo.push(l.clone());
                        }
                        None => parts.push(x),
                    }
                }
                parts
            };
            let Some((pre, _)) = dest_binary("==>", last.concl()).filter(|(pre, _)| given.len() == 1 || given[..given.len() - 1] == asked(pre)[..]) else {
                let parts = conjuncts(&th)?;
                if parts.len() > 1 && parts[0].concl().dest_eq().is_some_and(|(a, b)| a == b) {
                    for (i, c) in parts.into_iter().enumerate() {
                        if c.concl().dest_eq().is_some_and(|(a, b)| a == b) || sub.asms.iter().any(|(_, x)| x == c.concl()) {
                            continue;
                        }
                        sub.asms.push((format!("{name}e{i}"), c.concl().clone()));
                        made.push(c);
                    }
                }
                continue;
            };
            let called = conjuncts(&th)?.first().is_some_and(|c| c.concl().dest_eq().is_some_and(|(a, b)| a == b));
            let known = || d.lemmas.iter().filter_map(|l| l.strip_suffix('~')).any(|l| self.script(&sub, last.concl(), &format!("{{ apply lemma_{l} }} | {{ intro; apply lemma_{l} >> {{ assumption | arith | {{ simp [] }} | {{ conjs >> {{ assumption | arith | hfrw | {{ simp [] }} }} }} }} }} | {{ intro1; apply lemma_{l} >> {{ assumption | arith | {{ simp [sq_len_put] }} | {{ conjs >> {{ assumption | arith | hfrw | {{ simp [sq_len_put] }} | close }} }} | close }} }}")).is_ok());
            let derived = optional && called && known();
            let tried = match (assume, called) {
                (true, true) => fake(&pre),
                _ if derived => self.lscript(&sub, &pre, &direct),
                (true, false) => Err(String::new()),
                _ => self.lscript(&sub, &pre, &proof),
            };
            let pt = match tried {
                Ok(pt) => pt,
                Err(e) if e.contains("[given: ") => return Err(e),
                Err(_) if assume => continue,
                Err(_) if called && (derived || known()) => {
                    if !sub.asms.iter().any(|(_, x)| x == last.concl()) {
                        sub.asms.push((format!("{name}i"), last.concl().clone()));
                        made.push(last);
                    }
                    continue;
                }
                Err(e) if called => {
                    if let Ok(path) = std::env::var("PEL_DR_DUMP") {
                        let _ = std::fs::write(path, format!("{}\n\n{}", sub.show(), show(&pre)));
                    }
                    let which = self.dr_which(&sub, &pre, "").unwrap_or_else(|| show(&pre).chars().take(600).collect::<String>());
                    return Err(format!("sep: at {here}: what the lemma called here requires does not follow from what is known\n  condition: {which}\n  {e}"));
                }
                Err(_) => continue,
            };
            for (i, c) in conjuncts(&mp(&last, &pt)?)?.into_iter().enumerate() {
                let c = match fold(c.concl()) {
                    Some(e) => Thm::eq_mp(&e, &c)?,
                    None => c,
                };
                if !sub.asms.iter().any(|(_, x)| x == c.concl()) {
                    sub.asms.push((format!("{name}e{i}"), c.concl().clone()));
                    made.push(c);
                }
            }
        }
        if made.is_empty() {
            return Ok(None);
        }
        let mut rest = k(&sub)?;
        for c in made.iter().rev() {
            rest = prove_hyp(c, &rest)?;
        }
        Ok(Some(rest))
    }

    fn dr_end(&self, g: &Goal, f: &Term, q: &Term, head: u128) -> u128 {
        let mut end = head;
        let d = drv();
        for (l, r) in d.code.iter().chain(g.asms.iter().filter_map(|(_, t)| t.dest_eq())) {
            let Kind::App(ff, at) = l.kind() else { continue };
            if ff != f {
                continue;
            }
            let (qq, k) = super::sep::split_pc(at);
            if qq != *q {
                continue;
            }
            let (h, a) = strip_app(r);
            let Kind::Const(name) = h.kind() else { continue };
            if !["Branch", "Bne", "Beq", "Blo", "Bhs", "Bhi", "Bls", "Cbz", "Cbnz"].contains(&name.as_ref()) {
                continue;
            }
            let Some(off) = a.last().and_then(crate::arith::dest_numeral) else { continue };
            if off >= 1 << 63 && k.checked_add(off).and_then(|v| v.checked_sub(1u128 << 64)) == Some(head) {
                end = end.max(k);
            }
        }
        end
    }

    fn dr_cell(&self, g: &Goal, defs: &[String], seq: &str, j: u128) -> Res<Term> {
        let t = self.parse(g, &format!("sq_at ({seq}) {j}"), None)?;
        let v = rhs(&self.sx_simp(g, defs, &t)?)?;
        let alias = g.asms.iter().find_map(|(_, t)| t.dest_eq().filter(|(l, _)| **l == v).map(|(_, r)| r.clone()));
        Ok(alias.unwrap_or(v))
    }

    fn dr_inst(&self, g: &Goal, lam: &Term, rg: &Term, maps: &(Vec<(u128, Term)>, Vec<(u128, Term)>)) -> Res<Term> {
        let (Some((lv, _)), ) = (open_quant("!", &self.parse(g, "!(l:num -> num). T", None)?), ) else { return Err("sep: map".into()) };
        let lty = lv.ty().clone();
        let Some((av, _)) = open_quant("!", &self.parse(g, "!(a:num -> num -> num). T", None)?) else { return Err("sep: map".into()) };
        let aty = av.ty().clone();
        let lv = Term::var("l%map", lty)?;
        let av = Term::var("a%map", aty)?;
        let t = Term::app(&Term::app(&Term::app(lam, rg)?, &lv)?, &av)?;
        let mut t = rhs(&beta_norm(&t)?)?;
        for (n, x) in &maps.0 {
            t = replace_sub(&t, &Term::app(&lv, &crate::arith::mk_numeral(*n)?)?, x)?;
        }
        for (n, x) in &maps.1 {
            t = replace_sub(&t, &Term::app(&av, &crate::arith::mk_numeral(*n)?)?, x)?;
        }
        let mut t = rhs(&beta_norm(&t)?)?;
        let mut found = vec![];
        wrapped(&t, &mut found);
        for (from, to) in found {
            t = replace_sub(&t, &from, &to)?;
        }
        Ok(t)
    }

    #[allow(clippy::type_complexity)]
    fn dr_maps(&self, g: &Goal, defs: &[String], r: &Term, list: &[Pt], lams: &[&Term]) -> Res<(Vec<(u128, Term)>, Vec<(u128, Term)>)> {
        let d = drv();
        let text: String = lams.iter().map(|l| show(l)).collect::<Vec<_>>().join(" ");
        let sp = lin(&show(&self.dr_val(g, defs, r, 31)?));
        let mut lt = vec![];
        for n in indices(&text, 'l') {
            if let Some(p) = list.iter().find(|p| p.base == format!("r {n}")) {
                lt.push((n, self.parse(g, &format!("sq_len {}", wrap(&p.seq)), None)?));
            }
        }
        let mut at = vec![];
        for n in indices(&text, 'a') {
            let inside = |target: &Lin| -> Option<String> {
                list.iter().find_map(|p| {
                    let off = target.add(&lin(&p.base), -1).as_num()?;
                    let unit = if p.wide() { 8 } else { 1 };
                    let len = lin(&p.len).as_num();
                    (off >= 0 && off % unit == 0 && len.is_none_or(|l| off / unit < l)).then(|| match off / unit {
                        0 => format!("sq_at {}", wrap(&p.seq)),
                        o => format!("(\\(i:num). sq_at {} ({o} + i))", wrap(&p.seq)),
                    })
                })
            };
            let got = match list.iter().find(|p| p.base == format!("r {n}")) {
                Some(p) => Some(format!("sq_at {}", wrap(&p.seq))),
                None => match d.arrays.iter().find(|a| a.0 == n) {
                    Some(a) => inside(&sp.add(&Lin::num(a.1), 1)),
                    None if n < 32 => inside(&lin(&show(&self.dr_val(g, defs, r, n)?))),
                    None => None,
                },
            };
            let got = got.ok_or_else(|| format!("sep: the memory of the variable {n} in a loop invariant or an assert cannot be found"))?;
            at.push((n, self.parse(g, &got, None)?));
        }
        Ok((lt, at))
    }

    fn dr_cut(&self, g: &Goal, defs: &[String], n: u128, m: &Mods, keep: bool) -> Res<Cut> {
        let d = drv();
        let (f, pc, mem) = tri_parts(&g.concl).ok_or("sep: not a state")?;
        let ta = super::sep::tri_args(&g.concl).map(|x| x.1).ok_or("sep: not a state")?;
        let (_, cb) = strip_app(&ta[1]);
        let r = cb[1].clone();
        let (_, ma) = strip_app(&mem);
        let all = pieces(&ma[0]);
        let stack = all.first().and_then(Pt::of).ok_or("sep: no stack piece")?;
        let list: Vec<Pt> = all.iter().skip(1).filter_map(Pt::of).collect();
        let rg = format!("rg{n}");
        let mut vars = vec![format!("({rg}:num -> num)"), format!("zl{n}"), format!("cl{n}")];
        let mut prems = vec![];
        if !keep {
            vars.push(format!("sk{n}"));
            prems.push(format!("sq_len sk{n} = {}", stack.len));
        }
        let fixed = vars.len();
        let skt = match keep {
            true => wrap(&stack.seq),
            false => format!("sk{n}"),
        };
        for x in 0..=31u128 {
            if x != 31 && m.regs.contains(&x) {
                continue;
            }
            prems.push(format!("{rg} {x} = {}", ifwrap(show(&self.dr_val(g, defs, &r, x)?))));
        }
        if let Some(sv) = &d.saved {
            prems.push(format!("abi_on ({sv}) {rg} r"));
        }
        if g.asms.iter().any(|(_, a)| a.dest_eq().is_some_and(|(l, z)| show(&l) == "r 32" && show(&z) == "0")) {
            prems.push(format!("{rg} 32 = 0"));
        }
        let mut out = vec![];
        let mut bytes = vec![];
        for (i, p) in list.iter().enumerate() {
            let cells = m.cells.get(&p.base);
            if !m.whole.contains(&p.base) && cells.is_none() {
                out.push(p.clone());
                continue;
            }
            let t = format!("tl{n}_{i}");
            vars.push(t.clone());
            prems.push(format!("sq_len {t} = {}", p.len));
            if let (Some(cs), Some(len)) = (cells, self.dr_cells(g, p)) {
                for j in (0..len).filter(|j| !cs.contains(j)) {
                    prems.push(format!("sq_at {t} {j} = {}", ifwrap(show(&self.dr_cell(g, defs, &p.seq, j)?))));
                }
            }
            if !p.wide() {
                bytes.push(Step { lemma: "cs_bytes".into(), args: vec![(i + 1).to_string(), p.base.clone(), p.len.clone(), t.clone()], side: "{ left; simp [pnth_def] } | { right; simp [pnth_def] }".into() });
            }
            out.push(Pt { seq: t, ..p.clone() });
        }
        let lp = d.loops.iter().find(|l| l.0 == n).cloned();
        let outer: Vec<(u128, Term)> = ENCL.with(|e| {
            e.borrow().iter().filter(|(lo, hi, _)| *lo < n && n <= *hi).map(|(lo, _, m)| (*lo, m.clone())).collect()
        });
        let mut lams: Vec<&Term> = vec![];
        if let Some((_, li, lm)) = &lp {
            lams.push(li);
            lams.push(lm);
        }
        lams.extend(outer.iter().map(|o| &o.1));
        let mut ctx = g.clone();
        for v in vars.iter().skip(fixed) {
            ctx.asms.push((String::new(), self.parse(g, &format!("sq_len {v} = sq_len {v}"), None)?));
        }
        let maps = self.dr_maps(&ctx, defs, &r, &out, &lams)?;
        let rgt = Term::var(&rg, r.ty().clone())?;
        if let Some((_, li, _)) = &lp {
            let inv = self.dr_inst(g, li, &rgt, &maps)?;
            let mut cj = vec![];
            super::sep::conj_parts(&inv, &mut cj);
            prems.extend(cj.iter().filter(|c| !is_const(c, "T") && !c.dest_eq().is_some_and(|(a, b)| a == b)).map(|c| format!("({})", show(c))));
        }
        for (p, ml) in &outer {
            if *p != n {
                prems.push(format!("({} <= mw{p})", wrap(&show(&self.dr_inst(g, ml, &rgt, &maps)?))));
            }
        }
        let mut ctr = None;
        let mes = match &lp {
            Some((_, _, lm)) => {
                let m = self.dr_inst(g, lm, &rgt, &maps)?;
                let mut atoms = vec![];
                cut_atoms(&m, n, &mut atoms);
                if std::env::var("PEL_SX_TRACE").is_ok() {
                    eprintln!("drive: loop {n}: measure {} atoms {:?}", show(&m), atoms.iter().map(show).collect::<Vec<_>>());
                }
                atoms.retain(|x| !prems.iter().any(|p| p.starts_with(&format!("{} = ", show(x)))));
                if atoms.len() == 1 {
                    ctr = atoms.pop();
                }
                show(&m)
            }
            None => String::new(),
        };
        if let (true, None, Some(c), Some((o, _))) = (lp.is_some(), leak_out(), &ctr, super::sep::tri_args(&g.concl).and_then(|x| x.0)) {
            let mut body = LEAKIN.with(|l| l.borrow().iter().find(|x| x.0 == n).map(|x| x.1.clone())).ok_or_else(|| format!("sep: no observation is recorded for the loop at q + {n}"))?;
            for (p, t) in counters() {
                if p != n {
                    body = replace_word(&body, &format!("cj{p}"), &format!("({})", show(&t)));
                }
            }
            prems.push(format!("(ob{n} = oiter ({body}) ({}) ({}))", show(c), show(&o)));
        }
        let mut cands = vec![];
        if lp.is_none() {
            for (p, ml) in outer.iter().rev().take(1) {
                let Some((_, li, _)) = d.loops.iter().find(|l| l.0 == *p) else { continue };
                let maps2 = match self.dr_maps(&ctx, defs, &r, &out, &[li, ml]) {
                    Ok(m) => m,
                    Err(e) => {
                        if std::env::var("PEL_SX_TRACE").is_ok() {
                            eprintln!("drive: cut {n}: no loop facts of {p}: {e}");
                        }
                        continue;
                    }
                };
                if let Err(e) = self.dr_inst(g, li, &rgt, &maps2) {
                    if std::env::var("PEL_SX_TRACE").is_ok() {
                        eprintln!("drive: cut {n}: no loop facts of {p}: {e}");
                    }
                }
                if let Ok(inv) = self.dr_inst(g, li, &rgt, &maps2) {
                    let mut cj = vec![];
                    super::sep::conj_parts(&inv, &mut cj);
                    cands.extend(cj.into_iter().filter(|c| !is_const(c, "T") && !c.dest_eq().is_some_and(|(a, b)| a == b)));
                }
                if let Ok(t) = self.dr_inst(g, ml, &rgt, &maps2).and_then(|m| self.parse(g, &format!("{} < mw{p}", wrap(&show(&m))), Some(&Type::bool()))) {
                    cands.push(t);
                }
            }
        }
        let lt = match list_text(&out).as_str() {
            "Pend" => "Pend".to_string(),
            t => format!("({t})"),
        };
        let head = match super::sep::tri_args(&g.concl).and_then(|x| x.0) {
            Some((_, oy)) => {
                vars.push(format!("(ob{n}:seq)"));
                format!("tro {} ob{n} {}", wrap(&show(&f)), wrap(&show(&oy)))
            }
            None if guarded() => {
                let bound = super::sep::read_bound(&g.concl).ok_or("missing read bound")?;
                format!("rtri {} {}", wrap(&show(&f)), wrap(&show(&bound)))
            }
            None => format!("tri {}", wrap(&show(&f))),
        };
        let goal = format!(
            "{head} (cst ({}) {rg} zl{n} cl{n} (stars (Pcons (Mu {} {} {skt}) {lt}) {} {})) {}",
            match super::sep::split_pc(&pc) {
                (q, _) if n > 0 => format!("{} + {n}", show(&q)),
                _ => show(&pc),
            },
            wrap(&stack.base),
            wrap(&stack.len),
            wrap(&show(&ma[1])),
            wrap(&show(&ma[2])),
            wrap(&show(&ta[2]))
        );
        Ok(Cut { ctr, all: vars.join(" "), prems, mes: wrap(&mes), goal, list: out, bytes, cands })
    }

    fn dr_body(&self, g: &Goal, n: u128, cut: &Cut, m: &Mods, k: Next) -> Res<Thm> {
        let prems = cut.prems.join(" ==> ");
        let mut sub = g.clone();
        sub.asms.push((format!("cut{n}"), self.parse(g, &format!("!{}. {prems} ==> {} < mw{n} ==> {}", cut.all, cut.mes, cut.goal), Some(&Type::bool()))?));
        sub.concl = self.parse(g, &format!("!{}. {prems} ==> {} = mw{n} ==> {}", cut.all, cut.mes, cut.goal), Some(&Type::bool()))?;
        CUTS.with(|c| c.borrow_mut().push((n, cut.list.clone(), m.clone())));
        let r = self.seq_k(&sub, "intro", &mut |s| {
            SKIP.with(|x| x.set(Some(n)));
            self.dr_go(s, k)
        });
        SKIP.with(|x| x.set(None));
        CUTS.with(|c| c.borrow_mut().pop());
        r
    }

    fn dr_changes(&self, g: &Goal, defs: &[String], n: u128, hi: u128, here: &str) -> Res<Mods> {
        let mut m = Mods::default();
        let mut rounds = 0;
        loop {
            let cut = self.dr_cut(g, defs, n, &m, false)?;
            DRY.with(|d| d.borrow_mut().push(Dry { pc: n, lo: n, hi, found: Mods::default(), join: false, arrs: vec![] }));
            let r = self.dr_body(g, n, &cut, &m, &mut |x| fake(&x.concl));
            let found = DRY.with(|d| d.borrow_mut().pop()).map(|d| d.found).unwrap_or_default();
            r.map_err(|e| if e.starts_with("sep:") { e } else { format!("sep: at the loop at {here}: {e}") })?;
            if !m.merge(&found) {
                return Ok(m);
            }
            rounds += 1;
            if rounds > 8 {
                return Err(format!("sep: what the loop at {here} changes does not settle"));
            }
        }
    }

    fn dr_loop(&self, g: &Goal, defs: &[String], n: u128, k: Next) -> Res<Thm> {
        lab(Some("loop"), "-", || self.dr_loop_in(g, defs, n, k))
    }

    fn dr_loop_in(&self, g: &Goal, defs: &[String], n: u128, k: Next) -> Res<Thm> {
        let (f, pc, _) = tri_parts(&g.concl).ok_or("sep: not a state")?;
        let (q, _) = super::sep::split_pc(&pc);
        let hi = self.dr_end(g, &f, &q, n);
        let here = show(&pc);
        let key = if !dry() && !obs() && crate::fragments::defer_implications()
            && crate::request::var("PEL_EDIT_LOOPS").as_deref() == Ok("1")
        {
            let d = drv();
            d.loops.iter().enumerate().find_map(|(i, (pc, inv, measure))| {
                (*pc == n).then(|| crate::fragments::loop_key(&d.name, i, inv, measure))
            })
        } else {
            None
        };
        let m = match key.and_then(crate::fragments::modified) {
            Some(m) => m,
            None => lab(None, "changes", || self.dr_changes(g, defs, n, hi, &here))?,
        };
        let cut = lab(None, "cut", || self.dr_cut(g, defs, n, &m, false))?;
        if dry() {
            self.dr_body(g, n, &cut, &m, &mut |x| fake(&x.concl))?;
            return fake(&g.concl);
        }
        if std::env::var("PEL_SX_TRACE").is_ok() {
            eprintln!("drive: loop at {here}: registers {:?}, pieces {:?}, cells {:?}", m.regs, m.whole, m.cells);
        }
        if obs() {
            let c = cut.ctr.clone().ok_or_else(|| format!("sep: the loop at {here} has no single counter in its measure, so what it lets be observed cannot be stated"))?;
            CTRS.with(|x| {
                let mut x = x.borrow_mut();
                x.retain(|e| e.0 != n);
                x.push((n, c));
            });
        }
        let prems = cut.prems.join(" ==> ");
        let (all, mes, goal) = (&cut.all, &cut.mes, &cut.goal);
        let body = format!("{prems} ==> {mes} = mw{n} ==> {goal}");
        let lp = self.parse(g, &format!("!mw{n} {all}. {body}"), Some(&Type::bool()))?;
        let words: String = m.regs.iter().map(|x| format!("have \"rg{n} {x} < WORD\" {{ apply lw{n} }}\n")).collect();
        let script = format!(
            "apply wf_induct \"\\mw{n}. !{all}. {body}\"\nintro_as \"mw{n}\"; take \"ih{n}\"\n\
             have cut{n} \"!{all}. {prems} ==> {mes} < mw{n} ==> {goal}\" {{ intro; apply ih{n} \"{mes}\" >> {{ assumption | arith | simp }} }}\n\
             intro\napply {}; take \"lw{n}\"\n{words}", on("cs_words")
        );
        let lm = drv().loops.iter().find(|l| l.0 == n).map(|l| l.2.clone()).ok_or("sep: not a loop head")?;
        ENCL.with(|e| e.borrow_mut().push((n, hi, lm)));
        CUTS.with(|c| c.borrow_mut().push((n, cut.list.clone(), m.clone())));
        let th = lab(None, "induct", || self.seq_k(&g.to(&lp), &script, &mut |s| {
            lab(None, "bytes", || self.steps(s, &cut.bytes, &format!("at the loop at {here}"), &mut |s2| {
                lab(None, "opened", || self.dr_add(s2, self.dr_opened(s2), &mut |s3| {
                    SKIP.with(|x| x.set(Some(n)));
                    seg_push();
                    let r = lab(None, "go", || self.dr_go(s3, k));
                    seg_pop();
                    r
                }))
            }))
        }));
        SKIP.with(|x| x.set(None));
        CUTS.with(|c| c.borrow_mut().pop());
        ENCL.with(|e| e.borrow_mut().pop());
        let th = th.map_err(|e| if e.starts_with("sep:") { e } else { format!("sep: at the loop at {here}: {e}") })?;
        let enter = format!("have cutl{n} \"!{all}. {prems} ==> {goal}\" {{ intro; apply lp{n} \"{mes}\" >> {{ assumption | arith | simp }} }}");
        let result = self.add(g, Some(&format!("lp{n}")), &th, &mut |g2| lab(None, "enter", || self.seq_k(g2, &enter, &mut |g3| self.dr_back(g3, defs, &format!("cutl{n}"), n, false))))?;
        if let Some(key) = key {
            crate::fragments::remember_modified(key, &m);
        }
        Ok(result)
    }

    fn dr_cells(&self, g: &Goal, p: &Pt) -> Option<u128> {
        self.dr_len(g, p).filter(|l| p.wide() && *l <= 64)
    }

    fn dr_len(&self, g: &Goal, p: &Pt) -> Option<u128> {
        if let Ok(n) = p.len.parse::<u128>() {
            return Some(n);
        }
        let eqs: Vec<(String, &Term)> = g.asms.iter().filter_map(|(_, t)| t.dest_eq()).map(|(l, r)| (show(l), r)).collect();
        let num = |text: &str| eqs.iter().find_map(|(l, r)| (l == text).then(|| crate::arith::dest_numeral(r)).flatten());
        if let Some(n) = num(&p.len) {
            return Some(n);
        }
        eqs.iter().filter(|(l, r)| l.starts_with("sq_len ") && show(r) == p.len).find_map(|(l, _)| num(l))
    }

    fn dr_arr(&self, g: &Goal, defs: &[String]) -> Res<Arr> {
        let (_, _, mem) = tri_parts(&g.concl).ok_or("sep: not a state")?;
        let ta = super::sep::tri_args(&g.concl).map(|x| x.1).ok_or("sep: not a state")?;
        let (_, cb) = strip_app(&ta[1]);
        let r = cb[1].clone();
        let mut regs = vec![];
        for x in 0..=30u128 {
            regs.push(self.dr_val(g, defs, &r, x)?);
        }
        let (_, ma) = strip_app(&mem);
        let all = pieces(&ma[0]);
        let stack = all.first().and_then(Pt::of).ok_or("sep: no stack piece")?.seq;
        let list: Vec<Pt> = all.iter().skip(1).filter_map(Pt::of).collect();
        let mut cells = vec![];
        for p in &list {
            let len = self.dr_cells(g, p);
            cells.push(match len {
                Some(len) => {
                    let got = (0..len).map(|j| self.dr_cell(g, defs, &p.seq, j)).collect::<Res<Vec<Term>>>();
                    if let (Err(e), true) = (&got, std::env::var("PEL_SX_TRACE").is_ok()) {
                        eprintln!("drive: cells of {}: {e}", p.text());
                    }
                    got.ok()
                }
                None => None,
            });
        }
        let seqs: Vec<Term> = all.iter().skip(1).filter(|t| Pt::of(t).is_some()).filter_map(|t| strip_app(t).1.get(2).cloned()).collect();
        if seqs.len() != list.len() {
            return Err("sep: a piece without a sequence".into());
        }
        let asms = g.asms.iter().map(|(_, t)| t.clone()).filter(|t| small(t, &mut 400) && !t.dest_eq().is_some_and(|(l, _)| matches!(l.kind(), Kind::App(ff, _) if *ff == ta[0]))).collect();
        Ok(Arr { regs, stack, list, cells, seqs, asms, goal: g.clone() })
    }

    fn dr_note(&self, g: &Goal, defs: &[String], n: u128) -> Res<()> {
        let kinds: Vec<(u128, bool)> = DRY.with(|d| d.borrow().iter().map(|d| (d.pc, d.join)).collect());
        for (i, (pc, join)) in kinds.iter().enumerate().rev() {
            if *pc == n {
                match join {
                    true => {
                        let a = self.dr_arr(g, defs)?;
                        DRY.with(|d| d.borrow_mut()[i].arrs.push(a));
                    }
                    false => {
                        let found = self.dr_found(g, defs, n)?;
                        DRY.with(|d| d.borrow_mut()[i].found.merge(&found));
                    }
                }
                return Ok(());
            }
            if !join {
                return Ok(());
            }
        }
        Ok(())
    }

    fn dr_closes(&self, g: &Goal, n: u128) -> bool {
        let Some((f, pc, _)) = tri_parts(&g.concl) else { return false };
        let (q, _) = super::sep::split_pc(&pc);
        let mut at = n;
        let heads: Vec<u128> = drv().loops.iter().map(|l| l.0).collect();
        for _ in 0..64 {
            if heads.contains(&at) {
                return true;
            }
            let here = match at {
                0 => Ok(q.clone()),
                at => crate::arith::mk_numeral(at).and_then(|k| num_op("+", &q, &k)),
            };
            let Some(ins) = here.and_then(|pc| Term::app(&f, &pc)).ok().and_then(|t| self.instruction_at(g, &t)) else { return false };
            let (head, args) = strip_app(&ins);
            let Kind::Const(op) = head.kind() else { return false };
            let inner = args.first().map(|x| strip_app(x).0).filter(|_| op.as_ref() == "Ext");
            if inner.is_some_and(|h| ["Bcond", "Bl", "Breg", "Cbr", "Tbr"].iter().any(|c| is_const(&h, c))) {
                return false;
            }
            at = match straight(op, args.last().and_then(crate::arith::dest_numeral)) {
                Some(0) => return true,
                Some(step) => (at + step) % (1 << 64),
                None => return false,
            };
        }
        false
    }

    fn dr_join(&self, g: &Goal, defs: &[String], n: u128, skip: bool, k: Next) -> Res<Thm> {
        lab(Some("join"), "-", || self.dr_join_in(g, defs, n, skip, k))
    }

    fn dr_join_in(&self, g: &Goal, defs: &[String], n: u128, skip: bool, k: Next) -> Res<Thm> {
        let (_, pc, _) = tri_parts(&g.concl).ok_or("sep: not a state")?;
        let (_, b) = super::sep::split_pc(&pc);
        let base = lab(None, "arr", || self.dr_arr(g, defs))?;
        let mut sub = g.clone();
        sub.asms.push((format!("cut{n}"), self.parse(g, "T", Some(&Type::bool()))?));
        DRY.with(|d| d.borrow_mut().push(Dry { pc: n, lo: b, hi: n, found: Mods::default(), join: true, arrs: vec![] }));
        if skip {
            SKIP.with(|x| x.set(Some(b)));
        }
        let r = lab(None, "dry", || self.dr_go(&sub, &mut |x| fake(&x.concl)));
        let arrs = DRY.with(|d| d.borrow_mut().pop()).map(|d| d.arrs).unwrap_or_default();
        r?;
        let fits = |a: &Arr| a.list.len() == base.list.len() && base.list.iter().all(|p| a.list.iter().any(|c| c.kind == p.kind && same(&c.base, &p.base) && same(&c.len, &p.len)));
        if arrs.len() < 2 || !arrs.iter().all(fits) {
            NOJ.with(|x| x.borrow_mut().push(n));
            if skip {
                SKIP.with(|x| x.set(Some(b)));
            }
            return self.dr_go(g, k);
        }
        let mut m = Mods::default();
        for x in 0..=30usize {
            if arrs.iter().any(|a| a.regs[x] != base.regs[x]) {
                m.regs.insert(x as u128);
            }
        }
        let at = |a: &Arr, p: &Pt| a.list.iter().position(|c| c.kind == p.kind && same(&c.base, &p.base) && same(&c.len, &p.len));
        for (i, p) in base.list.iter().enumerate() {
            let mut whole = false;
            let mut cs = std::collections::BTreeSet::new();
            for a in &arrs {
                let Some(ci) = at(a, p) else { continue };
                if a.list[ci].seq == p.seq {
                    continue;
                }
                match (&base.cells[i], &a.cells[ci]) {
                    (Some(x), Some(y)) if x.len() == y.len() => cs.extend((0..x.len()).filter(|j| x[*j] != y[*j]).map(|j| j as u128)),
                    _ => whole = true,
                }
            }
            match whole {
                true => {
                    m.whole.insert(p.base.clone());
                }
                false if !cs.is_empty() => {
                    m.cells.insert(p.base.clone(), cs);
                }
                _ => {}
            }
        }
        let keep = arrs.iter().all(|a| a.stack == base.stack);
        let mut cut = lab(None, "cut", || self.dr_cut(g, defs, n, &m, keep))?;
        let mut known = vec![];
        g.concl.free_vars(&mut known);
        for (_, t) in &g.asms {
            t.free_vars(&mut known);
        }
        let portable = |t: &Term| {
            let mut fv = vec![];
            t.free_vars(&mut fv);
            fv.iter().all(|v| known.contains(v))
        };
        let changed = base.list.iter().filter(|p| m.whole.contains(&p.base));
        let closing = self.dr_closes(g, n);
        if !closing && changed.into_iter().any(|p| arrs.iter().any(|a| at(a, p).is_some_and(|i| !portable(&a.seqs[i])))) {
            if std::env::var("PEL_SX_TRACE").is_ok() {
                eprintln!("drive: join {n} at {b}: a changed piece has a value from one path only");
            }
            NOJ.with(|x| x.borrow_mut().push(n));
            if skip {
                SKIP.with(|x| x.set(Some(b)));
            }
            return self.dr_go(g, k);
        }
        let mut alts: Vec<String> = vec![];
        let mut open = false;
        for a in &arrs {
            let mut eqs = vec![];
            for x in m.regs.iter().filter(|x| !matches!(**x, 10..=15 | 20..=23 | 29 | 30)) {
                let v = &a.regs[*x as usize];
                if portable(v) {
                    eqs.push(format!("rg{n} {x} = {}", wrap(&show(v))));
                }
            }
            for (i, p) in base.list.iter().enumerate() {
                let Some(ci) = at(a, p) else { continue };
                if m.whole.contains(&p.base) {
                    let v = &a.seqs[ci];
                    if portable(v) && small(v, &mut 80) {
                        eqs.push(format!("tl{n}_{i} = {}", wrap(&show(v))));
                    }
                }
                let Some(cs) = m.cells.get(&p.base) else { continue };
                let Some(vals) = &a.cells[ci] else { continue };
                for j in cs {
                    if let Some(v) = vals.get(*j as usize).filter(|v| portable(v)) {
                        eqs.push(format!("sq_at tl{n}_{i} {j} = {}", wrap(&show(v))));
                    }
                }
            }
            let mut said = 0;
            let valued = !eqs.is_empty();
            for h in a.asms.iter().filter(|h| valued && !base.asms.contains(h)) {
                let chain = ["UPDATE", "kregs", "clob"].iter().any(|c| has_const(h, c));
                if said < 4 && !chain && portable(h) && small(h, &mut 60) && open_quant("!", h).is_none() && open_quant("?", h).is_none() && !is_const(h, "T") {
                    said += 1;
                    eqs.push(wrap(&show(h)));
                }
            }
            match eqs.is_empty() {
                true => open = true,
                false => {
                    let t = eqs.join(" /\\ ");
                    if !alts.contains(&t) {
                        alts.push(t);
                    }
                }
            }
        }
        if !open && !alts.is_empty() && alts.len() <= 6 {
            cut.prems.push(format!("({})", alts.iter().map(|a| format!("({a})")).collect::<Vec<_>>().join(" \\/ ")));
        }
        let rgv = Term::var(&format!("rg{n}"), cb_ty(&g.concl)?)?;
        let mut locs: Vec<Term> = vec![];
        let mut srcs: Vec<&Arr> = arrs.iter().collect();
        srcs.push(&base);
        let mut vals: Vec<Vec<Term>> = vec![vec![]; srcs.len()];
        for x in m.regs.iter().filter(|x| **x < 10 || (19..29).contains(*x)) {
            locs.push(Term::app(&rgv, &crate::arith::mk_numeral(*x)?)?);
            for (i, a) in srcs.iter().enumerate() {
                vals[i].push(a.regs[*x as usize].clone());
            }
        }
        for (i, p) in base.list.iter().enumerate() {
            let tl = Term::var(&format!("tl{n}_{i}"), base.seqs[i].ty().clone())?;
            if let Some(cs) = m.cells.get(&p.base) {
                for j in cs {
                    let Ok(lt) = self.parse(g, &format!("sq_at ({}) {j}", p.seq), None) else { continue };
                    let lt = replace_sub(&lt, &base.seqs[i], &tl)?;
                    let got: Vec<Option<Term>> = srcs.iter().map(|a| at(a, p).and_then(|ci| a.cells[ci].as_ref()).and_then(|v| v.get(*j as usize).cloned())).collect();
                    if got.iter().all(|v| v.is_some()) {
                        locs.push(lt);
                        for (k, v) in got.into_iter().enumerate() {
                            vals[k].push(v.unwrap_or_else(|| base.seqs[i].clone()));
                        }
                    }
                }
            }
            if m.whole.contains(&p.base) {
                let got: Vec<Option<Term>> = srcs.iter().map(|a| at(a, p).map(|ci| a.seqs[ci].clone())).collect();
                if got.iter().all(|v| v.is_some()) {
                    locs.push(tl);
                    for (k, v) in got.into_iter().enumerate() {
                        vals[k].push(v.unwrap_or_else(|| base.seqs[i].clone()));
                    }
                }
            }
        }
        let mut cands: Vec<Term> = vec![];
        for (i, a) in srcs.iter().enumerate() {
            let mut order: Vec<(Term, usize)> = vec![];
            for k in 0..locs.len() {
                let v = &vals[i][k];
                let mut class = vec![v.clone()];
                for h in a.asms.iter().filter(|_| crate::arith::dest_numeral(v).is_none()) {
                    let Some((l, r)) = h.dest_eq() else { continue };
                    if l == v {
                        class.push(r.clone());
                    }
                    if r == v {
                        class.push(l.clone());
                    }
                }
                for c in class {
                    if crate::arith::dest_numeral(&c).is_none() && !matches!(c.kind(), Kind::Var(..)) && !order.iter().any(|o| o.0 == c) {
                        order.push((c, k));
                    }
                }
            }
            order.sort_by_key(|o| std::cmp::Reverse(show(&o.0).len()));
            let mut mine = vec![];
            for h in &a.asms {
                let mut t = h.clone();
                for (v, k) in &order {
                    t = replace_sub(&t, v, &locs[*k])?;
                }
                if t == *h || mine.contains(&t) {
                    continue;
                }
                let mut fv = vec![];
                t.free_vars(&mut fv);
                if fv.iter().all(|v| known.contains(v) || *v == rgv || show(v).starts_with(&format!("tl{n}_"))) {
                    mine.push(t);
                }
            }
            if std::env::var("PEL_SX_TRACE").is_ok() {
                eprintln!("drive: join {n} path {i}: forms {:?}", order.iter().map(|o| format!("{} -> {}", show(&o.0), show(&locs[o.1]))).collect::<Vec<_>>());
            }
            for t in mine {
                if !cands.contains(&t) && cands.len() < 80 {
                    cands.push(t);
                }
            }
        }
        for l in &locs {
            let (tl, cell) = match l.kind() {
                Kind::Var(..) => (l.clone(), None),
                Kind::App(f, j) => match f.kind() {
                    Kind::App(_, v) if matches!(v.kind(), Kind::Var(..)) && show(v).starts_with(&format!("tl{n}_")) => (v.clone(), Some(j.clone())),
                    _ => continue,
                },
                _ => continue,
            };
            let mut olds: Vec<Term> = vec![];
            for h in &base.asms {
                let mut fv = vec![];
                h.free_vars(&mut fv);
                for v in fv {
                    if v.ty() == tl.ty() && v != tl && !olds.contains(&v) {
                        olds.push(v);
                    }
                }
            }
            for x in &olds {
                let (from, to) = match &cell {
                    None => (x.clone(), tl.clone()),
                    Some(_) => (replace_sub(l, &tl, x)?, l.clone()),
                };
                for h in &base.asms {
                    let t = replace_sub(h, &from, &to)?;
                    let mut fv = vec![];
                    t.free_vars(&mut fv);
                    if t != *h && (cell.is_some() || !fv.contains(x)) && !cands.contains(&t) && cands.len() < 120 && fv.iter().all(|v| known.contains(v) || *v == rgv || show(v).starts_with(&format!("tl{n}_"))) {
                        cands.push(t);
                    }
                }
            }
        }
        let nums: Vec<usize> = (0..locs.len()).filter(|k| !matches!(locs[*k].kind(), Kind::Var(..))).collect();
        let mut rels: Vec<Term> = vec![];
        for &x in &nums {
            let values: Vec<_> = vals.iter().take(arrs.len()).map(|v| &v[x]).collect();
            if values.windows(2).all(|p| p[0] == p[1]) || values.iter().any(|v| !small(v, &mut 60)) {
                continue;
            }
            let forms: Vec<_> = values.iter().map(|v| lin(&show(v))).collect();
            for (value, upper) in values.into_iter().zip(&forms) {
                if crate::arith::dest_numeral(value).is_none() && portable(value)
                    && forms.iter().all(|f| upper.dominates(f))
                {
                    rels.push(binary("<=", &locs[x], value)?);
                    break;
                }
            }
        }
        for x in &nums {
            for y in nums.iter().filter(|y| *y > x) {
                for i in 0..arrs.len() {
                    let d = lin(&show(&vals[i][*x])).add(&lin(&show(&vals[i][*y])), -1);
                    let pos = Lin { atoms: d.atoms.iter().filter(|a| a.1 > 0).cloned().collect(), c: d.c.max(0) };
                    let neg = Lin { atoms: d.atoms.iter().filter(|a| a.1 < 0).map(|a| (a.0.clone(), -a.1)).collect(), c: (-d.c).max(0) };
                    let side = |v: &str, l: &Lin| match l.atoms.is_empty() && l.c == 0 {
                        true => format!("({v}:num)"),
                        false => format!("({v}:num) + {}", l.text()),
                    };
                    let Ok(t) = self.parse(g, &format!("{} = {}", side("jxq", &neg), side("jyq", &pos)), Some(&Type::bool())) else { continue };
                    let jx = Term::var("jxq", crate::arith::mk_numeral(0)?.ty().clone())?;
                    let jy = Term::var("jyq", crate::arith::mk_numeral(0)?.ty().clone())?;
                    let t = replace_sub(&replace_sub(&t, &jx, &locs[*x])?, &jy, &locs[*y])?;
                    let mut fv = vec![];
                    t.free_vars(&mut fv);
                    if !rels.contains(&t) && rels.len() < 60 && fv.iter().all(|v| known.contains(v) || *v == rgv || show(v).starts_with(&format!("tl{n}_"))) {
                        rels.push(t);
                    }
                }
            }
        }
        for x in &nums {
            let mut ns: Vec<u128> = (0..arrs.len()).filter_map(|i| crate::arith::dest_numeral(&vals[i][*x])).collect();
            ns.sort();
            ns.dedup();
            for c in ns {
                for text in [format!("(jxq:num) <= {c}"), format!("{c} <= (jxq:num)")] {
                    if c == 0 && text.starts_with('0') {
                        continue;
                    }
                    let Ok(t) = self.parse(g, &text, Some(&Type::bool())) else { continue };
                    let jx = Term::var("jxq", crate::arith::mk_numeral(0)?.ty().clone())?;
                    rels.push(replace_sub(&t, &jx, &locs[*x])?);
                }
            }
        }
        for x in &nums {
            let mut top: Option<u128> = Some(0);
            for (i, a) in arrs.iter().enumerate() {
                let l = lin(&show(&vals[i][*x]));
                let mut sum = u128::try_from(l.c).ok();
                for (atom, k) in &l.atoms {
                    let ub = a.asms.iter().find_map(|h| {
                        let (le, lt) = (dest_binary("<=", h), dest_binary("<", h));
                        let (lhs, rhs, strict) = match (le, lt) {
                            (Some((p, q)), _) => (p, q, 0),
                            (_, Some((p, q))) => (p, q, 1),
                            _ => return None,
                        };
                        let n = crate::arith::dest_numeral(&rhs)?;
                        (show(&lhs) == *atom && n < 1 << 32 && n >= strict).then(|| n - strict)
                    });
                    sum = match (sum, ub, u128::try_from(*k).ok()) {
                        (Some(s0), Some(u), Some(k)) => Some(s0 + u * k),
                        _ => None,
                    };
                }
                top = match (top, sum) {
                    (Some(t), Some(s0)) => Some(t.max(s0)),
                    _ => None,
                };
            }
            if let Some(t) = top {
                if let Ok(c) = self.parse(g, &format!("(jxq:num) <= {t}"), Some(&Type::bool())) {
                    let jx = Term::var("jxq", crate::arith::mk_numeral(0)?.ty().clone())?;
                    rels.push(replace_sub(&c, &jx, &locs[*x])?);
                }
            }
        }
        cands.extend(rels);
        let deep = cut.cands.len();
        let mut first = cut.cands.clone();
        first.extend(cands);
        let cands = first;
        if std::env::var("PEL_SX_TRACE").is_ok() {
            eprintln!("drive: join {n}: {deep} loop facts, {} candidates", cands.len());
        }
        let mut kept = 0;
        let current = drv();
        let back = &current.back;
        for (ci, c) in cands.iter().enumerate() {
            let mut all = true;
            for (i, a) in arrs.iter().enumerate() {
                let mut t = c.clone();
                if ci < deep {
                    for x in 0..=30u128 {
                        t = replace_sub(&t, &Term::app(&rgv, &crate::arith::mk_numeral(x)?)?, &a.regs[x as usize])?;
                    }
                }
                for (k, l) in locs.iter().enumerate().filter(|(_, l)| !matches!(l.kind(), Kind::Var(..))) {
                    t = replace_sub(&t, l, &vals[i][k])?;
                }
                for (pi, p) in base.list.iter().enumerate() {
                    let name = format!("tl{n}_{pi}");
                    if !show(&t).contains(&name) {
                        continue;
                    }
                    let Some(cells) = at(a, p).and_then(|ci| a.cells[ci].as_ref()) else { continue };
                    for (j, v) in cells.iter().enumerate() {
                        let Ok(lt) = self.parse(g, &format!("sq_at ({}) {j}", p.seq), None) else { continue };
                        let lt = replace_sub(&lt, &base.seqs[pi], &Term::var(&name, base.seqs[pi].ty().clone())?)?;
                        t = replace_sub(&t, &lt, v)?;
                    }
                }
                for (k, l) in locs.iter().enumerate().filter(|(_, l)| matches!(l.kind(), Kind::Var(..))) {
                    t = replace_sub(&t, l, &vals[i][k])?;
                }
                let plain = small(c, &mut 80) && open_quant("!", c).is_none();
                let q = "assumption | arith | { simp []; { assumption | arith } }";
                let script = match ci < deep {
                    true => {
                        let scripts = back.get_or_init(|| self.back_alts());
                        scripts.join.get_or_init(|| format!("{{ {q} | {} }}", scripts.alts))
                    }
                    false => &format!("{{ {q} }}"),
                };
                if !(a.asms.contains(&t) || (plain || ci < deep) && lab(None, if ci < deep { "cands_inv" } else { "cands" }, || self.lscript(&a.goal, &t, script)).is_ok()) {
                    if ci < deep && !dry() {
                        let ret = a.goal.asms.iter().find_map(|(m, _)| m.strip_prefix("pr").and_then(|d| d.parse::<u128>().ok()));
                        let ens = format!("{}_ensures", drv().name);
                        if let (Some(pc), Some(et)) = (ret, find_app(&t, &ens)) {
                            let which = self.dr_which(&a.goal, &et, &format!("once {{ unfold [{ens}_def] }}; ")).unwrap_or_else(|| show(&et).chars().take(600).collect());
                            RETFAIL.with(|x| *x.borrow_mut() = Some((pc, which)));
                        }
                    }
                    if std::env::var("PEL_SX_TRACE").is_ok() {
                        eprintln!("drive: join {n}: {} fails on path {i} as {}", show(c), show(&t));
                        if ci < deep {
                            for (m, h) in &a.goal.asms {
                                eprintln!("    {m}: {}", show(h).chars().take(1500).collect::<String>());
                            }
                        }
                    }
                    if ci < deep && !dry() && std::env::var("PEL_JOIN_LABEL").is_ok() {
                        let _ = self.oblige(&a.goal, &t, script, n, "the loop invariant on a path to a join");
                    }
                    all = false;
                    break;
                }
            }
            let text = format!("({})", show(c));
            if all && kept < 40 && !cut.prems.contains(&text) {
                kept += 1;
                cut.prems.push(text);
            }
        }
        let here = format!("where paths meet at q + {n}");
        if std::env::var("PEL_SX_TRACE").is_ok() {
            eprintln!("drive: join at {n} from {b}: {} paths, registers {:?}, pieces {:?}, cells {:?}", arrs.len(), m.regs, m.whole, m.cells);
        }
        let prems = cut.prems.join(" ==> ");
        let (all, goal) = (&cut.all, &cut.goal);
        let ct = self.parse(g, &format!("!{all}. {prems} ==> {goal}"), Some(&Type::bool()))?;
        if dry() {
            let r = self.seq_k(&g.to(&ct), "intro", &mut |s| {
                SKIP.with(|x| x.set(Some(n)));
                self.dr_go(s, &mut |x| fake(&x.concl))
            });
            SKIP.with(|x| x.set(None));
            r?;
            return fake(&g.concl);
        }
        let words: String = m.regs.iter().map(|x| format!("have \"rg{n} {x} < WORD\" {{ apply lw{n} }}\n")).collect();
        let script = format!("intro\napply {}; take \"lw{n}\"\n{words}", on("cs_words"));
        let th = lab(None, "words", || self.seq_k(&g.to(&ct), &script, &mut |s| {
            lab(None, "bytes", || self.steps(s, &cut.bytes, &here, &mut |s2| {
                lab(None, "opened", || self.dr_add(s2, self.dr_opened(s2), &mut |s3| {
                    SKIP.with(|x| x.set(Some(n)));
                    lab(None, "go", || self.dr_go(s3, k))
                }))
            }))
        }));
        SKIP.with(|x| x.set(None));
        let th = th?;
        lab(None, "after", || self.add(g, Some(&format!("cut{n}")), &th, &mut |g2| {
            if skip {
                SKIP.with(|x| x.set(Some(b)));
            }
            self.dr_go(g2, k)
        }))
    }

    fn dr_found(&self, g: &Goal, defs: &[String], n: u128) -> Res<Mods> {
        let mut found = Mods::default();
        let Some((_, _, mem)) = tri_parts(&g.concl) else { return Ok(found) };
        let ta = super::sep::tri_args(&g.concl).map(|x| x.1).ok_or("sep: not a state")?;
        let (_, cb) = strip_app(&ta[1]);
        let r = cb[1].clone();
        let (pat, m) = CUTS.with(|c| c.borrow().iter().rev().find(|c| c.0 == n).map(|c| (c.1.clone(), c.2.clone()))).ok_or("sep: no cut")?;
        let rg = format!("rg{n}");
        for x in 0..=30u128 {
            if m.regs.contains(&x) {
                continue;
            }
            let was = self.parse(g, &format!("{rg} {x}"), None)?;
            let want = g.asms.iter().find_map(|(_, t)| t.dest_eq().filter(|(l, _)| **l == was).map(|(_, r)| r.clone()));
            let now = self.dr_val(g, defs, &r, x)?;
            if now != was && Some(&now) != want.as_ref() {
                found.regs.insert(x);
            }
        }
        let (_, ma) = strip_app(&mem);
        let cur: Vec<Pt> = pieces(&ma[0]).iter().skip(1).filter_map(Pt::of).collect();
        for p in &pat {
            if m.whole.contains(&p.base) {
                continue;
            }
            let Some(c) = cur.iter().find(|c| c.kind == p.kind && same(&c.base, &p.base) && same(&c.len, &p.len)) else {
                found.whole.insert(p.base.clone());
                continue;
            };
            if c.seq == p.seq {
                continue;
            }
            let len = self.dr_cells(g, p);
            let Some(len) = len else {
                found.whole.insert(p.base.clone());
                continue;
            };
            let known = m.cells.get(&p.base).cloned().unwrap_or_default();
            let mut changed = std::collections::BTreeSet::new();
            for j in (0..len).filter(|j| !known.contains(j)) {
                let (a, b) = (self.dr_cell(g, defs, &c.seq, j), self.dr_cell(g, defs, &p.seq, j));
                match (a, b) {
                    (Ok(a), Ok(b)) if a == b => {}
                    (Ok(a), Ok(b)) if a.ty() == b.ty() && binary("=", &a, &b).is_ok_and(|e| self.lscript(g, &e, "{ assumption | arith }").is_ok()) => {}
                    _ => {
                        changed.insert(j);
                    }
                }
            }
            found.cells.insert(p.base.clone(), changed);
        }
        Ok(found)
    }

    fn back_alts(&self) -> BackScripts {
        let d = drv();
        let sp = &d.sp;
        let up = format!("{UPD}, sq_at_put_if, sq_len_put");
        let ens = format!("{}_ensures_def", d.name);
        let base = format!(
            "assumption | {{ simp [{UPD}]; {{ assumption | arith | {{ diffs; arith }} }} }} | {{ simp [{up}] }} | arith | {{ diffs; arith }} | {{ simp [{up}]; {{ assumption | arith | {{ diffs; arith }} }} }} | hfrw | {{ hfrw; arith }} | close | {{ intro; simp [{up}]; {{ assumption | arith | {{ diffs; arith }} }} }} | brief {{ words []; {{ arith | {{ diffs; arith }} }} }} | brief {{ simp [{up}]; words []; {{ arith | {{ diffs; arith }} }} }} | {{ unfold [{ens}]; simp [{up}]; conjs >> {{ assumption | arith | {{ diffs; arith }} | hfrw | {{ hfrw; arith }} }} }} | {{ unfold [{ens}, {sp}diff_cancel]; simp [{up}]; conjs >> {{ assumption | arith | {{ diffs; arith }} | brief {{ auto }} }} }} | {{ simp [{up}]; intro; conjs >> {{ assumption | arith | insts }} }} | {{ norms; simp [{up}]; {{ assumption | arith | {{ ifs; arith }} | {{ ifs >> {{ assumption | arith | simp }} }} }} }} | {{ regs; normsq; {{ assumption | hfrw | {{ hfrw; assumption }} | {{ hfrw; simp [sq_at_put_if, sq_len_put]; {{ assumption | arith | insts | {{ ifs >> {{ assumption | arith | simp | insts }} }} }} }} }} }} | {{ regs; normsq; cells; {{ assumption | hfrw | {{ hfrw; assumption }} | {{ hfrw; simp [sq_at_put_if, sq_len_put]; {{ assumption | arith | insts | {{ ifs >> {{ assumption | arith | simp | insts }} }} }} }} }} }} | {{ normsq; simp [{up}]; intro; conjs >> {{ assumption | arith | insts | {{ ifs >> {{ assumption | arith | simp | insts }} }} }} }} | {{ norms; unfold [{sp}diff_cancel]; simp [{up}]; conjs >> {{ assumption | arith | {{ ifs; arith }} | {{ ifs >> {{ assumption | arith | simp }} }} }} }}"
        );
        let slow = format!(
            "{{ simp [{up}]; brief {{ auto }} }} | {{ unfold [{sp}diff_cancel]; simp [{up}]; {{ brief {{ auto }} | {{ diffs; brief {{ auto }} }} }} }} | {{ simp [{up}, sq_put_def]; {{ assumption | arith | {{ diffs; arith }} | brief {{ auto }} }} }}"
        );
        let deep = self.deep();
        let base = format!("{base} | {{ once {{ unfold [{ens}] }}; regs; conjs >> {{ {deep} }} }}");
        let base = match sp.is_empty() {
            true => base,
            false => format!("{base} | {{ regs; cells; normsq; simp [{sp}{up}] }} | {{ simp [{up}]; apply al_snoc >> {{ assumption | arith | {{ openhead; apply al_mod_lt; {{ assumption | arith | {{ hfrw; arith }} }} }} }} }}"),
        };
        let lalts = format!("{base} | {{ left; conjs >> {{ {base} }} }} | {{ right; conjs >> {{ {base} }} }} | {{ conjs >> {{ {base} }} }} | {slow} | {{ left; conjs >> {{ {base} | {slow} }} }} | {{ right; conjs >> {{ {base} | {slow} }} }}");
        BackScripts { base, alts: lalts, returning: Default::default(), regular: Default::default(), join: Default::default() }
    }

    fn dr_back(&self, g: &Goal, defs: &[String], cut: &str, n: u128, back: bool) -> Res<Thm> {
        let ctx = match (drv().joins.iter().any(|j| j.0 == n), back) {
            (true, _) => "joinback",
            (_, true) => "back",
            _ => "enter",
        };
        lab(Some(ctx), "-", || self.dr_back_in(g, defs, cut, n, back))
    }

    fn dr_back_in(&self, g: &Goal, defs: &[String], cut: &str, n: u128, back: bool) -> Res<Thm> {
        if dry() {
            self.dr_note(g, defs, n)?;
            return fake(&g.concl);
        }
        let d = drv();
        let joined = d.joins.iter().any(|j| j.0 == n);
        let (_, pc, mem) = tri_parts(&g.concl).ok_or("sep: not a state")?;
        let here = show(&pc);
        let ct = g.asms.iter().find(|(m, _)| m == cut).map(|(_, t)| t.clone()).ok_or("sep: no cut")?;
        let mut body = ct.clone();
        while let Some((_, b)) = open_quant("!", &body) {
            body = b;
        }
        let (_, concl) = premises(&body);
        let (_, _, pmem) = tri_parts(&concl).ok_or("sep: the cut is not a state")?;
        let pat: Vec<Pt> = pieces(&strip_app(&pmem).1[0]).iter().skip(1).filter_map(Pt::of).collect();
        let (_, ma) = strip_app(&mem);
        let mut cur: Vec<Pt> = pieces(&ma[0]).iter().skip(1).filter_map(Pt::of).collect();
        if cur.len() != pat.len() {
            return Err(format!("sep: at the loop head {here}: the pieces are not the ones the loop started with"));
        }
        let mut pre = vec![];
        for p in pat.iter().rev() {
            let at = cur.iter().position(|c| c.kind == p.kind && same(&c.base, &p.base) && same(&c.len, &p.len)).ok_or_else(|| format!("sep: at the loop head {here}: the piece at {} is not there", p.base))?;
            pull(&mut cur, at, &mut pre);
            if cur[0].base != p.base {
                rebase(&mut cur, &p.base, &mut pre);
            }
        }
        let what = match joined {
            true => format!("where paths meet at {here}"),
            false => format!("at the loop head {here}"),
        };
        let scripts = d.back.get_or_init(|| self.back_alts());
        let (base, lalts) = (&scripts.base, &scripts.alts);
        if let Some((o, _)) = super::sep::tri_args(&g.concl).and_then(|x| x.0) {
            self.leak_put(g, &format!("{} {n}", if back { "back" } else { "enter" }), &o)?;
        }
        self.steps(g, &pre, &what, &mut |g2| lab(None, "apply", || {
            self.apply(g2, &Thm::assume(&ct)?, false, &mut |prem| {
                let c = &prem.concl;
                if let Some((l, r)) = c.dest_eq().filter(|(_, r)| obs() && is_const(&strip_app(r).0, "oiter")) {
                    return self.obs_cut(prem, defs, l, r);
                }
                let abi = is_const(&strip_app(c).0, "abi_on");
                let mut dj = vec![];
                let mut rest = c.clone();
                while let Some((a, b)) = dest_binary("\\/", &rest) {
                    dj.push(a);
                    rest = b;
                }
                let pick: String = match joined && !dj.is_empty() {
                    true => (0..=dj.len()).map(|i| format!("{{ {}{}conjs >> {{ {base} }} }} | ", "right; ".repeat(i), if i < dj.len() { "left; " } else { "" })).collect(),
                    false => String::new(),
                };
                let script = match abi {
                    true => &self.dr_abi(&strip_app(c).1[1]),
                    false if !joined && open_quant("!", c).is_some() && has_const(c, "sq_put") => {
                        let quick = "assumption | arith | simp [] | frames | insts";
                        let prepare = format!("simp [{UPD}, sq_at_put_if, sq_len_put]; intro; diffs");
                        let sp = d.sp.trim_end().trim_end_matches(',').trim();
                        let opened = match sp.is_empty() {
                            true => String::new(),
                            false => format!(" | {{ unfold [{sp}]; ifs >> {{ assumption | arith | {{ apply al_mod_lt; arith }} }} }}"),
                        };
                        &format!("{{ {{ {prepare}; {{ {quick} | {{ ifs >> {{ {quick} }} }} | {{ words []; insts }} | {{ ifcase >> {{ {quick}{opened} }} }} }} }} | {lalts} }}")
                    }
                    false if !joined && !dj.is_empty() => scripts.returning.get_or_init(|| {
                        let up = format!("{UPD}, sq_at_put_if, sq_len_put, {}_ensures_def", d.name);
                        let quick = "assumption | { intro; conjs >> { assumption | arith | hfrw | { hfrw; arith } } } | arith | { diffs; arith } | close | { diffs; close } | { hfrw; assumption }";
                        format!("{{ {{ simp [{up}]; conjs >> {{ {quick} }} }} | {lalts} }}")
                    }),
                    false if pick.is_empty() => scripts.regular.get_or_init(|| format!("{{ {lalts} }}")),
                    false => &format!("{{ {pick}{lalts} }}"),
                };
                let said = match (abi, joined, back) {
                    (true, _, _) => "the saved registers are kept",
                    (_, true, _) => "the facts kept where paths meet",
                    (_, _, true) => "the loop invariant after the body",
                    _ => "the loop invariant on entry",
                };
                let tag = match (abi, joined, back) {
                    (true, _, _) => "abi",
                    (_, true, _) => "kept",
                    (_, _, true) => "inv",
                    _ => "inv",
                };
                lab(None, tag, || self.oblige(prem, c, script, n, said)).map_err(|e| {
                    let defs = vec!["kregs_def".to_string(), "clob_def".to_string()];
                    let text = match abi {
                        true => show(c),
                        false => self.sx_simp(prem, &defs, c).and_then(|e| rhs(&e)).map(|t| show(&t)).unwrap_or_else(|_| show(c)),
                    };
                    let why = match () {
                        _ if abi => "the saved registers are not shown to be kept",
                        _ if joined => "a fact kept across the join does not follow on this path",
                        _ if back && dest_binary("<", c).is_some_and(|(_, bound)| show(&bound) == format!("mw{n}")) => "the measure of the loop is not shown to go down",
                        _ if back => "the loop invariant is not shown again after the body",
                        _ => "the loop invariant is not shown where the loop starts",
                    };
                    let ret = prem.asms.iter().find_map(|(m, _)| m.strip_prefix("pr").and_then(|d| d.parse::<u128>().ok()));
                    if let (None, true, false, Some((pc, which))) = (ret, back, abi, RETFAIL.with(|x| x.borrow().clone())) {
                        if text.contains(&format!("{}_ensures", drv().name)) {
                            return format!("sep: at q + {pc}: the postcondition does not follow at the return\n  condition: {which}\n  {e}");
                        }
                    }
                    match ret {
                        Some(pc) if back && !abi => format!("sep: at q + {pc}: the postcondition does not follow at the return\n  condition: {}\n  {e}", text.chars().take(600).collect::<String>()),
                        _ => format!("sep: {what}: {why}\n  condition: {}\n  {e}", text.chars().take(600).collect::<String>()),
                    }
                })
            })
            .map_err(|e| if e.starts_with("sep:") { e } else { format!("sep: {what}: the state does not fit the loop invariant: {e}") })
        }))
    }

    fn dr_opened(&self, g: &Goal) -> Vec<Thm> {
        self.open_specs(g, false)
    }

    fn open_specs(&self, g: &Goal, negative: bool) -> Vec<Thm> {
        let d = drv();
        let mut out = vec![];
        let none = Goal { asms: Default::default(), concl: g.concl.clone() };
        for (_, t) in &g.asms {
            let negated = negative.then(|| dest_unary("~", t)).flatten();
            let (h, args) = strip_app(negated.as_ref().unwrap_or(t));
            let Kind::Const(c) = h.kind() else { continue };
            let def = format!("{c}_def");
            if !c.starts_with("spec_") || args.is_empty() || !d.sp.split(',').any(|x| x.trim() == def) || self.thms.contains_key(&format!("{c}_raw_def")) || self.thms.contains_key(&format!("{c}_next")) {
                continue;
            }
            let defs = if negated.is_some() { vec![def, "nnf_not_or".into()] } else { vec![def] };
            let Ok(cv) = self.simplifier(&none, &defs, false, false).and_then(|s| s.conv(t)) else { continue };
            let Ok(th) = Thm::assume(t).and_then(|a| Thm::eq_mp(&cv, &a)) else { continue };
            if open_quant("!", th.concl()).is_some() {
                continue;
            }
            for c in conjuncts(&th).unwrap_or_default() {
                if open_quant("!", c.concl()).is_none() && !g.asms.iter().any(|(_, x)| x == c.concl()) {
                    out.push(c);
                }
            }
        }
        out
    }

    pub(super) fn dr_add(&self, g: &Goal, facts: Vec<Thm>, k: Next) -> Res<Thm> {
        let mut sub = g.clone();
        let mut kept = vec![];
        for th in facts {
            if !sub.asms.iter().any(|(_, x)| x == th.concl()) {
                sub.asms.push((sub.new_name(), th.concl().clone()));
                kept.push(th);
            }
        }
        let mut out = k(&sub)?;
        for th in kept.iter().rev() {
            out = prove_hyp(th, &out)?;
        }
        Ok(out)
    }

    fn dr_go(&self, g: &Goal, k: Next) -> Res<Thm> {
        let defs = vec!["kregs_def".to_string(), "clob_def".to_string()];
        lab(None, "sx_regs", || self.sx_regs(g, &mut |g| self.sx(g, &defs, true, k)))
    }

    fn dr_finish(&self, leaf: &Goal, k: Next) -> Res<Thm> {
        if dry() || !has_const(&leaf.concl, "fpost") {
            return k(leaf);
        }
        self.oblige_ret(leaf, &drv().name, &mut |leaf| {
            if std::env::var("PEL_DR_NO").is_ok_and(|v| v.contains("ret")) {
                return k(leaf);
            }
            let route = if crate::cert::Route::active() && std::env::var_os("PEL_DR_TRY").is_none() {
                find_app(&leaf.concl, "fpost").and_then(|post| {
                    let (op, args) = strip_app(&post);
                    let [registers, goal, state, _, _, _] = &args[..] else { return None };
                    if !is_const(&strip_app(state).0, "Mach") {
                        return None;
                    }
                    let predicate = Term::app(&Term::app(&op, registers).ok()?, goal).ok()?;
                    Some(crate::cert::Route::new(leaf, &predicate, &drv().name))
                })
            } else {
                None
            };
            if let Some(choice) = route.as_ref().filter(|c| c.prefer()) {
                let th = lab(Some("finish"), "routek", || k(leaf))?;
                choice.remember();
                return Ok(th);
            }
            let cost = crate::auto::work();
            let own = lab(Some("finish"), "ret", || self.dr_ret(leaf));
            let Err(first) = own else { return own };
            let slow = crate::auto::work() - cost >= 32_768;
            if std::env::var("PEL_DR_TRY").is_ok() {
                eprintln!("drive: return: {first}");
                return Err(first);
            }
            let at = match leaf.asms.iter().find_map(|(m, _)| m.strip_prefix("pr").and_then(|d| d.parse::<u128>().ok())) {
                Some(pc) => format!("at q + {pc}: "),
                None => String::new(),
            };
            lab(Some("finish"), "retk", || k(leaf)).inspect(|_| {
                if let Some(choice) = route.filter(|_| slow) {
                    choice.remember();
                }
            }).map_err(|e| match e.contains("\n  condition: ") {
                true => e,
                false => match first.lines().rev().find(|l| l.trim_start().starts_with("|- ")) {
                    Some(w) => format!("sep: {at}the postcondition does not follow at the return\n  condition: {}\n  {e}", w.trim_start().trim_start_matches("|- ").chars().take(700).collect::<String>()),
                    None => e,
                },
            })
        })
    }

    pub(super) fn fwd(&self, g: &Goal, k: Next) -> Res<Thm> {
        fn chain(t: &Term) -> bool {
            match t.kind() {
                Kind::App(f, x) => matches!(strip_app(t).0.kind(), Kind::Const(c) if ["UPDATE", "kregs", "clob"].contains(&c.as_ref())) || chain(f) || chain(x),
                Kind::Abs(_, b) => chain(b),
                _ => false,
            }
        }
        let defs = vec!["kregs_def".to_string(), "clob_def".to_string()];
        let mut facts = vec![];
        for (_, t) in &g.asms {
            if !chain(t) || !small(t, &mut 600) || open_quant("!", t).is_some() {
                continue;
            }
            let Ok(cv) = self.sx_simp(g, &defs, t) else { continue };
            let Ok(new) = rhs(&cv) else { continue };
            if new == *t || is_const(&new, "T") {
                continue;
            }
            if let Ok(th) = Thm::assume(t).and_then(|a| Thm::eq_mp(&cv, &a)) {
                facts.push(th);
            }
        }
        self.dr_add(g, facts, &mut |g2| self.dr_add(g2, self.dr_chain(g2), k))
    }

    pub(super) fn casearith(&self, g: &Goal) -> Res<Thm> {
        let sub = lean(g);
        let fin = "{ assumption | arith | absurd | clash | { ifs >> { assumption | arith | simp | clash } } | { ifs; arith } | { left; conjs >> { assumption | arith } } | { right; conjs >> { assumption | arith } } }";
        if let Ok(th) = self.script(&sub, &g.concl, fin) {
            return Ok(th);
        }
        let depth = SPLITS.with(|x| x.get());
        if depth >= 4 {
            return Err("casearith: too many cases".into());
        }
        fn atoms(t: &Term, out: &mut Vec<Term>) {
            if let Some(x) = dest_unary("~", t) {
                return atoms(&x, out);
            }
            for op in ["/\\", "\\/"] {
                if let Some((a, b)) = dest_binary(op, t) {
                    atoms(&a, out);
                    atoms(&b, out);
                    return;
                }
            }
            let arithmetic = t.dest_eq().is_some_and(|(l, _)| l.ty() != &Type::bool()) || dest_binary("<=", t).is_some() || dest_binary("<", t).is_some();
            if arithmetic && !out.contains(t) {
                out.push(t.clone());
            }
        }
        let mut cands = vec![];
        let mut cs = vec![];
        super::sepfast::conds(&g.concl, &mut cs);
        for c in &cs {
            atoms(c, &mut cands);
        }
        fn names(t: &Term, out: &mut Vec<String>) {
            match t.kind() {
                Kind::Var(n) => {
                    if !out.iter().any(|x| **x == **n) {
                        out.push(n.to_string());
                    }
                }
                Kind::App(f, a) => {
                    names(f, out);
                    names(a, out);
                }
                Kind::Abs(_, b) => names(b, out),
                _ => {}
            }
        }
        let mut gv = vec![];
        names(&g.concl, &mut gv);
        let has = |t: &Term| sub.asms.iter().any(|(_, x)| x == t);
        let dj = sub.asms.iter().rev().find(|(n, t)| {
            let mut tv = vec![];
            names(t, &mut tv);
            !n.is_empty() && dest_binary("\\/", t).is_some_and(|(a, b)| !has(&a) && !has(&b)) && small(t, &mut 600) && tv.iter().all(|v| gv.contains(v))
        });
        if let Some((name, _)) = dj {
            let text = format!("cases {name} {{ casearith }} {{ casearith }}");
            SPLITS.with(|x| x.set(depth + 1));
            let got = self.script(&sub, &g.concl, &text);
            SPLITS.with(|x| x.set(depth));
            if got.is_ok() {
                return got;
            }
        }
        for near in [true, false] {
            for (_, t) in &sub.asms {
                let compound = dest_unary("~", t).is_some_and(|x| dest_binary("/\\", &x).is_some()) || dest_binary("\\/", t).is_some();
                if !compound || !small(t, &mut 600) {
                    continue;
                }
                let mut tv = vec![];
                names(t, &mut tv);
                if tv.iter().all(|v| gv.contains(v)) == near {
                    atoms(t, &mut cands);
                }
            }
        }
        let known = |a: &Term| sub.asms.iter().any(|(_, x)| x == a || unary("~", a).is_ok_and(|n| n == *x));
        let Some(a) = cands.into_iter().find(|a| !known(a)) else { return Err("casearith: nothing to split".into()) };
        let text = format!("cases \"{}\" {{ casearith }} {{ casearith }}", show(&a));
        SPLITS.with(|x| x.set(depth + 1));
        let got = self.script(&sub, &g.concl, &text);
        SPLITS.with(|x| x.set(depth));
        got
    }

    pub(super) fn resolve_guard(&self, g: &Goal) -> Res<Thm> {
        for (_, t) in g.asms.iter().rev() {
            let Some((a, b)) = dest_binary("\\/", t) else { continue };
            let alt = if a == g.concl { &b } else if b == g.concl { &a } else { continue };
            let Some(guard) = dest_unary("~", alt) else { continue };
            let Ok(proof) = self.script(g, &guard, "conjs >> { assumption | arith | hfrw | { hfrw; arith } }") else { continue };
            let contradiction = mp(&not_elim(&Thm::assume(alt)?)?, &proof)?;
            let other = contr(&g.concl, &contradiction)?;
            let goal = Thm::assume(&g.concl)?;
            let disjunction = Thm::assume(t)?;
            return match a == g.concl {
                true => disj_cases(&disjunction, &goal, &other),
                false => disj_cases(&disjunction, &other, &goal),
            };
        }
        Err("resolve_guard: no matching disjunction with a proved guard".into())
    }

    pub(super) fn clash(&self, g: &Goal) -> Res<Thm> {
        let sub = lean(g);
        for (_, t) in sub.asms.iter().rev() {
            let Some(e) = dest_unary("~", t) else { continue };
            if e.dest_eq().is_none() && dest_binary("<=", &e).is_none() && dest_binary("<", &e).is_none() && dest_binary("/\\", &e).is_none() {
                continue;
            }
            if let Ok(th) = self.script(&sub, &e, "{ assumption | arith | { conjs >> { assumption | arith } } }") {
                let f = mp(&not_elim(&Thm::assume(t)?)?, &th)?;
                return contr(&g.concl, &f);
            }
        }
        Err("clash: the facts do not contradict".into())
    }

    fn resolve_put_read(&self, g: &Goal, eq: &Thm) -> Option<Thm> {
        let (_, value) = eq.concl().dest_eq()?;
        let (head, args) = strip_app(value);
        if !is_const(&head, "COND") || args.len() != 3 {
            return None;
        }
        let (index, len) = dest_binary("<", &args[0])?;
        crate::arith::dest_numeral(&index)?;
        dest_unary("sq_len", &len)?;
        let reduced = self.ifs_conv(g, value, &|c| c == &args[0]).ok()?;
        if rhs(&reduced).ok()? == *value {
            return None;
        }
        Thm::trans(eq, &reduced).ok()
    }

    pub(super) fn regs(&self, g: &Goal, k: Next) -> Res<Thm> {
        fn heads(t: &Term, out: &mut Vec<Term>) {
            if let Kind::App(f, x) = t.kind() {
                let chain = matches!(strip_app(f).0.kind(), Kind::Const(c) if ["UPDATE", "kregs", "clob"].contains(&c.as_ref()));
                if chain && crate::arith::dest_numeral(x).is_some() {
                    if !out.contains(t) {
                        out.push(t.clone());
                    }
                    return;
                }
                heads(f, out);
                heads(x, out);
            }
            if let Kind::Abs(_, b) = t.kind() {
                heads(b, out);
            }
        }
        let defs = vec!["kregs_def".to_string(), "clob_def".to_string()];
        let mut now = g.concl.clone();
        let mut total = Thm::refl(&now)?;
        for pass in 0..2 {
            let mut found = vec![];
            match pass {
                0 => put_reads(&now, &mut found),
                _ => heads(&now, &mut found),
            }
            let eqs: Vec<Thm> = found.iter().filter_map(|t| {
                let eq = self.sx_simp(g, &defs, t).ok()?;
                let eq = if pass == 0 { self.resolve_put_read(g, &eq).unwrap_or(eq) } else { eq };
                eq.concl().dest_eq().is_some_and(|(l, r)| l != r).then_some(eq)
            }).collect();
            if eqs.is_empty() {
                continue;
            }
            let e = Simp::over(&eqs, &[])?.conv(&now)?;
            now = rhs(&e)?;
            total = Thm::trans(&total, &e)?;
        }
        if now == g.concl {
            return k(g);
        }
        let th = k(&g.to(&now))?;
        Thm::eq_mp(&sym(&total)?, &th)
    }

    fn plain(&self, spt: &str, extra: Option<&str>) -> String {
        let plain = "assumption | hfrw | { hfrw; assumption } | { cells; { assumption | arith | hfrw | { hfrw; assumption } } } | arith | { norms; { assumption | arith | hfrw | { hfrw; assumption } } } | { cells; simp [sq_at_put_if, sq_len_put]; { assumption | arith | { ifs; arith } | { ifs >> { arith | simp } } | casearith } } | { fwd; { assumption | arith | hfrw | { hfrw; assumption } | { conjs >> { assumption | arith | hfrw } } } } | { intro; absurd } | { intro; clash } | { simp [sq_at_put_if, sq_len_put]; { assumption | arith | { ifs; arith } | { ifs >> { arith | simp } } } } | { normsq; simp [sq_at_put_if, sq_len_put]; { assumption | arith | insts | { ifs; arith } | { ifs >> { arith | simp | insts } } } } | insts";
        let xtra = match extra {
            Some(t) => format!(" | {{ {t} }}"),
            None => format!(" | {{ apply al_byte_eq >> {{ assumption | arith | bound | {{ simp [sq_at_sub]; ifs; {{ alike_num [{spt}] | {{ hfrw; alike_num [{spt}] }} | {{ hfrw; hfrw; alike_num [{spt}] }} | {{ simp [] }} }} }} | alike_num [{spt}] | {{ hfrw; alike_num [{spt}] }} }} }}"),
        };
        let next: Vec<String> = self.thms.keys().filter(|n| n.starts_with("spec_") && n.ends_with("_next")).cloned().collect();
        let snoc = match next.is_empty() {
            true => String::new(),
            false => format!("{{ unfold [{}]; apply al_snoc >> {{ assumption | arith | near | near [{spt}] | hfrw | {{ hfrw; assumption }} | alike_num | alike_num [{spt}] | {{ unfold [{spt}]; alike_num }}{xtra} }} }} | {{ norms; unfold [{}]; apply al_snoc >> {{ assumption | arith | near | near [{spt}] | hfrw | {{ hfrw; assumption }} | alike_num | alike_num [{spt}] | {{ unfold [{spt}]; alike_num }}{xtra} }} }} | ", next.join(", "), next.join(", "), spt = spt, xtra = xtra),
        };
        let mut guards = vec!["sq_at_put_if", "sq_len_put", "nnf_not_or"];
        for name in spt.split(',').map(str::trim) {
            let Some(th) = self.thms.get(name) else { continue };
            let mut t = th.concl().clone();
            while let Some((_, body)) = open_quant("!", &t) {
                t = body;
            }
            if t.dest_eq().is_some_and(|(l, _)| *l.ty() == pel_hol::term::Type::bool()) {
                guards.push(name);
            }
        }
        let finish = "assumption | arith | alike_num | hfrw | { hfrw; alike_num }";
        let branches = format!("{{ openhead; simp [{}]; {{ {finish} | {{ ifs >> {{ {finish} | simp }} }} }} }}", guards.join(", "));
        let plain = match spt.is_empty() || !self.thms.contains_key("cs_low") {
            true => plain.to_string(),
            false => plain.replacen("assumption | ", &format!("assumption | resolve_guard | absurd | {{ bytes8; unfold [{spt}]; simp [sq_at_put_if, sq_len_put]; ifs >> arith }} | {{ unfold [{spt}]; ifs >> {{ arith | {{ apply al_mod_lt; arith }} }} }} | near | alike_num | {{ hfrw; alike_num }} | {branches} | {snoc}{{ apply al_all; {{ assumption | near | hfrw | {{ hfrw; assumption }} }} }} | {{ apply al_snoc >> {{ assumption | arith | near | near [{spt}] | hfrw | {{ hfrw; assumption }} | alike_num | alike_num [{spt}] | {{ unfold [{spt}]; alike_num }}{xtra} }} }} | {{ norms; apply al_snoc >> {{ assumption | arith | near | near [{spt}] | hfrw | {{ hfrw; assumption }} | alike_num | alike_num [{spt}] | {{ unfold [{spt}]; alike_num }}{xtra} }} }} | {{ openhead; {{ assumption | alike_num | hfrw | {{ hfrw; assumption }} | {{ hfrw; alike_num }} | {{ cells; {{ alike_num | {{ hfrw; alike_num }} }} }} | {{ hfrw; simp [] }} }} }} | {{ apply al_of_eq >> {{ assumption | arith | {{ cells; hfrw; alike_num [{spt}] }} | {{ hfrw; alike_num [{spt}] }} | {{ cells; alike_num [{spt}] }} | near [{spt}] }} }} | {{ cells; {{ near [{spt}] | alike_num [{spt}] | {{ apply al_of_eq >> {{ arith | assumption | near [{spt}] | alike_num [{spt}] | {{ hfrw; alike_num [{spt}] }} }} }} }} }} | {{ focus [h]; unfold [{spt}]; rewrite [sq_put_fold]; simp [sq_at_put_if, sq_len_put]; {{ {{ ifs; simp [] }} | {{ simp [] }} }} }} | {{ intro; bound }} | "), 1),
        };
        match spt.is_empty() {
            true => plain.to_string(),
            false => format!("{plain} | {{ unfold [{spt}]; conjs >> {{ {plain} | {{ imp; intro; conjs >> {{ {plain} | absurd | clash }} }} | {{ cross [{spt}]; {{ arith | close }} }} }} }}"),
        }
    }

    fn deep(&self) -> String {
        let d = drv();
        let names = d.sp.trim_end().trim_end_matches(',').trim();
        match std::env::var("PEL_X") {
            Ok(extra) => self.expand_deep(names, Some(&extra)),
            Err(_) => format!("sep_close [{names}]"),
        }
    }

    pub(super) fn sep_close(&self, g: &Goal, names: &[String]) -> Res<Thm> {
        let source = self.expand_deep(&names.join(", "), None);
        let script = parsed(&source)?;
        self.run(g, &script.commands)
    }

    fn expand_deep(&self, names: &str, extra: Option<&str>) -> String {
        let plain = self.plain(names, extra);
        format!("{{ imp; intro; fwd; conjs >> {{ {{ imp; intro; fwd; conjs >> {{ {plain} | absurd | clash }} }} | {{ imp; intro; conjs >> {{ {plain} | absurd | clash }} }} | {plain} | absurd | clash }} }} | {{ imp; intro; conjs >> {{ {{ imp; intro; conjs >> {{ {plain} | absurd | clash }} }} | {plain} | absurd | clash }} }} | {plain}")
    }

    fn dr_ret(&self, g: &Goal) -> Res<Thm> {
        for (_, t) in g.asms.iter().rev() {
            let Some((a, b)) = dest_binary("\\/", t) else { continue };
            if !has_const(t, "sq_put") {
                continue;
            }
            let assigned = |arm: &Term| {
                flat_conj(arm).into_iter().filter_map(|e| {
                    let (v, _) = e.dest_eq()?;
                    (matches!(v.kind(), Kind::Var(..)) && crate::syntax::show_type(v.ty()) == "seq"
                        && contains(&g.concl, v)).then(|| v.clone())
                }).collect::<Vec<_>>()
            };
            let right = assigned(&b);
            let Some(v) = assigned(&a).into_iter().find(|v| right.contains(v)) else { continue };
            let split = self.cases(g, &Thm::assume(t)?, &mut |path| {
                let (rule, _) = path.asms.iter().rev().find(|(_, h)| h.dest_eq().is_some_and(|(l, _)| *l == v))
                    .ok_or("no array equality on this branch")?;
                self.seq_k(path, &format!("rewrite [{rule}]"), &mut |sub| self.dr_ret_direct(sub))
            });
            if split.is_ok() {
                return split;
            }
            break;
        }
        self.dr_ret_direct(g)
    }

    fn dr_ret_direct(&self, g: &Goal) -> Res<Thm> {
        let d = drv();
        let ens = format!("{}_ensures_def", d.name);
        let ensd = format!("{}_ensuresd_def", d.name);
        let ens = match self.thms.contains_key(&ensd) {
            true => format!("{ens}, {ensd}"),
            false => ens,
        };
        let up = format!("{UPD}, sq_at_put_if, sq_len_put");
        let each = self.each();
        let deep = self.deep();
        let mach = find_app(&g.concl, "Mach").ok_or("sep: no state at the return")?;
        let abi = self.dr_abi(&strip_app(&mach).1[0]);
        let simple = "assumption | { openhead; hfrw } | { imp; intro; { absurd | { prune; near } | { conjs >> { assumption | near | arith | { diffs; alike_num } } } } } | arith | { diffs; alike_num }";
        let quick = |names: &str| format!("{{ once {{ unfold [{names}] }}; regs; conjs >> {{ {simple} }} }} | ");
        let mut first = format!("{{ regs; assumption }} | {}", quick(&ens));
        if !d.sp.is_empty() {
            first += &quick(&format!("{ens}, {}", d.sp.trim_end_matches(", ")));
        }
        let script = format!(
            "intro1; intro1; intro1; intro1; intro1; take \"hb\"; take \"rb\"; take \"st\"\n\
             unfold_at st [emp_def, stars_iff, all_ok_def, pok_def, reads_def, readq_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def]\n\
             unfold [fpost_def, mpc_def, regs_def, memory_def]\nconjs\n{{ simp [{up}] }}\n{{ apply abi_start\n{abi} }}\n\
             {{ apply_some cq >> {{ assumption | {{ apply rb }} | {{ intro; simp [] }} | {{ simp [{UPD}] }} | {first}{{ once {{ unfold [{ens}] }}; regs; conjs >> {{ {deep} }} }} | {{ once {{ unfold [{ens}] }}; once {{ simp [{up}] }}; conjs >> {{ {each} | assumption }} }} }} }}"
        );
        if std::env::var("PEL_DR_RET").is_ok() {
            let only = script.replace(&format!(" | {{ once {{ unfold [{ens}] }}; once {{ simp [{up}] }}; conjs >> {{ {each} | assumption }} }}"), "");
            return self.lscript(g, &g.concl, &only);
        }
        self.lscript(g, &g.concl, &script)
    }

    fn dr_val(&self, g: &Goal, defs: &[String], r: &Term, k: u128) -> Res<Term> {
        rhs(&self.sx_simp(g, defs, &Term::app(r, &crate::arith::mk_numeral(k)?)?)?)
    }

    pub(super) fn dr_call(&self, g: &Goal, defs: &[String], k: Next) -> Res<Thm> {
        let d = drv();
        let (f, pc, mem) = tri_parts(&g.concl).ok_or("sep: not a state")?;
        let ta = super::sep::tri_args(&g.concl).map(|x| x.1).ok_or("sep: not a state")?;
        let (_, cb) = strip_app(&ta[1]);
        let r = cb[1].clone();
        let at = Term::app(&f, &pc)?;
        let ins = self.instruction_at(g, &at).ok_or("sep: no instruction")?;
        let x = strip_app(&ins).1.first().and_then(crate::arith::dest_numeral).ok_or("sep: the call register")?;
        let here = show(&pc);
        let qc = self.dr_val(g, defs, &r, x)?;
        let mut ml = None;
        let (mn, mm, mz) = g
            .asms
            .iter()
            .find_map(|(_, t)| {
                let (h, a) = strip_app(t);
                if obs() {
                    if !is_const(&h, "meets2") || a.len() != 7 || a[6] != qc {
                        return None;
                    }
                    let (zh, za) = strip_app(&a[5]);
                    if !is_const(&zh, "obs_z") || za.len() != 2 {
                        return None;
                    }
                    ml = Some(za[1].clone());
                    return Some((a[2].clone(), a[3].clone(), za[0].clone()));
                }
                if !is_const(&h, "meets") || a.len() != 5 || a[0] != f || a[1] != qc {
                    return None;
                }
                if guarded() {
                    let (zh, za) = strip_app(&a[4]);
                    if !is_const(&zh, "rmask") || za.len() != 2 {
                        return None;
                    }
                    ml = Some(za[0].clone());
                    return Some((a[2].clone(), a[3].clone(), za[1].clone()));
                }
                Some((a[2].clone(), a[3].clone(), a[4].clone()))
            })
            .ok_or_else(|| format!("sep: at {here}: no contract is known for the code at {}", show(&qc)))?;
        let mut zs = vec![];
        let extended = is_const(&strip_app(&mz).0, "pick8");
        let selector = if extended { 8 } else { 7 };
        let mut t = mz.clone();
        loop {
            let (h, a) = strip_app(&t);
            if is_const(&h, if extended { "pick8" } else { "pick" }) && a.len() == 2 {
                zs.push(a[0].clone());
                t = a[1].clone();
            } else {
                zs.push(t);
                break;
            }
        }
        let idx = match zs.len() {
            1 => 0,
            _ => crate::arith::dest_numeral(&self.dr_val(g, defs, &r, selector)?).ok_or_else(|| format!("sep: at {here}: cannot tell which function is called"))? as usize,
        };
        let c = zs.get(idx).and_then(spec_name).ok_or_else(|| format!("sep: at {here}: the callee is not known"))?;
        let writes: String = zs.iter().filter_map(spec_name).map(|n| format!("pel_{n}_writes_def, ")).collect();
        let what = format!("at {here}, the call of {c}");
        let base_lemma = format!("{}_use_{c}", d.name);
        let lth = self.thms.get(&base_lemma).cloned().ok_or_else(|| format!("sep: {what}: no lemma {base_lemma}"))?;
        let (vars, body) = spec_all(&lth)?;
        let (prems, _) = premises(body.concl());
        let hold_at = prems.iter().position(|p| is_const(&strip_app(p).0, "holds")).ok_or("sep: the use lemma has no holds")?;
        let mut reg_of: Vec<(Term, u128)> = vec![];
        for p in &prems[..hold_at] {
            let (l, v) = p.dest_eq().ok_or("sep: use lemma register")?;
            let k = strip_app(l).1.first().and_then(crate::arith::dest_numeral).ok_or("sep: use lemma register")?;
            reg_of.push((v.clone(), k));
        }
        let (_, ha) = strip_app(&prems[hold_at]);
        let (_, sa) = strip_app(&ha[0]);
        let mut chain = vec![];
        let mut t = sa[0].clone();
        loop {
            let (h, a) = strip_app(&t);
            if !is_const(&h, "Pcons") || a.len() != 2 {
                break;
            }
            let (kh, ka) = strip_app(&a[0]);
            let Kind::Const(kind) = kh.kind() else { return Err("sep: use lemma piece".into()) };
            chain.push((kind.to_string(), ka[0].clone(), ka[1].clone(), ka[2].clone()));
            t = a[1].clone();
        }
        let wsv = t;
        let reg = |v: &Term| reg_of.iter().find(|(x, _)| x == v).map(|(_, k)| *k);
        let (_, ma) = strip_app(&mem);
        let all = pieces(&ma[0]);
        let stack = all.first().and_then(Pt::of).ok_or("sep: no stack piece")?;
        let mut list: Vec<Pt> = all.iter().skip(1).filter_map(Pt::of).collect();
        if list.len() + 1 != all.len() {
            return Err(format!("sep: {what}: the pieces are not a list"));
        }
        let (mut pre, mut splits) = (vec![], vec![]);
        let mut requests = vec![];
        for (kind, a, l, _) in &chain {
            let (kb, kl) = (reg(a).ok_or("sep: use lemma base")?, reg(l).ok_or("sep: use lemma length")?);
            let (bt, lt) = (show(&self.dr_val(g, defs, &r, kb)?), show(&self.dr_val(g, defs, &r, kl)?));
            requests.push((kind.starts_with('W'), kind == "Mu" || kind == "Wmu", bt, lt));
        }
        let bases: Vec<_> = requests.iter().map(|r| lin(&r.2)).collect();
        let mut selected: Vec<(usize, Pt)> = vec![];
        for i in partition_order(&bases) {
            let (wide, mutable, bt, lt) = &requests[i];
            let used: Vec<_> = selected.iter().filter(|(j, _)| *mutable || requests[*j].1).map(|(_, x)| x.text()).collect();
            let piece = pick(&mut list, *wide, *mutable, bt, lt, &c, &mut pre, &mut splits, &used).map_err(|e| format!("{e} ({what})"))?;
            selected.push((i, piece));
        }
        selected.sort_by_key(|(i, _)| *i);
        let mine: Vec<_> = selected.into_iter().map(|(_, piece)| piece).collect();
        let mask: String = mine.iter().zip(&chain).filter(|(_, c)| c.0 == "Ro" || c.0 == "Wro").map(|(m, _)| if m.mutable() { 'm' } else { 'r' }).collect();
        let lemma = match mask.contains('m') {
            true => format!("{base_lemma}_{mask}"),
            false => base_lemma.clone(),
        };
        if !self.thms.contains_key(&lemma) {
            return Err(format!("sep: {what}: no lemma {lemma}"));
        }
        let nm = chain.iter().filter(|c| c.0 == "Mu" || c.0 == "Wmu").count();
        let mut l = list.clone();
        for y in mine.iter().rev() {
            let k = l.iter().position(|x| x.text() == y.text()).ok_or("sep: a piece is given twice")?;
            pull(&mut l, k, &mut pre);
        }
        let ys: Vec<Pt> = l[..nm].to_vec();
        let ws: Vec<Pt> = l[nm..].to_vec();
        let rest: Vec<Pt> = l[mine.len()..].to_vec();
        let site = 1 + g.asms.iter().filter_map(|(n, _)| n.strip_prefix("ez").and_then(|d| d.parse::<usize>().ok())).max().unwrap_or(0);
        let os: Vec<String> = (0..nm).map(|j| format!("o{site}_{j}")).collect();
        let zl: Vec<Pt> = ys.iter().zip(&os).map(|(y, o)| Pt { seq: o.clone(), ..y.clone() }).collect();
        let cont = prems.last().ok_or("sep: use lemma continuation")?.clone();
        let mut cvars = vec![];
        let mut cb = cont.clone();
        while let Some((v, b)) = open_quant("!", &cb) {
            cvars.push(v);
            cb = b;
        }
        let (cprems, _) = premises(&cb);
        let stars_at = cprems.iter().position(|p| is_const(&strip_app(p).0, "stars")).ok_or("sep: use lemma result")?;
        if cvars.len() != nm + 2 {
            return Err("sep: use lemma outputs".into());
        }
        let num = crate::arith::mk_numeral(0)?.ty().clone();
        let mut sub: Vec<(Term, Term)> = vec![];
        for ((_, a, l, s), m) in chain.iter().zip(&mine) {
            sub.push((a.clone(), self.parse(g, &m.base, Some(a.ty()))?));
            sub.push((l.clone(), self.parse(g, &m.len, Some(l.ty()))?));
            sub.push((s.clone(), self.parse(g, &m.seq, Some(s.ty()))?));
        }
        let mut views = vec![];
        for args in sub.chunks_exact(3) {
            if let Some(th) = self.view_equality(g, &args[2].1)? {
                views.push(th);
            }
        }
        let mut scalars = vec![];
        for (v, k) in &reg_of {
            if chain.iter().any(|c| c.1 == *v || c.2 == *v) {
                continue;
            }
            let t = self.dr_val(g, defs, &r, *k)?;
            scalars.push(show(&t));
            sub.push((v.clone(), t));
        }
        let vv = Term::var("v", num.clone())?;
        let mut osub = sub.clone();
        let mut ksub = sub.clone();
        for (j, w) in cvars[..nm].iter().enumerate() {
            let o = Term::var(&os[j], w.ty().clone())?;
            osub.push((w.clone(), o.clone()));
            ksub.push((w.clone(), o));
        }
        osub.push((cvars[nm].clone(), vv.clone()));
        let k0 = Term::app(&Term::var(&format!("k{site}"), Type::fun(num.clone(), num.clone()))?, &crate::arith::mk_numeral(0)?)?;
        ksub.push((cvars[nm].clone(), k0));
        let inst = |t: &Term, m: &[(Term, Term)]| -> Res<Term> {
            let mut t = t.clone();
            for (a, b) in m {
                t = replace_sub(&t, a, b)?;
            }
            Ok(t)
        };
        let posts: Vec<String> = cprems[..stars_at].iter().map(|p| inst(p, &osub).map(|t| show(&t))).collect::<Res<_>>()?;
        let reqs: Vec<Term> = prems[hold_at + 3..prems.len() - 1].iter().filter_map(|p| inst(p, &sub).ok()).collect();
        let et = show(&inst(&cprems[0], &ksub)?);
        let ex = match os.is_empty() {
            true => String::new(),
            false => format!("?{}. ", os.join(" ")),
        };
        let post = format!("\\v zs. {ex}zs = {} /\\ {}", list_text(&zl), posts.iter().map(|p| format!("({p})")).collect::<Vec<_>>().join(" /\\ "));
        let window = if guarded() {
            let mut fields = Vec::new();
            if let Some(th) = self.thms.get(&format!("pel_{c}_window_def")) {
                descriptor_lengths(th.concl(), &mut fields);
            }
            let mut setup = String::from("intro1; intro1\n");
            for (i, (base, slot)) in fields.iter().enumerate() {
                let j = chain.iter().position(|x| reg(&x.1) == Some(*base)).ok_or("sep: missing read window header")?;
                let pt = &mine[j];
                let (a, n, seq) = (&pt.base, &pt.len, &pt.seq);
                let b = wrap(a);
                let full = format!("pcat ({}) ({})",list_text(&ys),list_text(&ws));
                setup += &format!("have held{i} \"load 8 heap ({b} + 8 * {slot}) = sq_at {} {slot}\" {{ apply rheld_word \"{full}\" \"{j}\" \"{a}\" \"{n}\" \"{seq}\" \"{slot}\" \"U\" \"V\" \"heap\" >> {{ assumption | {{ simp [pcat_def, pnth_def] }} | arith }} }}\n",wrap(seq));
                setup += &format!("have value{i} \"load 8 heap ({b} + {}) = sq_at {} {slot}\" {{ revert held{i}; simp [] }}\n", slot * 8, wrap(seq));
            }
            let rewrite = (0..fields.len()).map(|i| format!("value{i}, ")).collect::<String>();
            format!("{setup}simp [rlive_def, rpick_def, pel_{c}_window_def, {rewrite}{UPD}]; intro1; take \"allowed\"; cases allowed >> {{ diffs; arith }}")
        } else {
            String::new()
        };
        let mut args: Vec<String> = vec![];
        for y in &mine {
            args.extend([y.base.clone(), y.len.clone(), y.seq.clone()]);
        }
        args.extend([list_text(&rest), "U".to_string(), "V".to_string()]);
        args.extend(scalars);
        let _ = (&wsv, &vars);
        let argt: String = args.iter().map(|a| format!(" \"{a}\"")).collect();
        let wz: Vec<Pt> = ys.iter().enumerate().map(|(j, y)| Pt { seq: format!("w{j}"), ..y.clone() }).collect();
        let wsn: Vec<String> = (0..nm).map(|j| format!("\"w{j}\"")).collect();
        let post_ex = match nm {
            0 => "conjs >> { simp [] | assumption }".to_string(),
            _ => format!("exists {}; conjs >> {{ simp [] | assumption }}", wsn.join(" ")),
        };
        let sp = &d.sp;
        let rq = format!("pel_{c}_requires_def, pel_{c}_requiresd_def");
        let rq: String = rq.split(", ").filter(|n| self.thms.contains_key(*n)).collect::<Vec<_>>().join(", ");
        let req_specs = match sp.trim().is_empty() {
            true => String::new(),
            false => {
                let each = "assumption | hfrw | { hfrw; arith } | arith";
                format!("{{ unfold [{rq}, {sp}diff_cancel]; conjs >> {{ {each} | {{ conjs >> {{ {each} }} }} }} }} | {{ unfold [{rq}, {sp}diff_cancel]; simp [{UPD}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ diffs; arith }} | {{ focus [h]; auto [sq_at_put_if] }} }} }} | ")
            }
        };
        let folded = match rq.is_empty() {
            true => String::new(),
            false => {
                let each = "assumption | hfrw | { hfrw; assumption } | { hfrw; arith } | arith | { cells; { assumption | arith } }";
                let open = match sp.trim().is_empty() {
                    true => String::new(),
                    false => format!(" | {{ unfold [{sp}diff_cancel]; conjs >> {{ {each} | insts }} }} | {{ unfold [{sp}diff_cancel]; simp [{UPD}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ diffs; arith }} | insts }} }}"),
                };
                format!("{{ once {{ unfold [{rq}] }}; conjs >> {{ {each}{open} | insts }} }} | ")
            }
        };
        let open = if crate::fragments::defer_implications() {
            format!("{{ simp [{UPD}]; {{ assumption | arith | {{ diffs; arith }} }} }} | arith | {{ diffs; arith }} | {folded}")
        } else {
            format!("arith | {{ diffs; arith }} | {folded}{{ simp [{UPD}]; {{ assumption | arith | {{ diffs; arith }} }} }} | ")
        };
        let use_ = format!(
            "apply {lemma}{argt} >> {{ assumption | {open}{{ unfold [{rq}]; simp [{UPD}]; brief {{ auto }} }} | {{ unfold [{rq}]; simp [{UPD}, sq_at_put_if, sq_len_put] }} | {{ unfold [{rq}]; simp [{UPD}, sq_at_put_if, sq_len_put]; brief {{ auto }} }} | {{ unfold [{rq}]; simp_all [holds_stars, all_ok_def, pok_def, {UPD}]; parts }} | {{ unfold [{rq}, {sp}diff_cancel]; simp [{UPD}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ diffs; arith }} }} }} | {{ unfold [{rq}]; simp [{UPD}, sq_at_put_if, sq_len_put]; conjs >> {{ arith | {{ focus [h]; brief {{ auto [sq_at_put_if] }} }} }} }} | {req_specs}{{ unfold [{rq}]; simp_all [holds_stars, all_ok_def, pok_def, {UPD}]; brief {{ auto }} }} | {{ intro; exists \"{}\"; split {{ {post_ex} }} {{ assumption }} }} }}",
            list_text(&wz)
        );
        let zalt = format!("repeat {{ rewrite [pcat_def] }}; intro; {}", match zs.len() {
            1 => use_.clone(),
            m => format!("unfold [{}]; {}", if extended { "pick8_def" } else { "pick_def" }, select(idx, m, &use_)),
        });
        let mut std = vec![
            "{ simp [pcat_def] }".to_string(),
            "assumption".to_string(),
            format!("{{ simp [{UPD}]; {{ arith | {{ diffs; arith }} }} }}"),
            "{ apply wadd_small; arith }".to_string(),
            format!("{{ simp [pickm_def, {writes}{UPD}, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; brief {{ auto }} }}"),
        ];
        if nm == 0 {
            std.insert(2, format!("{{ simp [pickm_def, {writes}owned_def] }}"));
        }
        if let Some(w) = self.dr_wcases(&c, &writes) {
            std.insert(2, w);
        }
        if chain.is_empty() {
            std.push(format!("{{ simp [pickm_def, {writes}owned_def, lens_def, {UPD}, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def] }}"));
        }
        std.push(format!("{{ intro1; take \"wq\"; simp_at wq [pickm_def, {writes}owned_def, lens_def, {UPD}, diff_cancel2]; simp [feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def, diff_cancel2]; {{ arith | {{ diffs; arith }} | casearith }} }}"));
        let std = format!("{{ {} }}", std.join(" | "));
        let std = if extended { std.replace("pickm_def", "pickm8_def") } else { std };
        let (q, n) = super::sep::split_pc(&pc);
        let p1 = format!("{} + {}", show(&q), n + 4);
        let mut cargs = vec![list_text(&ys), list_text(&ws), post, show(&qc), show(&mn), show(&mm), show(&mz)];
        cargs.extend(ml.iter().map(show));
        cargs.extend([p1, x.to_string()]);
        let call = Step { lemma: "cs_callp".into(), args: cargs, side: String::new() };
        let ens_defs: Vec<String> = [format!("pel_{c}_ensures_def"), format!("pel_{c}_ensuresd_def")].into_iter().filter(|n| self.thms.contains_key(n)).collect();
        let intro = format!(
            "intro_as \"k{site}\" \"zf{site}\" \"cf{site}\" \"zs{site}\" \"s{site}\"; intro\n\
             have ez{site} \"zs{site} = {}\" {{ assumption }}\n\
             have et{site} \"{et}\" {{ assumption }}\n\
             unfold_at et{site} [{}]\n\
             rewrite [ez{site}, pcat_def]",
            list_text(&zl),
            ens_defs.iter().cloned().chain(["sq_put_fold".to_string()]).chain((0..views.len()).map(|i| format!("cv{site}x{i}"))).collect::<Vec<_>>().join(", ")
        );
        let mut after = zl.clone();
        after.extend(ws.iter().cloned());
        let mut back = vec![];
        lens(&after, zl.len(), &mut back);
        back.extend(unsplit(&mut after, &splits)?);
        let _ = stack;
        self.steps(g, &pre, &what, &mut |g1| lab(None, "callrule", || {
            let cargs: Vec<Arg> = call.args.iter().map(|a| Arg::Str(a.clone())).collect();
            self.apply_named(g1, &on("cs_callp"), &cargs, &mut |sub| {
                if tri_core(&sub.concl) {
                    let mut augmented = sub.clone();
                    for (i, th) in views.iter().enumerate() {
                        augmented.asms.push((format!("cv{site}x{i}"), th.concl().clone()));
                    }
                    let mut result = lab(None, "intro", || self.seq_k(&augmented, &intro, &mut |s2| lab(None, "chain", || self.dr_add(s2, self.dr_chain(s2), &mut |s4| lab(None, "back", || self.steps(s4, &back, &what, &mut |s3| lab(None, "go", || self.dr_go(s3, k)))))))).map_err(|e| if e.starts_with("sep:") { e } else { format!("sep: {what}: after the call: {e}") })?;
                    for th in views.iter().rev() {
                        result = prove_hyp(th, &result)?;
                    }
                    return Ok(result);
                }
                if dry() {
                    return fake(&sub.concl);
                }
                if self.instruction_premise(&sub.concl) {
                    return Thm::assume(&sub.concl);
                }
                if guarded() && has_const(&sub.concl, "rlive") {
                    return self.lscript(sub, &sub.concl, &window)
                        .map_err(|e| format!("callee read outside the accessible area: {e}"));
                }
                let holds = open_quant("!", &sub.concl).is_some_and(|(_, b)| dest_binary("==>", &b).is_some_and(|(a, _)| is_const(&strip_app(&a).0, "holds")));
                match holds {
                    true => lab(None, "requires", || self.oblige(sub, &sub.concl, &zalt, super::sep::split_pc(&pc).1, &format!("the requires of {c} at this call"))).map_err(|e| {
                        if let Ok(path) = std::env::var("PEL_DR_DUMP") {
                            let _ = std::fs::write(path, format!("{}\n\n{}", g1.show(), sub.show()));
                        }
                        let open = format!("once {{ unfold [{rq}] }}; once {{ simp [{UPD}, sq_at_put_if, sq_len_put] }}; ");
                        let plain = folded.trim_end().trim_end_matches('|').to_string();
                        let first = reqs.iter().find_map(|r| {
                            let e = self.lscript(g1, r, &plain).err()?;
                            let line = e.lines().rev().find(|l| l.trim_start().starts_with("|- "))?;
                            Some(line.trim_start().trim_start_matches("|- ").chars().take(700).collect::<String>())
                        });
                        let which = first.or_else(|| reqs.iter().find_map(|r| self.dr_which(g1, r, &open)));
                        match which {
                            Some(w) => format!("sep: {what}: what {c} requires does not follow from what is known here\n  condition: {w}\n  {e}"),
                            None => format!("sep: {what}: what {c} requires does not follow from what is known here\n  {e}"),
                        }
                    }),
                    false => lab(None, "conds", || self.script(sub, &sub.concl, "assumption").or_else(|_| self.lscript(sub, &sub.concl, &std)).or_else(|e| {
                        let mut less = sub.clone();
                        less.asms.retain(|(n, _)| !viewed(n.as_ref()));
                        match less.asms.len() < sub.asms.len() {
                            true => self.lscript(&less, &sub.concl, &std).map_err(|_| e),
                            false => Err(e),
                        }
                    })).map_err(|e| format!("sep: {what}: a condition of the call rule does not follow\n  condition: {}\n  {e}", show(&sub.concl).chars().take(400).collect::<String>())),
                }
            })
            .map_err(|e| if e.starts_with("sep:") { e } else { format!("sep: {what}: the call rule does not apply: {e}") })
        }))
    }

    fn dr_wcases(&self, c: &str, writes: &str) -> Option<String> {
        let def = self.thms.get(&format!("pel_{c}_writes_def"))?;
        let text = show(def.concl());
        let at = text.find("owned (")? + 7;
        let inner = &text[at..text.find(" (lens r)")?];
        let mut pairs = vec![];
        let mut rest = inner;
        while let Some(i) = rest.find(") ") {
            let mut it = rest[i + 2..].split([' ', ')']);
            let (Some(k), Some(t)) = (it.next(), it.next()) else { break };
            if let Ok(k) = k.parse::<usize>() {
                pairs.push((k, t.to_string()));
            }
            rest = &rest[i + 2..];
        }
        if !inner.contains("(\\y. Dead)") {
            return None;
        }
        let mut text = "Dead".to_string();
        for (k, t) in &pairs {
            text = format!("if x = {k} then {t} else {text}");
        }
        let mut body = format!("have u \"({text}) = Unique\" {{ assumption }}; simp_at u []");
        for (k, t) in pairs.iter() {
            let case = match t.as_str() {
                "Unique" => format!("have xk \"x = {k}\" {{ assumption }}; {{ {{ simp_on \"x\" [xk]; rewrite [xk]; simp []; {{ arith | {{ diffs; arith }} }} }} | {{ simp_all [xk]; {{ arith | {{ simp []; {{ arith | {{ diffs; arith }} }} }} }} }} | {{ subst_at xk; rewrite [xk]; simp []; {{ arith | {{ diffs; arith }} | brief {{ auto }} }} }} | {{ rewrite [xk]; simp []; {{ arith | {{ diffs; arith }} | brief {{ auto }} }} }} }}"),
                _ => format!("have xk \"x = {k}\" {{ assumption }}; have u \"({text}) = Unique\" {{ assumption }}; simp_at u [xk]"),
            };
            body = format!("cases \"x = {k}\" {{ {case} }} {{ {body} }}");
        }
        Some(format!("{{ intro1; take \"wq\"; simp_at wq [pickm_def, {writes}owned_def, lens_def, {UPD}]; simp [feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; {body} }}"))
    }
}

#[test]
fn only_plain_instructions_and_jumps_continue_a_straight_path() {
    assert_eq!(straight("Ret", None), Some(0));
    assert_eq!(straight("Mov", Some(3)), Some(4));
    assert_eq!(straight("Branch", Some(36)), Some(36));
    assert_eq!(straight("Branch", Some(18446744073709551372)), Some(18446744073709551372));
    for (op, last) in [("Branch", Some(0)), ("Branch", Some(6)), ("Branch", None), ("Blr", Some(29)), ("Cbz", Some(16)), ("Bne", Some(16))] {
        assert_eq!(straight(op, last), None);
    }
}

#[test]
fn symbolic_slices_are_cut_from_the_largest_offset_first() {
    let order = |terms: &[&str]| partition_order(&terms.iter().map(|s| lin(s)).collect::<Vec<_>>());
    assert_eq!(order(&["p", "p + k", "p + k + m"]), [2, 1, 0]);
    assert_eq!(order(&["p + 8 * k", "p", "p + 8 * k + 8"]), [2, 0, 1]);
    assert_eq!(order(&["p", "q", "p"]), [0, 1, 2]);
    assert_eq!(order(&["p + m", "p + k", "p"]), [0, 1, 2]);
    assert_eq!(order(&["p + 1", "p", "p + 1", "q"]), [0, 1, 2, 3]);
    assert_eq!(order(&["p", "p + 32"]), [0, 1]);
    assert_eq!(order(&["p + 1", "p", "p + k + 1", "q"]), [2, 0, 1, 3]);
}

#[test]
fn word_offsets_preserve_every_symbolic_coefficient() {
    let delta = |addr: &str| lin(addr).add(&lin("r 0"), -1).word_offset();
    assert_eq!(delta("r 0 + (r 3 + 1) * 8"), Some(lin("r 3 + 1")));
    assert_eq!(delta("r 0 + 16 * i + 8 * n + 32"), Some(lin("2 * i + n + 4")));
    assert_eq!(delta("r 0"), Some(lin("0")));
    for addr in ["r 0 + i * 4", "r 0 + 8 * n + 1", "8 * n", "r 0 + n"] {
        assert_eq!(delta(addr), None);
    }
}

#[test]
fn word_offsets_compose_stride_and_element_size() {
    let delta = |expr: &str| lin(expr).add(&lin("r 4"), -1).word_offset();
    let shifted = lin("8 * DIFF (sq_at s_v 0) 1");
    for addr in ["r 4 + DIFF (sq_at s_v 0) 1 * 8 * 8", "r 4 + 8 * DIFF (sq_at s_v 0) 1 * 8"] {
        assert_eq!(delta(addr), Some(shifted.clone()));
    }
    assert_eq!(delta("r 4 + (i + j) * 2 * 4"), Some(lin("i + j")));
    assert_eq!(delta("r 4 + 2 * 3 * 8"), Some(lin("6")));
    assert_eq!(delta("r 4 + 2 * 3 * i"), None);
    assert_eq!(delta("r 4 + 8 * i * k"), None);
    assert_eq!(delta("r 1 + 8 * i * 8"), None);
    for v in [format!("{} * 8 * i", i128::MAX), format!("8 * ({} * i)", i128::MAX)] {
        assert_eq!(lin(&v), Lin::atom(&v));
    }
}

#[test]
fn word_offsets_preserve_the_source_of_loaded_addresses() {
    let data = lin("sq_at header 0");
    let delta = |addr: &str| lin(addr).add(&data, -1).word_offset();
    assert_eq!(delta("sq_at header 0 + 8 * (i + 1)"), Some(lin("i + 1")));
    assert_eq!(delta("8 * sq_at header 1 + (sq_at header 0)"), Some(lin("sq_at header 1")));
    assert_eq!(delta("sq_at (sq_put header 0 y) 0 + 8 * i"), None);
    assert_eq!(delta("sq_at header 3 + 8 * i"), None);
    assert!(!same("sq_at header 0", "sq_at (sq_put header 1 used) 0"));
    assert!(!same("load 8 h a", "load 8 h1 a"));
}

#[test]
fn delayed_closing_uses_the_saved_names_and_the_same_goals() -> Res<()> {
    let ctx = Context::new()?;
    let truth = crate::syntax::term("T")?;
    let mut g = Goal { asms: vec![("h".into(), truth.clone())].into(), concl: truth };
    for names in ["", "spec_a, spec_b"] {
        let short = parsed(&format!("sep_close [{names}]"))?;
        let replay = parsed(&written(&short.commands))?;
        let expanded = parsed(&ctx.expand_deep(names, None))?;
        let expected = ctx.run(&g, &expanded.commands)?;
        assert_eq!(ctx.run(&g, &replay.commands)?.statement(), expected.statement());
    }
    g.concl = crate::syntax::term("F")?;
    let short = parsed("sep_close []")?;
    assert!(ctx.run(&g, &short.commands).is_err());
    Ok(())
}

#[test]
fn equation_cache_follows_the_active_context() -> Res<()> {
    let first = Context::new()?;
    let second = Context::new()?;
    let push = |ctx: &Context| DRV.with_borrow_mut(|stack| stack.push(std::rc::Rc::new(Drv {
        owner: std::ptr::from_ref(ctx) as usize, ..Default::default()
    })));
    assert!(equations(&first).is_none());
    push(&first);
    let cache = equations(&first).unwrap();
    assert!(equations(&second).is_none());
    push(&second);
    assert!(equations(&first).is_none());
    assert!(!std::rc::Rc::ptr_eq(&cache, &equations(&second).unwrap()));
    DRV.with_borrow_mut(|stack| stack.pop());
    assert!(std::rc::Rc::ptr_eq(&cache, &equations(&first).unwrap()));
    DRV.with_borrow_mut(|stack| stack.pop());
    assert!(equations(&first).is_none());
    Ok(())
}

#[test]
fn view_normalization_distinguishes_the_order_of_slice_and_write() -> Res<()> {
    let mut script = crate::script::Script::new()?;
    for theory in [include_str!("../theories/bool.thy"), include_str!("../theories/num.thy")] {
        script.load(theory)?;
    }
    script.load("define sq_at (s:num -> num) i = s i;\n\
        define sq_len (s:num -> num) = s 0;\n\
        define sq_sub (s:num -> num) a b = \\i. s (a + i);\n\
        define sq_put (s:num -> num) i (v:num) = \\j. if i = j then v else s j;")?;
    for (text, expected) in [
        ("sq_len (sq_sub s a b) <= c", true),
        ("sq_len s = b", false),
        ("v = sq_at (sq_sub (sq_put s a v) b c) i", true),
        ("sq_at (sq_put (sq_sub s b c) a v) i < n", false),
        ("sq_at (sq_sub s b c) i = sq_at (sq_put s a v) i", false),
        ("!i. sq_at (sq_sub (sq_put s a v) b c) i = x", false),
    ] {
        assert_eq!(reads_view(&term(text)?), expected, "{text}");
    }
    Ok(())
}

#[test]
fn instruction_index_separates_contexts_and_exact_machine_facts() -> Res<()> {
    let source = Context::new()?;
    let other = Context::new()?;
    let ty = Type::fun(Type::bool(), Type::bool());
    let f = Term::var("f", ty.clone())?;
    let p = term("T")?;
    let q = term("F")?;
    let at = Term::app(&f, &p)?;
    let g_at = Term::app(&Term::var("g", ty)?, &p)?;
    let actual = Term::eq(&at, &p)?;
    let mismatch = Term::eq(&at, &q)?;
    let external = Term::eq(&g_at, &q)?;
    let mut input = Goal {
        asms: vec![("given".into(), actual.clone()), ("unrelated".into(), external.clone())].into(),
        concl: actual.clone(),
    };
    for fact in [&actual, &mismatch] {
        let mut ambiguous = input.clone();
        ambiguous.asms.push(("repeat".to_string(), fact.clone()));
        assert!(extract_code(&mut ambiguous, &f).is_empty());
        assert_eq!(ambiguous.asms.len(), 3);
    }
    let code = extract_code(&mut input, &f);
    assert_eq!(input.asms.len(), 1);
    assert_eq!(input.asms[0].1, external);
    let push = |ctx: &Context| DRV.with_borrow_mut(|stack| stack.push(std::rc::Rc::new(Drv {
        owner: std::ptr::from_ref(ctx) as usize, code: code.clone(), ..Default::default()
    })));
    assert_eq!(source.instruction_at(&input, &at), None);
    push(&source);
    assert!(source.instruction_premise(&actual));
    assert!(!source.instruction_premise(&mismatch));
    assert!(!source.instruction_premise(&external));
    assert_eq!(source.instruction_at(&input, &at), Some(p.clone()));
    assert_eq!(source.instruction_at(&input, &g_at), Some(q.clone()));
    assert_eq!(other.instruction_at(&input, &at), None);
    assert_eq!(source.instruction_at(&input, &Term::app(&f, &q)?), None);
    push(&other);
    assert!(!source.instruction_premise(&actual));
    DRV.with_borrow_mut(|stack| stack.pop());
    assert!(source.instruction_premise(&actual));
    DRV.with_borrow_mut(|stack| stack.pop());
    assert_eq!(source.instruction_at(&input, &at), None);
    Ok(())
}

#[cfg(test)]
mod mark_tests {
    use super::*;

    #[test]
    fn lemma_phases_keep_the_full_search_available() {
        let first = mark_lemma("assoc", "spec_f_def", MarkPhase::Basic);
        let middle = mark_lemma("assoc", "spec_f_def", MarkPhase::Close);
        let full = mark_lemma("assoc", "spec_f_def", MarkPhase::Full);
        for rule in ["apply lemma_assoc", "intro1", "hfrw", "sq_len_put"] {
            assert!(first.contains(rule) && full.contains(rule));
        }
        for rule in ["close", "unfold [spec_f_def]", "brief { auto"] {
            assert!(!first.contains(rule) && full.contains(rule));
        }
        assert!(middle.contains("close") && middle.contains("unfold [spec_f_def]"));
        assert!(!middle.contains("brief { auto"));
        assert!(parsed(&(first + "assumption")).is_ok());
        assert!(parsed(&(middle + "assumption")).is_ok());
        assert!(parsed(&(full + "assumption")).is_ok());
    }
}
