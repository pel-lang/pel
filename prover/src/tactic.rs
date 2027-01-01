use crate::derive::*;
use crate::meson;
use crate::simp::{basic_rules, match_term, taut, Match, Simp};
use crate::syntax::{is_const, show, term, term_in, Input, Parser, Tok, Tokens};
use crate::Res;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::Thm;
use std::collections::BTreeMap;

#[path = "facts.rs"]
mod facts;
pub use facts::{Facts, Reads};
#[path = "scripts.rs"]
mod scripts;
pub use scripts::Scripts;
#[path = "direct.rs"]
mod direct;
#[path = "shifted.rs"]
mod shifted;
#[path = "sepmark.rs"]
mod sepmark;
#[path = "reflect.rs"]
mod reflect;
#[path = "sep.rs"]
mod sep;
#[path = "sepdrive.rs"]
mod sepdrive;
#[path = "sepview.rs"]
mod sepview;
#[path = "sepfast.rs"]
mod sepfast;
#[path = "relevant.rs"]
mod relevant;
#[path = "sepgoal.rs"]
mod sepgoal;
#[path = "sepregs.rs"]
mod sepregs;

mod assumptions;
pub use assumptions::Assumptions;

#[derive(Clone)]
pub struct Goal {
    pub asms: Assumptions,
    pub concl: Term,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Arg {
    Id(String),
    Str(String),
    List(Vec<String>),
}

#[derive(Clone, Debug)]
pub enum Cmd {
    Tac(String, Vec<Arg>, usize),
    Then(Box<Cmd>, Box<Cmd>),
    Or(Box<Cmd>, Box<Cmd>, u64),
    Repeat(Vec<Cmd>),
    Once(Vec<Cmd>),
    Block(Vec<Cmd>),
    Label(String, Vec<Cmd>),
    Brief(Vec<Cmd>),
}

type Next<'a> = &'a mut dyn FnMut(&Goal) -> Res<Thm>;

pub fn written(cmds: &[Cmd]) -> String {
    let mut out = String::new();
    write_all(cmds, &mut out);
    out
}

fn write_all(cmds: &[Cmd], out: &mut String) {
    for (i, c) in cmds.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        write_one(c, out);
    }
}

fn write_one(c: &Cmd, out: &mut String) {
    let mut block = |head: &str, b: &[Cmd]| {
        out.push_str(head);
        out.push_str("{ ");
        write_all(b, out);
        out.push_str(" }");
    };
    match c {
        Cmd::Repeat(b) => block("repeat ", b),
        Cmd::Once(b) => block("once ", b),
        Cmd::Block(b) => block("", b),
        Cmd::Label(t, b) => block(&format!("label \"{t}\" "), b),
        Cmd::Brief(b) => block("brief ", b),
        Cmd::Or(a, b, _) => {
            match **a {
                Cmd::Tac(..) | Cmd::Block(_) => write_one(a, out),
                _ => block("", std::slice::from_ref(a)),
            }
            out.push_str("\n| ");
            write_one(b, out);
        }
        Cmd::Then(a, b) => {
            write_one(a, out);
            out.push_str(" >> ");
            write_one(b, out);
        }
        Cmd::Tac(name, args, _) => {
            out.push_str(name);
            for a in args {
                match a {
                    Arg::Id(s) => {
                        out.push(' ');
                        out.push_str(s);
                    }
                    Arg::Str(s) => {
                        out.push_str(" \"");
                        out.push_str(s);
                        out.push('"');
                    }
                    Arg::List(l) => {
                        out.push_str(" [");
                        for (i, x) in l.iter().enumerate() {
                            if i > 0 {
                                out.push_str(", ");
                            }
                            out.push_str(x);
                        }
                        out.push(']');
                    }
                }
            }
        }
    }
}

thread_local! {
    static FAILED: std::cell::RefCell<std::collections::HashSet<(u64, u64)>> = std::cell::RefCell::new(Default::default());
    static WINNERS: std::cell::RefCell<(u64, std::collections::HashMap<(u64, u64), usize>)> = std::cell::RefCell::new(Default::default());
    static BARE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static CLAUSE: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    static RECENT: std::cell::RefCell<(u64, std::collections::HashMap<u64, Vec<usize>>)> = std::cell::RefCell::new(Default::default());
    static BRIEF: std::cell::Cell<u64> = const { std::cell::Cell::new(12) };
}

pub(crate) fn brief_part(n: u64) -> u64 {
    BRIEF.with(|b| b.replace(n))
}

pub(crate) fn try_order() -> bool {
    crate::request::search().order
}

pub(crate) fn pruning() -> bool {
    try_order() && sepdrive::driving()
}

fn glance_part() -> Option<u64> {
    match crate::request::var("PEL_GLANCE").ok().and_then(|v| v.parse::<u64>().ok()) {
        Some(0) => None,
        Some(n) => Some(n),
        None => Some(240),
    }
}

fn shape_key(t: &Term) -> u64 {
    use std::hash::{Hash, Hasher};
    fn inner(t: &Term) -> Term {
        match t.kind() {
            Kind::App(f, x) if is_const(f, "!") => match x.kind() {
                Kind::Abs(_, b) => inner(b),
                _ => t.clone(),
            },
            _ => t.clone(),
        }
    }
    fn heads(t: &Term, depth: u32, h: &mut std::collections::hash_map::DefaultHasher) {
        let (f, args) = crate::syntax::strip_app(t);
        match f.kind() {
            Kind::Const(c) => (0u8, c).hash(h),
            Kind::Var(_) => 1u8.hash(h),
            Kind::Bound(_) => 2u8.hash(h),
            Kind::Abs(..) => 3u8.hash(h),
            Kind::App(..) => 4u8.hash(h),
        }
        args.len().hash(h);
        if depth > 0 {
            for x in &args {
                heads(x, depth - 1, h);
            }
        }
    }
    let mut h = std::collections::hash_map::DefaultHasher::new();
    heads(&inner(t), 2, &mut h);
    h.finish()
}

fn after_call(t: &Term) -> bool {
    let mut body = t.clone();
    let mut bound = false;
    while let Some((_, b)) = open_quant("!", &body) {
        body = b;
        bound = true;
    }
    bound && dest_binary("==>", &body).is_some_and(|(a, _)| match crate::syntax::strip_app(&a).0.kind() {
        Kind::Const(c) => c.starts_with("pel_") && c.contains("_ensures"),
        _ => false,
    })
}

fn deciding(text: &str) -> bool {
    text.split(|c: char| c.is_whitespace() || "{}|;".contains(c)).filter(|w| !w.is_empty()).all(|w| ["arith", "arith_linear", "diffs", "conjs", "assumption", "norms", ">>", "[WORD_def]"].contains(&w))
}

fn atoms(t: &Term, out: &mut Vec<Term>) {
    const OPS: [&str; 22] = ["+", "*", "DIFF", "DIV", "MOD", "<", "<=", "=", "~", "/\\", "\\/", "==>", "!", "?", "SUC", "BIT0", "BIT1", "0", "T", "F", "COND", "EXP"];
    let (h, args) = crate::syntax::strip_app(t);
    match h.kind() {
        Kind::Const(c) if OPS.contains(&&**c) => {}
        Kind::Const(_) if args.is_empty() => return,
        Kind::Abs(_, b) => {
            atoms(b, out);
        }
        Kind::Bound(_) => {}
        _ => {
            if t.is_closed() && crate::arith::dest_numeral(t).is_none() && !out.contains(t) {
                out.push(t.clone());
            }
        }
    }
    for x in &args {
        atoms(x, out);
    }
}

fn atoms_of(t: &Term) -> std::rc::Rc<Vec<Term>> {
    thread_local! {
        static ATOMS: std::cell::RefCell<pel_hol::term::FxMap<Term, std::rc::Rc<Vec<Term>>>> = Default::default();
    }
    if let Some(a) = ATOMS.with_borrow(|m| m.get(t).cloned()) {
        return a;
    }
    let mut out = vec![];
    atoms(t, &mut out);
    let out = std::rc::Rc::new(out);
    ATOMS.with_borrow_mut(|m| {
        if m.len() > 100_000 {
            m.clear();
        }
        m.insert(t.clone(), out.clone());
    });
    out
}

fn numeric_fact(t: &Term) -> bool {
    if let Some((a, b)) = dest_binary("/\\", t) {
        return numeric_fact(&a) || numeric_fact(&b);
    }
    let inner = dest_unary("~", t).unwrap_or_else(|| t.clone());
    if is_const(&inner, "F") {
        return true;
    }
    match inner.dest_eq() {
        Some((a, _)) => *a.ty() == crate::arith::num(),
        None => dest_binary("<", &inner).or_else(|| dest_binary("<=", &inner)).is_some(),
    }
}

fn relevant_key(g: &Goal, concl: &Term, text: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut reach: std::collections::HashSet<Term> = atoms_of(concl).iter().cloned().collect();
    let hyps: Vec<(&Term, std::rc::Rc<Vec<Term>>)> = g.asms.iter().filter(|(_, t)| numeric_fact(t)).map(|(_, t)| (t, atoms_of(t))).collect();
    let mut taken = vec![false; hyps.len()];
    loop {
        let mut grew = false;
        for (i, (_, a)) in hyps.iter().enumerate() {
            if !taken[i] && (a.is_empty() || a.iter().any(|x| reach.contains(x))) {
                taken[i] = true;
                grew = true;
                reach.extend(a.iter().cloned());
            }
        }
        if !grew {
            break;
        }
    }
    let mut h = std::collections::hash_map::DefaultHasher::new();
    text.hash(&mut h);
    concl.hash(&mut h);
    for (i, (t, _)) in hyps.iter().enumerate() {
        if taken[i] {
            t.hash(&mut h);
        }
    }
    h.finish()
}

thread_local! {
    static HOPELESS: std::cell::RefCell<(u64, std::collections::HashSet<u64>)> = std::cell::RefCell::new(Default::default());
}

fn numerals(t: &Term) -> Term {
    thread_local! {
        static SEEN: std::cell::RefCell<pel_hol::term::FxMap<Term, Term>> = Default::default();
    }
    fn go(t: &Term, seen: &mut pel_hol::term::FxMap<Term, Term>) -> Term {
        let Kind::App(f, x) = t.kind() else { return t.clone() };
        if let Some(n) = seen.get(t) {
            return n.clone();
        }
        let (nf, nx) = (go(f, seen), go(x, seen));
        let out = match (nf.kind(), crate::arith::dest_numeral(&nx)) {
            (Kind::App(op, a), Some(y)) => match (op.kind(), crate::arith::dest_numeral(a)) {
                (Kind::Const(c), Some(x)) if &**c == "+" => x.checked_add(y),
                (Kind::Const(c), Some(x)) if &**c == "*" => x.checked_mul(y),
                _ => None,
            },
            _ => None,
        };
        let out = match out.and_then(|v| crate::arith::mk_numeral(v).ok()) {
            Some(n) => n,
            None if nf == *f && nx == *x => t.clone(),
            None => Term::app(&nf, &nx).unwrap_or_else(|_| t.clone()),
        };
        if seen.len() > 200_000 {
            seen.clear();
        }
        seen.insert(t.clone(), out.clone());
        out
    }
    SEEN.with_borrow_mut(|seen| go(t, seen))
}

fn numeral_conv(t: &Term) -> Res<Option<Thm>> {
    let Kind::App(f, x) = t.kind() else { return Ok(None) };
    if numerals(t) == *t {
        return Ok(None);
    }
    let th = match (numeral_conv(f)?, numeral_conv(x)?) {
        (None, None) => Thm::refl(t)?,
        (Some(a), None) => ap_thm(&a, x)?,
        (None, Some(b)) => ap_term(f, &b)?,
        (Some(a), Some(b)) => Thm::comb(&a, &b)?,
    };
    let now = rhs(&th)?;
    match crate::arith::eval(&now)? {
        Some(e) if crate::arith::dest_numeral(&rhs(&e)?).is_some() => Ok(Some(Thm::trans(&th, &e)?)),
        _ => Ok(Some(th)),
    }
}

fn numeral_assumption(g: &Goal) -> Option<Res<Thm>> {
    let want = numerals(&g.concl);
    let (_, t) = g.asms.iter().rev().find(|(_, t)| numerals(t) == want)?;
    Some((|| {
        let hyp = Thm::assume(t)?;
        let hyp = match numeral_conv(t)? {
            Some(eq) => Thm::eq_mp(&eq, &hyp)?,
            None => hyp,
        };
        match numeral_conv(&g.concl)? {
            Some(eq) => Thm::eq_mp(&sym(&eq)?, &hyp),
            None => Ok(hyp),
        }
    })())
}

fn sequence(alts: &[&Cmd], won: Option<usize>, light: bool) -> Vec<usize> {
    let mut order: Vec<usize> = (0..alts.len()).collect();
    order.sort_by_key(|&i| (light && heavy(alts[i]), Some(i) != won));
    order
}

fn stops(e: &str) -> bool {
    (e.contains("out of time") && !e.starts_with("its own budget ran out")) || e.contains("[given: ") || e.contains("budget in a given proof")
}

fn joined(eb: String, ea: String, bare: bool, a: &Cmd, g: &Goal) -> String {
    match eb.split("\n  tried: ").next().unwrap_or("").contains("the address is not") {
        true if bare => format!("{ea}\n{}", g.show()),
        true => ea,
        false if std::env::var("PEL_TRIED").is_ok() && eb.matches("\n  tried: ").count() < 16 => {
            let what: String = written(std::slice::from_ref(a)).replace('\n', " ").chars().take(70).collect();
            let why: String = ea.lines().next().unwrap_or("").chars().take(220).collect();
            let goal: String = crate::syntax::show(&g.concl).chars().take(120).collect();
            format!("{eb}\n  tried: {what} ... -> {why} [on: {goal}]")
        }
        false => eb,
    }
}

type Lost = (u64, usize, std::rc::Rc<String>, Option<Goal>, String, Vec<std::rc::Rc<String>>);

thread_local! {
    static FAR: std::cell::RefCell<(usize, u64, Vec<Lost>)> = const { std::cell::RefCell::new((0, 0, vec![])) };
    static TRAIL: std::cell::RefCell<Vec<std::rc::Rc<String>>> = const { std::cell::RefCell::new(vec![]) };
}

fn trail(c: Option<(&Cmd, &Goal)>) {
    if !far_on() {
        return;
    }
    TRAIL.with_borrow_mut(|s| match c {
        Some((c, g)) => {
            let step: String = written(std::slice::from_ref(c)).replace('\n', " ").chars().take(160).collect();
            let on: String = match is_const(&crate::syntax::strip_app(&g.concl).0, "tri") {
                true => "tri ...".to_string(),
                false => show(&g.concl).chars().take(2500).collect(),
            };
            s.push(std::rc::Rc::new(format!("{step}\n   ON {on}")))
        }
        None => {
            s.pop();
        }
    });
}

fn far_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("PEL_FURTHEST").is_ok())
}

fn far_now() -> u64 {
    match far_on() {
        true => FAR.with_borrow(|s| s.1),
        false => 0,
    }
}

fn far_drop(from: u64, to: u64) {
    if far_on() {
        FAR.with_borrow_mut(|s| s.2.retain(|x| x.0 <= from || x.0 > to));
    }
}

fn further(f: impl FnOnce() -> Res<Thm>) -> Res<Thm> {
    if !far_on() {
        return f();
    }
    let before = far_now();
    FAR.with_borrow_mut(|s| s.0 += 1);
    let r = f();
    FAR.with_borrow_mut(|s| s.0 -= 1);
    if r.is_ok() {
        far_drop(before, u64::MAX);
    }
    r
}

fn onward(before: u64, failed: &std::cell::Cell<bool>, f: impl FnOnce() -> Res<Thm>) -> Res<Thm> {
    if !far_on() {
        return f();
    }
    if !failed.get() {
        far_drop(before, u64::MAX);
    }
    let r = further(f);
    if r.is_err() {
        failed.set(true);
    }
    r
}

fn far(g: &Goal, r: Res<Thm>, c: &Cmd) -> Res<Thm> {
    if let (true, Err(e)) = (far_on(), &r) {
        FAR.with_borrow_mut(|s| {
            if s.2.last().is_some_and(|x| *x.2 == *e) {
                return;
            }
            s.1 += 1;
            let step: String = written(std::slice::from_ref(c)).replace('\n', " ").chars().take(1500).collect();
            let path = TRAIL.with_borrow(|v| v.iter().rev().take(16).rev().cloned().collect());
            let record = (s.1, s.0, std::rc::Rc::new(e.clone()), Some(g.clone()), step, path);
            s.2.push(record);
            if s.2.len() > 24 {
                let old = s.2.len() - 6;
                if let Some(i) = (0..old).min_by_key(|&i| (s.2[i].1, std::cmp::Reverse(s.2[i].0))) {
                    s.2.remove(i);
                }
            }
        });
    }
    r
}

pub fn furthest() -> Vec<String> {
    FAR.with_borrow(|s| {
        let mut deep: Vec<&Lost> = s.2.iter().collect();
        deep.sort_by_key(|x| std::cmp::Reverse(x.1));
        deep.truncate(8);
        deep.sort_by_key(|x| x.0);
        deep.into_iter()
            .map(|(seq, depth, e, g, step, path)| {
                let error: String = e.chars().take(60000).collect();
                let goal = match (e.contains("|- "), g) {
                    (false, Some(g)) => format!("\n{}", g.show()),
                    (_, Some(g)) => format!("\nSTEP GOAL {}", show(&g.concl).chars().take(6000).collect::<String>()),
                    _ => String::new(),
                };
                let path: String = path.iter().map(|x| format!("\nTRAIL {x}")).collect();
                format!("FURTHEST {seq} depth {depth}: {error}{goal}\nSTEP {step}{path}")
            })
            .collect()
    })
}

fn goal_key(g: &Goal) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    g.concl.hash(&mut h);
    g.asms.len().hash(&mut h);
    for (n, t) in &g.asms {
        n.hash(&mut h);
        t.hash(&mut h);
    }
    h.finish()
}

pub(crate) fn nested(c: &Cmd) -> bool {
    labelled(c) || drives(c)
}

fn labelled(c: &Cmd) -> bool {
    match c {
        Cmd::Tac(..) => false,
        Cmd::Then(a, b) | Cmd::Or(a, b, _) => labelled(a) || labelled(b),
        Cmd::Repeat(l) | Cmd::Once(l) | Cmd::Block(l) | Cmd::Brief(l) => l.iter().any(labelled),
        Cmd::Label(..) => true,
    }
}

fn drives(c: &Cmd) -> bool {
    match c {
        Cmd::Tac(name, ..) => name == "drive",
        Cmd::Then(a, b) | Cmd::Or(a, b, _) => drives(a) || drives(b),
        Cmd::Repeat(l) | Cmd::Once(l) | Cmd::Block(l) | Cmd::Label(_, l) | Cmd::Brief(l) => l.iter().any(drives),
    }
}

fn straight(c: &Cmd) -> bool {
    match c {
        Cmd::Tac(name, ..) => name != "sep_close",
        Cmd::Then(a, b) => straight(a) && straight(b),
        Cmd::Repeat(l) | Cmd::Once(l) | Cmd::Block(l) | Cmd::Brief(l) => l.iter().all(straight),
        Cmd::Or(..) | Cmd::Label(..) => false,
    }
}

fn heavy(c: &Cmd) -> bool {
    match c {
        Cmd::Tac(name, ..) => ["decide", "meson", "auto", "paths", "direct", "by"].contains(&name.as_str()),
        Cmd::Then(a, b) | Cmd::Or(a, b, _) => heavy(a) || heavy(b),
        Cmd::Repeat(l) | Cmd::Once(l) | Cmd::Block(l) | Cmd::Brief(l) => l.iter().any(heavy),
        Cmd::Label(..) => false,
    }
}

pub(crate) struct Parsed {
    commands: std::sync::Arc<Vec<Cmd>>,
    saved: std::cell::OnceCell<crate::labels::SavedScript>,
}

pub(crate) fn parsed(text: &str) -> Res<std::rc::Rc<Parsed>> {
    thread_local! {
        static LAST: std::cell::RefCell<Option<(std::sync::Arc<str>, std::rc::Rc<Parsed>)>> = const { std::cell::RefCell::new(None) };
        static PARSED: std::cell::RefCell<std::collections::HashMap<std::sync::Arc<str>, std::rc::Rc<Parsed>>> = Default::default();
    }
    if text.len() >= 1024 {
        if let Some(found) = LAST.with_borrow(|p| p.as_ref().filter(|(source, _)| source.as_ref() == text).map(|(_, c)| c.clone())) {
            return Ok(found);
        }
    }
    if let Some(c) = PARSED.with_borrow(|p| {
        let (s, c) = p.get_key_value(text)?;
        if s.len() >= 1024 {
            LAST.replace(Some((s.clone(), c.clone())));
        }
        Some(c.clone())
    }) {
        return Ok(c);
    }
    let (source, commands) = scripts::parse(text)?;
    let cmds = std::rc::Rc::new(Parsed { commands, saved: std::cell::OnceCell::new() });
    PARSED.with(|p| {
        let mut p = p.borrow_mut();
        if p.len() > 500 {
            p.clear();
            LAST.take();
        }
        if source.len() >= 1024 {
            LAST.replace(Some((source.clone(), cmds.clone())));
        }
        p.insert(source, cmds.clone());
    });
    Ok(cmds)
}

fn mix(c: &Cmd, h: &mut std::collections::hash_map::DefaultHasher) {
    use std::hash::Hash;
    match c {
        Cmd::Tac(name, args, line) => {
            (0u8, name, line, args.len()).hash(h);
            for a in args {
                match a {
                    Arg::Id(s) => (0u8, s).hash(h),
                    Arg::Str(s) => (1u8, s).hash(h),
                    Arg::List(l) => (2u8, l).hash(h),
                }
            }
        }
        Cmd::Then(a, b) => {
            1u8.hash(h);
            mix(a, h);
            mix(b, h);
        }
        Cmd::Or(_, _, id) => (2u8, id).hash(h),
        Cmd::Repeat(l) | Cmd::Once(l) | Cmd::Block(l) | Cmd::Brief(l) => {
            let tag: u8 = match c {
                Cmd::Repeat(_) => 3,
                Cmd::Once(_) => 4,
                Cmd::Block(_) => 5,
                _ => 6,
            };
            (tag, l.len()).hash(h);
            for x in l {
                mix(x, h);
            }
        }
        Cmd::Label(t, l) => {
            (7u8, t, l.len()).hash(h);
            for x in l {
                mix(x, h);
            }
        }
    }
}

fn either(a: Cmd, b: Cmd) -> Cmd {
    use std::hash::Hasher;
    let mut h = std::collections::hash_map::DefaultHasher::new();
    mix(&a, &mut h);
    mix(&b, &mut h);
    Cmd::Or(Box::new(a), Box::new(b), h.finish())
}

#[derive(Default)]
struct Ways {
    wins: BTreeMap<u64, (usize, usize, String)>,
    heads: BTreeMap<(u64, String), (usize, usize)>,
    lost: BTreeMap<u64, f64>,
}

static WAYS: std::sync::Mutex<Option<Ways>> = std::sync::Mutex::new(None);

fn took(id: u64, side: u8, a: &Cmd, b: &Cmd, g: &Goal) {
    if let Some(w) = WAYS.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
        let row = w.wins.entry(id).or_insert_with(|| {
            let text = format!("{a:?} | {b:?}");
            (0, 0, text.chars().take(600).collect())
        });
        let head = match crate::syntax::strip_app(&g.concl).0.kind() {
            Kind::Const(n) => n.to_string(),
            Kind::Var(_) => "(variable)".to_string(),
            _ => "(other)".to_string(),
        };
        let by = w.heads.entry((id, head)).or_insert((0, 0));
        match side {
            0 => {
                row.0 += 1;
                by.0 += 1;
            }
            _ => {
                row.1 += 1;
                by.1 += 1;
            }
        }
    }
}

fn lost(id: u64, secs: f64) {
    if let Some(w) = WAYS.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
        *w.lost.entry(id).or_insert(0.0) += secs;
    }
}

pub fn ways_open() {
    *WAYS.lock().unwrap_or_else(|e| e.into_inner()) = Some(Ways::default());
}

pub fn ways_close() {
    let guard = WAYS.lock().unwrap_or_else(|e| e.into_inner());
    let Some(w) = guard.as_ref() else { return };
    if let Ok(log) = std::env::var("PEL_WAYS_LOG") {
        use std::io::Write;
        let mut text = String::new();
        for (id, (first, second, said)) in &w.wins {
            let heads: Vec<String> = w.heads.iter().filter(|((i, _), _)| i == id).map(|((_, h), (x, y))| format!("{h}:{x}/{y}")).collect();
            text += &format!("{id}\t{first}\t{second}\t{:.3}\t{}\t{said}\n", w.lost.get(id).copied().unwrap_or(0.0), heads.join(","));
        }
        for (id, secs) in w.lost.iter().filter(|(id, _)| !w.wins.contains_key(*id)) {
            text += &format!("{id}\t0\t0\t{secs:.3}\t\t\n");
        }
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(log) {
            let _ = f.write_all(text.as_bytes());
        }
    }
}

thread_local! {
    pub static BEFORE: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

fn script_commands(text: &str) -> Res<Vec<Cmd>> {
    let source = format!("{text}\nqed");
    let mut tokens = Tokens::new(&source);
    let result = commands(&mut tokens, "qed");
    tokens.finish()?;
    result
}

pub fn parse_cmds(p: &mut Parser, close: &str) -> Res<Vec<Cmd>> {
    commands(p, close)
}

fn commands(p: &mut impl Input, close: &str) -> Res<Vec<Cmd>> {
    let mut out = vec![];
    while !p.eat(close) {
        out.push(parse_cmd(p, close)?);
        while p.eat(";") {}
    }
    Ok(out)
}

fn parse_cmd(p: &mut impl Input, close: &str) -> Res<Cmd> {
    if p.eat("{") {
        let block = Cmd::Block(commands(p, "}")?);
        if p.eat("|") {
            return Ok(either(block, parse_cmd(p, close)?));
        }
        return Ok(block);
    }
    let line = p.line();
    let name = p.id()?;
    if name == "repeat" {
        p.need("{")?;
        return Ok(Cmd::Repeat(commands(p, "}")?));
    }
    if name == "once" {
        p.need("{")?;
        return Ok(Cmd::Once(commands(p, "}")?));
    }
    if name == "brief" {
        p.need("{")?;
        let block = Cmd::Brief(commands(p, "}")?);
        if p.eat("|") {
            return Ok(either(block, parse_cmd(p, close)?));
        }
        return Ok(block);
    }
    if name == "label" {
        let line = p.line();
        let text = match p.take() {
            Some(Tok::Str(s)) => s,
            other => return Err(format!("line {}: label needs a text, found {other:?}", line)),
        };
        p.need("{")?;
        let block = Cmd::Label(text, commands(p, "}")?);
        if p.eat("|") {
            return Ok(either(block, parse_cmd(p, close)?));
        }
        return Ok(block);
    }
    let mut args = vec![];
    while p.line() == line && !p.at(";") && !p.at("{") && !p.at(close) && !p.at(">>") && !p.at("|") {
        match p.take() {
            Some(Tok::Id(s)) => args.push(Arg::Id(s)),
            Some(Tok::Str(s)) => args.push(Arg::Str(s)),
            Some(Tok::Sym(s)) if s == "[" => {
                let mut list = vec![];
                while !p.eat("]") {
                    list.push(p.id()?);
                    p.eat(",");
                }
                args.push(Arg::List(list));
            }
            other => return Err(format!("line {}: unexpected {other:?}", line)),
        }
    }
    let cmd = Cmd::Tac(name, args, line);
    if p.eat("|") {
        return Ok(either(cmd, parse_cmd(p, close)?));
    }
    match p.eat(">>") {
        true => Ok(Cmd::Then(Box::new(cmd), Box::new(parse_cmd(p, close)?))),
        false => Ok(cmd),
    }
}

static ALT_DEPTH: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

impl Context {
    fn results(&self, g: &Goal, from: &str, defs: &[String]) -> Res<Option<Thm>> {
        let Some((_, held)) = g.asms.iter().find(|(n, _)| n == from) else { return Ok(None) };
        let Some(value) = crate::syntax::strip_app(held).1.last().cloned() else { return Ok(None) };
        let eq = self.simplifier(g, defs, true, true)?.conv(held)?;
        let opened = beta_rule(&Thm::eq_mp(&eq, &Thm::assume(held)?)?)?;
        let facts = g.asms.iter().map(|(_, t)| Thm::assume(t)).collect::<Res<Vec<_>>>()?;
        let mut clauses = conjuncts(&opened)?;
        clauses.reverse();
        while let Some(clause) = clauses.pop() {
            if let Some((guard, _)) = dest_binary("==>", clause.concl()) {
                if let Ok(yes) = crate::arith::decide(&guard, &facts) {
                    clauses.extend(conjuncts(&mp(&clause, &yes)?)?.into_iter().rev());
                }
                continue;
            }
            if clause.concl().dest_eq().is_some_and(|(left, _)| *left == value) {
                return Ok(Some(clause));
            }
        }
        Ok(None)
    }
}

fn unmirrored(g: &Goal) -> Option<Goal> {
    let mut seen = Vec::<(Term, Term)>::new();
    let mut less = g.clone();
    less.asms.retain(|(_, t)| {
        let Some((l, r)) = t.dest_eq() else { return true };
        let again = seen.iter().any(|(a, b)| a == r && b == l);
        if !again {
            seen.push((l.clone(), r.clone()));
        }
        !again
    });
    (less.asms.len() < g.asms.len()).then_some(less)
}

impl Goal {
    pub fn show(&self) -> String {
        let mut out = self.asms.display();
        out.push_str("    |- ");
        out.push_str(&crate::syntax::show_short(&self.concl, 20000));
        out
    }

    fn to(&self, concl: &Term) -> Goal {
        Goal { asms: self.asms.clone(), concl: concl.clone() }
    }

    fn free(&self) -> Vec<Term> {
        let mut out = self.asms.variables();
        self.concl.free_vars(&mut out);
        out
    }

    fn fresh_var(&self, hint: &str, ty: &Type) -> Res<Term> {
        self.avoid(hint, ty, None)
    }

    fn avoid(&self, hint: &str, ty: &Type, extra: Option<&Term>) -> Res<Term> {
        let mut name = hint.split('%').next().unwrap_or("x").to_string();
        let mut free = self.free();
        if let Some(t) = extra {
            t.free_vars(&mut free);
        }
        let taken = |n: &str| {
            pel_hol::term::const_type(n).is_some()
                || free.iter().any(|v| matches!(v.kind(), Kind::Var(m) if &**m == n))
        };
        while taken(&name) {
            name.push('\'');
        }
        Term::var(&name, ty.clone())
    }

    fn open(&self, op: &str, t: &Term) -> Res<Option<(Term, Term)>> {
        let Some(f) = dest_unary(op, t) else { return Ok(None) };
        let Kind::Abs(hint, _) = f.kind() else { return Ok(None) };
        let x = self.avoid(hint, f.ty().dest_fun().ok_or("bad quantifier")?.0, Some(t))?;
        let body = f.open(&x)?;
        Ok(Some((x, body)))
    }

    fn new_name(&self) -> String {
        let mut used = vec![false; self.asms.len() + 1];
        for (name, _) in &self.asms {
            let Some(digits) = name.strip_prefix('h') else { continue };
            if matches!(digits.as_bytes().first(), Some(b'1'..=b'9')) {
                if let Some(slot) = digits.parse::<usize>().ok().and_then(|n| used.get_mut(n - 1)) {
                    *slot = true;
                }
            }
        }
        format!("h{}", 1 + used.iter().position(|b| !b).unwrap())
    }
}

#[derive(Default)]
struct ProofCache {
    terms: crate::syntax::ProofTerms,
    temporary: pel_hol::term::FxMap<u8, Thm>,
}

pub struct Context {
    pub thms: Facts,
    simpset: Vec<Thm>,
    pub(crate) deferred: Vec<(usize, std::sync::Arc<crate::simp::Deferred>)>,
    proof: std::cell::RefCell<Option<ProofCache>>,
    marks: std::cell::RefCell<sepmark::Marks>,
    pub failed: std::cell::RefCell<Vec<(Term, Vec<Term>)>>,
    pub run_defs: std::cell::RefCell<Vec<String>>,
    congruence: std::cell::RefCell<Option<(Thm, Thm)>>,
    instructions: std::cell::RefCell<pel_hol::term::FxMap<String, std::rc::Rc<sep::Instruction>>>,
    opened: std::cell::RefCell<pel_hol::term::FxMap<String, std::rc::Rc<sep::Opened>>>,
    base: std::cell::OnceCell<std::rc::Rc<crate::simp::RuleSet>>,
}

pub(crate) enum Step {
    Var(Term),
    Premise(Term),
}

pub(crate) type Proof = (Thm, Option<(Vec<Step>, Thm, Term)>);

impl Context {
    pub fn new() -> Res<Context> {
        let simpset = basic_rules()?
            .iter()
            .map(pel_hol::trace::seal)
            .collect::<Res<_>>()?;
        Ok(Context {
            thms: Facts::default(),
            simpset,
            deferred: vec![],
            proof: Default::default(),
            marks: Default::default(),
            failed: Default::default(),
            run_defs: Default::default(),
            instructions: Default::default(),
            congruence: Default::default(),
            opened: Default::default(),
            base: Default::default(),
        })
    }

    pub fn prove(&self, t: &Term, cmds: &[Cmd]) -> Res<Thm> {
        if crate::request::var("PEL_ADMIT").is_ok() {
            let all = crate::syntax::term("!admitted:bool. admitted")?;
            let th = self.run(&Goal { asms: vec![("admit%all".to_string(), all)].into(), concl: t.clone() }, cmds)?;
            return match th.hyps().is_empty() {
                true => Ok(th),
                false => Err("admit: the proof ran to the end with admitted goals".into()),
            };
        }
        let goal = Goal { asms: Default::default(), concl: t.clone() };
        let cache = (crate::request::search().open && crate::request::compact_labels()).then(ProofCache::default);
        let saved = self.proof.replace(cache);
        let previous = self.marks.take();
        let outcome = assumptions::scoped(|| self.whole(&goal, cmds));
        self.marks.replace(previous);
        self.proof.replace(saved);
        let th = outcome?;
        crate::labels::refused()?;
        match th.hyps().is_empty() && th.concl() == t {
            true => Ok(th),
            false => Err(format!("the proof gives a different theorem: {}", show(th.concl()))),
        }
    }

    pub(crate) fn prove_open(&self, t: &Term, cmds: &[Cmd]) -> Res<Proof> {
        let first = matches!(cmds.first(), Some(Cmd::Tac(name, args, _)) if name == "intro" && args.is_empty());
        let plain = crate::request::search().open && !crate::request::compact_labels() && !crate::cert::on();
        if !first || !plain || crate::request::var("PEL_ADMIT").is_ok() || std::env::var("PEL_TRACE").is_ok() {
            return Ok((self.prove(t, cmds)?, None));
        }
        let goal = Goal { asms: Default::default(), concl: t.clone() };
        let saved = self.proof.replace(None);
        let previous = self.marks.take();
        let (mut steps, mut concl) = (vec![], t.clone());
        let outcome = assumptions::scoped(|| self.opening(&goal, &mut steps, &mut |sub| {
            concl = sub.concl.clone();
            self.run(sub, &cmds[1..])
        }));
        self.marks.replace(previous);
        self.proof.replace(saved);
        let inner = pel_hol::trace::seal(&outcome?)?;
        crate::labels::refused()?;
        let mut th = inner.clone();
        for step in steps.iter().rev() {
            th = match step {
                Step::Var(x) => gen(x, &th)?,
                Step::Premise(a) => disch(a, &th)?,
            };
        }
        if !th.hyps().is_empty() || th.concl() != t {
            return Err(format!("the proof gives a different theorem: {}", show(th.concl())));
        }
        Ok((th, Some((steps, inner, concl))))
    }

    fn opening(&self, g: &Goal, steps: &mut Vec<Step>, k: Next) -> Res<Thm> {
        if let Some((x, body)) = g.open("!", &g.concl)? {
            steps.push(Step::Var(x));
            return self.opening(&g.to(&body), steps, k);
        }
        let Some((a, b)) = dest_binary("==>", &g.concl) else { return self.intro(g, usize::MAX, k) };
        steps.push(Step::Premise(a.clone()));
        self.add(&g.to(&b), None, &Thm::assume(&a)?, &mut |s| self.opening(s, steps, k))
    }

    fn whole(&self, g: &Goal, cmds: &[Cmd]) -> Res<Thm> {
        crate::heap::begin();
        if !crate::cert::on() {
            return self.run(g, cmds);
        }
        let key = crate::cert::key(&format!("top{}{}", crate::cert::setting(), crate::cert::key("", &show(&g.concl)).trim_start_matches(':')), &written(cmds));
        let driver = cmds.iter().any(drives);
        let kept = crate::cert::find(&key).filter(|_| !driver && crate::request::var("PEL_CERT_TOP").map_or(true, |v| v != "off"));
        let replay = kept.is_some();
        crate::cert::enter(kept);
        crate::cert::driver(driver);
        let got = self.run(g, cmds);
        crate::cert::driver(false);
        let tape = crate::cert::leave();
        match got {
            Ok(th) => {
                if !driver {
                    crate::cert::keep(&key, tape);
                }
                Ok(th)
            }
            Err(e) if replay || crate::cert::skipped() => Err(format!("[certificate: rerun] {e}")),
            Err(e) => Err(e),
        }
    }

    pub fn run(&self, g: &Goal, cmds: &[Cmd]) -> Res<Thm> {
        let run = || self.chain(g, cmds, &mut |sub| Err(format!("unsolved goal:\n{}", sub.show())));
        match cmds {
            [Cmd::Or(..)] => crate::cert::block(g, cmds, run),
            _ => run(),
        }
    }

    fn chain(&self, g: &Goal, cmds: &[Cmd], k: Next) -> Res<Thm> {
        let Some((first, rest)) = cmds.split_first() else { return k(g) };
        if let (Cmd::Tac(name, args, _), Some(Cmd::Block(b))) = (first, rest.first()) {
            if name == "at_state" && args.is_empty() {
                let st = mach_state(&g.concl).ok_or_else(|| format!("at_state: the goal has no reaches:\n{}", g.show()))?;
                let (head, parts) = crate::syntax::strip_app(&st);
                if !is_const(&head, "Mach") || parts.len() != 7 {
                    return Err("at_state: the state is not Mach r z c p h n v".into());
                }
                let names = ["$R", "$Z", "$C", "$P", "$H", "$N", "$V"];
                let mut subs: Vec<(&str, String)> = vec![];
                let (up, wrote) = crate::syntax::strip_app(&parts[4]);
                if is_const(&up, "UPDATE") && wrote.len() == 3 {
                    match dest_binary("+", &wrote[1]) {
                        Some((_, index)) => subs.push(("$HX", format!("({})", show(&index)))),
                        None => subs.push(("$HX", "0".to_string())),
                    }
                    for (n, t) in ["$HB", "$HA", "$HV"].iter().zip(&wrote) {
                        subs.push((*n, format!("({})", show(t))));
                    }
                }
                if is_const(&up, "store") && wrote.len() == 4 {
                    if let Some((_, index)) = dest_binary("+", &wrote[2]).and_then(|(_, m)| dest_binary("*", &m)) {
                        subs.push(("$HX", format!("({})", show(&index))));
                    }
                    for (n, t) in ["$HB", "$HA", "$HV"].iter().zip(&wrote[1..]) {
                        subs.push((*n, format!("({})", show(t))));
                    }
                }
                subs.extend(names.iter().zip(&parts).map(|(n, t)| (*n, format!("({})", show(t)))));
                if let Ok(Some((x, body))) = g.open("?", &g.concl) {
                    if let Some((_, b)) = dest_binary("/\\", &body) {
                        subs.push(("$G", format!("({})", show(&Term::abs(&x, &b)?))));
                    }
                }
                let mut cmds = fill_cmds(b, &subs);
                cmds.extend(rest[1..].iter().cloned());
                return self.chain(g, &cmds, k);
            }
        }
        if let Cmd::Block(inner) = first {
            return self.run(g, inner);
        }
        let blocks = rest.iter().take_while(|c| matches!(c, Cmd::Block(_))).count();
        let mut n = 0;
        let (before, failed) = (far_now(), std::cell::Cell::new(false));
        trail(Some((first, g)));
        let r = self.step(g, first, &mut |sub| {
            n += 1;
            match rest[..blocks].get(n - 1) {
                Some(Cmd::Block(b)) => onward(before, &failed, || self.run(sub, b)),
                _ => onward(before, &failed, || self.chain(sub, &rest[blocks..], k)),
            }
        });
        let r = far(g, r, first);
        trail(None);
        r
    }

    fn attempt(&self, g: &Goal, a: &Cmd, id: u64, quick: Option<u64>, k: Next) -> (Res<Thm>, bool, u64) {
        let from = pel_hol::thm::made();
        let upto = std::cell::Cell::new(None);
        let big = heavy(a);
        let seen = big.then(|| (id, goal_key(g)));
        let tried = seen.is_some_and(|s| FAILED.with(|f| f.borrow().contains(&s)));
        let own = match quick {
            Some(part) if !tried => Some((crate::auto::late(), crate::auto::share(part))),
            _ => (!tried && big && straight(a) && crate::auto::bounded() && !crate::labels::giving()).then(|| (crate::auto::late(), crate::auto::share(3))),
        };
        let reached = std::cell::Cell::new(false);
        let brief = !tried && matches!(a, Cmd::Tac(..));
        BARE.with(|b| b.set(brief));
        let spent = sepregs::probe();
        let first = match tried {
            true => Err("tried before on this goal".to_string()),
            false => self.step(g, a, &mut |sub| {
                reached.set(true);
                if upto.get().is_none() {
                    upto.set(Some(pel_hol::thm::made()));
                }
                match &own {
                    Some((_, limit)) => limit.outside(|| k(sub)),
                    None => k(sub),
                }
            }),
        };
        let first = match own {
            Some((was, limit)) => {
                let hit = quick.is_some() && !was && !reached.get() && first.is_err() && crate::auto::late();
                limit.end();
                match first {
                    Err(e) if (hit || e.contains("out of time")) && !was && limit.outer_open() => {
                        crate::auto::revive();
                        Err(format!("its own budget ran out: {e}"))
                    }
                    other => other,
                }
            }
            None => first,
        };
        if first.as_ref().is_err_and(|e| !reached.get() && !e.contains("out of time") && !e.contains("budget")) && !tried && !labelled(a) {
            if let Some(seen) = seen {
                FAILED.with(|f| f.borrow_mut().insert(seen));
            }
        }
        BARE.with(|b| b.set(false));
        if first.is_err() {
            sepregs::wasted(&spent);
        }
        if let (Err(e), Ok(least)) = (&first, std::env::var("PEL_WASTE")) {
            let cost = pel_hol::thm::made() - from;
            if cost >= least.parse::<u64>().unwrap_or(100000) {
                eprintln!("WASTE {cost} own {} | {} | {} | {}", upto.get().map_or(cost, |u| u - from), e.lines().next().unwrap_or("").chars().take(140).collect::<String>(), format!("{a:?}").chars().take(260).collect::<String>(), crate::syntax::show(&g.concl).chars().take(300).collect::<String>());
            }
        }
        let cost = upto.get().unwrap_or_else(pel_hol::thm::made) - from;
        (first, brief && !reached.get(), cost)
    }

    fn or_chain(&self, g: &Goal, cmd: &Cmd, m: usize, clause: Option<u64>, k: Next) -> Option<Res<Thm>> {
        let mut nodes: Vec<(u64, &Cmd, &Cmd)> = vec![];
        let mut at = cmd;
        while let Cmd::Or(a, b, id) = at {
            nodes.push((*id, a, b));
            at = b;
        }
        let mut alts: Vec<&Cmd> = nodes.iter().map(|n| n.1).collect();
        alts.push(at);
        if alts.iter().any(|c| nested(c)) {
            return None;
        }
        let n = alts.len();
        let key = match clause {
            Some(c) => (c, shape_key(&g.concl)),
            None => (nodes[0].0, shape_key(&g.concl)),
        };
        let serial = crate::request::serial();
        let won = WINNERS.with_borrow_mut(|(at, w)| {
            if *at != serial {
                *at = serial;
                w.clear();
            }
            w.get(&key).copied()
        });
        let recent: Vec<usize> = match clause {
            Some(c) => RECENT.with_borrow_mut(|(at, w)| {
                if *at != serial {
                    *at = serial;
                    w.clear();
                }
                w.get(&c).cloned().unwrap_or_default()
            }),
            None => vec![],
        };
        let order: Vec<usize> = match clause {
            Some(_) => {
                let mut o: Vec<usize> = won.into_iter().filter(|&w| w < n).collect();
                o.extend(recent.iter().copied().filter(|&i| i < n && Some(i) != won));
                let rest: Vec<usize> = (0..n).filter(|i| !o.contains(i)).collect();
                o.extend(rest);
                o
            }
            None => sequence(&alts, won, after_call(&g.concl)),
        };
        let glance = match clause {
            Some(_) if !crate::labels::giving() => glance_part(),
            _ => None,
        };
        let mut errs: Vec<(String, bool)> = vec![(String::new(), false); n];
        let mut lost_work = 0;
        let levels: Vec<Option<u64>> = match glance {
            Some(part) => vec![Some(part), None],
            None => vec![None],
        };
        let known = won.filter(|&w| clause.is_some() && w < n);
        let mut later: Vec<usize> = order.clone();
        for (pass, level) in levels.iter().enumerate() {
            let list = std::mem::take(&mut later);
            for &i in &list {
                let quick = match known {
                    Some(w) if w == i => None,
                    _ => *level,
                };
                crate::cert::reset(m);
                for _ in 0..i {
                    crate::cert::took(1);
                }
                if i + 1 < n {
                    crate::cert::took(0);
                }
                let start = std::time::Instant::now();
                let (r, bare, cost) = match nodes.get(i) {
                    Some(&(id, a, _)) => self.attempt(g, a, id, quick, k),
                    None => {
                        let from = pel_hol::thm::made();
                        let upto = std::cell::Cell::new(None);
                        let own = quick.map(|part| (crate::auto::late(), crate::auto::share(part)));
                        let r = self.step(g, alts[i], &mut |sub| {
                            if upto.get().is_none() {
                                upto.set(Some(pel_hol::thm::made()));
                            }
                            match &own {
                                Some((_, limit)) => limit.outside(|| k(sub)),
                                None => k(sub),
                            }
                        });
                        let r = match own {
                            Some((was, limit)) => {
                                let hit = !was && upto.get().is_none() && r.is_err() && crate::auto::late();
                                limit.end();
                                match r {
                                    Err(e) if (hit || e.contains("out of time")) && !was && limit.outer_open() => {
                                        crate::auto::revive();
                                        Err(format!("its own budget ran out: {e}"))
                                    }
                                    other => other,
                                }
                            }
                            None => r,
                        };
                        (r, false, upto.get().unwrap_or_else(pel_hol::thm::made) - from)
                    }
                };
                if let (Some(c), Ok(path)) = (clause, std::env::var("PEL_RUNG_LOG")) {
                    use std::io::Write;
                    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
                        let how = match &r {
                            Ok(_) => "ok",
                            Err(e) if e.starts_with("its own budget ran out") => "cut",
                            Err(_) => "no",
                        };
                        let _ = writeln!(f, "{:.2}\t{:016x}\t{i}\t{pass}\t{how}\t{}", start.elapsed().as_secs_f64(), c, won.map_or(-1, |w| w as i64));
                    }
                }
                match r {
                    Ok(th) => {
                        for &(id, a, b) in &nodes[..i] {
                            took(id, 1, a, b, g);
                        }
                        if let Some(&(id, a, b)) = nodes.get(i) {
                            took(id, 0, a, b, g);
                        }
                        if lost_work > cost || (clause.is_some() && won != Some(i)) {
                            WINNERS.with_borrow_mut(|(_, w)| w.insert(key, i));
                        }
                        if let Some(c) = clause {
                            RECENT.with_borrow_mut(|(_, w)| {
                                let v = w.entry(c).or_default();
                                v.retain(|&x| x != i);
                                v.insert(0, i);
                            });
                        }
                        return Some(Ok(th));
                    }
                    Err(e) => {
                        crate::cert::reset(m);
                        if let Some(&(id, ..)) = nodes.get(i) {
                            lost(id, start.elapsed().as_secs_f64());
                        }
                        let e = match bare && (stops(&e) || crate::quick::fast() && crate::quick::fatal(&e)) {
                            true => format!("{e}\n{}", g.show()),
                            false => e,
                        };
                        if stops(&e) {
                            return Some(Err(e));
                        }
                        if crate::quick::fast() && crate::quick::fatal(&e) {
                            crate::quick::stop(&e);
                            return Some(Err(e));
                        }
                        if quick.is_some() && e.starts_with("its own budget ran out") {
                            later.push(i);
                        }
                        lost_work += cost;
                        errs[i] = (e, bare);
                    }
                }
            }
            if later.is_empty() {
                break;
            }
        }
        let mut err = std::mem::take(&mut errs[n - 1].0);
        for i in (0..n - 1).rev() {
            let (ea, bare) = std::mem::take(&mut errs[i]);
            err = joined(err, ea, bare, alts[i], g);
        }
        Some(Err(err))
    }

    fn step(&self, g: &Goal, cmd: &Cmd, k: Next) -> Res<Thm> {
        if let Some(e) = crate::quick::stopped() {
            return Err(e);
        }
        if crate::heap::over() {
            return Err(crate::heap::told());
        }
        match cmd {
            Cmd::Then(a, b) => {
                let (before, failed) = (far_now(), std::cell::Cell::new(false));
                trail(Some((a, g)));
                let r = far(g, self.step(g, a, &mut |sub| onward(before, &failed, || self.step(sub, b, k))), a);
                trail(None);
                r
            }
            Cmd::Or(a, b, id) => {
                let m = crate::cert::mark();
                match crate::cert::pick()? {
                    Some(0) => return self.step(g, a, k).inspect_err(|_| crate::cert::reset(m)),
                    Some(_) => return self.step(g, b, k).inspect_err(|_| crate::cert::reset(m)),
                    None => {}
                }
                let clause = CLAUSE.with(|c| c.take());
                if clause.is_some() || (try_order() && sepdrive::driving()) {
                    if let Some(r) = self.or_chain(g, cmd, m, clause, k) {
                        return r;
                    }
                }
                crate::cert::took(0);
                let start = std::time::Instant::now();
                let depth = ALT_DEPTH.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let far_before = far_now();
                let (first, bare, _) = self.attempt(g, a, *id, None, k);
                ALT_DEPTH.store(depth, std::sync::atomic::Ordering::Relaxed);
                let full = |e: String| match bare {
                    true => format!("{e}\n{}", g.show()),
                    false => e,
                };
                first.inspect(|_| took(*id, 0, a, b, g)).or_else(|ea| {
                    crate::cert::reset(m);
                    lost(*id, start.elapsed().as_secs_f64());
                    if let Ok(key) = std::env::var("PEL_ALT_DEBUG") {
                        let text = format!("{a:?}");
                        if let Some(at) = text.find(&key) {
                            let goal: String = crate::syntax::show(&g.concl).chars().take(160).collect();
                            eprintln!("ALT {} | {} | {goal}", &text[at..(at + 40).min(text.len())], ea.lines().next().unwrap_or("").chars().take(200).collect::<String>());
                            if std::env::var("PEL_ALT_FULL").is_ok_and(|k| goal.contains(&k)) {
                                eprintln!("ALTFULL {}", ea.chars().take(12000).collect::<String>());
                            }
                        }
                    }
                    if stops(&ea) {
                        return Err(full(ea));
                    }
                    if crate::quick::fast() && crate::quick::fatal(&ea) {
                        let ea = full(ea);
                        crate::quick::stop(&ea);
                        return Err(ea);
                    }
                    crate::cert::took(1);
                    let chained = matches!(**b, Cmd::Or(..));
                    if !chained {
                        ALT_DEPTH.store(depth + 1, std::sync::atomic::Ordering::Relaxed);
                    }
                    let far_first = far_now();
                    let reached = std::cell::Cell::new(false);
                    let second = self.step(g, b, &mut |sub| {
                        reached.set(true);
                        k(sub)
                    });
                    if reached.get() {
                        far_drop(far_before, far_first);
                    }
                    ALT_DEPTH.store(depth, std::sync::atomic::Ordering::Relaxed);
                    second.inspect(|_| took(*id, 1, a, b, g)).inspect_err(|_| crate::cert::reset(m)).map_err(|eb| {
                        if crate::quick::fast() && crate::quick::fatal(&eb) {
                            crate::quick::stop(&eb);
                            return eb;
                        }
                        if std::env::var("PEL_ALT_DEAD").is_ok() {
                            let at = ea.lines().rev().find(|l| l.trim_start().starts_with("|- ")).unwrap_or("").trim();
                            eprintln!("DEADALT d{depth} {} {}", ea.lines().next().unwrap_or("").chars().take(160).collect::<String>(), at.chars().take(400).collect::<String>());
                            if std::env::var("PEL_ALT_WHY").is_ok_and(|d| d == depth.to_string()) {
                                let keep = std::env::var("PEL_ALT_KEEP").ok();
                                let wide = if keep.is_some() { 60000 } else { 700 };
                                let shown = if bare { format!("{ea}\n{}", g.show()) } else { ea.clone() };
                                for l in shown.lines().filter(|l| keep.as_ref().is_some_and(|k| l.contains(k.as_str())) || !l.trim_start().split_once(": ").is_some_and(|(n, _)| n.chars().all(|c| c.is_ascii_alphanumeric()))) {
                                    eprintln!("WHY {}", l.chars().take(wide).collect::<String>());
                                }
                            }
                        }
                        if let Some(key) = std::env::var("PEL_ALT_DEAD").ok().filter(|_| !chained) {
                            let shown = crate::syntax::show(&g.concl);
                            eprintln!("DEAD d{depth} {} | {}", eb.lines().next().unwrap_or("").chars().take(120).collect::<String>(), shown.chars().take(600).collect::<String>());
                            if key.len() > 1 && shown.contains(&key) {
                                eprintln!("DEADFULL\n{}\nDEADEND", g.show());
                            }
                        }
                        joined(eb, ea, bare, a, g)
                    })
                })
            }
            Cmd::Block(b) => {
                let before = pel_hol::thm::made();
                self.run(g, b).and_then(|th| {
                    if crate::request::search().open && crate::request::compact_labels()
                        && pel_hol::thm::made() - before < 512 && pel_hol::node_bytes() < 160 << 20
                    {
                        Ok(th)
                    } else {
                        pel_hol::trace::seal(&th)
                    }
                })
            }
            Cmd::Label(text, b) if crate::labels::on() && !crate::labels::pass() => crate::labels::visit(text, g, b, None, &self.thms, &mut |given| match given {
                Some(cmds) => self.run(g, cmds),
                None => self.step(g, cmd, k),
            }),
            Cmd::Label(text, b) => {
                if let Ok(dir) = crate::request::var("PEL_GOALS") {
                    let mut vars = vec![];
                    g.concl.free_vars(&mut vars);
                    for (_, t) in &g.asms {
                        t.free_vars(&mut vars);
                    }
                    vars.sort_by_key(crate::syntax::show);
                    vars.dedup();
                    let mut out = String::from("theorem goal: !");
                    let mut script = String::from("proof\nintro_as");
                    for v in &vars {
                        out += &format!("({}:{}) ", crate::syntax::show(v), crate::syntax::show_type(v.ty()));
                        script += &format!(" \"{}\"", crate::syntax::show(v));
                    }
                    out += ".\n";
                    for (name, t) in &g.asms {
                        out += &format!("  ({}) ==>   -- {name}\n", crate::syntax::show(t));
                        script += &format!("\ntake \"{name}\"");
                    }
                    out += &format!("  ({})\n", crate::syntax::show(&g.concl));
                    let key = {
                        use std::hash::{Hash, Hasher};
                        let mut h = std::collections::hash_map::DefaultHasher::new();
                        let mut lines: Vec<String> = g.asms.iter().map(|(n, t)| format!("{n}: {}", crate::syntax::show(t))).collect();
                        lines.sort();
                        lines.push(crate::syntax::show(&g.concl));
                        lines.hash(&mut h);
                        format!("{:016x}", h.finish())
                    };
                    if let Ok(given) = std::fs::read_to_string(format!("{dir}/{key}.proof")) {
                        let toks = crate::syntax::lex(&format!("{given}\nqed"))?;
                        let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                        return self.run(g, &cmds).map_err(|e| format!("[source: {text}] the proof in {dir}/{key}.proof: {e}"));
                    }
                    let asked = std::env::var("PEL_GOAL_AT").is_ok_and(|k| text.contains(&k));
                    let file = format!("{dir}/{key}.thy");
                    let room = std::fs::read_dir(&dir).map(|d| d.count()).unwrap_or(200) < 120;
                    if asked && room && !std::path::Path::new(&file).exists() {
                        use std::io::Write;
                        let before = BEFORE.with(|b| b.borrow().clone());
                        let _ = std::fs::write(&file, format!("{before}\n{out}{script}\n@BODY@\nqed\n"));
                        let _ = std::fs::write(format!("{dir}/{key}.script"), written(b) + "\n");
                        let args: Vec<String> = std::env::args().collect();
                        let uses: Vec<String> = args.windows(2).filter(|w| w[0] == "--use").map(|w| format!("--use {}", w[1])).collect();
                        let here = std::env::current_dir().map(|d| d.display().to_string()).unwrap_or_default();
                        let _ = std::fs::write(format!("{dir}/{key}.cmd"), format!("cd {here} && {} {} {file} --export {dir}/{key}.holproof\n", args[0], uses.join(" ")));
                        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(format!("{dir}/index.tsv")) {
                            let _ = writeln!(f, "{key}\t{text}");
                        }
                    }
                }
                if let Ok(spec) = std::env::var("PEL_LABEL_DUMP") {
                    let (dir, key) = spec.split_once('|').unwrap_or((spec.as_str(), ""));
                    let n = std::fs::read_dir(dir).map(|d| d.count()).unwrap_or(8);
                    if text.contains(key) && n < 8 {
                        let mut vars = vec![];
                        g.concl.free_vars(&mut vars);
                        for (_, t) in &g.asms {
                            t.free_vars(&mut vars);
                        }
                        vars.sort_by_key(crate::syntax::show);
                        vars.dedup();
                        let mut out = String::from("theorem t: !");
                        let mut script = String::from("proof\nintro_as");
                        for v in &vars {
                            out += &format!("({}:{}) ", crate::syntax::show(v), crate::syntax::show_type(v.ty()));
                            script += &format!(" \"{}\"", crate::syntax::show(v));
                        }
                        out += ".\n";
                        for (name, t) in &g.asms {
                            out += &format!("  ({}) ==>\n", crate::syntax::show(t));
                            script += &format!("\ntake \"{name}\"");
                        }
                        out += &format!("  ({})\n{script}\n@BODY@\nqed\n", crate::syntax::show(&g.concl));
                        let _ = std::fs::write(format!("{dir}/l{n}.thy"), out);
                    }
                }
                let limit = crate::auto::limit(1);
                let start = std::time::Instant::now();
                let made = crate::auto::work();
                let got = self.run(g, b);
                limit.end();
                if let Ok(path) = std::env::var("PEL_STEPS_LOG") {
                    use std::io::Write;
                    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
                        let _ = writeln!(f, "{}\t{:.2}\t{}\t{text}", crate::auto::work() - made, start.elapsed().as_secs_f64(), got.is_ok());
                    }
                }
                if std::env::var("PEL_MEM").is_ok() {
                    let rss = std::process::Command::new("ps")
                        .args(["-o", "rss=", "-p", &std::process::id().to_string()])
                        .output()
                        .ok()
                        .and_then(|o| String::from_utf8_lossy(&o.stdout).trim().parse::<u64>().ok())
                        .unwrap_or(0);
                    eprintln!(
                        "MEM {}MB {:.0}s ids,norms={:?} values,rules,open={:?} rank={} | {text}",
                        rss / 1000,
                        start.elapsed().as_secs_f64(),
                        crate::arith::cached(),
                        crate::arith::held(),
                        crate::arith::exact::ranked()
                    );
                }
                if start.elapsed().as_secs() >= 3 && std::env::var("PEL_TRACE").is_ok() {
                    eprintln!("label: {:.1}s {text}", start.elapsed().as_secs_f64());
                }
                if let (Err(e), Some((_, all))) = (&got, g.asms.iter().find(|a| a.0 == "admit%all")) {
                    eprintln!("ADMIT {:.2}s {text} | {}", start.elapsed().as_secs_f64(), e.lines().filter(|l| !l.trim_start().starts_with(|c: char| c.is_ascii_lowercase()) || l.contains("|-") || !l.starts_with("    ")).take(4).map(|l| l.chars().take(260).collect::<String>()).collect::<Vec<_>>().join(" ## "));
                    if crate::auto::late() {
                        crate::auto::revive();
                    }
                    return spec(&g.concl, &Thm::assume(all)?);
                }
                got.map_err(|e| {
                    let e = match e.contains("[source: ") {
                        true => e,
                        false => format!("[source: {text}] {e}"),
                    };
                    match crate::auto::late() {
                        true => crate::auto::first_late(&e),
                        false => e,
                    }
                })
            }
            Cmd::Brief(b) => {
                let was = crate::auto::late();
                let part = match b.first() {
                    Some(Cmd::Tac(name, args, _)) if name == "glance" && args.is_empty() => 120,
                    _ => BRIEF.with(|b| b.get()),
                };
                let limit = crate::auto::limit(part);
                let got = self.run(g, b);
                limit.end();
                match got {
                    Err(e) if e.contains("out of time") && !was && limit.outer_open() => {
                        crate::auto::revive();
                        if let Ok(path) = crate::request::var("PEL_BRIEF_LOG") {
                            use std::io::Write;
                            let at = e.split("line ").nth(1).and_then(|r| r.split(':').next()).unwrap_or("?").to_string();
                            let what: String = written(b).replace('\n', " ").chars().take(160).collect();
                            if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
                                let _ = writeln!(f, "line {at}, {} facts: {what}", g.asms.len());
                            }
                        }
                        Err("brief: gave up".into())
                    }
                    other => other,
                }
            }
            Cmd::Once(b) => {
                let m = crate::cert::mark();
                match crate::cert::pick()? {
                    Some(1) => return k(g).inspect_err(|_| crate::cert::reset(m)),
                    Some(_) => return self.chain(g, b, k).inspect_err(|_| crate::cert::reset(m)),
                    None => crate::cert::took(0),
                }
                let reached = std::cell::Cell::new(false);
                let tried = self.chain(g, b, &mut |sub| {
                    reached.set(true);
                    k(sub)
                });
                match tried {
                    Err(_) if !reached.get() => {
                        crate::cert::reset(m);
                        crate::cert::took(1);
                        k(g).inspect_err(|_| crate::cert::reset(m))
                    }
                    Err(e) => {
                        crate::cert::reset(m);
                        Err(e)
                    }
                    other => other,
                }
            }
            Cmd::Repeat(b) => {
                let m = crate::cert::mark();
                match crate::cert::pick()? {
                    Some(1) => return k(g).inspect_err(|_| crate::cert::reset(m)),
                    Some(_) => return self.chain(g, b, &mut |sub| self.step(sub, cmd, k)).inspect_err(|_| crate::cert::reset(m)),
                    None => crate::cert::took(0),
                }
                BARE.with(|x| x.set(matches!(b.first(), Some(Cmd::Tac(..)))));
                let again = self.chain(g, b, &mut |sub| self.step(sub, cmd, k));
                BARE.with(|x| x.set(false));
                again.or_else(|_| {
                    crate::cert::reset(m);
                    crate::cert::took(1);
                    k(g).inspect_err(|_| crate::cert::reset(m))
                })
            }
            Cmd::Tac(name, args, line) => {
                let bare = BARE.with(|b| b.replace(false));
                if crate::auto::late() {
                    return Err(format!("line {line}: {name}: out of time"));
                }
                let mut inner = false;
                if std::env::var("PEL_TRACE").is_ok() && ["auto", "paths", "run_to", "words", "meson"].contains(&name.as_str()) {
                    eprintln!("start: line {line} {name}");
                    if std::env::var("PEL_TRACE").is_ok_and(|v| v == "2") && name != "run_to" {
                        eprintln!("goal: {} facts |- {}", g.asms.len(), show(&g.concl).chars().take(300).collect::<String>());
                        eprintln!("args: {args:?}");
                        if std::env::var("PEL_DUMP").is_ok() && g.asms.len() < 40 {
                            for (n, t) in &g.asms {
                                eprintln!("dump: {n}: {t:?}");
                            }
                            eprintln!("dump: |- {:?}", g.concl);
                        }
                    }
                }
                let start = std::time::Instant::now();
                let mut later = std::time::Duration::ZERO;
                let sizes = std::env::var("PEL_TRACE").is_ok_and(|v| v == "4");
                let mut below: Vec<Thm> = vec![];
                let mut wrapped = |sub: &Goal| {
                    let t = std::time::Instant::now();
                    let m = crate::cert::mark();
                    let r = k(sub).inspect_err(|_| crate::cert::reset(m));
                    later += t.elapsed();
                    inner |= r.is_err();
                    if let (true, Ok(t)) = (sizes, &r) {
                        below.push(t.clone());
                    }
                    r
                };
                let result = match crate::cert::SEARCH.contains(&name.as_str()) {
                    true => self.searched(g, name, args, &mut wrapped),
                    false => self.tactic(g, name, args, &mut wrapped),
                };
                if let (true, Ok(t)) = (sizes, &result) {
                    let n = match std::env::var("PEL_BYTES").is_ok() {
                        true => pel_hol::trace::new_bytes(t),
                        false => pel_hol::trace::own(t, &below),
                    };
                    let mut rows = SIZES.lock().unwrap_or_else(|e| e.into_inner());
                    let first = match args.first() {
                        Some(Arg::Id(s) | Arg::Str(s)) => s.chars().take(24).collect(),
                        Some(Arg::List(l)) => l.first().cloned().unwrap_or_default(),
                        None => String::new(),
                    };
                    let row = rows.entry((*line, format!("{name} {first}"))).or_insert((0, 0));
                    row.0 += 1;
                    row.1 += n;
                }
                let own = start.elapsed().saturating_sub(later);
                crate::stats::tac(name, args.first().and_then(|a| match a { Arg::Id(s) | Arg::Str(s) => Some(s.as_str()), _ => None }), own);
                if std::env::var("PEL_TRACE").is_ok() {
                    trace(*line, name, own.as_secs_f64());
                    if own.as_secs_f64() > 1.0 && std::env::var("PEL_TRACE").is_ok_and(|v| v == "2") {
                        let rss = std::process::Command::new("ps")
                            .args(["-o", "rss=", "-p", &std::process::id().to_string()])
                            .output()
                            .ok()
                            .and_then(|o| String::from_utf8_lossy(&o.stdout).trim().parse::<u64>().ok())
                            .unwrap_or(0);
                        eprintln!("slow: line {line} {name} {:.1}s {} MB {} facts, {:?}, ok {} |- {}", own.as_secs_f64(), rss / 1024, g.asms.len(), args, result.is_ok(), show(&g.concl).chars().take(400).collect::<String>());
                    }
                }
                result.map_err(|e| match inner {
                    true => e,
                    false if bare => format!("line {line}: {name}: {e}"),
                    false => format!("line {line}: {name}: {e}\n{}", g.show()),
                })
            }
        }
    }

    fn searched(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        if crate::labels::giving() && !crate::auto::late() {
            let (secs, steps) = (crate::labels::given_secs(), crate::labels::given_steps());
            let old = (crate::auto::deadline(secs.map(|s| std::time::Instant::now() + std::time::Duration::from_secs(s))), crate::auto::step_limit(Some(crate::auto::work().saturating_add(steps))));
            let got = self.found(g, name, args, k);
            let late = crate::auto::late();
            crate::auto::deadline(old.0);
            crate::auto::step_limit(old.1);
            if late {
                crate::auto::revive();
                let secs = secs.map_or(String::new(), |s| format!(" or {s} s"));
                return Err(format!("ran out of its budget in a given proof ({steps} units of work{secs}; PEL_GIVEN_STEPS, PEL_GIVEN_SECS): give {name} fewer facts with `only [...]`, or prove this step another way"));
            }
            return got;
        }
        self.found(g, name, args, k)
    }

    fn found(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        let m = crate::cert::mark();
        match crate::cert::used()? {
            Some(keep) => {
                let named: Vec<&String> = args.iter().flat_map(|a| if let Arg::List(l) = a { l.iter().collect() } else { vec![] }).collect();
                let mut sub = g.clone();
                sub.asms.retain(|(n, t)| crate::cert::keeps(&keep, n, t) || named.iter().any(|key| n == *key));
                let late = crate::auto::late();
                self.tactic(&sub, name, args, k)
                    .or_else(|_| {
                        if !late && crate::auto::late() {
                            crate::auto::revive();
                        }
                        self.tactic(g, name, args, k)
                    })
                    .inspect_err(|_| crate::cert::reset(m))
            }
            None => self.tactic(g, name, args, k).inspect(|th| crate::cert::found(g, th)),
        }
    }

    pub fn lookup(&self, g: &Goal, name: &str) -> Res<Thm> {
        if let Some((_, t)) = g.asms.iter().find(|(n, _)| n == name) {
            return Thm::assume(t);
        }
        let known = self.thms.get(name).cloned();
        known.or_else(|| self.thms.definition(name)).ok_or_else(|| format!("unknown fact {name}"))
    }

    fn parse(&self, g: &Goal, text: &str, want: Option<&Type>) -> Res<Term> {
        self.parse_bound(text, &g.free(), want)
    }

    fn parse_bound(&self, text: &str, context: &[Term], want: Option<&Type>) -> Res<Term> {
        match self.proof.borrow_mut().as_mut() {
            Some(cache) => cache.terms.parse(text, context, want),
            None => term_in(&format!("({text})"), context, want),
        }
    }

    pub fn add(&self, g: &Goal, name: Option<&str>, th: &Thm, k: Next) -> Res<Thm> {
        let c = th.concl().clone();
        if dest_binary("/\\", &c).is_some() && name.is_none() {
            let (a, b) = (conjunct1(th)?, conjunct2(th)?);
            return self.add(g, None, &a, &mut |sub| self.add(sub, None, &b, k));
        }
        if name.is_none() {
            if let Some((x, body)) = g.open("?", &c)? {
                let r = self.add(g, None, &Thm::assume(&body)?, k)?;
                return choose(&x, th, &r);
            }
        }
        if is_const(&c, "T") || g.asms.iter().any(|(_, t)| *t == c) && name.is_none() {
            return k(g);
        }
        let mut sub = g.clone();
        sub.asms.push((name.map_or_else(|| g.new_name(), String::from), c));
        prove_hyp(th, &k(&sub)?)
    }

    fn special(&self, g: &Goal, mut th: Thm, args: &[Arg]) -> Res<Thm> {
        for a in args {
            let Arg::Str(text) = a else { return Err("expected a quoted term".into()) };
            let f = dest_unary("!", th.concl()).ok_or("too many arguments")?;
            let want = f.ty().dest_fun().ok_or("bad quantifier")?.0.clone();
            let t = self.parse(g, text, None)?;
            if *t.ty() == want {
                th = spec(&t, &th)?;
                continue;
            }
            let mut m = vec![];
            if th.hyps().is_empty() && want.matches(t.ty(), &mut m) {
                th = spec(&t, &Thm::inst_type(&m, &th)?)?;
            } else {
                th = spec(&self.parse(g, text, Some(&want))?, &th)?;
            }
        }
        Ok(th)
    }

    pub(crate) fn resident_rules(&self) -> (&[Thm], usize) {
        (&self.simpset, self.deferred.len())
    }

    pub(crate) fn simp_rules(&self) -> &[Thm] {
        if !self.deferred.is_empty() {
            self.thms.complete();
        }
        &self.simpset
    }

    pub(crate) fn defer(&mut self, law: std::sync::Arc<crate::simp::Deferred>) {
        self.deferred.push((self.simpset.len(), law));
        self.base.take();
    }

    pub(crate) fn add_simp(&mut self, th: Thm) {
        self.simpset.insert(0, th);
        self.base.take();
    }

    fn base_rules(&self) -> Res<std::rc::Rc<crate::simp::RuleSet>> {
        if let Some(base) = self.base.get() {
            return Ok(base.clone());
        }
        let base = Simp::defaults(&self.simpset, &self.deferred, &self.thms.missed, self.thms.prepared())?;
        Ok(self.base.get_or_init(|| base).clone())
    }

    fn spec_open(&self, g: &Goal, defs: &[String]) -> (Goal, Vec<Thm>) {
        let mut sub = g.clone();
        let mut facts = vec![];
        if defs.is_empty() {
            return (sub, facts);
        }
        let Ok(sp) = self.simplifier(&Goal { asms: Default::default(), concl: g.concl.clone() }, defs, false, false) else { return (sub, facts) };
        for (_, t) in &g.asms {
            let Some((l, r)) = t.dest_eq() else { continue };
            if *l.ty() != crate::arith::num() || facts.len() >= 24 {
                continue;
            }
            let spec = |x: &Term| matches!(crate::syntax::strip_app(x).0.kind(), Kind::Const(c) if c.starts_with("spec_"));
            if !spec(l) && !spec(r) || crate::syntax::show_short(t, 80).contains("..") {
                continue;
            }
            let Ok(cv) = sp.conv(t) else { continue };
            let Ok(now) = rhs(&cv) else { continue };
            if now == *t {
                continue;
            }
            if let Ok(th) = Thm::assume(t).and_then(|a| Thm::eq_mp(&cv, &a)) {
                sub.asms.push((sub.new_name(), th.concl().clone()));
                facts.push(th);
            }
        }
        (sub, facts)
    }

    fn imp_cong(&self, source: &Thm) -> Res<Thm> {
        let mut cache = self.congruence.borrow_mut();
        if let Some((old, th)) = cache.as_ref() {
            if std::ptr::eq(old.step(), source.step()) {
                return Ok(th.clone());
            }
        }
        let th = spec_all_named(source)?;
        *cache = Some((source.clone(), th.clone()));
        Ok(th)
    }

    pub fn simplifier(&self, g: &Goal, list: &[String], base: bool, asms: bool) -> Res<Simp> {
        let mut thms = vec![];
        for n in list {
            if let Some(maybe) = n.strip_prefix("maybe_") {
                if let Ok(th) = self.lookup(g, maybe) {
                    thms.push(th);
                }
                continue;
            }
            thms.push(self.lookup(g, n)?);
        }
        if base && list.iter().any(|n| n == "UPDATE_def" || n == "upd_read") && !list.iter().any(|n| n == "fclob_low") {
            if let Some(th) = self.thms.get("fclob_low") {
                thms.push(th.clone());
            }
        }
        if asms {
            g.asms.rewrites_into(&mut thms)?;
        }
        let s = match base {
            true => Simp::based(&thms, &self.base_rules()?)?,
            false => Simp::new(&thms)?,
        };
        Ok(match (self.thms.get("imp_cong"), base) {
            (Some(c), true) => s.with_cong(self.imp_cong(c)?),
            _ => s,
        })
    }

    fn cases(&self, g: &Goal, th: &Thm, k: Next) -> Res<Thm> {
        match dest_binary("\\/", th.concl()) {
            Some((a, b)) => {
                let left = self.cases(g, &Thm::assume(&a)?, k)?;
                let right = self.cases(g, &Thm::assume(&b)?, k)?;
                disj_cases(th, &left, &right)
            }
            None => self.add(g, None, th, k),
        }
    }

    fn clause_goals(&self, g: &Goal, t: &Term, tags: &[&str], i: usize, mut reuse: Option<(&[String], &mut Vec<Thm>)>, k: Next) -> Res<Thm> {
        thread_local! {
            static RETURNS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        }
        if i == 0 {
            RETURNS.with(|r| r.set(r.get() + 1));
        }
        let nth = RETURNS.with(|r| r.get());
        let named = |e: String, c: &Term| {
            if e.contains("\n  condition: ") || stops(&e) {
                return e;
            }
            if tags.first() == Some(&"loop") {
                return format!("sep: one way through the loop body does not keep the invariants\n  condition: part {} of what the loop keeps: {}\n  {e}", i + 1, crate::syntax::show(c).chars().take(600).collect::<String>());
            }
            let what = match tags.get(i) {
                Some(tag) => format!("ensures clause {} ({tag})", i + 1),
                None => format!("ensures clause {} (not written in the source: frame or bound)", i + 1),
            };
            format!("sep: the postcondition does not follow at the return\n  condition: {what}: {}\n  {e}", crate::syntax::show(c).chars().take(600).collect::<String>())
        };
        let note = |c: Option<&Term>| {
            if let Ok(path) = crate::request::var("PEL_CLAUSE_LOG") {
                let text = match (c, tags.get(i)) {
                    (None, _) => String::new(),
                    (Some(c), _) if tags.first() == Some(&"loop") => format!("step {nth}, part {} of what the loop keeps: {}", i + 1, crate::syntax::show(c).chars().take(300).collect::<String>()),
                    (Some(c), Some(tag)) => format!("return {nth}, ensures clause {} ({tag}): {}", i + 1, crate::syntax::show(c).chars().take(300).collect::<String>()),
                    (Some(c), None) => format!("return {nth}, ensures clause {} (not written in the source: frame or bound): {}", i + 1, crate::syntax::show(c).chars().take(300).collect::<String>()),
                };
                let _ = std::fs::write(path, text);
            }
        };
        note(Some(dest_binary("/\\", t).map(|x| x.0).as_ref().unwrap_or(t)));
        if std::env::var("PEL_PROBE_AT").is_ok_and(|v| v == format!("{nth}:{}", i + 1)) {
            let c = dest_binary("/\\", t).map(|x| x.0).unwrap_or(t.clone());
            self.wait_at(&g.to(&c), &format!("return {nth}, clause {}", i + 1));
        }
        let begun = std::time::Instant::now();
        let timed = |ok: bool| {
            if let Ok(path) = std::env::var("PEL_CLAUSE_TIMES") {
                use std::io::Write;
                if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
                    let row = format!("{:.2}\t{nth}\t{}\t{}\n", begun.elapsed().as_secs_f64(), i + 1, if ok { "ok" } else { "no" });
                    let _ = f.write_all(row.as_bytes());
                }
            }
        };
        let mark = || {
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            ("clause", i, tags.get(i), tags.first() == Some(&"loop")).hash(&mut h);
            CLAUSE.with(|c| c.set(Some(h.finish())));
        };
        mark();
        let mut prove = |c: &Term| {
            let sub = g.to(c);
            let result = match &reuse {
                Some((heads, prior)) if heads.iter().any(|h| is_const(&crate::syntax::strip_app(c).0, h)) => self.dr_add(&sub, prior.to_vec(), k),
                _ => k(&sub),
            };
            result.inspect_err(|e| self.wait_at(&sub, &format!("clause {} failed: {}", i + 1, e.lines().next().unwrap_or(""))))
                .inspect_err(|_| timed(false)).map_err(|e| named(e, c)).inspect(|_| timed(true)).inspect(|_| note(None))
        };
        match dest_binary("/\\", t) {
            Some((a, b)) => {
                let first = prove(&a)?;
                if let Some((_, prior)) = &mut reuse {
                    for fact in conjuncts(&first)? {
                        if has_const(fact.concl(), "sq_put") || has_const(fact.concl(), "UPDATE") {
                            if let Ok(cv) = self.sx_simp(g, &[], fact.concl()) {
                                let normal = Thm::eq_mp(&cv, &fact)?;
                                if normal.concl() != fact.concl() {
                                    prior.push(fact);
                                    prior.push(normal);
                                    continue;
                                }
                            }
                        }
                        prior.push(fact);
                    }
                }
                conj(&first, &self.clause_goals(g, &b, tags, i + 1, reuse, k)?)
            }
            None => prove(t),
        }
    }

    fn wait_at(&self, g: &Goal, why: &str) {
        let Ok(dir) = std::env::var("PEL_PROBE") else { return };
        let dir = std::path::Path::new(&dir);
        let _ = std::fs::create_dir_all(dir);
        let _ = std::fs::write(dir.join("goal.txt"), format!("{why}\n{}", g.show()));
        let _ = std::fs::write(dir.join("ready"), "");
        let ask = dir.join("try.txt");
        let mut idle = std::time::Instant::now();
        loop {
            let Ok(text) = std::fs::read_to_string(&ask) else {
                if idle.elapsed().as_secs() > 1800 {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(50));
                continue;
            };
            let _ = std::fs::remove_file(&ask);
            if text.trim() == "quit" {
                break;
            }
            let start = std::time::Instant::now();
            let said = match self.script(g, &g.concl, text.trim()) {
                Ok(_) => format!("OK {:.1}s", start.elapsed().as_secs_f64()),
                Err(e) => format!("NO {:.1}s\n{}", start.elapsed().as_secs_f64(), e.chars().take(200000).collect::<String>()),
            };
            let _ = std::fs::write(dir.join("result.tmp"), said);
            let _ = std::fs::rename(dir.join("result.tmp"), dir.join("result.txt"));
            idle = std::time::Instant::now();
        }
        let _ = std::fs::remove_file(dir.join("ready"));
    }

    fn conj_goals(&self, g: &Goal, t: &Term, k: Next) -> Res<Thm> {
        match dest_binary("/\\", t) {
            Some((a, b)) => conj(&self.conj_goals(g, &a, k)?, &self.conj_goals(g, &b, k)?),
            None => k(&g.to(t)),
        }
    }

    fn probe(&self, tag: &str, th: &Thm, below: &[Thm]) {
        if std::env::var("PEL_TRACE").is_ok_and(|v| v == "4") {
            let rest: usize = below.iter().map(pel_hol::trace::new_bytes).sum();
            let n = pel_hol::trace::new_bytes(th);
            let mut rows = SIZES.lock().unwrap_or_else(|e| e.into_inner());
            let row = rows.entry((0, tag.to_string())).or_insert((0, 0));
            row.0 += 1;
            row.1 += n;
            rows.entry((0, "run_to: other".to_string())).or_insert((0, 0)).1 += rest;
        }
    }

    fn run_start(&self, g: &Goal) -> Res<Option<(Run, Thm)>> {
        let Some(parts) = reach_parts(&g.concl) else { return Ok(None) };
        let counted = parts.len() == 7;
        let found = match counted {
            false => (self.opened("fwd_step", 2)?, self.thms.get("reach_from"), self.thms.get("reaches_rule1")),
            true => (self.opened("fwd_step_in", 3)?, self.thms.get(if exact_run(&g.concl) { "reach_from_x" } else { "reach_from_in" }), self.thms.get("took_start")),
        };
        let (Some((vars, plain, open)), Some(land), Some(start)) = found else {
            return Ok(None);
        };
        let Some(pattern) = dest_binary("==>", plain.concl()).and_then(|(_, rest)| dest_binary("==>", &rest)).and_then(|(e, _)| e.dest_eq().map(|(l, _)| l.clone())) else {
            return Ok(None);
        };
        let mut names: Vec<String> = vec!["go_def".into(), "update_same".into()];
        for name in ["flag_not", "flag_zero", "flag_and"] {
            if self.thms.contains_key(name) {
                names.push(name.into());
            }
        }
        let mut chain = start.clone();
        for x in parts[..4].iter() {
            chain = spec(x, &chain)?;
        }
        Ok(Some((Run { parts, vars, pattern, open, land: land.clone(), names, counted }, chain)))
    }

    fn script(&self, g: &Goal, concl: &Term, text: &str) -> Res<Thm> {
        let key = (pruning() && deciding(text) && !crate::cert::replaying()).then(|| relevant_key(g, concl, text));
        if let Some(key) = key {
            let serial = crate::request::serial();
            let known = HOPELESS.with_borrow_mut(|(at, set)| {
                if *at != serial {
                    *at = serial;
                    set.clear();
                }
                set.contains(&key)
            });
            if known {
                return Err("arith cannot prove this".into());
            }
        }
        let r = self.script_run(g, concl, text);
        if let (Some(key), Err(e)) = (key, &r) {
            if !e.contains("out of time") && !e.contains("budget") {
                HOPELESS.with_borrow_mut(|(_, set)| set.insert(key));
            }
        }
        r
    }

    fn script_run(&self, g: &Goal, concl: &Term, text: &str) -> Res<Thm> {
        let cmds = parsed(text)?;
        let goal = Goal { asms: g.asms.clone(), concl: concl.clone() };
        sepregs::guard(|| crate::fragments::script(&goal, text, || crate::cert::aside(&goal, text, &mut || self.run(&goal, &cmds.commands))))
    }

    fn word_fact(&self, g: &Goal, state: &Term) -> Res<Option<Vec<Thm>>> {
        let hyps: Vec<Term> = g.asms.iter().map(|(_, t)| t.clone()).collect();
        for (t, eq, script, extra) in word_ops(state)? {
            let sub = is_const(&crate::syntax::strip_app(&t).0, "WSUB");
            let key = (t, hyps.clone());
            if self.failed.borrow().contains(&key) {
                continue;
            }
            let defs = self.run_defs.borrow().join(", ");
            let all = match defs.is_empty() {
                true => "WORD_def".to_string(),
                false => format!("{defs}, WORD_def"),
            };
            let flags = match self.thms.contains_key("flag_sum") {
                true => "{ apply flag_sum } | { apply flag_sum_lo } | { apply flag_lo_sum } | { apply flag_lo_lo } | { apply flag_add_lo; arith } | { apply flag_add_hi; arith } | { apply flag_lo_add; arith } | { apply flag_hi_add; arith } | ",
                false => "",
            };
            let fallback = format!("{{ arith | {{ unfold [WORD_def]; arith }} | {flags}auto [{all}] }}");
            let script = script.replace("ARITH", &fallback);
            self.failed.borrow_mut().push(key);
            let limit = crate::auto::limit(1);
            let mut with = g.clone();
            let mut bound = None;
            if let Some(x) = extra.as_ref().filter(|x| !sub && !g.asms.iter().any(|(_, t)| t == *x)) {
                if let Ok(b) = self.script(g, x, &fallback) {
                    with.asms.push((g.new_name(), x.clone()));
                    bound = Some(b);
                }
            }
            let got = self.script(&with, &eq, &script);
            limit.end();
            let th = match got {
                Ok(th) => th,
                Err(e) if e.contains("out of time") => {
                    return Err(format!("out of time while proving {}", crate::syntax::show(&eq)));
                }
                Err(_) => continue,
            };
            let th = match &bound {
                Some(b) => prove_hyp(b, &th)?,
                None => th,
            };
            let mut facts = vec![th];
            facts.extend(bound);
            if let Some(x) = extra.filter(|_| sub) {
                facts.push(self.script(g, &x, &format!("apply diff_spec; {fallback}"))?);
            }
            facts.truncate(2);
            return Ok(Some(facts));
        }
        Ok(None)
    }

    fn permit(&self, g: &Goal, c: &Term) -> Res<Thm> {
        let defs = self.run_defs.borrow().join(", ");
        let quick = "{ conjs >> { { apply arw0; arith } | { apply arr0; arith } | { intro; apply arw0; arith } | { intro; apply arr0; arith } | arith } }";
        let script = match defs.is_empty() {
            true => format!("{{ {quick} | auto 300 }}"),
            false => format!("{{ {quick} | auto 300 | auto 300 [{defs}] }}"),
        };
        if let Some(th) = slice_permit(g, c) {
            return Ok(th);
        }
        let limit = crate::auto::limit(1);
        let got = self.script(g, c, &script);
        limit.end();
        got
    }

    fn land(&self, g: &Goal, run: &Run, chain: &Thm, now: &Term, k: Next) -> Res<Thm> {
        if *now == run.parts[3] {
            return k(g);
        }
        let mut th = run.land.clone();
        for x in run.parts[..4].iter().chain([now]) {
            th = spec(x, &th)?;
        }
        let th = match run.counted {
            false => {
                let Some((p, _)) = open_quant("!", th.concl()) else { return Err("run_to: bad landing lemma".into()) };
                gen(&p, &mp(&spec(&p, &th)?, chain)?)?
            }
            true => {
                let (_, args) = crate::syntax::strip_app(chain.concl());
                let Some(took) = args.first() else { return Err("run_to: bad chain".into()) };
                mp(&spec(took, &th)?, chain)?
            }
        };
        self.probe("run_to: chain rest", chain, &[]);
        let mut below = vec![];
        let r = self.apply(g, &th, false, &mut |sub| {
            let r = k(sub);
            below.extend(r.iter().cloned());
            r
        });
        if let Ok(t) = &r {
            self.probe("run_to: landing", t, &below);
        }
        r
    }

    #[allow(clippy::too_many_arguments)]
    fn again(&self, g: &Goal, targets: &[Term], n: usize, run: &Run, chain: &Thm, now: &Term, count: usize, strict: bool, k: Next) -> Res<Thm> {
        let s = self.simplifier(g, &run.names, true, true)?;
        let new = s.conv(now).ok().and_then(|eq| rhs(&eq).ok().filter(|t| t != now).map(|t| (eq, t)));
        drop(s);
        let Some((eq, new)) = new else {
            return match strict {
                true => Err(stuck(g, n + count, now, "a new fact did not change the state")),
                false => self.ahead(g, targets, n, run, chain.clone(), now.clone(), count, k),
            };
        };
        let Kind::App(f, _) = chain.concl().kind() else { return Err("run_to: bad chain".into()) };
        self.probe("run_to: renorm", &eq, &[]);
        let chain = Thm::eq_mp(&ap_term(f, &eq)?, chain)?;
        self.ahead(g, targets, n, run, chain, new, count, k)
    }

    #[allow(clippy::too_many_arguments)]
    fn ahead(&self, g: &Goal, targets: &[Term], n: usize, run: &Run, mut chain: Thm, mut now: Term, mut count: usize, k: Next) -> Res<Thm> {
        let mut s = self.simplifier(g, &run.names, true, true)?;
        let why = loop {
            let Some(pc) = mach_pc(&now) else { break "the state is not a machine state".to_string() };
            let fact = match (self.wadd_quick(g, &pc), wadd_fact(&pc)?) {
                (Some(th), _) => Some(th),
                (None, Some((eq, script))) => Some(self.script(g, &eq, &script.replace("ARITH", "{ arith | { unfold [WORD_def]; arith } }"))?),
                (None, None) => None,
            };
            if let Some(th) = fact {
                drop(s);
                self.probe("run_to: address fact", &th, &[]);
                return self.add(g, None, &th, &mut |sub| self.again(sub, targets, n, run, &chain, &now, count, true, k));
            }
            if let Some(facts) = self.word_fact(g, &now)? {
                drop(s);
                self.probe("run_to: word fact", &facts[0], &[]);
                return self.add_all(g, &facts, &mut |sub| self.again(sub, targets, n, run, &chain, &now, count, false, k));
            }
            let (head, state) = crate::syntax::strip_app(&now);
            if is_const(&head, "COND") && state.len() == 3 {
                let th = match self.permit(g, &state[0]) {
                    Ok(th) => th,
                    Err(e) => {
                        let late = if e.contains("out of time") { "out of time: " } else { "" };
                        break format!("{late}the next state needs {}", show(&state[0]));
                    }
                };
                drop(s);
                self.probe("run_to: permission", &th, &[]);
                let mut facts = vec![th];
                facts.extend(byte_read(g, self.thms.get("byte_small"), &state[0], &state[1])?);
                return self.add_all(g, &facts, &mut |sub| self.again(sub, targets, n, run, &chain, &now, count, true, k));
            }
            if !is_const(&head, "Mach") || state.len() != 7 {
                break "the state is not a machine state".to_string();
            }
            let pc = &state[3];
            if n + count > 0 && targets.contains(pc) {
                drop(s);
                return match now == run.parts[3] {
                    true => k(g),
                    false => self.land(g, run, &chain, &now, &mut |sub| self.settle(sub, k)),
                };
            }
            if has_const(pc, "COND") {
                let Some(c) = inner_cond(pc) else { break "the address has no condition".to_string() };
                if known(g, &c) || unary("~", &c).is_ok_and(|nc| known(g, &nc)) {
                    break format!("the address still depends on {}", show(&c));
                }
                drop(s);
                return self.cases(g, &em(&c)?, &mut |sub| self.again(sub, targets, n, run, &chain, &now, count, true, k));
            }
            if n + count >= 4096 {
                return Err("run_to: 4096 steps without reaching an address".into());
            }
            let at = Term::app(&run.parts[0], pc)?;
            if !g.asms.iter().any(|(_, t)| t.dest_eq().is_some_and(|(l, _)| *l == at)) {
                break format!("no instruction is known at {}", show(pc));
            }
            let mut map: Vec<(Term, Term)> = run.vars[..4].iter().cloned().zip(run.parts[..4].iter().cloned()).collect();
            map.extend(run.vars[4..11].iter().cloned().zip(state.iter().cloned()));
            let term = Thm::inst(&map, &Thm::refl(&run.pattern)?)?;
            let Some((term, _)) = term.concl().dest_eq() else { break "bad step lemma".to_string() };
            let next = num_op("WADD", pc, &crate::arith::mk_numeral(4)?)?;
            if let Some(to) = self.wadd_quick(g, &next) {
                s.add(&to)?;
            }
            let eq = match s.conv(term) {
                Ok(eq) => eq,
                Err(e) => break e,
            };
            let after = rhs(&eq)?;
            let (head, state) = crate::syntax::strip_app(&after);
            if !(is_const(&head, "Mach") && state.len() == 7 || is_const(&head, "COND") && state.len() == 3) {
                break format!("the instruction at {} does not give a state: {}", show(pc), show(&after));
            }
            map.push((run.vars[11].clone(), after.clone()));
            self.probe("run_to: step equation", &eq, &[]);
            let before = chain.clone();
            let mut sum = None;
            if run.counted {
                let (_, args) = crate::syntax::strip_app(chain.concl());
                let Some(took) = args.first().cloned() else { break "bad chain".to_string() };
                let Some(th) = crate::arith::eval(&num_op("+", &took, &crate::arith::mk_numeral(1)?)?)? else { break "the count is not a number".to_string() };
                map.push((run.vars[12].clone(), took));
                map.push((run.vars[13].clone(), rhs(&th)?));
                sum = Some(th);
            }
            chain = prove_hyp(&eq, &prove_hyp(&chain, &Thm::inst(&map, &run.open)?)?)?;
            if let Some(th) = &sum {
                chain = prove_hyp(th, &chain)?;
            }
            self.probe("run_to: step link", &chain, &[before, eq.clone()]);
            now = after;
            count += 1;
        };
        Err(stuck(g, n + count, &now, &why))
    }

    fn run_to(&self, g: &Goal, targets: &[Term], n: usize, k: Next) -> Res<Thm> {
        match self.run_start(g)? {
            Some((run, chain)) => {
                let first = run.parts[3].clone();
                self.ahead(g, targets, n, &run, chain, first, 0, k)
            }
            None => Err(format!("the goal is not a run, or fwd_step and reach_from are missing:\n{}", g.show())),
        }
    }

    fn opened(&self, name: &str, premises: usize) -> Res<Option<(Vec<Term>, Thm, Thm)>> {
        thread_local! {
            static OPEN: std::cell::RefCell<BTreeMap<String, (Term, Vec<Term>, Thm, Thm)>> = const { std::cell::RefCell::new(BTreeMap::new()) };
        }
        let Some(lemma) = self.thms.get(name) else { return Ok(None) };
        if let Some((_, vars, plain, th)) = OPEN.with(|o| o.borrow().get(name).filter(|row| row.0 == *lemma.concl()).cloned()) {
            return Ok(Some((vars, plain, th)));
        }
        let (vars, plain) = spec_all(lemma)?;
        let plain = pel_hol::trace::seal(&plain)?;
        let mut th = plain.clone();
        for _ in 0..premises {
            th = undisch(&th)?;
        }
        let th = pel_hol::trace::seal(&th)?;
        OPEN.with(|o| o.borrow_mut().insert(name.to_string(), (lemma.concl().clone(), vars.clone(), plain.clone(), th.clone())));
        Ok(Some((vars, plain, th)))
    }

    fn wadd_quick(&self, g: &Goal, pc: &Term) -> Option<Thm> {
        self.wadd_try(g, pc).ok().flatten()
    }

    fn wadd_try(&self, g: &Goal, pc: &Term) -> Res<Option<Thm>> {
        let Some((vars, _, lemma)) = self.opened("wadd_off", 3)? else { return Ok(None) };
        let Some((a, k)) = dest_binary("WADD", pc) else { return Ok(None) };
        let Some((q, n)) = dest_binary("+", &a) else { return Ok(None) };
        let (Some(nv), Some(kv)) = (crate::arith::dest_numeral(&n), crate::arith::dest_numeral(&k)) else { return Ok(None) };
        let Some(end) = nv.checked_add(kv) else { return Ok(None) };
        let c = crate::arith::mk_numeral(end)?;
        let found = g.asms.iter().find_map(|(_, t)| {
            let (l, r) = dest_binary("<", t)?;
            let (base, m) = dest_binary("+", &l)?;
            let fits = is_const(&r, "WORD") && base == q && crate::arith::dest_numeral(&m)? >= end;
            fits.then(|| (t.clone(), m))
        });
        let Some((bound, m)) = found else { return Ok(None) };
        let Some(sum) = crate::arith::eval(&num_op("+", &n, &k)?)? else { return Ok(None) };
        let Some(le) = crate::arith::eval(&binary("<=", &c, &m)?)? else { return Ok(None) };
        let _ = bound;
        let map: Vec<(Term, Term)> = vars.into_iter().zip([q, n, k, c, m]).collect();
        Ok(Some(prove_hyp(&eqt_elim(&le)?, &prove_hyp(&sum, &Thm::inst(&map, &lemma)?)?)?))
    }

    fn rewrite_rest(&self, g: &Goal, s: &Simp, keep: &[Term], i: usize, k: Next) -> Res<Thm> {
        let Some((name, t)) = g.asms.get(i).cloned() else { return k(g) };
        if keep.contains(&t) {
            return self.rewrite_rest(g, s, keep, i + 1, k);
        }
        match s.conv(&t) {
            Ok(c) if rhs(&c)? != t => {
                let th = Thm::eq_mp(&c, &Thm::assume(&t)?)?;
                let mut sub = g.clone();
                sub.asms[i] = (name, th.concl().clone());
                let got = self.rewrite_rest(&sub, s, keep, i + 1, k)?;
                prove_hyp(&th, &got)
            }
            _ => self.rewrite_rest(g, s, keep, i + 1, k),
        }
    }

    fn rewrite_all(&self, g: &Goal, s: &Simp, i: usize, k: Next) -> Res<Thm> {
        let Some((name, t)) = g.asms.get(i).cloned() else { return k(g) };
        match s.conv(&t) {
            Ok(c) if rhs(&c)? != t => {
                let th = Thm::eq_mp(&c, &Thm::assume(&t)?)?;
                let mut sub = g.clone();
                sub.asms[i] = (name, th.concl().clone());
                let got = self.rewrite_all(&sub, s, i + 1, k)?;
                prove_hyp(&th, &got)
            }
            _ => self.rewrite_all(g, s, i + 1, k),
        }
    }

    fn diffs_step(&self, g: &Goal, found: &[Term], i: usize, k: Next) -> Res<Thm> {
        let Some(d) = found.get(i) else { return k(g) };
        let (_, args) = crate::syntax::strip_app(d);
        let want = binary("=", &args[0], &num_op("+", &args[1], d)?)?;
        if g.asms.iter().any(|(_, t)| *t == want) {
            return self.diffs_step(g, found, i + 1, k);
        }
        let source = if self.thms.contains_key("WORD_def") && crate::arith::dest_numeral(&args[0]).is_some() {
            "apply diff_spec; { arith | arith [WORD_def] }\nqed"
        } else {
            "apply diff_spec; arith\nqed"
        };
        let toks = crate::syntax::lex(source)?;
        let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
        match self.run(&Goal { asms: g.asms.clone(), concl: want }, &cmds) {
            Ok(th) => self.add(g, None, &th, &mut |sub| self.diffs_step(sub, found, i + 1, k)),
            Err(_) => self.diffs_step(g, found, i + 1, k),
        }
    }

    fn add_role(&self, g: &Goal, role: &str, count: &std::cell::Cell<usize>, th: &Thm, open: bool, k: Next) -> Res<Thm> {
        if dest_binary("/\\", th.concl()).is_some() {
            let (a, b) = (conjunct1(th)?, conjunct2(th)?);
            return self.add_role(g, role, count, &a, open, &mut |sub| self.add_role(sub, role, count, &b, open, k));
        }
        if let Some((x, body)) = g.open("?", th.concl())?.filter(|_| open) {
            let r = self.add_role(g, role, count, &Thm::assume(&body)?, open, k)?;
            return choose(&x, th, &r);
        }
        let n = count.get();
        count.set(n + 1);
        let r = self.add(g, Some(&format!("{role}_{n}")), th, k);
        count.set(n);
        r
    }

    fn add_all(&self, g: &Goal, facts: &[Thm], k: Next) -> Res<Thm> {
        match facts.split_first() {
            None => k(g),
            Some((first, rest)) => self.add(g, None, first, &mut |sub| self.add_all(sub, rest, k)),
        }
    }

    fn settle(&self, g: &Goal, k: Next) -> Res<Thm> {
        let rules = [Arg::List(vec![])];
        let mut called = false;
        let r = self.tactic(g, "simp", &rules, &mut |sub| {
            called = true;
            k(sub)
        });
        match r {
            Err(e) if !called && e.contains("nothing to simplify") => k(g),
            r => r,
        }
    }

    fn apply(&self, g: &Goal, start: &Thm, deep: bool, k: Next) -> Res<Thm> {
        let start = &beta_rule(start)?;
        let goal_beta = beta_norm(&g.concl)?;
        let goal = rhs(&goal_beta)?;
        let (mut vars, mut steps, mut t) = (vec![], vec![], start.concl().clone());
        let mut missing: Vec<String> = vec![];
        let mut wanted: Vec<Term> = vec![];
        loop {
            let mut m = Match::default();
            let hit = match_term(&t, &goal, &vars, &mut vec![], &mut m);
            let free_types = start.hyps().is_empty()
                || m.types.iter().all(|(n, t)| *t == Type::Var(n.clone()));
            if deep && hit && free_types && !steps.iter().flatten().all(|v| m.get(v).is_some()) {
                fn parts(t: &Term, out: &mut Vec<Term>) {
                    match dest_binary("/\\", t) {
                        Some((a, b)) => {
                            parts(&a, out);
                            parts(&b, out);
                        }
                        None => out.push(t.clone()),
                    }
                }
                let (mut need, mut have) = (vec![], vec![]);
                for w in &wanted {
                    parts(w, &mut need);
                }
                for (_, a) in &g.asms {
                    parts(a, &mut have);
                }
                need.retain(|n| vars.iter().any(|v| n.has_free(v)));
                fn search(need: &[Term], have: &[Term], vars: &[Term], m: &Match, left: &mut usize) -> Option<Match> {
                    let Some((n, rest)) = need.split_first() else { return Some(m.clone()) };
                    for h in have {
                        if *left == 0 {
                            return None;
                        }
                        *left -= 1;
                        let mut more = m.clone();
                        if match_term(n, h, vars, &mut vec![], &mut more) && more.types == m.types {
                            if let Some(done) = search(rest, have, vars, &more, left) {
                                return Some(done);
                            }
                        }
                    }
                    None
                }
                if let Some(done) = search(&need, &have, &vars, &m, &mut 20_000) {
                    m = done;
                } else {
                    let mut fuel = 4000usize;
                    let mut partial = m.clone();
                    need.truncate(128);
                    need.sort_by_cached_key(|p| std::cmp::Reverse(vars.iter().filter(|v| p.has_free(v)).count()));
                    for premise in &need {
                        if fuel == 0 || vars.iter().all(|v| partial.get(v).is_some()) {
                            break;
                        }
                        if !vars.iter().any(|v| partial.get(v).is_none() && premise.has_free(v)) {
                            continue;
                        }
                        for known in have.iter().rev() {
                            if fuel == 0 {
                                break;
                            }
                            fuel -= 1;
                            let mut more = partial.clone();
                            if match_term(premise, known, &vars, &mut vec![], &mut more) && more.types == m.types {
                                partial = more;
                                break;
                            }
                        }
                    }
                    if vars.iter().all(|v| partial.get(v).is_some()) {
                        m = partial;
                    }
                }
            }
            let bound = steps.iter().flatten().all(|v| m.get(v).is_some());
            if hit && free_types && !bound && missing.is_empty() {
                for v in steps.iter().flatten() {
                    if m.get(v).is_none() {
                        missing.push(show(v).split('%').next().unwrap_or_default().to_string());
                    }
                }
            }
            if hit && free_types && bound {
                let th = match start.hyps().is_empty() {
                    true => Thm::inst_type(&m.types, start)?,
                    false => start.clone(),
                };
                if start.hyps().is_empty() {
                    let (own, open, wants) = unfolded(&th, &steps)?;
                    let mut map = vec![];
                    for (v, x) in own.iter().zip(steps.iter().flatten()) {
                        map.push((v.clone(), m.get(x).ok_or("unbound variable")?.clone()));
                    }
                    let applied = Thm::inst(&map, &open)?;
                    let specialize = crate::request::search().open;
                    let direct = specialize && open.hyps().len() == applied.hyps().len()
                        && open.hyps().iter().eq(wants.iter().map(Thm::concl));
                    let mut th = applied.clone();
                    for (i, w) in wants.iter().enumerate() {
                        let a = if direct { applied.hyps()[i].clone() } else { Thm::inst(&map, w)?.concl().clone() };
                        let got = if specialize && !a.has_redex() {
                            self.conj_goals(g, &a, k)?
                        } else {
                            let beta = beta_norm(&a)?;
                            let rhs = rhs(&beta)?;
                            let got = self.conj_goals(g, &rhs, k)?;
                            if rhs == a { got } else { Thm::eq_mp(&sym(&beta)?, &got)? }
                        };
                        th = prove_hyp(&got, &th)?;
                    }
                    return Thm::eq_mp(&sym(&goal_beta)?, &beta_rule(&th)?);
                }
                let mut th = th;
                for s in &steps {
                    th = match s {
                        Some(v) => spec(m.get(v).ok_or("unbound variable")?, &th)?,
                        None => {
                            if dest_unary("~", th.concl()).is_some() {
                                th = not_elim(&th)?;
                            }
                            let (a, _) = dest_binary("==>", th.concl()).ok_or("apply")?;
                            let beta = beta_norm(&a)?;
                            let got = self.conj_goals(g, &rhs(&beta)?, k)?;
                            mp(&th, &Thm::eq_mp(&sym(&beta)?, &got)?)?
                        }
                    };
                }
                return Thm::eq_mp(&sym(&goal_beta)?, &beta_rule(&th)?);
            }
            if let Some((x, body)) = open_quant("!", &t) {
                vars.push(x.clone());
                steps.push(Some(x));
                t = body;
            } else if let Some((a, b)) = dest_binary("==>", &t) {
                steps.push(None);
                wanted.push(a);
                t = b;
            } else if dest_unary("~", &t).is_some() && is_const(&goal, "F") {
                steps.push(None);
                wanted.extend(dest_unary("~", &t));
                t = goal.clone();
            } else if !missing.is_empty() {
                return Err(format!(
                    "the fact matches the goal, but {} appear only in its premises; give them in order, as apply name \"...\"",
                    missing.join(", ")
                ));
            } else {
                return Err("the fact does not match the goal".into());
            }
        }
    }

    fn tactic(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        if name == "paths" {
            use std::hash::{Hash, Hasher};
            thread_local! {
                static LOST: std::cell::RefCell<std::collections::HashSet<u64>> = std::cell::RefCell::new(std::collections::HashSet::new());
            }
            let mut h = std::collections::hash_map::DefaultHasher::new();
            for (_, t) in &g.asms {
                show(t).hash(&mut h);
            }
            show(&g.concl).hash(&mut h);
            format!("{args:?}").hash(&mut h);
            let key = h.finish();
            if LOST.with(|l| l.borrow().contains(&key)) {
                return Err("paths: this search already failed on the same goal".into());
            }
            let got = self.tactic_do_named(g, name, args, k);
            if got.as_ref().is_err_and(|e| e.contains("ran out of budget") || e.contains("is stuck")) {
                LOST.with(|l| l.borrow_mut().insert(key));
            }
            return got;
        }
        self.tactic_do_named(g, name, args, k)
    }

    fn tactic_do_named(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        let swap = matches!(name, "simp" | "simp_all" | "simp_at" | "simp_hyp")
            && args.iter().any(|a| matches!(a, Arg::List(l) if l.iter().any(|x| x == "UPDATE_def")))
            && sepregs::on()
            && sepdrive::driving()
            && self.thms.contains_key("upd_read");
        if swap && self.reads_on()? {
            let args: Vec<Arg> = args.iter().map(|a| match a {
                Arg::List(l) if !l.iter().any(|x| x == "upd_read") => Arg::List(l.iter().cloned().chain(["upd_read".to_string()]).collect()),
                other => other.clone(),
            }).collect();
            let was = crate::simp::reads(Some(sepregs::read_hook));
            let r = self.tactic_labelled(g, name, &args, &mut |sub| {
                let inner = crate::simp::reads(was);
                let r = k(sub);
                crate::simp::reads(inner);
                r
            });
            crate::simp::reads(was);
            return r;
        }
        self.tactic_labelled(g, name, args, k)
    }

    fn tactic_labelled(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        if std::env::var("PEL_TAC_START").is_ok() {
            eprintln!("tac> {name} {} |- {}", args.iter().take(1).map(|a| format!("{a:?}").chars().take(60).collect::<String>()).collect::<String>(), crate::syntax::show_short(&g.concl, 400).chars().take(std::env::var("PEL_TAC_START").ok().and_then(|v| v.parse::<usize>().ok()).filter(|n| *n > 1).unwrap_or(160)).collect::<String>());
        }
        if crate::stats::on() {
            let upd = args.iter().any(|a| matches!(a, Arg::List(l) if l.iter().any(|x| x == "UPDATE_def" || x == "upd_read")));
            let label = if upd { format!("{name}+U") } else { name.to_string() };
            return sepregs::tac(&label, || self.tactic_traced(g, name, args, k));
        }
        self.tactic_traced(g, name, args, k)
    }

    fn tactic_traced(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        let Ok(want) = std::env::var("PEL_TAC_TRACE") else { return self.tactic_do(g, name, args, k) };
        if !want.split(',').any(|w| w == name || w == "all") {
            return self.tactic_do(g, name, args, k);
        }
        let reached = std::cell::Cell::new(false);
        let r = self.tactic_do(g, name, args, &mut |sub| {
            reached.set(true);
            k(sub)
        });
        if let (Err(e), false) = (&r, reached.get()) {
            eprintln!("tac {name} FAIL {} :: {}", crate::syntax::show(&g.concl).chars().take(500).collect::<String>(), e.lines().next().unwrap_or_default().chars().take(160).collect::<String>());
            if want.split(',').any(|w| w.strip_prefix('=').is_some_and(|p| crate::syntax::show(&g.concl).starts_with(p))) {
                for (n, t) in &g.asms {
                    let text = crate::syntax::show(t);
                    if !text.starts_with("f (q") && !text.starts_with("f q") {
                        eprintln!("tach   {n}: {}", text.chars().take(400).collect::<String>());
                    }
                }
            }
        }
        r
    }

    fn tactic_do(&self, g: &Goal, name: &str, args: &[Arg], k: Next) -> Res<Thm> {
        let list = |args: &[Arg]| -> Vec<String> {
            args.iter().flat_map(|a| if let Arg::List(l) = a { l.clone() } else { vec![] }).collect()
        };
        match (name, args) {
            ("intro", []) => self.intro(g, usize::MAX, k),
            ("cross", rest) => self.cross(g, &list(rest), k),
            ("unhold", []) => self.unhold(g, k),
            ("subst_at", [Arg::Id(n)]) => self.subst_at(g, n, k),
            ("fit", []) => self.fit(g),
            ("akin", []) => self.akin(g, &[], 2),
            ("akin", [Arg::List(_)]) => {
                let mut extra = vec![];
                for n in list(args) {
                    extra.push(self.lookup(g, &n)?);
                }
                self.akin(g, &extra, 2)
            }
            ("slice_at", []) => {
                let (a, b) = g.concl.dest_eq().ok_or("slice_at: expected an equality")?;
                let (head, left) = crate::syntax::strip_app(a);
                let (other, right) = crate::syntax::strip_app(b);
                if !is_const(&head, "sq_at") || head != other || left.len() != 2 || right.len() != 2 || left[1] != right[1] {
                    return Err("slice_at: expected two reads at the same index".into());
                }
                let rule = self.thms.get("sq_at_sub").ok_or("slice_at: no subrange rule")?;
                let mut facts = vec![];
                for (_, t) in &g.asms {
                    let Some((sub, _)) = t.dest_eq() else { continue };
                    let (f, args) = crate::syntax::strip_app(sub);
                    if !is_const(&f, "sq_sub") || args.len() != 3 || args[0] != left[0] && args[0] != right[0] {
                        continue;
                    }
                    let i = num_op("DIFF", &left[1], &args[1])?;
                    let at = ap_thm(&ap_term(&head, &Thm::assume(t)?)?, &i)?;
                    let read = args.iter().chain([&i]).try_fold(rule.clone(), |th, x| spec(x, &th))?;
                    facts.push(Thm::trans(&sym(&read)?, &at)?);
                }
                if facts.is_empty() {
                    return Err("slice_at: no matching subrange".into());
                }
                self.add_all(g, &facts, k)
            }
            ("guarded_unique", offsets) => {
                let (prems, goal) = sep::premises(&g.concl);
                let post = prems.last().ok_or("guarded_unique: missing contract")?;
                let mut clauses = vec![];
                sep::conj_parts(post, &mut clauses);
                let slices = has_const(post, "sq_sub") && dest_unary("!", &goal).is_some();
                if slices && prems.len() >= 2 {
                    sep::conj_parts(&prems[prems.len() - 2], &mut clauses);
                }
                let mut guards = vec![];
                for clause in clauses {
                    let Some((guard, _)) = dest_binary("==>", &clause) else { continue };
                    let mut parts = vec![];
                    sep::conj_parts(&guard, &mut parts);
                    for p in parts {
                        let test = dest_unary("~", &p).unwrap_or(p);
                        if !guards.contains(&test) {
                            guards.push(test);
                        }
                    }
                }
                let mut choices: Vec<(&Term, Option<&Term>)> = vec![];
                for guard in &guards {
                    let opposite = |prev: &Term| {
                        [("<", "<="), ("<=", "<")].into_iter().any(|(p, q)| {
                            dest_binary(p, prev).is_some_and(|(x, y)| dest_binary(q, guard) == Some((y, x)))
                        })
                    };
                    if let Some((_, complement)) = choices.iter_mut().find(|(prev, _)| opposite(prev)) {
                        *complement = Some(guard);
                    } else {
                        choices.push((guard, None));
                    }
                }
                if choices.is_empty() || choices.len() > 3 {
                    return Err("guarded_unique: expected one to three independent tests".into());
                }
                let mut script = match dest_unary("!", &goal) {
                    Some(_) if !offsets.is_empty() => {
                        let (point, _) = g.open("!", &goal)?.ok_or("guarded_unique: expected an index")?;
                        let index = show(&point);
                        let mut steps = format!("simp []; intro; each_at \"{index}\" h; ");
                        for offset in offsets {
                            let Arg::Str(text) = offset else { return Err("guarded_unique: expected an offset".into()) };
                            let at = show(&self.parse(g, text, None)?);
                            steps += &format!("each_at \"DIFF {index} ({at})\" h; ");
                        }
                        steps + if slices { "{ { diffs; close } | { slice_at; diffs; close } }" } else { "diffs; close" }
                    }
                    Some(_) if slices => "simp []; each h; intro; { close | { slice_at; diffs; close } }".to_string(),
                    Some(_) => "simp []; each h; intro; close".to_string(),
                    None => "simp []; intro; close".to_string(),
                };
                for (i, (guard, complement)) in choices.iter().enumerate().rev() {
                    let (yes, no) = match complement {
                        Some(other) => {
                            let text = show(other);
                            (
                                format!("have opposite{i} \"~({text})\" {{ arith }}; "),
                                format!("have opposite{i} \"{text}\" {{ arith }}; "),
                            )
                        }
                        None => (String::new(), String::new()),
                    };
                    script = format!("cases \"{}\" {{ {yes}{script} }} {{ {no}{script} }}", show(guard));
                }
                self.script(g, &g.concl, &script)
            }
            ("each" | "each_at", names) if !names.is_empty() => {
                fn loose(t: &Term, depth: u32) -> bool {
                    match t.kind() {
                        Kind::Bound(i) => *i >= depth,
                        Kind::App(f, a) => loose(f, depth) || loose(a, depth),
                        Kind::Abs(_, b) => loose(b, depth + 1),
                        _ => false,
                    }
                }
                fn redexes(t: &Term, out: &mut Vec<Term>) {
                    match t.kind() {
                        Kind::App(f, a) => {
                            if matches!(f.kind(), Kind::Abs(..)) && !loose(a, 0) && !out.contains(a) {
                                out.push(a.clone());
                            }
                            redexes(f, out);
                            redexes(a, out);
                        }
                        Kind::Abs(_, b) => redexes(b, out),
                        _ => {}
                    }
                }
                fn reaches(t: &Term) -> bool {
                    match (dest_unary("!", t), dest_binary("==>", t), dest_binary("/\\", t)) {
                        (Some(_), ..) => true,
                        (_, Some((_, b)), _) => reaches(&b),
                        (_, _, Some((a, b))) => reaches(&a) || reaches(&b),
                        _ => false,
                    }
                }
                fn instances(th: &Thm, x: &Term, depth: usize, out: &mut Vec<Thm>) -> Res<()> {
                    let c = th.concl().clone();
                    if let Some(f) = dest_unary("!", &c) {
                        if f.ty().dest_fun().is_some_and(|d| d.0 == x.ty()) {
                            out.push(beta_rule(&spec(x, th)?)?);
                        }
                        return Ok(());
                    }
                    if depth == 0 {
                        return Ok(());
                    }
                    if dest_binary("/\\", &c).is_some() {
                        instances(&conjunct1(th)?, x, depth - 1, out)?;
                        instances(&conjunct2(th)?, x, depth - 1, out)?;
                    } else if let Some((a, _)) = dest_binary("==>", &c) {
                        let mut inner = vec![];
                        instances(&mp(th, &Thm::assume(&a)?)?, x, depth - 1, &mut inner)?;
                        for t in inner {
                            out.push(disch(&a, &t)?);
                        }
                    }
                    Ok(())
                }
                let (opened, names, mut at) = match (name, names) {
                    ("each_at", [Arg::Str(point), rest @ ..]) if !rest.is_empty() => (None, rest, vec![self.parse(g, point, None)?]),
                    ("each_at", _) => return Err("each_at: expected an expression and fact prefixes".into()),
                    _ => (g.open("!", &g.concl)?, names, vec![]),
                };
                if opened.is_none() && at.is_empty() {
                    if let Some((a, b)) = dest_binary("==>", &g.concl).filter(|(_, b)| reaches(b)) {
                        let got = self.add(&g.to(&b), None, &Thm::assume(&a)?, &mut |sub| self.tactic(sub, "each", names, k))?;
                        return disch(&a, &got);
                    }
                    if let Some((a, b)) = dest_binary("/\\", &g.concl).filter(|(a, b)| reaches(a) || reaches(b)) {
                        let mut one = |t: &Term| match reaches(t) {
                            true => self.tactic(&g.to(t), "each", names, k),
                            false => k(&g.to(t)),
                        };
                        let left = one(&a)?;
                        return conj(&left, &one(&b)?);
                    }
                }
                match &opened {
                    Some((x, _)) => at.push(x.clone()),
                    None if at.is_empty() => redexes(&g.concl, &mut at),
                    None => {}
                }
                if at.is_empty() {
                    return Err("each: nothing to use the facts at".into());
                }
                let mut facts: Vec<Thm> = vec![];
                for (n, t) in &g.asms {
                    let named = names.iter().any(|a| matches!(a, Arg::Id(p) | Arg::Str(p) if n.starts_with(p.as_str())));
                    if !named {
                        continue;
                    }
                    for x in &at {
                        let mut got = vec![];
                        instances(&Thm::assume(t)?, x, 3, &mut got)?;
                        for th in got {
                            if !facts.iter().any(|f| f.concl() == th.concl()) && !g.asms.iter().any(|(_, a)| a == th.concl()) {
                                facts.push(th);
                            }
                        }
                    }
                }
                match opened {
                    Some((x, body)) => gen(&x, &self.add_all(&g.to(&body), &facts, k)?),
                    None => self.add_all(g, &facts, k),
                }
            }
            ("reads_chase", names) if !names.is_empty() => {
                fn free(t: &Term, depth: u32) -> bool {
                    match t.kind() {
                        Kind::Bound(i) => *i < depth,
                        Kind::App(f, a) => free(f, depth) && free(a, depth),
                        Kind::Abs(_, b) => free(b, depth + 1),
                        _ => true,
                    }
                }
                fn fits(pat: &Term, t: &Term, got: &mut Option<Term>) -> bool {
                    if matches!(pat.kind(), Kind::Bound(0)) {
                        return match got {
                            Some(x) => x == t,
                            None => {
                                *got = Some(t.clone());
                                free(t, 0)
                            }
                        };
                    }
                    if free(pat, 0) {
                        return pat == t;
                    }
                    match (pat.kind(), t.kind()) {
                        (Kind::App(f, a), Kind::App(g, b)) => fits(f, g, got) && fits(a, b, got),
                        _ => false,
                    }
                }
                fn scan(pat: &Term, t: &Term, out: &mut Vec<Term>) {
                    let mut got = None;
                    if fits(pat, t, &mut got) {
                        if let Some(x) = got {
                            if !out.contains(&x) {
                                out.push(x);
                            }
                        }
                    }
                    match t.kind() {
                        Kind::App(f, a) => {
                            scan(pat, f, out);
                            scan(pat, a, out);
                        }
                        Kind::Abs(_, b) => scan(pat, b, out),
                        _ => {}
                    }
                }
                let mut pats = vec![];
                for (n, t) in &g.asms {
                    if !names.iter().any(|a| matches!(a, Arg::Id(p) | Arg::Str(p) if n.starts_with(p.as_str()))) {
                        continue;
                    }
                    let Some(f) = dest_unary("!", t) else { continue };
                    let Kind::Abs(_, body) = f.kind() else { continue };
                    let mut inner = body.clone();
                    while let Some((_, b)) = dest_binary("==>", &inner) {
                        inner = b;
                    }
                    let left = match (inner.dest_eq(), dest_binary("<", &inner)) {
                        (Some((l, _)), _) => l.clone(),
                        (_, Some((l, _))) => l,
                        _ => continue,
                    };
                    pats.push((t.clone(), f.clone(), left));
                }
                let mut done: Vec<(usize, Term)> = vec![];
                let mut facts: Vec<Thm> = vec![];
                let mut front = vec![g.concl.clone()];
                for _ in 0..200 {
                    let mut next = vec![];
                    for (i, (t, f, left)) in pats.iter().enumerate() {
                        let mut at = vec![];
                        for l in &front {
                            scan(left, l, &mut at);
                        }
                        for x in at {
                            if f.ty().dest_fun().is_some_and(|d| d.0 == x.ty()) && !done.contains(&(i, x.clone())) {
                                let th = beta_rule(&spec(&x, &Thm::assume(t)?)?)?;
                                next.push(th.concl().clone());
                                facts.push(th);
                                done.push((i, x));
                            }
                        }
                    }
                    if next.is_empty() || facts.len() > 600 {
                        break;
                    }
                    front = next;
                }
                self.add_all(g, &facts, k)
            }
            ("reads" | "reads_last", names) if !names.is_empty() => {
                let last: Vec<Term> = match name {
                    "reads_last" => g.asms.iter().map(|a| a.1.clone()).collect(),
                    _ => vec![],
                };
                fn free(t: &Term, depth: u32) -> bool {
                    match t.kind() {
                        Kind::Bound(i) => *i < depth,
                        Kind::App(f, a) => free(f, depth) && free(a, depth),
                        Kind::Abs(_, b) => free(b, depth + 1),
                        _ => true,
                    }
                }
                fn fits(pat: &Term, t: &Term, got: &mut Option<Term>) -> bool {
                    if matches!(pat.kind(), Kind::Bound(0)) {
                        return match got {
                            Some(x) => x == t,
                            None => {
                                *got = Some(t.clone());
                                free(t, 0)
                            }
                        };
                    }
                    if free(pat, 0) {
                        return pat == t;
                    }
                    match (pat.kind(), t.kind()) {
                        (Kind::App(f, a), Kind::App(g, b)) => fits(f, g, got) && fits(a, b, got),
                        _ => false,
                    }
                }
                fn scan(pat: &Term, t: &Term, out: &mut Vec<Term>) {
                    let mut got = None;
                    if fits(pat, t, &mut got) {
                        if let Some(x) = got {
                            if !out.contains(&x) {
                                out.push(x);
                            }
                        }
                    }
                    match t.kind() {
                        Kind::App(f, a) => {
                            scan(pat, f, out);
                            scan(pat, a, out);
                        }
                        Kind::Abs(_, b) => scan(pat, b, out),
                        _ => {}
                    }
                }
                let mut facts = vec![];
                for (n, t) in &g.asms {
                    if !names.iter().any(|a| matches!(a, Arg::Id(p) | Arg::Str(p) if n.starts_with(p.as_str()))) {
                        continue;
                    }
                    let Some(f) = dest_unary("!", t) else { continue };
                    let Kind::Abs(_, body) = f.kind() else { continue };
                    let mut inner = body.clone();
                    while let Some((_, b)) = dest_binary("==>", &inner) {
                        inner = b;
                    }
                    let Some((left, _)) = inner.dest_eq() else { continue };
                    let mut at = vec![];
                    scan(left, &g.concl, &mut at);
                    for l in &last {
                        scan(left, l, &mut at);
                    }
                    for x in &at {
                        if f.ty().dest_fun().is_some_and(|d| d.0 == x.ty()) {
                            facts.push(beta_rule(&spec(x, &Thm::assume(t)?)?)?);
                        }
                    }
                }
                let mut bounds = vec![];
                for (n, t) in &g.asms {
                    if !names.iter().any(|a| matches!(a, Arg::Id(p) | Arg::Str(p) if n.starts_with(p.as_str()))) {
                        continue;
                    }
                    let Some(f) = dest_unary("!", t) else { continue };
                    let Kind::Abs(_, body) = f.kind() else { continue };
                    let mut inner = body.clone();
                    while let Some((_, b)) = dest_binary("==>", &inner) {
                        inner = b;
                    }
                    let Some((left, _)) = dest_binary("<", &inner) else { continue };
                    let mut at = vec![];
                    scan(&left, &g.concl, &mut at);
                    for l in &last {
                        scan(&left, l, &mut at);
                    }
                    for th in &facts {
                        scan(&left, th.concl(), &mut at);
                    }
                    for x in &at {
                        if f.ty().dest_fun().is_some_and(|d| d.0 == x.ty()) {
                            bounds.push(beta_rule(&spec(x, &Thm::assume(t)?)?)?);
                        }
                    }
                }
                facts.extend(bounds);
                self.add_all(g, &facts, k)
            }
            ("intro1", []) => self.intro(g, 1, k),
            ("intro_as", args) if !args.is_empty() => {
                let names: Vec<String> = args
                    .iter()
                    .map(|a| match a {
                        Arg::Str(t) | Arg::Id(t) => Ok(t.clone()),
                        _ => Err("intro_as: expected names".to_string()),
                    })
                    .collect::<Res<_>>()?;
                self.intro_as(g, &names, k)
            }
            ("intro_role" | "intro_open", [Arg::Str(role) | Arg::Id(role)]) => {
                let (a, b) = dest_binary("==>", &g.concl).ok_or("intro_role: the goal is not an implication")?;
                let count = std::cell::Cell::new(0usize);
                let got = self.add_role(&g.to(&b), role, &count, &Thm::assume(&a)?, name == "intro_open", k)?;
                disch(&a, &got)
            }
            ("split_role", [Arg::Id(n), Arg::Str(role) | Arg::Id(role)]) => {
                let th = self.lookup(g, n)?;
                self.add_role(g, role, &std::cell::Cell::new(0usize), &th, false, k)
            }
            ("split", []) => {
                if let Some((a, b)) = dest_binary("/\\", &g.concl) {
                    return conj(&k(&g.to(&a))?, &k(&g.to(&b))?);
                }
                match g.concl.dest_eq() {
                    Some((a, b)) if *a.ty() == Type::bool() => {
                        let there = k(&g.to(&binary("==>", a, b)?))?;
                        imp_antisym(&there, &k(&g.to(&binary("==>", b, a)?))?)
                    }
                    _ => Err("expected a conjunction or an equivalence".into()),
                }
            }
            ("conjs", []) => self.conj_goals(g, &g.concl, k),
            ("clauses", [Arg::List(heads), tags @ ..]) if tags.iter().all(|a| matches!(a, Arg::Str(_))) => {
                let tags: Vec<&str> = tags.iter().filter_map(|a| if let Arg::Str(s) = a { Some(s.as_str()) } else { None }).collect();
                self.clause_goals(g, &g.concl, &tags, 0, Some((heads, &mut vec![])), k)
            }
            ("clauses", tags) if tags.iter().all(|a| matches!(a, Arg::Str(_))) => {
                let tags: Vec<&str> = tags.iter().filter_map(|a| if let Arg::Str(s) = a { Some(s.as_str()) } else { None }).collect();
                self.clause_goals(g, &g.concl, &tags, 0, None, k)
            }
            ("probe", []) => {
                self.wait_at(g, "probe");
                k(g)
            }
            ("alone", []) => {
                let mut sub = g.clone();
                sub.asms.clear();
                k(&sub)
            }
            ("relevant", []) => relevant::relevant(g, k),
            ("focus", args) => {
                let keep = list(args);
                let noise = [
                    "UPDATE", "pushed", "WADD", "WSUB", "WMUL", "moves_on", "reaches", "installed", "fine", "stack", "outer", "pickm",
                    "pick", "safe", "meets", "tame", "owned", "Mach", "at",
                ];
                let mut sub = g.clone();
                let mut heaps = vec![];
                for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
                    first_heaps(t, &mut heaps);
                }
                let mut back = vec![];
                if !heaps.is_empty() {
                    let mut free = vec![];
                    for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
                        t.free_vars(&mut free);
                    }
                    let used: Vec<String> = free.iter().map(show).collect();
                    let mut n = 0;
                    for heap in &heaps {
                        let mut name = format!("hp{n}");
                        while used.contains(&name) {
                            n += 1;
                            name = format!("hp{n}");
                        }
                        n += 1;
                        let v = Term::var(&name, heap.ty().clone())?;
                        for (_, t) in sub.asms.iter_mut() {
                            *t = replace_sub(t, heap, &v)?;
                        }
                        sub.concl = replace_sub(&sub.concl, heap, &v)?;
                        back.push((v, heap.clone()));
                    }
                }
                sub.asms.retain(|(name, t)| {
                    let quantified = dest_unary("!", t).is_some();
                    !noise.iter().any(|n| has_const(t, n))
                        && !mentions_code(t)
                        && !scratch(t)
                        && !generated(name)
                        && (!quantified || keep.iter().any(|k| name.starts_with(k.as_str())) || ranged(t))
                });
                if std::env::var("PEL_TRACE").is_ok_and(|v| v == "2") {
                    eprintln!("focus: {} facts", sub.asms.len());
                    for (n, t) in &sub.asms {
                        eprintln!("focus:   {n}: {}", show(t).chars().take(160).collect::<String>());
                    }
                    eprintln!("focus: |- {}", show(&sub.concl).chars().take(200).collect::<String>());
                }
                match back.is_empty() {
                    true => k(&sub),
                    false => Thm::inst(&back, &k(&sub)?),
                }
            }
            ("wordsr", args) => {
                let defs = list(args);
                let all = match defs.is_empty() {
                    true => "WORD_def".to_string(),
                    false => format!("{}, WORD_def", defs.join(", ")),
                };
                let flags = match self.thms.contains_key("flag_sum") {
                    true => "{ apply flag_sum } | ",
                    false => "",
                };
                let fallback = format!("{{ arith | {{ unfold [WORD_def]; arith }} | {flags}auto [{all}] }}");
                let mut cur = g.clone();
                let mut eqs: Vec<Thm> = vec![];
                for _ in 0..4 {
                    let mut facts: Vec<Thm> = vec![];
                    for (_, eq, script, _) in word_ops(&cur.concl)? {
                        let script = script.replace("ARITH", &fallback);
                        let toks = crate::syntax::lex(&format!("{script}\nqed"))?;
                        let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                        if let Ok(th) = self.run(&Goal { asms: g.asms.clone(), concl: eq }, &cmds) {
                            facts.push(th);
                        }
                    }
                    if facts.is_empty() {
                        break;
                    }
                    let Ok(eq) = Simp::over(&facts, &[]).and_then(|s| s.conv(&cur.concl)) else { break };
                    cur = cur.to(&rhs(&eq)?);
                    eqs.push(eq);
                }
                if eqs.is_empty() {
                    return Err("wordsr: no word operation to rewrite".into());
                }
                let mut th = k(&cur)?;
                for eq in eqs.iter().rev() {
                    th = Thm::eq_mp(&sym(eq)?, &th)?;
                }
                Ok(th)
            }
            ("words", args) => {
                let defs = list(args);
                let all = match defs.is_empty() {
                    true => "WORD_def".to_string(),
                    false => format!("{}, WORD_def", defs.join(", ")),
                };
                let flags = match self.thms.contains_key("flag_sum") {
                    true => "{ apply flag_sum } | ",
                    false => "",
                };
                let fallback = format!("{{ arith | {{ unfold [WORD_def]; arith }} | {flags}auto [{all}] }}");
                let mut terms: Vec<Term> = g.asms.iter().map(|(_, t)| t.clone()).collect();
                terms.push(g.concl.clone());
                let mut tried: Vec<Term> = vec![];
                let mut facts: Vec<Thm> = vec![];
                for t in &terms {
                    if let Some((l, _)) = t.dest_eq() {
                        let (head, _) = crate::syntax::strip_app(&l);
                        if ["WSUB", "WADD", "WMUL", "WDIV"].iter().any(|n| is_const(&head, n)) {
                            continue;
                        }
                    }
                    for (op, eq, script, extra) in word_ops(t)? {
                        if tried.contains(&op) {
                            continue;
                        }
                        tried.push(op);
                        let script = script.replace("ARITH", &fallback);
                        let toks = crate::syntax::lex(&format!("{script}\nqed"))?;
                        let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                        let Ok(th) = self.run(&Goal { asms: g.asms.clone(), concl: eq }, &cmds) else { continue };
                        facts.push(th);
                        if let Some(x) = extra {
                            let toks = crate::syntax::lex(&format!("apply diff_spec; {fallback}\nqed"))?;
                            let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                            if let Ok(th) = self.run(&Goal { asms: g.asms.clone(), concl: x }, &cmds) {
                                facts.push(th);
                            }
                        }
                    }
                }
                self.add_all(g, &facts, k)
            }
            ("paths", args) => {
                let mut names: Vec<String> = list(args).into_iter().filter(|n| !folded(n)).collect();
                names.push("cond_imp".into());
                let mut thms = vec![];
                for n in &names {
                    thms.push(self.lookup(g, n)?);
                }
                for (_, t) in &g.asms {
                    if let Some((l, r)) = t.dest_eq() {
                        if matches!(r.kind(), Kind::Var(..)) && matches!(l.kind(), Kind::App(f, _) if matches!(f.kind(), Kind::Var(..))) {
                            thms.push(Thm::assume(t)?);
                        }
                    }
                }
                let mut s = Simp::based(&thms, &self.base_rules()?)?;
                if let Some(c) = self.thms.get("imp_cong") {
                    s = s.with_cong(self.imp_cong(c)?);
                }
                let eq = s.conv(&g.concl)?;
                let new = rhs(&eq)?;
                if is_const(&new, "T") {
                    return eqt_elim(&eq);
                }
                Thm::eq_mp(&sym(&eq)?, &self.paths(&g.to(&new), args)?)
            }
            ("left", []) | ("right", []) => {
                let (a, b) = dest_binary("\\/", &g.concl).ok_or("expected a disjunction")?;
                match name {
                    "left" => disj1(&k(&g.to(&a))?, &b),
                    _ => disj2(&a, &k(&g.to(&b))?),
                }
            }
            ("exists", list) => {
                let Some((Arg::Str(text), rest)) = list.split_first() else {
                    return k(g);
                };
                let f = dest_unary("?", &g.concl).ok_or("expected an existential goal")?;
                let t = self.parse(g, text, Some(f.ty().dest_fun().ok_or("exists")?.0))?;
                let body = match f.kind() {
                    Kind::Abs(..) => f.open(&t)?,
                    _ => Term::app(&f, &t)?,
                };
                let beta = beta_norm(&body)?;
                let got = match rest.is_empty() {
                    true => k(&g.to(&rhs(&beta)?))?,
                    false => self.tactic(&g.to(&rhs(&beta)?), "exists", rest, k)?,
                };
                exists(&g.concl, &t, &Thm::eq_mp(&sym(&beta)?, &got)?)
            }
            ("pick", [Arg::Id(n)]) => {
                let ex = self.lookup(g, n)?;
                let th = beta_rule(&select_rule(&ex)?)?;
                self.add(g, Some(&format!("{n}_at")), &th, k)
            }
            ("exhibit", []) => {
                let (mut vars, mut body) = (vec![], g.concl.clone());
                while let Some(f) = dest_unary("?", &body) {
                    let Kind::Abs(..) = f.kind() else { break };
                    let x = Term::var(&format!("ex%{}", vars.len()), f.ty().dest_fun().ok_or("exhibit")?.0.clone())?;
                    body = f.open(&x)?;
                    vars.push(x);
                }
                if vars.is_empty() {
                    return Err("exhibit: expected an existential goal".into());
                }
                fn parts(t: &Term, out: &mut Vec<Term>) {
                    match dest_binary("/\\", t) {
                        Some((a, b)) => {
                            parts(&a, out);
                            parts(&b, out);
                        }
                        None => out.push(t.clone()),
                    }
                }
                let (mut wants, mut facts) = (vec![], vec![]);
                parts(&body, &mut wants);
                for (_, a) in &g.asms {
                    parts(a, &mut facts);
                }
                fn search(wants: &[Term], facts: &[Term], vars: &[Term], m: &Match) -> Option<Match> {
                    if vars.iter().all(|v| m.get(v).is_some()) {
                        return Some(m.clone());
                    }
                    let (first, rest) = wants.split_first()?;
                    for a in facts {
                        let mut next = m.clone();
                        if match_term(first, a, vars, &mut vec![], &mut next) {
                            if let Some(done) = search(rest, facts, vars, &next) {
                                return Some(done);
                            }
                        }
                    }
                    search(rest, facts, vars, m)
                }
                let Some(m) = search(&wants, &facts, &vars, &Match::default()) else {
                    return Err("exhibit: no facts here give every bound name of the goal a value; assert the instance first".into());
                };
                let mut layers = vec![];
                let mut cur = g.concl.clone();
                for v in &vars {
                    let f = dest_unary("?", &cur).ok_or("exhibit")?;
                    let t = m.get(v).ok_or("exhibit")?.clone();
                    let next = f.open(&t)?;
                    layers.push((cur, t));
                    cur = next;
                }
                let mut th = k(&g.to(&cur))?;
                for (goal, t) in layers.iter().rev() {
                    th = exists(goal, t, &th)?;
                }
                Ok(th)
            }
            ("witness", list) if !list.is_empty() => {
                let Some(f) = dest_unary("?", &g.concl) else { return k(g) };
                let ty = f.ty().dest_fun().ok_or("witness")?.0.clone();
                let mut ways = vec![];
                for a in list {
                    let Arg::Str(text) = a else { return Err("witness: expected terms".into()) };
                    let t = self.parse(g, text, Some(&ty))?;
                    let body = match f.kind() {
                        Kind::Abs(..) => f.open(&t)?,
                        _ => Term::app(&f, &t)?,
                    };
                    let beta = beta_norm(&body)?;
                    let flat = rhs(&beta)?;
                    let from = exists(&g.concl, &t, &Thm::eq_mp(&sym(&beta)?, &Thm::assume(&flat)?)?)?;
                    ways.push((flat, from));
                }
                let mut any = ways[ways.len() - 1].0.clone();
                for (flat, _) in ways.iter().rev().skip(1) {
                    any = binary("\\/", flat, &any)?;
                }
                let got = k(&g.to(&any))?;
                fn fold(or: &Thm, ways: &[(Term, Thm)]) -> Res<Thm> {
                    match ways {
                        [(_, one)] => prove_hyp(or, one),
                        [(_, first), rest @ ..] => {
                            let (_, b) = dest_binary("\\/", or.concl()).ok_or("witness")?;
                            disj_cases(or, first, &fold(&Thm::assume(&b)?, rest)?)
                        }
                        [] => Err("witness".into()),
                    }
                }
                fold(&got, &ways)
            }
            ("choose", [Arg::Id(n), Arg::Str(name)]) => {
                let ex = self.lookup(g, n)?;
                let f = dest_unary("?", ex.concl()).ok_or("choose: this fact is not an exists")?;
                let x = Term::var(name, f.ty().dest_fun().ok_or("choose")?.0.clone())?;
                let mut free = vec![];
                g.concl.free_vars(&mut free);
                for (_, t) in &g.asms {
                    t.free_vars(&mut free);
                }
                if free.contains(&x) {
                    return Err(format!("choose: the name {name} is taken"));
                }
                let body = match f.kind() {
                    Kind::Abs(..) => f.open(&x)?,
                    _ => Term::app(&f, &x)?,
                };
                let r = self.add(g, Some(&format!("{n}_at")), &Thm::assume(&body)?, k)?;
                choose(&x, &ex, &r)
            }
            ("assumption", []) => match g.asms.iter().find(|(_, t)| *t == g.concl) {
                Some((_, t)) => Thm::assume(t),
                None => match pruning() {
                    true => numeral_assumption(g).unwrap_or_else(|| Err("no assumption matches".into())),
                    false => Err("no assumption matches".into()),
                },
            },
            ("backchain", []) => {
                for (_, t) in g.asms.iter().rev() {
                    let Some((p, q)) = dest_binary("==>", t) else { continue };
                    if q == g.concl {
                        if let Ok(th) = k(&g.to(&p)) {
                            return mp(&Thm::assume(t)?, &th);
                        }
                    }
                }
                Err("backchain: no implication with a proved premise".into())
            }
            ("matched", []) => {
                let (head, args) = crate::syntax::strip_app(&g.concl);
                if args.is_empty() || !matches!(head.kind(), Kind::Const(_)) || g.concl.dest_eq().is_some() {
                    return Err("matched: the goal is not a predicate with arguments".into());
                }
                let mut last: Res<Thm> = Err("matched: no fact has the same predicate".into());
                for (_, t) in &g.asms {
                    let (other, given) = crate::syntax::strip_app(t);
                    if other != head || given.len() != args.len() {
                        continue;
                    }
                    let mut th = Thm::refl(&head);
                    for (a, b) in given.iter().zip(args.iter()) {
                        let eq = match a == b {
                            true => Thm::refl(a),
                            false => Term::eq(a, b).and_then(|e| k(&g.to(&e))),
                        };
                        th = th.and_then(|f| Thm::comb(&f, &eq?));
                        if th.is_err() {
                            break;
                        }
                    }
                    match th.and_then(|e| Thm::eq_mp(&e, &Thm::assume(t)?)) {
                        Ok(done) => return Ok(done),
                        Err(e) => last = Err(e),
                    }
                }
                last
            }
            ("same", []) => {
                let want = beta_norm(&g.concl)?;
                for (_, t) in &g.asms {
                    let got = beta_norm(t)?;
                    if rhs(&got)? == rhs(&want)? {
                        return Thm::eq_mp(&sym(&want)?, &Thm::eq_mp(&got, &Thm::assume(t)?)?);
                    }
                }
                Err("same: no assumption matches".into())
            }
            ("absurd", []) => {
                for (_, t) in &g.asms {
                    if is_const(t, "F") {
                        return contr(&g.concl, &Thm::assume(t)?);
                    }
                    let no = unary("~", t)?;
                    if g.asms.iter().any(|(_, u)| *u == no) {
                        let f = mp(&not_elim(&Thm::assume(&no)?)?, &Thm::assume(t)?)?;
                        return contr(&g.concl, &f);
                    }
                }
                Err("no contradiction in the assumptions".into())
            }
            ("contradiction", []) => {
                let no = unary("~", &g.concl)?;
                let f = term("F")?;
                let got = self.add(g, None, &Thm::assume(&no)?, &mut |sub| k(&sub.to(&f)))?;
                ccontr(&g.concl, &got)
            }
            ("by_cases", [Arg::Str(text)]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                let th = em(&t)?;
                let (_, negative) = dest_binary("\\/", th.concl()).ok_or("expected excluded middle")?;
                let yes = self.add(g, None, &Thm::assume(&t)?, k)?;
                let no = self.add(g, None, &Thm::assume(&negative)?, k)?;
                disj_cases(&th, &yes, &no)
            }
            ("cases" | "cases_simp", [Arg::Str(text)]) | ("cases_simp", [Arg::Str(text), Arg::List(_)]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                let t = if name == "cases_simp" {
                    rhs(&self.simplifier(g, &list(&args[1..]), true, true)?.conv(&t)?)?
                } else {
                    t
                };
                self.cases(g, &em(&t)?, k)
            }
            ("cases", [Arg::Id(n), rest @ ..]) => {
                let th = self.special(g, self.lookup(g, n)?, rest)?;
                let mut sub = g.clone();
                if rest.is_empty() {
                    sub.asms.retain(|(m, _)| m != n);
                }
                self.cases(&sub, &th, k)
            }
            ("use_in", [Arg::Id(n), rest @ ..]) => {
                let cut = rest.iter().position(|a| matches!(a, Arg::Id(w) if w == "with")).ok_or("use_in: write with before the inner values")?;
                let th = beta_rule(&self.special(g, self.lookup(g, n)?, &rest[..cut])?)?;
                let (there, _) = eq_imp(&th).map_err(|_| "use_in: the fact is not a definition of a truth value".to_string())?;
                let (head, _) = dest_binary("==>", there.concl()).ok_or("use_in: bad fact")?;
                let mut todo = vec![mp(&there, &Thm::assume(&head)?)?];
                let mut found: Option<Thm> = None;
                while let Some(part) = todo.pop() {
                    if dest_binary("/\\", part.concl()).is_some() {
                        todo.push(conjunct1(&part)?);
                        todo.push(conjunct2(&part)?);
                        continue;
                    }
                    if dest_unary("!", part.concl()).is_none() {
                        continue;
                    }
                    let Ok(one) = self.special(g, part, &rest[cut + 1..]) else { continue };
                    let one = disch(&head, &beta_rule(&one)?)?;
                    found = Some(match found {
                        Some(f) => conj(&f, &one)?,
                        None => one,
                    });
                }
                let found = found.ok_or("use_in: the definition has no forall part that takes these values")?;
                self.add(g, None, &found, k)
            }
            ("use", [Arg::Id(n), rest @ ..]) => {
                let mut th = self.lookup(g, n)?;
                let mut kept = vec![];
                let mut left = &rest[..];
                while !left.is_empty() {
                    if dest_unary("!", th.concl()).is_some() {
                        th = beta_rule(&self.special(g, th, &left[..1])?)?;
                        left = &left[1..];
                        continue;
                    }
                    let Some((a, _)) = dest_binary("==>", th.concl()) else { break };
                    match self.holds(g, &a)? {
                        Some(got) => th = mp(&th, &got)?,
                        None => {
                            th = mp(&th, &Thm::assume(&a)?)?;
                            kept.push(a);
                        }
                    }
                }
                let mut th = beta_rule(&self.special(g, th, left)?)?;
                while let Some((a, _)) = dest_binary("==>", th.concl()) {
                    match self.holds(g, &a)? {
                        Some(got) => th = mp(&th, &got)?,
                        None => break,
                    }
                }
                for a in kept.iter().rev() {
                    th = disch(a, &th)?;
                }
                self.add(g, None, &beta_rule(&th)?, k)
            }
            ("use_given", [Arg::Str(text), rest @ ..]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                if !g.asms.iter().any(|(_, a)| *a == t) {
                    return Err(format!("use_given: this fact is not among the facts: {text}"));
                }
                let th = beta_rule(&self.special(g, Thm::assume(&t)?, rest)?)?;
                self.add(g, None, &th, k)
            }
            ("have" | "obtain", [Arg::Str(text)]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                let th = k(&g.to(&t))?;
                let fresh = g.new_name();
                self.add(g, (name == "have").then_some(fresh.as_str()), &th, k)
            }
            ("obtain", [Arg::Id(label), Arg::Str(text)]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                let th = k(&g.to(&t))?;
                let (x, body) = g.open("?", th.concl())?.ok_or("obtain: expected an existential")?;
                let r = self.add(g, Some(label), &Thm::assume(&body)?, k)?;
                choose(&x, &th, &r)
            }
            ("have", [Arg::Id(label), Arg::Str(text)]) => {
                let t = self.parse(g, text, Some(&Type::bool()))?;
                let th = k(&g.to(&t))?;
                self.add(g, Some(label), &th, k)
            }
            ("results", [Arg::Id(label), Arg::Id(from), rest @ ..]) => {
                match self.results(g, from, &list(rest)) {
                    Ok(Some(th)) => self.add(g, Some(label), &th, k),
                    _ => k(g),
                }
            }
            ("carry", [Arg::Id(label), Arg::Id(from), Arg::Id(via)]) => {
                let made = (|| -> Res<Option<Thm>> {
                    let Some((_, old)) = g.asms.iter().find(|(n, _)| n == from) else { return Ok(None) };
                    let old = Thm::assume(old)?;
                    let Some((l, _)) = old.concl().dest_eq() else { return Ok(None) };
                    let Kind::App(_, addr) = l.kind() else { return Ok(None) };
                    let Some((_, e)) = dest_binary("+", addr) else { return Ok(None) };
                    let mut th = beta_rule(&spec(&e, &self.lookup(g, via)?)?)?;
                    let mut facts = vec![];
                    for (_, t) in &g.asms {
                        facts.push(Thm::assume(t)?);
                    }
                    while let Some((a, _)) = dest_binary("==>", th.concl()) {
                        let Ok(yes) = crate::arith::decide(&a, &facts) else { return Ok(None) };
                        th = mp(&th, &yes)?;
                    }
                    let th = beta_rule(&th)?;
                    Ok(match th.concl().dest_eq() {
                        Some((_, r)) if r == l => Some(Thm::trans(&th, &old)?),
                        _ => None,
                    })
                })();
                match made {
                    Ok(Some(th)) => self.add(g, Some(label), &th, k),
                    _ => k(g),
                }
            }
            ("note", [Arg::Id(label), Arg::Id(n), rest @ ..]) => {
                let mut th = beta_rule(&self.special(g, self.lookup(g, n)?, rest)?)?;
                while let Some((a, _)) = dest_binary("==>", th.concl()) {
                    match self.holds(g, &a)? {
                        Some(got) => th = mp(&th, &got)?,
                        None => break,
                    }
                }
                self.add(g, Some(label), &beta_rule(&th)?, k)
            }
            ("run_to", args) if !args.is_empty() => {
                let mut targets = vec![];
                *self.run_defs.borrow_mut() = vec![];
                for a in args {
                    match a {
                        Arg::Str(text) => targets.push(self.parse(g, text, None)?),
                        Arg::List(l) => *self.run_defs.borrow_mut() = l.clone(),
                        _ => return Err("run_to: expected quoted addresses and a list of definitions".into()),
                    }
                }
                self.run_to(g, &targets, 0, k)
            }
            ("apply_pred", [Arg::Id(n)]) => {
                let (x, body) = open_quant("!", &g.concl).ok_or("apply_pred: the goal is not !x. ...")?;
                let (_, rest) = dest_binary("==>", &body).ok_or("apply_pred: the goal is not !x. A ==> B")?;
                let at = find_update(&rest, &x).ok_or("apply_pred: no UPDATE at an index that depends on the variable")?;
                let y = Term::var("y%pred", at.ty().clone())?;
                let p = Term::abs(&x, &Term::abs(&y, &replace_sub(&rest, &at, &y)?)?)?;
                let th = spec(&p, &self.lookup(g, n)?)?;
                self.apply(g, &th, false, k)
            }
            ("apply_upd", [Arg::Id(n)]) => {
                let (x, body) = open_quant("!", &g.concl).ok_or("apply_upd: the goal is not !x. ...")?;
                let (cond, rest) = dest_binary("==>", &body).ok_or("apply_upd: the goal is not !x. A ==> B")?;
                let at = find_update(&rest, &x).ok_or("apply_upd: no UPDATE at an index that depends on the variable")?;
                let y = Term::var("y%pred", at.ty().clone())?;
                let c = Term::abs(&x, &cond)?;
                let p = Term::abs(&x, &Term::abs(&y, &replace_sub(&rest, &at, &y)?)?)?;
                let th = spec(&p, &spec(&c, &self.lookup(g, n)?)?)?;
                self.apply(g, &th, false, k)
            }
            ("apply_rhs", [Arg::Id(n)]) => {
                let (x, body) = open_quant("!", &g.concl).ok_or("apply_rhs: the goal is not !x. ...")?;
                let mut t = body;
                while let Some((_, b)) = dest_binary("==>", &t) {
                    t = b;
                }
                let (_, r) = dest_binary("=", &t).ok_or("apply_rhs: the goal does not end in an equation")?;
                let th = spec(&Term::abs(&x, &r)?, &self.lookup(g, n)?)?;
                self.apply(g, &th, false, k)
            }
            ("at_pc", [Arg::Str(text)]) => {
                let want = self.parse(g, text, None)?;
                match mach_pc(&g.concl) {
                    Some(pc) if pc == want => k(g),
                    _ => Err(format!("the address is not {text}")),
                }
            }
            ("apply_given", [Arg::Id(n)]) => {
                let th = self.lookup(g, n)?;
                self.apply(g, &th, true, k)
            }
            ("apply_at", [Arg::Id(n), rest @ ..]) => {
                let mut th = self.lookup(g, n)?;
                let (mut map, mut free) = (vec![], vec![]);
                for a in rest {
                    let Arg::Str(text) = a else { return Err("expected a quoted term".into()) };
                    let (x, _) = g.open("!", th.concl())?.ok_or("apply_at: too many arguments")?;
                    th = spec(&x, &th)?;
                    match text.as_str() {
                        "_" => free.push(x),
                        _ => map.push((x.clone(), self.parse(g, text, Some(x.ty()))?)),
                    }
                }
                th = beta_rule(&Thm::inst(&map, &th)?)?;
                for x in free.iter().rev() {
                    th = gen(x, &th)?;
                }
                self.apply(g, &th, false, k)
            }
            ("apply", [Arg::Id(n), rest @ ..]) => {
                self.apply_named(g, n, rest, k)
            }
            ("apply_true", [Arg::List(rules)]) => {
                let goal = g.to(&Term::eq(&g.concl, truth()?.concl())?);
                for name in rules {
                    let rule = self.lookup(g, name)?;
                    if let Ok(th) = self.apply(&goal, &rule, true, k) {
                        return eqt_elim(&th);
                    }
                }
                Err("apply_true: no rule proved the goal equal to true".into())
            }
            ("revert", [Arg::Id(n)]) => {
                let at = g.asms.iter().position(|(m, _)| m == n).ok_or("unknown assumption")?;
                let mut sub = g.clone();
                let (_, t) = sub.asms.remove(at);
                sub.concl = binary("==>", &t, &g.concl)?;
                undisch(&k(&sub)?)
            }
            ("gen", [Arg::Str(text)]) => {
                let x = self.parse(g, text, None)?;
                if g.asms.iter().any(|(_, t)| t.has_free(&x)) {
                    return Err("the variable is free in an assumption".into());
                }
                spec(&x, &k(&g.to(&quant("!", &x, &g.concl)?))?)
            }
            ("forget_since", [Arg::Id(mark)]) => {
                let at = g.asms.iter().position(|(n, _)| n == mark).ok_or_else(|| format!("unknown fact {mark}"))?;
                let auto = |n: &str| n.strip_prefix('h').is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()));
                let mut sub = g.clone();
                let mut i = 0;
                sub.asms.retain(|(n, t)| {
                    i += 1;
                    i <= at + 1 || !auto(n) || mentions_code(t)
                });
                k(&sub)
            }
            ("direct", args) => self.direct(g, &list(args)),
            ("shifted", args) => self.shifted(g, &list(args)),
            ("symex", args) => self.symex(g, &list(args), k),
            ("drive", args) => {
                let from = pel_hol::thm::made();
                let th = self.drive(g, args, k);
                sepregs::tally("rc drive", from);
                th
            }
            ("slice_reads", []) => self.slice_reads(g),
            ("sep_close", [Arg::List(names)]) => self.sep_close(g, names),
            ("insts", []) => self.insts(g),
            ("frames", []) => self.frames(g),
            ("norms", []) => self.norms(g, 0, k),
            ("cells", []) => self.norms(g, 1, k),
            ("normsq", []) => self.norms(g, 2, k),
            ("abi_temp", [Arg::Str(d)]) => self.abi_temp(g, d, k),
            ("regs", []) => self.regs(g, k),
            ("clash", []) => self.clash(g),
            ("resolve_guard", []) => self.resolve_guard(g),
            ("casearith", []) => self.casearith(g),
            ("fwd", []) => self.fwd(g, k),
            ("imp", []) => match dest_binary("==>", &g.concl).is_some() || open_quant("!", &g.concl).is_some() {
                true => k(g),
                false => Err("imp: the goal is not an implication".into()),
            },
            ("ifs", []) => self.ifs(g, k),
            ("values", []) => self.values(g, k),
            ("tabled", []) => self.tabled(g, 4, k),
            ("via", []) => self.via(g, k),
            ("ifcase", []) => self.ifcase(g, k),
            ("ifcases", []) => self.ifcases(g, 16, k),
            ("seqsame" | "seqparts", []) => {
                fn differ(a: &Term, b: &Term, deep: bool, out: &mut Vec<(Term, Term)>) -> bool {
                    if a == b {
                        return true;
                    }
                    let seq = a.ty() == b.ty() && crate::syntax::show_type(a.ty()) == "seq";
                    if seq && deep {
                        let mark = out.len();
                        if let (Kind::App(f, x), Kind::App(h, y)) = (a.kind(), b.kind()) {
                            if differ(f, h, deep, out) && differ(x, y, deep, out) {
                                return true;
                            }
                        }
                        out.truncate(mark);
                    }
                    if seq {
                        if !out.contains(&(a.clone(), b.clone())) {
                            out.push((a.clone(), b.clone()));
                        }
                        return true;
                    }
                    match (a.kind(), b.kind()) {
                        (Kind::App(f, x), Kind::App(h, y)) => differ(f, h, deep, out) && differ(x, y, deep, out),
                        _ => false,
                    }
                }
                fn cong(a: &Term, b: &Term, pairs: &[((Term, Term), Thm)]) -> Res<Thm> {
                    if a == b {
                        return Thm::refl(a);
                    }
                    if let Some((_, eq)) = pairs.iter().find(|(p, _)| &p.0 == a && &p.1 == b) {
                        return Ok(eq.clone());
                    }
                    match (a.kind(), b.kind()) {
                        (Kind::App(f, x), Kind::App(h, y)) => Thm::comb(&cong(f, h, pairs)?, &cong(x, y, pairs)?),
                        _ => Err("seqsame: no congruence".into()),
                    }
                }
                let deep = name == "seqparts";
                let (l, r) = g.concl.dest_eq().ok_or("seqsame: expected an equation")?;
                let mut pairs = vec![];
                let whole = |p: &(Term, Term)| &p.0 == l && &p.1 == r;
                if !differ(l, r, deep, &mut pairs) || pairs.is_empty() || (!deep && pairs.len() != 1) || pairs.len() > 8 || pairs.iter().any(whole) {
                    return Err("seqsame: the sides do not differ in one sequence".into());
                }
                let ext = self.thms.get("sq_ext").cloned().ok_or("seqsame: no lemma")?;
                let mut proved = vec![];
                for pair in pairs {
                    let rule = crate::derive::spec(&pair.1, &crate::derive::spec(&pair.0, &ext)?)?;
                    let (need, _) = dest_binary("==>", rule.concl()).ok_or("seqsame: the lemma is not an implication")?;
                    let eq = crate::derive::mp(&rule, &k(&g.to(&need))?)?;
                    proved.push((pair, eq));
                }
                cong(l, r, &proved)
            }
            ("bound", []) => self.bound(g),
            ("bytes8", []) => {
                let lem = self.thms.get("al_bytes8").cloned().ok_or("bytes8: no lemma")?;
                fn find(t: &Term, out: &mut Vec<Term>) {
                    if let Some((d, m)) = dest_binary("MOD", t) {
                        if crate::arith::dest_numeral(&m).is_some_and(|n| n == 256u32.into()) {
                            if let Some((v, k)) = dest_binary("DIV", &d) {
                                if crate::arith::dest_numeral(&k).is_some_and(|n| n == 72057594037927936u64.into()) && v.is_closed() && !out.contains(&v) {
                                    out.push(v);
                                }
                            }
                        }
                    }
                    if let Kind::App(f, x) = t.kind() {
                        find(f, out);
                        find(x, out);
                    }
                    if let Kind::Abs(_, b) = t.kind() {
                        find(b, out);
                    }
                }
                let mut vs = vec![];
                find(&g.concl, &mut vs);
                if vs.is_empty() || vs.len() > 4 {
                    return Err("bytes8: no eight byte value in the goal".into());
                }
                let mut sub = g.clone();
                let mut facts = vec![];
                for v in &vs {
                    let inst = spec(v, &lem)?;
                    let (pre, _) = dest_binary("==>", inst.concl()).ok_or("bytes8: lemma shape")?;
                    let Ok(small) = self.script(g, &pre, "assumption | arith | { unfold [WORD_def]; arith } | { apply rw }") else { continue };
                    let fact = mp(&inst, &small)?;
                    sub.asms.push((sub.new_name(), fact.concl().clone()));
                    facts.push(fact);
                }
                if facts.is_empty() {
                    return Err("bytes8: the value is not known to be a word".into());
                }
                let mut th = k(&sub)?;
                for f in facts.iter().rev() {
                    th = prove_hyp(f, &th)?;
                }
                Ok(th)
            }
            ("alike_num", open) => {
                let defs = list(open).join(", ");
                let how = match defs.is_empty() {
                    true => "arith".to_string(),
                    false => "arith".to_string(),
                };
                fn diff(a: &Term, b: &Term, out: &mut Vec<(Term, Term)>, flat_ops: &[&str]) -> bool {
                    if a == b {
                        return true;
                    }
                    let whole = |t: &Term| {
                        crate::syntax::show_type(t.ty()) == "seq" && matches!(crate::syntax::strip_app(t).0.kind(), Kind::Const(c) if ["sq_sub", "sq_of", "sq_put", "sq_push"].contains(&c.as_ref()))
                    };
                    let atom = |t: &Term| matches!(crate::syntax::strip_app(t).0.kind(), Kind::Const(c) if flat_ops.contains(&c.as_ref()));
                    if let (Kind::App(f, x), Kind::App(h, y), false) = (a.kind(), b.kind(), atom(a) || atom(b)) {
                        let before = out.len();
                        if diff(f, h, out, flat_ops) && diff(x, y, out, flat_ops) {
                            let odd = out[before..].iter().any(|(p, _)| crate::syntax::show_type(p.ty()) == "seq");
                            if !(odd && whole(a) && whole(b) && a.is_closed() && b.is_closed()) {
                                return true;
                            }
                        }
                        out.truncate(before);
                    }
                    let built = matches!(a.kind(), Kind::App(..)) || matches!(b.kind(), Kind::App(..));
                    let flat = |t: &Term| *t.ty() == crate::arith::num() || built && crate::syntax::show_type(t.ty()) == "seq";
                    if a.ty() == b.ty() && flat(a) && a.is_closed() && b.is_closed() {
                        if !out.contains(&(a.clone(), b.clone())) {
                            out.push((a.clone(), b.clone()));
                        }
                        return true;
                    }
                    false
                }
                fn cong(a: &Term, b: &Term, pairs: &[(Term, Term)], eqs: &[Thm]) -> Res<Thm> {
                    if a == b {
                        return Thm::refl(a);
                    }
                    if let Some(k) = pairs.iter().position(|(x, y)| x == a && y == b) {
                        return Ok(eqs[k].clone());
                    }
                    match (a.kind(), b.kind()) {
                        (Kind::App(f, x), Kind::App(h, y)) => Thm::comb(&cong(f, h, pairs, eqs)?, &cong(x, y, pairs, eqs)?),
                        _ => Err("same: no congruence".into()),
                    }
                }
                let (l, r) = g.concl.dest_eq().ok_or("same: expected an equation")?;
                let mut last: Res<Thm> = Err("same: the sides differ in more than numbers".into());
                for flat_ops in [&["DIV"][..], &["DIV", "+", "*", "DIFF", "MOD"][..]] {
                let mut pairs = vec![];
                if !diff(l, r, &mut pairs, flat_ops) || pairs.is_empty() || pairs.len() > 4 || pairs.iter().any(|(a, b)| a == l && b == r) {
                    continue;
                }
                let mut eqs = vec![];
                let mut bad = None;
                for (a, b) in &pairs {
                    let mut sub = g.clone();
                    let mut facts = vec![];
                    for x in [a, b] {
                        let (h, args) = crate::syntax::strip_app(x);
                        if args.len() == 2 && matches!(h.kind(), Kind::Const(c) if c.as_ref() == "sq_at") {
                            for th in self.read_facts(g, &args[0], &args[1]) {
                                sub.asms.push((sub.new_name(), th.concl().clone()));
                                facts.push(th);
                            }
                        }
                    }
                    let (wide, more) = self.spec_open(&sub, &list(open));
                    let seqs = format!("{{ assumption | {{ apply al_sub_sub >> arith }} | near [{defs}] | {{ fwd; {{ near [{defs}] | {{ apply al_of_back; near [{defs}] }} }} }} }}");
                    let how = match *a.ty() == crate::arith::num() {
                        true => how.clone(),
                        false => seqs,
                    };
                    let mut th = match self.script(&wide, &Term::eq(a, b)?, &how) {
                        Ok(th) => th,
                        Err(e) => {
                            bad = Some(e);
                            break;
                        }
                    };
                    for f in more.iter().rev() {
                        th = prove_hyp(f, &th)?;
                    }
                    for f in facts.iter().rev() {
                        th = prove_hyp(f, &th)?;
                    }
                    eqs.push(th);
                }
                last = match bad {
                    Some(e) => Err(e),
                    None => cong(l, r, &pairs, &eqs),
                };
                if last.is_ok() {
                    break;
                }
                }
                last
            }
            ("near", open) => {
                if let Some((l, r)) = g.concl.dest_eq() {
                    if l == r {
                        return Thm::refl(l);
                    }
                    if *l.ty() == crate::arith::num() && has_const(l, "sq_at") && has_const(r, "sq_at") {
                        if let Ok(th) = self.frames(g) {
                            return Ok(th);
                        }
                    }
                }
                let defs = list(open).join(", ");
                let how = match defs.is_empty() {
                    true => "arith".to_string(),
                    false => "arith".to_string(),
                };
                fn diff(a: &Term, b: &Term, out: &mut Vec<(Term, Term)>) -> bool {
                    if a == b {
                        return true;
                    }
                    let whole = |t: &Term| {
                        crate::syntax::show_type(t.ty()) == "seq" && matches!(crate::syntax::strip_app(t).0.kind(), Kind::Const(c) if ["sq_sub", "sq_of", "sq_put", "sq_push"].contains(&c.as_ref()))
                    };
                    let atom = |t: &Term| matches!(crate::syntax::strip_app(t).0.kind(), Kind::Const(c) if ["DIV"].contains(&c.as_ref()));
                    if let (Kind::App(f, x), Kind::App(h, y), false) = (a.kind(), b.kind(), atom(a) || atom(b)) {
                        let before = out.len();
                        if diff(f, h, out) && diff(x, y, out) {
                            let odd = out[before..].iter().any(|(p, _)| crate::syntax::show_type(p.ty()) == "seq");
                            if !(odd && whole(a) && whole(b) && a.is_closed() && b.is_closed()) {
                                return true;
                            }
                        }
                        out.truncate(before);
                    }
                    let built = matches!(a.kind(), Kind::App(..)) || matches!(b.kind(), Kind::App(..));
                    let flat = |t: &Term| *t.ty() == crate::arith::num() || built && crate::syntax::show_type(t.ty()) == "seq";
                    if a.ty() == b.ty() && flat(a) && a.is_closed() && b.is_closed() {
                        if !out.contains(&(a.clone(), b.clone())) {
                            out.push((a.clone(), b.clone()));
                        }
                        return true;
                    }
                    false
                }
                let head = |t: &Term| crate::syntax::strip_app(t).0.clone();
                let want = head(&g.concl);
                let reads = sepdrive::driving() && !crate::labels::giving() && g.concl.dest_eq().is_some_and(|(l, r)| *l.ty() == crate::arith::num() && has_const(l, "sq_at") && has_const(r, "sq_at"));
                for (_, t) in &g.asms {
                    if head(t) != want || *t == g.concl || reads && !has_const(t, "sq_at") {
                        continue;
                    }
                    let mut pairs = vec![];
                    if !diff(t, &g.concl, &mut pairs) || pairs.is_empty() || pairs.len() > 4 || pairs.iter().any(|(a, _)| *a.ty() != crate::arith::num()) {
                        continue;
                    }
                    if reads && pairs.len() > 1 && pairs.iter().all(|(l, r)| head(l) != head(r)) {
                        continue;
                    }
                    let mut eqs = vec![];
                    for (a, b) in &pairs {
                        let how = match *a.ty() == crate::arith::num() {
                            true => how.clone(),
                            false => "assumption".to_string(),
                        };
                        let got = self.script(g, &Term::eq(a, b)?, &how).or_else(|e| {
                            let (sub, facts) = self.spec_open(g, &list(open));
                            if facts.is_empty() {
                                return Err(e);
                            }
                            let (wide, more) = self.spec_open(&sub, &list(open));
                    let seqs = format!("{{ assumption | {{ apply al_sub_sub >> arith }} | near [{defs}] | {{ fwd; {{ near [{defs}] | {{ apply al_of_back; near [{defs}] }} }} }} }}");
                    let how = match *a.ty() == crate::arith::num() {
                        true => how.clone(),
                        false => seqs,
                    };
                    let mut th = self.script(&wide, &Term::eq(a, b)?, &how)?;
                    for f in more.iter().rev() {
                        th = prove_hyp(f, &th)?;
                    }
                            for f in facts.iter().rev() {
                                th = prove_hyp(f, &th)?;
                            }
                            Ok(th)
                        });
                        match got {
                            Ok(th) => eqs.push(th),
                            Err(_) => break,
                        }
                    }
                    if eqs.len() != pairs.len() {
                        continue;
                    }
                    fn cong(a: &Term, b: &Term, pairs: &[(Term, Term)], eqs: &[Thm]) -> Res<Thm> {
                        if a == b {
                            return Thm::refl(a);
                        }
                        if let Some(k) = pairs.iter().position(|(x, y)| x == a && y == b) {
                            return Ok(eqs[k].clone());
                        }
                        match (a.kind(), b.kind()) {
                            (Kind::App(f, x), Kind::App(h, y)) => Thm::comb(&cong(f, h, pairs, eqs)?, &cong(x, y, pairs, eqs)?),
                            _ => Err("near: no congruence".into()),
                        }
                    }
                    if let Ok(cv) = cong(t, &g.concl, &pairs, &eqs) {
                        return Thm::eq_mp(&cv, &Thm::assume(t)?);
                    }
                }
                Err("near: no fact is the goal up to arithmetic".into())
            }
            ("openhead", []) => {
                let (l, r) = g.concl.dest_eq().ok_or("openhead: expected an equation")?;
                let (h, args) = crate::syntax::strip_app(r);
                let Kind::Const(name) = h.kind() else { return Err("openhead: no definition at the head".into()) };
                if !name.starts_with("spec_") {
                    return Err("openhead: the head is not a spec fn".into());
                }
                if let Some(next) = self.thms.get(&format!("{name}_next")) {
                    if let Ok(c) = Simp::new(&[next.clone()])?.conv(r) {
                        let body = rhs(&c)?;
                        if body != *r {
                            let sub = k(&g.to(&Term::eq(l, &body)?))?;
                            return Thm::trans(&sub, &sym(&c)?);
                        }
                    }
                }
                let mut th = self.thms.get(&format!("{name}_def")).cloned().ok_or("openhead: no definition")?;
                for a in &args {
                    th = spec(a, &th)?;
                }
                let body = rhs(&th)?;
                let sub = k(&g.to(&Term::eq(l, &body)?))?;
                Thm::trans(&sub, &sym(&th)?)
            }
            ("parts", []) => self.parts(g),
            ("exreads", []) => self.exreads(g),
            ("prune", []) => self.prune(g, k),
            ("seqs", []) => self.seqs(g, k),
            ("opens", args) => self.opens(g, &list(args), k),
            ("simp_on", [Arg::Str(v), rest @ ..]) => self.simp_on(g, v, &list(rest), k),
            ("reflect", args) => self.reflect(g, &list(args), k),
            ("apply_some", [Arg::Id(n)]) => self.apply_some(g, n, k),
            ("only", args) => {
                if !matches!(args, [] | [Arg::List(_)]) {
                    return Err("only: write the names in brackets, `only [a, b]`".into());
                }
                let keep = list(args);
                let mut sub = g.clone();
                sub.asms.retain(|(n, _)| keep.iter().any(|k| k == n));
                k(&sub)
            }
            ("clear", names) => {
                let mut sub = g.clone();
                let drop = |n: &str| names.iter().any(|a| matches!(a, Arg::Id(m) if m == n));
                sub.asms.retain(|(n, _)| !drop(n));
                k(&sub)
            }
            ("without", args) => {
                let mut gone = vec![];
                for a in args {
                    if let Arg::Str(text) = a {
                        if let Ok(t) = self.parse(g, text, None) {
                            gone.push(t);
                        }
                    }
                }
                let mut sub = g.clone();
                sub.asms.retain(|(_, s)| !gone.iter().any(|t| within(t, s)));
                k(&sub)
            }
            ("ext", []) => {
                let (l, r) = g.concl.dest_eq().ok_or("expected an equation")?;
                let ty = l.ty().dest_fun().ok_or("expected functions")?.0.clone();
                let x = g.fresh_var("x", &ty)?;
                let (a, b) = (Term::app(l, &x)?, Term::app(r, &x)?);
                let eq = Term::eq(&a, &b)?;
                let beta = beta_norm(&eq)?;
                let got = k(&g.to(&rhs(&beta)?))?;
                ext(&x, &Thm::eq_mp(&sym(&beta)?, &got)?)
            }
            ("simp" | "unfold" | "rewrite", args) => {
                let names = list(args);
                let eq = match name == "simp" {
                    true => crate::cert::rewrote(g, &mut |g| {
                        let mut result = self.simplifier(g, &names, true, true)?.conv(&g.concl);
                        if result.as_ref().is_err_and(|e| Simp::cycle(e)) {
                            if let Some(less) = unmirrored(g) {
                                let again = self.simplifier(&less, &names, true, true).and_then(|s| s.conv(&g.concl));
                                if again.as_ref().is_ok_and(|th| rhs(th).is_ok_and(|t| is_const(&t, "T"))) {
                                    result = again;
                                }
                            }
                        }
                        match result {
                            Err(e) if !names.is_empty() && Simp::cycle(&e) => {
                                match self.simplifier(g, &names, true, false)?.conv(&g.concl) {
                                    Ok(th) if rhs(&th)? != g.concl => Ok(th),
                                    _ => Err(e),
                                }
                            }
                            other => other,
                        }
                    }, &names)?,
                    false => self.simplifier(g, &names, false, false)?.conv(&g.concl)?,
                };
                let new = rhs(&eq)?;
                if is_const(&new, "T") {
                    return eqt_elim(&eq);
                }
                if let Some((l, _)) = new.dest_eq().filter(|(l, r)| l == r) {
                    return Thm::eq_mp(&sym(&eq)?, &Thm::refl(l)?);
                }
                if new == g.concl {
                    return Err("nothing to simplify".into());
                }
                Thm::eq_mp(&sym(&eq)?, &k(&g.to(&new))?)
            }
            ("simp_at" | "unfold_at" | "simp_hyp", [Arg::Id(n), rest @ ..]) => {
                let th = self.lookup(g, n)?;
                let mut sub = g.clone();
                sub.asms.retain(|(m, _)| m != n);
                let base = name != "unfold_at";
                let names = list(rest);
                let eq = match base {
                    true => crate::cert::rewrote(&sub, &mut |g| self.simplifier(g, &names, true, true)?.conv(th.concl()), &names)?,
                    false => self.simplifier(&sub, &names, false, false)?.conv(th.concl())?,
                };
                let th = Thm::eq_mp(&eq, &th)?;
                match is_const(th.concl(), "F") {
                    true => contr(&g.concl, &th),
                    false => self.add(&sub, (name == "simp_hyp").then_some(n.as_str()), &th, k),
                }
            }
            ("unfold_last", rest) => {
                let Some((n, t)) = g.asms.last().cloned() else { return k(g) };
                let mut sub = g.clone();
                sub.asms.pop();
                let eq = self.simplifier(&sub, &list(rest), false, false)?.conv(&t)?;
                let th = beta_rule(&Thm::eq_mp(&eq, &Thm::assume(&t)?)?)?;
                self.add(&sub, Some(&n), &th, k)
            }
            ("take", [Arg::Id(n) | Arg::Str(n)]) => {
                let (a, b) = dest_binary("==>", &g.concl).ok_or("take: the goal is not an implication")?;
                let mut sub = g.to(&b);
                sub.asms.push((n.clone(), a.clone()));
                disch(&a, &k(&sub)?)
            }
            ("borrow", []) => {
                let f = dest_unary("?", &g.concl).ok_or("borrow: expected an existential goal")?;
                let ty = f.ty().dest_fun().ok_or("borrow")?.0.clone();
                let mut last: Res<Thm> = Err("borrow: no fact gives a witness".into());
                for (_, t) in &g.asms {
                    let (mut guards, mut rest) = (vec![], t.clone());
                    while let Some((a, b)) = dest_binary("==>", &rest) {
                        guards.push(a);
                        rest = b;
                    }
                    let Some(hf) = dest_unary("?", &rest) else { continue };
                    if hf.ty().dest_fun().map(|x| x.0.clone()) != Some(ty.clone()) {
                        continue;
                    }
                    let mut th = Thm::assume(t)?;
                    let mut held = true;
                    for a in &guards {
                        match self.script(g, a, "{ assumption | arith }") {
                            Ok(p) => th = mp(&th, &p)?,
                            Err(_) => {
                                held = false;
                                break;
                            }
                        }
                    }
                    if !held {
                        continue;
                    }
                    let Some((x, body)) = g.open("?", th.concl())? else { continue };
                    let at = match f.kind() {
                        Kind::Abs(..) => f.open(&x)?,
                        _ => Term::app(&f, &x)?,
                    };
                    let beta = beta_norm(&at)?;
                    fn heads(t: &Term, out: &mut Vec<String>) {
                        match dest_binary("/\\", t) {
                            Some((a, b)) => {
                                heads(&a, out);
                                heads(&b, out);
                            }
                            None => out.push(show(&crate::syntax::strip_app(t).0)),
                        }
                    }
                    let (mut have, mut want) = (vec![], vec![]);
                    heads(&body, &mut have);
                    heads(&rhs(&beta)?, &mut want);
                    if have != want {
                        continue;
                    }
                    let run = self.add(g, None, &Thm::assume(&body)?, &mut |sub| {
                        let got = k(&sub.to(&rhs(&beta)?))?;
                        exists(&g.concl, &x, &Thm::eq_mp(&sym(&beta)?, &got)?)
                    });
                    match run.and_then(|r| choose(&x, &th, &r)) {
                        Ok(th) => return Ok(th),
                        Err(e) => last = Err(format!("borrow: {e}")),
                    }
                }
                last
            }
            ("link", []) => {
                if is_const(&g.concl, "T") {
                    return truth();
                }
                let (l, r) = g.concl.dest_eq().ok_or_else(|| format!("link: expected an equation, found {}", show(&g.concl).chars().take(700).collect::<String>()))?;
                let mut sub = g.clone();
                let mut facts = vec![];
                for x in [l, r] {
                    let (h, args) = crate::syntax::strip_app(x);
                    if args.len() == 2 && matches!(h.kind(), Kind::Const(c) if c.as_ref() == "sq_at") {
                        for th in self.read_facts(g, &args[0], &args[1]) {
                            sub.asms.push((sub.new_name(), th.concl().clone()));
                            facts.push(th);
                        }
                    }
                }
                if facts.is_empty() {
                    return Err("link: no fact reads these bytes".into());
                }
                let mut th = self.script(&sub, &g.concl, "{ assumption | arith }")?;
                for f in facts.iter().rev() {
                    th = prove_hyp(f, &th)?;
                }
                Ok(th)
            }
            ("fits", [] | [Arg::Str(_)]) => {
                let how = match args.first() {
                    Some(Arg::Str(s)) => Some(s.clone()),
                    _ => None,
                };
                let head = |t: &Term| crate::syntax::strip_app(t).0.clone();
                let sides = |t: &Term| -> Option<(bool, Term, Term, Term)> {
                    let (neg, inner) = match dest_unary("~", t) {
                        Some(x) => (true, x),
                        None => (false, t.clone()),
                    };
                    let (h, xs) = crate::syntax::strip_app(&inner);
                    match xs.as_slice() {
                        [a, b] if *a.ty() == crate::arith::num() && *b.ty() == crate::arith::num() => Some((neg, h.clone(), a.clone(), b.clone())),
                        _ => None,
                    }
                };
                let want = head(&g.concl);
                let mut last: Res<Thm> = Err("fits: no assumption has the head of the goal".into());
                for (_, t) in &g.asms {
                    if head(t) != want || *t == g.concl {
                        continue;
                    }
                    if let Ok(eq) = self.script(g, &Term::eq(t, &g.concl)?, "alike_num") {
                        return Thm::eq_mp(&eq, &Thm::assume(t)?);
                    }
                    let (Some(how), Some((n1, h1, a1, b1)), Some((n2, h2, a2, b2))) = (&how, sides(t), sides(&g.concl)) else { continue };
                    if n1 != n2 || h1 != h2 || head(&a1) != head(&a2) || head(&b1) != head(&b2) {
                        continue;
                    }
                    let side = |x: &Term, y: &Term| -> Res<Thm> {
                        let eq = Term::eq(x, y)?;
                        self.script(g, &eq, how).map_err(|e| format!("{} | while showing {}", e.lines().next().unwrap_or(""), show(&eq).chars().take(900).collect::<String>()))
                    };
                    let both = side(&a1, &a2).and_then(|ea| Ok((ea, side(&b1, &b2)?)));
                    match both {
                        Ok((ea, eb)) => {
                            let inner = Thm::comb(&Thm::comb(&Thm::refl(&h1)?, &ea)?, &eb)?;
                            let eq = match n1 {
                                true => Thm::comb(&Thm::refl(&head(t))?, &inner)?,
                                false => inner,
                            };
                            return Thm::eq_mp(&eq, &Thm::assume(t)?);
                        }
                        Err(e) => last = Err(format!("fits: {e}")),
                    }
                }
                last
            }
            ("alike", []) => {
                let mut eqs = vec![];
                for (_, t) in &g.asms {
                    if let Some((l, r)) = dest_binary("=", t) {
                        if matches!(r.kind(), Kind::Var(_)) && !matches!(l.kind(), Kind::Var(_)) {
                            eqs.push(Thm::assume(t)?);
                        }
                    }
                }
                let s = Simp::new(&eqs)?;
                let ge = s.conv(&g.concl)?;
                let target = rhs(&ge)?;
                let head = |t: &Term| crate::syntax::strip_app(t).0.clone();
                let want = head(&g.concl);
                for (_, t) in &g.asms {
                    if head(t) != want {
                        continue;
                    }
                    let te = s.conv(t)?;
                    if rhs(&te)? == target {
                        let th = Thm::eq_mp(&te, &Thm::assume(t)?)?;
                        return Thm::eq_mp(&sym(&ge)?, &th);
                    }
                }
                Err("alike: no assumption is the goal".into())
            }
            ("conclude", []) => {
                let mut best: Option<(usize, Term, Term)> = None;
                for (_, t) in &g.asms {
                    let (mut n, mut rest) = (0, t.clone());
                    while let Some((_, q)) = dest_binary("==>", &rest) {
                        n += 1;
                        rest = q;
                    }
                    if n >= 2 && best.as_ref().is_none_or(|(m, _, _)| n > *m) {
                        best = Some((n, t.clone(), rest));
                    }
                }
                let Some((_, chain, end)) = best else { return k(g) };
                let mut facts = vec![];
                for (_, t) in &g.asms {
                    if *t != chain {
                        facts.push(Thm::assume(t)?);
                    }
                }
                let given = Thm::assume(&end)?;
                let mut ends = vec![given.clone()];
                if let Some(f) = dest_unary("!", &end) {
                    let mut own = vec![];
                    chain.free_vars(&mut own);
                    let mut vars = vec![];
                    g.concl.free_vars(&mut vars);
                    for v in vars {
                        if !own.contains(&v) && f.ty().dest_fun().is_some_and(|d| d.0 == v.ty()) {
                            ends.push(beta_rule(&spec(&v, &given)?)?);
                        }
                    }
                }
                let flat = beta_norm(&g.concl)?;
                let mut with = facts.clone();
                with.extend(ends.iter().cloned());
                let last = match crate::arith::exact::close(&rhs(&flat)?, &with)? {
                    crate::arith::exact::Verdict::Proved(th) => pel_hol::trace::seal(&Thm::eq_mp(&sym(&flat)?, &th)?)?,
                    crate::arith::exact::Verdict::False(m) => return Err(format!("conclude: the theorem does not give the goal: false when {m}")),
                    crate::arith::exact::Verdict::Outside(t) => return Err(format!("conclude: the theorem does not give the goal: outside: {t}")),
                    crate::arith::exact::Verdict::Unsettled => return Err("conclude: the theorem does not give the goal: not settled".into()),
                };
                let mut th = Thm::assume(&chain)?;
                let mut kept: Vec<Term> = vec![];
                while let Some((a, _)) = dest_binary("==>", th.concl()) {
                    if g.asms.iter().any(|(_, t)| *t == a) {
                        th = mp(&th, &Thm::assume(&a)?)?;
                        continue;
                    }
                    let flat = beta_norm(&a)?;
                    match crate::arith::exact::close(&rhs(&flat)?, &facts)? {
                        crate::arith::exact::Verdict::Proved(p) => {
                            let p = pel_hol::trace::seal(&Thm::eq_mp(&sym(&flat)?, &p)?)?;
                            th = mp(&th, &p)?;
                        }
                        other => {
                            if std::env::var("PEL_USE_DEBUG").is_ok() {
                                let why = match other {
                                    crate::arith::exact::Verdict::False(m) => format!("false when {m}"),
                                    crate::arith::exact::Verdict::Outside(t) => format!("outside: {t}"),
                                    _ => "not settled".to_string(),
                                };
                                eprintln!("CONCLUDE stops at: {} | {}", crate::syntax::show(&a).chars().take(300).collect::<String>(), why.chars().take(200).collect::<String>());
                            }
                            th = mp(&th, &Thm::assume(&a)?)?;
                            kept.push(a);
                        }
                    }
                }
                if kept.is_empty() {
                    return mp(&disch(&end, &last)?, &th);
                }
                for a in kept.iter().rev() {
                    th = disch(a, &th)?;
                }
                self.add(g, Some("lc"), &pel_hol::trace::seal(&th)?, k)
            }
            ("simp_keep", [Arg::Id(n), rest @ ..]) => {
                let th = self.lookup(g, n)?;
                let mut sub = g.clone();
                sub.asms.retain(|(m, _)| m != n);
                let eq = self.simplifier(&sub, &list(rest), true, false)?.conv(th.concl())?;
                let th = Thm::eq_mp(&eq, &th)?;
                match is_const(th.concl(), "F") {
                    true => contr(&g.concl, &th),
                    false => self.add(&sub, Some(n), &th, k),
                }
            }
            ("seq_at", []) => {
                fn found(t: &Term, out: &mut Vec<Term>) {
                    let (head, args) = crate::syntax::strip_app(t);
                    if is_const(&head, "sq_at") && args.len() == 2 && t.is_closed() && !out.contains(t) {
                        let (inner, parts) = crate::syntax::strip_app(&args[0]);
                        if is_const(&inner, "sq_of") && parts.len() == 2 {
                            out.push(t.clone());
                        }
                    }
                    match t.kind() {
                        Kind::App(f, a) => {
                            found(f, out);
                            found(a, out);
                        }
                        Kind::Abs(_, b) => found(b, out),
                        _ => {}
                    }
                }
                let mut reads = vec![];
                for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
                    found(t, &mut reads);
                }
                let rule = self.lookup(g, "sq_at_of")?;
                let mut facts = vec![];
                for t in reads {
                    let (_, args) = crate::syntax::strip_app(&t);
                    let (_, parts) = crate::syntax::strip_app(&args[0]);
                    facts.push(beta_rule(&spec(&args[1], &spec(&parts[1], &spec(&parts[0], &rule)?)?)?)?);
                }
                self.add_all(g, &facts, k)
            }
            ("diffs", []) => {
                let mut found = vec![];
                for t in g.asms.iter().map(|(_, t)| t).chain(std::iter::once(&g.concl)) {
                    collect_diffs(t, &mut found);
                }
                self.diffs_step(g, &found, 0, k)
            }
            ("substs", [] | [Arg::List(_)]) => {
                let projections = list(args);
                let mut thms = vec![];
                for (_, t) in &g.asms {
                    let Some((l, r)) = t.dest_eq() else { continue };
                    let variable = matches!(l.kind(), Kind::Var(..)) && !r.has_free(l) && !matches!(r.kind(), Kind::Var(..));
                    let projection = !projections.is_empty()
                        && matches!(l.kind(), Kind::App(..))
                        && projections.iter().any(|n| is_const(&crate::syntax::strip_app(l).0, n))
                        && !projections.iter().any(|n| has_const(r, n));
                    if variable || projection {
                        thms.push(Thm::assume(t)?);
                    }
                }
                if thms.is_empty() {
                    return Err("substs: no equation names a value".into());
                }
                let s = Simp::new(&thms)?;
                self.rewrite_all(g, &s, 0, &mut |sub| match s.conv(&sub.concl) {
                    Ok(c) if rhs(&c)? != sub.concl => {
                        let new = rhs(&c)?;
                        Thm::eq_mp(&sym(&c)?, &k(&sub.to(&new))?)
                    }
                    _ => k(sub),
                })
            }
            ("numbers", []) => {
                let mut thms = vec![];
                for (_, t) in &g.asms {
                    let Some((l, r)) = t.dest_eq() else { continue };
                    let named = |x: &Term| crate::arith::dest_numeral(x).is_none() && matches!(x.kind(), Kind::App(..)) && crate::syntax::strip_app(x).1.iter().all(|y| crate::arith::dest_numeral(y).is_some());
                    let back = thms.iter().any(|th: &Thm| th.concl().dest_eq().is_some_and(|(a, b)| a == r && b == l));
                    if named(l) && (crate::arith::dest_numeral(r).is_some() || (named(r) && l != r && !back)) {
                        thms.push(Thm::assume(t)?);
                    }
                }
                if std::env::var("PEL_NUMBERS").is_ok() {
                    eprintln!("NUMBERS {} of {} | {}", thms.len(), g.asms.len(), crate::syntax::show(&g.concl).chars().take(200).collect::<String>());
                }
                if thms.is_empty() {
                    return Err("numbers: no equation gives a value a number".into());
                }
                let s = Simp::new(&thms)?;
                let keep: Vec<Term> = thms.iter().map(|th| th.concl().clone()).collect();
                self.rewrite_rest(g, &s, &keep, 0, &mut |sub| match s.conv(&sub.concl) {
                    Ok(c) if rhs(&c)? != sub.concl => {
                        let new = rhs(&c)?;
                        Thm::eq_mp(&sym(&c)?, &k(&sub.to(&new))?)
                    }
                    _ => k(sub),
                })
            }
            ("hfrw", []) => {
                if matches!(crate::syntax::strip_app(&g.concl).0.kind(), Kind::Const(c) if ["tri", "!", "?", "==>", "/\\", "holds", "meets"].contains(&c.as_ref())) {
                    return Err("hfrw: the goal is not a plain fact".into());
                }
                let mut thms = vec![];
                for (n, t) in &g.asms {
                    let Some((l, r)) = t.dest_eq() else { continue };
                    let spec = matches!(crate::syntax::strip_app(l).0.kind(), Kind::Const(c) if c.starts_with("spec_"));
                    let named = n.starts_with("hf") && crate::arith::dest_numeral(l).is_none();
                    let var = matches!(l.kind(), Kind::Var(..)) && !matches!(r.kind(), Kind::Var(..));
                    let res = matches!(l.kind(), Kind::App(f, x) if matches!(f.kind(), Kind::Var(..)) && crate::arith::dest_numeral(x).is_some());
                    if (spec || named || var || res) && l != r && !part_of(l, r) {
                        thms.push(Thm::assume(t)?);
                    }
                }
                let mut lens = vec![];
                for (_, t) in &g.asms {
                    let Some((l, r)) = t.dest_eq() else { continue };
                    let len = |x: &Term| matches!(crate::syntax::strip_app(x).0.kind(), Kind::Const(c) if c.as_ref() == "sq_len");
                    if len(l) && !len(r) && !part_of(l, r) {
                        lens.push(Thm::assume(t)?);
                    }
                }
                if !lens.is_empty() {
                    let ls = Simp::new(&lens)?;
                    for t in thms.iter_mut() {
                        if let Ok(u) = ls.conv(t.concl()).and_then(|cv| Thm::eq_mp(&cv, t)) {
                            if u.concl().dest_eq().is_some_and(|(l, r)| l != r) {
                                *t = u;
                            }
                        }
                    }
                    thms.extend(lens);
                }
                if thms.is_empty() {
                    return Err("hfrw: no fact of a lemma is an equation".into());
                }
                let headed = |t: &Thm| t.concl().dest_eq().is_some_and(|(l, _)| matches!(crate::syntax::strip_app(l).0.kind(), Kind::Const(c) if c.starts_with("spec_")));
                let plain: Vec<Thm> = thms.iter().filter(|t| !headed(t)).cloned().collect();
                if !plain.is_empty() && plain.len() < thms.len() {
                    let ps = Simp::new(&plain)?;
                    for t in thms.iter_mut().filter(|t| headed(t)) {
                        let Some((l, r)) = t.concl().dest_eq() else { continue };
                        let (cl, cr) = (ps.conv(l).or_else(|_| Thm::refl(l)), ps.conv(r).or_else(|_| Thm::refl(r)));
                        let (Ok(cl), Ok(cr)) = (cl, cr) else { continue };
                        let Ok(u) = sym(&cl).and_then(|x| Thm::trans(&x, t)).and_then(|x| Thm::trans(&x, &cr)) else { continue };
                        if u.concl().dest_eq().is_some_and(|(l, r)| l != r && !part_of(l, r)) && headed(&u) {
                            *t = u;
                        }
                    }
                }
                fn regs(t: &Term, out: &mut Vec<Term>) {
                    let (h, a) = crate::syntax::strip_app(t);
                    let put = a.len() == 2 && matches!(h.kind(), Kind::Const(c) if c.as_ref() == "sq_at") && matches!(crate::syntax::strip_app(&a[0]).0.kind(), Kind::Const(c) if c.as_ref() == "sq_put");
                    let hit = put || matches!(h.kind(), Kind::Const(c) if (c.as_ref() == "UPDATE" && a.len() == 4) || (c.as_ref() == "kregs" && a.len() == 3));
                    if hit {
                        if !out.contains(t) {
                            out.push(t.clone());
                        }
                        return;
                    }
                    match t.kind() {
                        Kind::App(f, x) => {
                            regs(f, out);
                            regs(x, out);
                        }
                        Kind::Abs(_, b) => regs(b, out),
                        _ => {}
                    }
                }
                let names: Vec<String> = ["UPDATE_def", "kregs_def", "clob_def", "sq_at_put_if", "sq_len_put"].iter().filter(|n| self.thms.contains_key(**n)).map(|n| n.to_string()).collect();
                let mut subs = vec![];
                regs(&g.concl, &mut subs);
                let mut own = vec![];
                if !subs.is_empty() {
                    let lens: Assumptions = g.asms.iter().filter(|(_, x)| x.dest_eq().is_some_and(|(l, r)| crate::arith::dest_numeral(r).is_some() && is_const(&crate::syntax::strip_app(l).0, "sq_len"))).cloned().collect();
                    let sp = self.simplifier(&Goal { asms: lens, concl: g.concl.clone() }, &names, true, true)?;
                    for t in &subs {
                        match sp.conv(t) {
                            Ok(cv) => {
                                if rhs(&cv)? != *t {
                                    own.push(cv);
                                }
                            }
                            Err(e) => {
                                if std::env::var("PEL_TAC_TRACE").is_ok_and(|v| v.contains("hfrw")) {
                                    eprintln!("hfrw reg {} :: {}", crate::syntax::show(t).chars().take(200).collect::<String>(), e.chars().take(200).collect::<String>());
                                }
                            }
                        }
                    }
                }
                let zero = match own.is_empty() {
                    true => None,
                    false => Simp::new(&own)?.conv(&g.concl).ok().filter(|c| rhs(c).is_ok_and(|r| r != g.concl)),
                };
                let start = match &zero {
                    Some(c) => rhs(c)?,
                    None => g.concl.clone(),
                };
                fn has_spec(t: &Term) -> bool {
                    match t.kind() {
                        Kind::Const(c) => c.starts_with("spec_"),
                        Kind::App(f, x) => has_spec(f) || has_spec(x),
                        Kind::Abs(_, b) => has_spec(b),
                        _ => false,
                    }
                }
                let small: Vec<Thm> = thms.iter().filter(|t| t.concl().dest_eq().is_some_and(|(_, r)| !has_spec(r))).cloned().collect();
                let first = match small.is_empty() {
                    true => None,
                    false => Simp::new(&small)?.conv(&start).ok().filter(|c| rhs(c).is_ok_and(|r| r != start)),
                };
                let mid = match &first {
                    Some(c) => rhs(c)?,
                    None => start.clone(),
                };
                let c = match (Simp::new(&thms)?.conv(&mid), &first) {
                    (Ok(c2), Some(c1)) => Thm::trans(c1, &c2)?,
                    (Ok(c2), None) => c2,
                    (Err(_), Some(c1)) => c1.clone(),
                    (Err(_), None) => Thm::refl(&start)?,
                };
                let c = match &zero {
                    Some(z) => Thm::trans(z, &c)?,
                    None => c,
                };
                let start = g.concl.clone();
                let new = rhs(&c)?;
                if let Some((l, r)) = new.dest_eq() {
                    if l == r {
                        return Thm::eq_mp(&sym(&c)?, &Thm::refl(l)?);
                    }
                }
                if let Some(th) = g.asms.iter().find(|(_, t)| *t == new).map(|(_, t)| Thm::assume(t)) {
                    return Thm::eq_mp(&sym(&c)?, &th?);
                }
                if has_spec(&new) && new.dest_eq().is_none() {
                    fn head(t: &Term) -> Option<String> {
                        let (h, a) = crate::syntax::strip_app(t);
                        match h.kind() {
                            Kind::Const(c) if c.as_ref() == "~" && a.len() == 1 => head(&a[0]).map(|x| format!("~{x}")),
                            Kind::Const(c) => Some(c.to_string()),
                            _ => None,
                        }
                    }
                    let want = head(&new);
                    let all = Simp::new(&thms)?;
                    for (_, t) in &g.asms {
                        if want.is_none() || head(t) != want {
                            continue;
                        }
                        let Ok(ca) = all.conv(t) else { continue };
                        if rhs(&ca)? == new {
                            let th = Thm::eq_mp(&ca, &Thm::assume(t)?)?;
                            return Thm::eq_mp(&sym(&c)?, &th);
                        }
                    }
                }
                if has_spec(&new) && thms.len() <= 80 {
                    let mut tight = thms.clone();
                    for i in 0..tight.len() {
                        if !headed(&thms[i]) {
                            continue;
                        }
                        let others: Vec<Thm> = thms.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, t)| t.clone()).collect();
                        let os = Simp::new(&others)?;
                        let Some((l, r)) = thms[i].concl().dest_eq() else { continue };
                        let (cl, cr) = (os.conv(l).or_else(|_| Thm::refl(l)), os.conv(r).or_else(|_| Thm::refl(r)));
                        let (Ok(cl), Ok(cr)) = (cl, cr) else { continue };
                        let Ok(u) = sym(&cl).and_then(|x| Thm::trans(&x, &thms[i])).and_then(|x| Thm::trans(&x, &cr)) else { continue };
                        if u.concl().dest_eq().is_some_and(|(l, r)| l != r && !part_of(l, r)) && headed(&u) {
                            tight[i] = u;
                        }
                    }
                    if let Ok(c2) = Simp::new(&tight)?.conv(&new) {
                        let far = rhs(&c2)?;
                        let whole = Thm::trans(&c, &c2)?;
                        if let Some((l, r)) = far.dest_eq() {
                            if l == r {
                                return Thm::eq_mp(&sym(&whole)?, &Thm::refl(l)?);
                            }
                        }
                        if let Some(th) = g.asms.iter().find(|(_, t)| *t == far).map(|(_, t)| Thm::assume(t)) {
                            return Thm::eq_mp(&sym(&whole)?, &th?);
                        }
                    }
                }
                if new == start {
                    return Err("hfrw: nothing to rewrite".into());
                }
                if let Ok(c2) = self.simplifier(g, &[], true, false).and_then(|sp| sp.conv(&new)) {
                    if is_const(&rhs(&c2)?, "T") {
                        return Thm::eq_mp(&sym(&Thm::trans(&c, &c2)?)?, &truth()?);
                    }
                }
                if std::env::var("PEL_TAC_TRACE").is_ok_and(|v| v.contains("hfrw")) {
                    let text = crate::syntax::show(&new);
                    let n = text.chars().count();
                    eprintln!("hfrw to {} ... {}", text.chars().take(200).collect::<String>(), text.chars().skip(n.saturating_sub(700).max(200)).collect::<String>());
                }
                if new.dest_eq().is_some() {
                    let bare = Goal { asms: Default::default(), concl: new.clone() };
                    if let Ok(th) = self.tactic_do(&bare, "arith", &[], &mut |_| Err("hfrw: open".into())) {
                        return Thm::eq_mp(&sym(&c)?, &th);
                    }
                }
                Thm::eq_mp(&sym(&c)?, &k(&g.to(&new))?)
            }
            ("simp_all", args) => {
                let mut thms = vec![];
                for n in list(args) {
                    if let Some(maybe) = n.strip_prefix("maybe_") {
                        if let Ok(th) = self.lookup(g, maybe) {
                            thms.push(th);
                        }
                        continue;
                    }
                    thms.push(self.lookup(g, &n)?);
                }
                let s = Simp::new(&thms)?;
                self.rewrite_all(g, &s, 0, &mut |sub| match s.conv(&sub.concl) {
                    Ok(c) if rhs(&c)? != sub.concl => {
                        let new = rhs(&c)?;
                        Thm::eq_mp(&sym(&c)?, &k(&sub.to(&new))?)
                    }
                    _ => k(sub),
                })
            }
            ("antisym", []) => {
                let les: Vec<(Term, Term)> = g.asms.iter().filter_map(|(_, t)| dest_binary("<=", t)).collect();
                let pair = les.iter().find(|(a, b)| a != b && les.iter().any(|(c, d)| c == b && d == a) && !matches!(b.kind(), Kind::Const(_)));
                let Some((a, b)) = pair.cloned() else { return k(g) };
                let (big, small) = match crate::arith::dest_numeral(&a) {
                    Some(_) => (b.clone(), a.clone()),
                    None => (a.clone(), b.clone()),
                };
                let want = binary("=", &big, &small)?;
                let toks = crate::syntax::lex("arith\nqed")?;
                let cmds = parse_cmds(&mut Parser { toks: &toks, pos: 0 }, "qed")?;
                let eq = self.run(&Goal { asms: g.asms.clone(), concl: want }, &cmds)?;
                let s = Simp::new(&[eq])?;
                self.rewrite_all(g, &s, 0, &mut |sub| {
                    let c = s.conv(&sub.concl);
                    match c {
                        Ok(c) if rhs(&c)? != sub.concl => {
                            let new = rhs(&c)?;
                            Thm::eq_mp(&sym(&c)?, &self.tactic(&sub.to(&new), "antisym", &[], k)?)
                        }
                        _ => self.tactic(sub, "antisym", &[], k),
                    }
                })
            }
            ("meson" | "by", args) => {
                let mut facts = vec![];
                for n in list(args) {
                    facts.push(self.lookup(g, &n)?);
                }
                for (_, t) in g.asms.iter().filter(|_| name == "meson") {
                    facts.push(Thm::assume(t)?);
                }
                facts.push(Thm::assume(&unary("~", &g.concl)?)?);
                let budget = args.iter().find_map(|a| match a {
                    Arg::Id(n) => n.parse::<u64>().ok(),
                    _ => None,
                });
                ccontr(&g.concl, &meson::refute(&self.nnf()?, &facts, 24, budget.unwrap_or(400_000))?)
            }
            ("congruent", []) => {
                if g.concl.dest_eq().is_none() {
                    return Err("congruent: expected an equation".into());
                }
                let facts = g.asms.iter().map(|(_, t)| Thm::assume(t)).collect::<Res<Vec<_>>>()?;
                meson::equation(&g.concl, &facts).ok_or_else(|| "congruent: no equality follows".into())
            }
            ("close", [] | [_]) => {
                let deep = matches!(args.first(), Some(Arg::Id(a)) if a == "deep");
                let mut facts = vec![];
                for (_, t) in &g.asms {
                    facts.push(Thm::assume(t)?);
                }
                let flat = beta_norm(&g.concl)?;
                crate::arith::exact::DEEP.with(|d| d.set(deep));
                let run = crate::arith::exact::close(&rhs(&flat)?, &facts);
                crate::arith::exact::DEEP.with(|d| d.set(false));
                let verdict = match run? {
                    crate::arith::exact::Verdict::Proved(th) => crate::arith::exact::Verdict::Proved(pel_hol::trace::seal(&Thm::eq_mp(&sym(&flat)?, &th)?)?),
                    other if g.concl.dest_eq().is_some() => match meson::equation(&g.concl, &facts) {
                        Some(th) => crate::arith::exact::Verdict::Proved(pel_hol::trace::seal(&th)?),
                        None => other,
                    },
                    other => other,
                };
                if std::env::var("PEL_USE_DEBUG").is_ok_and(|v| v == "2") && !matches!(verdict, crate::arith::exact::Verdict::Proved(_)) {
                    let chain = |t: &Term| {
                        let mut parts = vec![];
                        let mut rest = t.clone();
                        while let Some((p, q)) = dest_binary("==>", &rest) {
                            parts.push(p);
                            rest = q;
                        }
                        (parts, rest)
                    };
                    let best = g.asms.iter().enumerate().map(|(i, (_, t))| (chain(t).0.len(), i)).max();
                    if let Some((n, at)) = best.filter(|b| b.0 >= 8) {
                        let (parts, rest) = chain(&g.asms[at].1);
                        let zz = Term::var("zz%use", Type::bool())?;
                        let mut missing = vec![];
                        for p in parts.iter().take(120) {
                            let mut fs: Vec<Thm> = facts.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, f)| f.clone()).collect();
                            fs.push(Thm::assume(&binary("==>", p, &zz)?)?);
                            if !matches!(crate::arith::exact::close(&zz, &fs), Ok(crate::arith::exact::Verdict::Proved(_))) {
                                missing.push(crate::syntax::show(p).chars().take(170).collect::<String>());
                            }
                        }
                        let goal = match matches!(crate::arith::exact::close(&g.concl, &[Thm::assume(&rest)?]), Ok(crate::arith::exact::Verdict::Proved(_))) {
                            true => String::new(),
                            false => format!(" GOAL {} FROM {}", crate::syntax::show(&g.concl).chars().take(120).collect::<String>(), crate::syntax::show(&rest).chars().take(120).collect::<String>()),
                        };
                        eprintln!("USE {n} premises, missing {}:{goal}\n  MISS {}", missing.len(), missing.join("\n  MISS "));
                    }
                }
                if let Ok(spec) = std::env::var("PEL_CLOSE_DUMP") {
                    let (dir, key) = spec.split_once('|').unwrap_or((spec.as_str(), ""));
                    let shown = crate::syntax::show(&g.concl);
                    if !matches!(verdict, crate::arith::exact::Verdict::Proved(_)) && shown.contains(key) {
                        let mut vars = vec![];
                        g.concl.free_vars(&mut vars);
                        for (_, t) in &g.asms {
                            t.free_vars(&mut vars);
                        }
                        vars.sort_by_key(crate::syntax::show);
                        vars.dedup();
                        let mut text = String::from("theorem t: !");
                        for v in &vars {
                            text += &format!("({}:{}) ", crate::syntax::show(v), crate::syntax::show_type(v.ty()));
                        }
                        text += ".\n";
                        for (_, t) in &g.asms {
                            text += &format!("  ({}) ==>\n", crate::syntax::show(t));
                        }
                        text += &format!("  ({shown})\nproof intro; close qed\n");
                        let n = std::fs::read_dir(dir).map(|d| d.count()).unwrap_or(0);
                        if n < 8 {
                            let _ = std::fs::write(format!("{dir}/c{n}.thy"), text);
                        }
                    }
                }
                match verdict {
                    crate::arith::exact::Verdict::Proved(th) => Ok(th),
                    crate::arith::exact::Verdict::False(m) => Err(format!("close: false when {m}")),
                    crate::arith::exact::Verdict::Outside(t) => Err(format!("close: outside: {t}")),
                    crate::arith::exact::Verdict::Unsettled => Err("close: not settled".into()),
                }
            }
            ("ring", args) => {
                let names = list(args);
                let facts = names.iter().map(|n| self.lookup(g, n)).collect::<Res<Vec<Thm>>>()?;
                crate::ring::prove(&g.concl, &facts)
            }
            ("reduce", [Arg::List(names)]) => {
                let eqs = names.iter().map(|n| self.lookup(g, n)).collect::<Res<Vec<Thm>>>()?;
                let rules = crate::compute::reductions(&g.concl, names, &eqs)?;
                if rules.is_empty() {
                    return Err("reduce: no closed calls found".into());
                }
                let eq = Simp::based(&rules, &self.base_rules()?)?.conv(&g.concl)?;
                let new = rhs(&eq)?;
                if is_const(&new, "T") {
                    return eqt_elim(&eq);
                }
                if new == g.concl {
                    return Err("reduce: unchanged goal".into());
                }
                Thm::eq_mp(&sym(&eq)?, &k(&g.to(&new))?)
            }
            ("compute", [Arg::List(names)]) => {
                let eqs = names.iter().map(|n| self.lookup(g, n)).collect::<Res<Vec<Thm>>>()?;
                crate::compute::prove(&g.concl, names, &eqs)
            }
            ("arith" | "arith_linear" | "decide", args) => {
                if is_const(&g.concl, "T") {
                    return truth();
                }
                let mut facts = vec![];
                for n in list(args) {
                    facts.push(self.lookup(g, &n)?);
                }
                let without: Vec<&str> = args.iter().find_map(|a| if let Arg::Str(t) = a { Some(t.split(' ').collect()) } else { None }).unwrap_or_default();
                if name == "arith" && args.is_empty() && g.asms.len() > 64 {
                    let t0 = std::time::Instant::now();
                    let alone = crate::arith::decide(&g.concl, &[]);
                    crate::stats::add(if alone.is_ok() { "arith alone ok" } else { "arith alone no" }, t0.elapsed());
                    if let Ok(th) = alone {
                        return Ok(th);
                    }
                }
                if without.is_empty() {
                    g.asms.assume_into(&mut facts)?;
                } else {
                    for (n, t) in &g.asms {
                        if without.iter().any(|w| n.starts_with(w)) && open_quant("!", t).is_some() {
                            continue;
                        }
                        facts.push(Thm::assume(t)?);
                    }
                }
                if let (true, Ok(path)) = (name == "decide", std::env::var("PEL_SHADOW")) {
                    use std::io::Write;
                    let t0 = std::time::Instant::now();
                    let mut said = String::new();
                    let new = match crate::arith::exact::close(&g.concl, &facts) {
                        Ok(crate::arith::exact::Verdict::Proved(_)) => "proved",
                        Ok(crate::arith::exact::Verdict::False(m)) => {
                            said = m;
                            "false"
                        }
                        Ok(crate::arith::exact::Verdict::Outside(m)) => {
                            said = m;
                            "outside"
                        }
                        Ok(crate::arith::exact::Verdict::Unsettled) => "unsettled",
                        Err(e) => {
                            said = e;
                            "error"
                        }
                    };
                    let t1 = t0.elapsed().as_secs_f64();
                    let old = crate::arith::settle(&g.concl, &facts).is_ok();
                    let t2 = t0.elapsed().as_secs_f64() - t1;
                    let rules = facts.iter().filter(|th| open_quant("!", th.concl()).is_some()).count();
                    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
                        let _ = writeln!(f, "{new}\t{t1:.3}\t{old}\t{t2:.3}\t{}\t{rules}", facts.len());
                    }
                    let wanted = std::env::var("PEL_SHADOW_DUMP").is_ok_and(|w| new != "proved" && crate::syntax::show(&g.concl).contains(&w));
                    if new == "unsettled" || wanted {
                        let mut vars = vec![];
                        g.concl.free_vars(&mut vars);
                        let plain: Vec<&Thm> = facts.iter().filter(|th| wanted || (open_quant("!", th.concl()).is_none() && open_quant("?", th.concl()).is_none())).collect();
                        for th in &plain {
                            th.concl().free_vars(&mut vars);
                        }
                        vars.sort_by_key(crate::syntax::show);
                        vars.dedup();
                        let mut text = String::from("theorem t: !");
                        for v in &vars {
                            text += &format!("({}:{}) ", crate::syntax::show(v), crate::syntax::show_type(v.ty()));
                        }
                        text += ".\n";
                        for th in &plain {
                            text += &format!("  ({}) ==>\n", crate::syntax::show(th.concl()));
                        }
                        text += &format!("  ({})\nproof intro; close qed\n", crate::syntax::show(&g.concl));
                        let n = std::fs::read_dir(std::path::Path::new(&path).parent().unwrap_or(std::path::Path::new("."))).map(|d| d.count()).unwrap_or(0);
                        let _ = std::fs::write(format!("{path}.{n}.thy"), text);
                        let _ = std::fs::write(format!("{path}.{n}.args"), std::env::args().collect::<Vec<_>>().join(" "));
                    }
                    if (old && new != "proved" && rules == 0) || t1 > 2.0 {
                        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(format!("{path}.why")) {
                            let _ = writeln!(f, "== {new} {t1:.1}s old {old} facts {} rules {rules}: {said}\n  |- {}", facts.len(), crate::syntax::show(&g.concl));
                            let _ = writeln!(f, "  at {:?}", std::env::current_dir().ok());
                            if facts.len() < 40 || new == "unsettled" {
                                for th in &facts {
                                    let _ = writeln!(f, "  {}", crate::syntax::show(th.concl()));
                                }
                            }
                        }
                    }
                }
                match name {
                    "decide" => crate::arith::settle(&g.concl, &facts).map_err(|e| {
                        if std::env::var("PEL_DECIDE_DEBUG").is_ok() {
                            eprintln!("DECIDE error: {e}");
                        }
                        e
                    }),
                    "arith_linear" => crate::arith::prove(&g.concl, &facts),
                    _ => crate::arith::decide(&g.concl, &facts),
                }
            }
            ("auto", args) => {
                let mut s = self.simplifier(g, &list(args), true, false)?;
                let mut facts = nonzero(g)?;
                for th in &facts {
                    s.add(th)?;
                }
                for (_, t) in &g.asms {
                    facts.push(Thm::eq_mp(&s.conv(t)?, &Thm::assume(t)?)?);
                }
                let eq = s.conv(&g.concl)?;
                let names = ["nnf_not_not", "nnf_imp", "nnf_iff", "nnf_not_and", "nnf_not_or", "nnf_not_all", "nnf_not_ex"];
                let mut rules = basic_rules()?;
                for n in names {
                    rules.push(self.lookup(g, n)?);
                }
                for n in ["cond_app", "cond_true", "cond_false"] {
                    if let Some(t) = self.thms.get(n) {
                        rules.push(t.clone());
                    }
                }
                let (mut names, mut types) = (vec![], vec![]);
                crate::auto::constants(&rhs(&eq)?, &mut names, &mut types);
                for th in &facts {
                    crate::auto::constants(th.concl(), &mut names, &mut types);
                }
                let family = |p: &str| p.split_inclusive('_').next().is_some_and(|f| names.iter().any(|n| n.starts_with(f)));
                let ext: Vec<(Thm, String)> = [("set_eq", "set_in"), ("map_eq", "map_get"), ("gs_eq", "gs_at")]
                    .into_iter()
                    .filter(|(_, p)| family(p))
                    .filter_map(|(n, p)| self.thms.get(n).map(|t| (t.clone(), p.to_string())))
                    .collect();
                let before: Vec<Term> = g.asms.iter().map(|(_, t)| t.clone()).chain([g.concl.clone()]).collect();
                facts.extend(crate::auto::unfolded(&s, &ext, &before)?);
                let auto = crate::auto::Auto {
                    ext,
                    cases: types.iter().filter(|n| n.starts_with("spec_")).filter_map(|n| self.thms.get(&format!("{n}_cases")).cloned()).collect(),
                    choice: self.thms.get("spec_cond_split").cloned(),
                    nnf: &Simp::new(&rules)?,
                    diff: self.thms.get("diff_spec").cloned(),
                    prep: &s,
                    apart: ["storeq_away", "storeq_hit", "loadq_skip", "loadq_skip_fn"]
                        .into_iter()
                        .filter_map(|n| self.thms.get(n).and_then(|t| spec_all(t).ok()))
                        .collect(),
                    cond: self.thms.get("cond_split").cloned(),
                    div: self.thms.get("div_mod").cloned(),
                    split: self.thms.get("le_or_next").cloned(),
                    zero: self.thms.get("zero_or_more").cloned(),
                    bits: [("BAND", "band_facts"), ("BOR", "bor_facts"), ("BXOR", "bxor_facts")]
                        .into_iter()
                        .filter_map(|(c, n)| self.thms.get(n).map(|t| (c, t.clone())))
                        .collect(),
                    budget: std::cell::Cell::new(
                        args.iter()
                            .find_map(|a| if let Arg::Id(n) = a { n.parse::<usize>().ok() } else { None })
                            .unwrap_or(2000),
                    ),
                    uses: Default::default(),
                    seq: match ["sq_eq_len", "sq_eq_at", "sq_ext"].map(|n| self.thms.get(n).cloned()) {
                        [Some(a), Some(b), Some(c)] => Some([a, b, c]),
                        _ => None,
                    },
                };
                Thm::eq_mp(&sym(&eq)?, &auto.prove(&rhs(&eq)?, &facts)?)
            }
            ("shrink", [Arg::Str(c) | Arg::Id(c)]) => {
                fn count(t: &Term, c: &str) -> usize {
                    match t.kind() {
                        Kind::Const(n) => (n.as_ref() == c) as usize,
                        Kind::App(f, x) => count(f, c) + count(x, c),
                        Kind::Abs(_, b) => count(b, c),
                        _ => 0,
                    }
                }
                fn size(t: &Term) -> usize {
                    match t.kind() {
                        Kind::App(f, x) => size(f) + size(x),
                        Kind::Abs(_, b) => 1 + size(b),
                        _ => 1,
                    }
                }
                fn inside(part: &Term, t: &Term) -> bool {
                    part == t
                        || match t.kind() {
                            Kind::App(f, x) => inside(part, f) || inside(part, x),
                            Kind::Abs(_, b) => inside(part, b),
                            _ => false,
                        }
                }
                let mut eqs: Vec<(&Term, Term)> = vec![];
                for (_, t) in &g.asms {
                    if let Some((l, r)) = t.dest_eq() {
                        if count(r, c) < count(l, c) {
                            eqs.push((t, l.clone()));
                        }
                    }
                }
                if eqs.is_empty() {
                    return Err(format!("shrink: no fact is an equation with fewer {c} on its right side"));
                }
                eqs.sort_by_key(|(_, l)| std::cmp::Reverse(size(l)));
                let mut now = g.concl.clone();
                let mut eq: Option<Thm> = None;
                loop {
                    let mut step = None;
                    for (t, l) in &eqs {
                        if !inside(l, &now) {
                            continue;
                        }
                        let cv = Simp::new(&[Thm::assume(t)?])?.conv(&now)?;
                        if rhs(&cv)? != now {
                            step = Some(cv);
                            break;
                        }
                    }
                    let Some(cv) = step else { break };
                    now = rhs(&cv)?;
                    eq = Some(match eq {
                        Some(e) => Thm::trans(&e, &cv)?,
                        None => cv,
                    });
                }
                let Some(eq) = eq else { return Err("shrink: nothing to rewrite".into()) };
                let new = now;
                if is_const(&new, "T") {
                    return eqt_elim(&eq);
                }
                if let Some((l, _)) = new.dest_eq().filter(|(l, r)| l == r) {
                    return Thm::eq_mp(&sym(&eq)?, &Thm::refl(l)?);
                }
                Thm::eq_mp(&sym(&eq)?, &k(&g.to(&new))?)
            }
            ("settle", []) => {
                let known = |t: &Term| -> Option<Thm> {
                    if g.asms.iter().any(|(_, x)| x == t) {
                        return Thm::assume(t).ok();
                    }
                    let plain = dest_binary("<=", t).or_else(|| dest_binary("<", t)).is_some();
                    let bare = dest_unary("~", t).is_some_and(|u| dest_binary("<=", &u).or_else(|| dest_binary("<", &u)).is_some());
                    match plain || bare {
                        true => self.tactic(&g.to(t), "arith", &[], &mut |_| Err("settle".into())).ok(),
                        false => None,
                    }
                };
                let mut facts = vec![];
                for (_, t) in &g.asms {
                    let Some((l, r)) = t.dest_eq() else { continue };
                    if *l.ty() != Type::bool() || matches!(l.kind(), Kind::Var(_) | Kind::Const(_)) || matches!(r.kind(), Kind::Var(_) | Kind::Const(_)) {
                        continue;
                    }
                    let th = Thm::assume(t)?;
                    for (a, b, eq) in [(l, r, sym(&th)?), (r, l, th.clone())] {
                        let not_a = unary("~", a)?;
                        if g.asms.iter().any(|(_, x)| x == a || *x == not_a) {
                            continue;
                        }
                        if let Some(yes) = known(b) {
                            facts.push(Thm::eq_mp(&eq, &yes)?);
                        } else if let (Some(no), Kind::App(not, _)) = (known(&unary("~", b)?), not_a.kind()) {
                            facts.push(Thm::eq_mp(&ap_term(not, &eq)?, &no)?);
                        }
                    }
                }
                match facts.is_empty() {
                    true => Err("settle: no equivalence among the facts has a side that is known".into()),
                    false => self.add_all(g, &facts, k),
                }
            }
            ("glance", []) => k(g),
            ("byiff", []) => {
                let (neg, body) = match dest_unary("~", &g.concl) {
                    Some(b) => (true, b),
                    None => (false, g.concl.clone()),
                };
                for (_, t) in &g.asms {
                    let Some((l, r)) = t.dest_eq() else { continue };
                    let (eq, other) = match (*l == body, *r == body) {
                        (true, _) => (Thm::assume(t)?, r.clone()),
                        (_, true) => (sym(&Thm::assume(t)?)?, l.clone()),
                        _ => continue,
                    };
                    let (eq, goal) = match (neg, g.concl.kind()) {
                        (true, Kind::App(not, _)) => (ap_term(not, &eq)?, unary("~", &other)?),
                        _ => (eq, other),
                    };
                    if let Ok(th) = k(&g.to(&goal)) {
                        return Thm::eq_mp(&sym(&eq)?, &th);
                    }
                }
                Err("byiff: no equivalence among the facts has this goal as one side".into())
            }
            ("taut", []) => {
                let mut t = g.concl.clone();
                for (_, a) in g.asms.iter().rev() {
                    t = binary("==>", a, &t)?;
                }
                g.asms.iter().try_fold(taut(&t)?, |th, _| undisch(&th))
            }
            ("fail", []) => Err("stopped here".into()),
            _ => Err("unknown tactic or bad arguments".into()),
        }
    }

    fn holds(&self, g: &Goal, t: &Term) -> Res<Option<Thm>> {
        if let Some((a, b)) = dest_binary("/\\", t) {
            return match (self.holds(g, &a)?, self.holds(g, &b)?) {
                (Some(a), Some(b)) => conj(&a, &b).map(Some),
                _ => Ok(None),
            };
        }
        if let Some((a, b)) = t.dest_eq() {
            if a == b {
                return Thm::refl(a).map(Some);
            }
        }
        match g.asms.iter().find(|(_, u)| u == t) {
            Some((_, t)) => Thm::assume(t).map(Some),
            None => Ok(None),
        }
    }

    pub fn nnf(&self) -> Res<Simp> {
        let mut thms = vec![];
        for (n, th) in self.thms.iter() {
            if n.starts_with("nnf_") {
                thms.push(th.clone());
            }
        }
        thms.extend(basic_rules()?);
        Simp::new(&thms)
    }

    fn paths(&self, g: &Goal, args: &[Arg]) -> Res<Thm> {
        if let Some((a, b)) = dest_binary("/\\", &g.concl) {
            return conj(&self.paths(&g.to(&a), args)?, &self.paths(&g.to(&b), args)?);
        }
        let open = dest_unary("!", &g.concl).is_some() || dest_binary("==>", &g.concl).is_some();
        if open {
            return self.intro(g, 1, &mut |h| self.paths(h, args));
        }
        let first = first_path(args);
        let m = crate::cert::mark();
        match crate::cert::pick()? {
            Some(0) => return self.searched(g, "auto", &first, &mut |_| Err("auto left a goal".into())).inspect_err(|_| crate::cert::reset(m)),
            Some(_) => return self.searched(g, "auto", args, &mut |_| Err("auto left a goal".into())).inspect_err(|_| crate::cert::reset(m)),
            None => crate::cert::took(0),
        }
        match self.searched(g, "auto", &first, &mut |_| Err("auto left a goal".into())) {
            Ok(th) => return Ok(th),
            Err(e) if first == args => {
                crate::cert::reset(m);
                return Err(format!("{e}\n  in the case\n{}", g.show()));
            }
            Err(_) => {}
        }
        crate::cert::reset(m);
        crate::cert::took(1);
        self.searched(g, "auto", args, &mut |_| Err("auto left a goal".into()))
            .inspect_err(|_| crate::cert::reset(m))
            .map_err(|e| format!("{e}\n  in the case\n{}", g.show()))
    }

    fn intro_as(&self, g: &Goal, names: &[String], k: Next) -> Res<Thm> {
        let Some((first, rest)) = names.split_first() else { return k(g) };
        let f = dest_unary("!", &g.concl).ok_or("intro_as: the goal is not !x. ...")?;
        let ty = f.ty().dest_fun().ok_or("bad quantifier")?.0.clone();
        let x = g.fresh_var(first, &ty)?;
        if show(&x) != *first {
            return Err(format!("intro_as: the name {first} is taken"));
        }
        let body = f.open(&x)?;
        gen(&x, &self.intro_as(&g.to(&body), rest, k)?)
    }

    fn intro(&self, g: &Goal, limit: usize, k: Next) -> Res<Thm> {
        if limit == 0 {
            return k(g);
        }
        if let Some((x, body)) = g.open("!", &g.concl)? {
            return gen(&x, &self.intro(&g.to(&body), limit - 1, k)?);
        }
        let (a, b, negated) = match (dest_binary("==>", &g.concl), dest_unary("~", &g.concl)) {
            (Some((a, b)), _) => (a, b, false),
            (_, Some(a)) => (a, term("F")?, true),
            _ => return k(g),
        };
        let sub = g.to(&b);
        let got = self.add(&sub, None, &Thm::assume(&a)?, &mut |s| self.intro(s, limit - 1, k))?;
        let th = disch(&a, &got)?;
        match negated {
            true => not_intro(&th),
            false => Ok(th),
        }
    }
}

fn slice_permit(g: &Goal, c: &Term) -> Option<Thm> {
    let (p, at) = crate::syntax::strip_app(c);
    let [addr] = at.as_slice() else { return None };
    let (base, index, zero) = match dest_binary("+", addr) {
        Some((b, i)) => (b, i, false),
        None => (addr.clone(), crate::arith::mk_numeral(0).ok()?, true),
    };
    for (_, t) in &g.asms {
        let Some((i, body)) = open_quant("!", t) else { continue };
        let Some((need, then)) = dest_binary("==>", &body) else { continue };
        if dest_binary("<", &need).is_none_or(|(l, _)| l != i) {
            continue;
        }
        let parts = flat_conj(&then);
        let Some(pos) = parts.iter().position(|part| {
            let (q, to) = crate::syntax::strip_app(part);
            let [to] = to.as_slice() else { return false };
            q == p && dest_binary("+", to).is_some_and(|(b, j)| b == base && j == i)
        }) else {
            continue;
        };
        let th = spec(&index, &Thm::assume(t).ok()?).ok()?;
        let (need, _) = dest_binary("==>", th.concl())?;
        let facts: Vec<Thm> = g.asms.iter().filter_map(|(_, t)| Thm::assume(t).ok()).collect();
        let small = crate::arith::prove(&need, &facts).ok()?;
        let got = conjuncts(&mp(&th, &small).ok()?).ok()?.into_iter().nth(pos)?;
        if !zero {
            return Some(got);
        }
        let (_, to) = crate::syntax::strip_app(got.concl());
        let eq = crate::arith::prove(&Term::eq(to.first()?, &base).ok()?, &[]).ok()?;
        return Thm::eq_mp(&ap_term(&p, &eq).ok()?, &got).ok();
    }
    None
}

fn flat_conj(t: &Term) -> Vec<Term> {
    match dest_binary("/\\", t) {
        Some((a, b)) => {
            let mut out = flat_conj(&a);
            out.extend(flat_conj(&b));
            out
        }
        None => vec![t.clone()],
    }
}

fn byte_read(g: &Goal, small: Option<&Thm>, permission: &Term, next: &Term) -> Res<Option<Thm>> {
    let (head, at) = crate::syntax::strip_app(permission);
    let (mach, parts) = crate::syntax::strip_app(next);
    if show(&head) != "R" || at.len() != 1 || !is_const(&mach, "Mach") || parts.len() != 7 {
        return Ok(None);
    }
    for (_, t) in &g.asms {
        let (f, args) = crate::syntax::strip_app(t);
        if let (true, 2, Some(small)) = (is_const(&f, "fine"), args.len(), small) {
            if args[1] == parts[4] {
                let th = spec(&at[0], &spec(&args[1], &spec(&args[0], small)?)?)?;
                return mp(&th, &Thm::assume(t)?).map(Some);
            }
        }
        let Some((x, body)) = open_quant("!", t) else { continue };
        let Some((l, r)) = dest_binary("<", &body) else { continue };
        let Kind::App(f, arg) = l.kind() else { continue };
        if *f == parts[4] && *arg == x && show(&r) == "256" {
            return spec(&at[0], &Thm::assume(t)?).map(Some);
        }
    }
    Ok(None)
}

fn folded(name: &str) -> bool {
    name.starts_with("spec_") && name.ends_with("_def")
}

fn first_path(args: &[Arg]) -> Vec<Arg> {
    let mut first = args.to_vec();
    let mut limited = false;
    for arg in &mut first {
        match arg {
            Arg::List(names) => names.retain(|name| !folded(name)),
            Arg::Id(n) if n.parse::<usize>().is_ok() => {
                *n = "300".into();
                limited = true;
            }
            _ => {}
        }
    }
    if !limited {
        first.push(Arg::Id("300".into()));
    }
    first
}

fn spec_all_named(th: &Thm) -> Res<Thm> {
    let mut th = th.clone();
    for n in ["p", "p'", "q", "q'"] {
        th = spec(&bvar(n)?, &th)?;
    }
    Ok(th)
}

fn first_heaps(t: &Term, out: &mut Vec<Term>) {
    match t.kind() {
        Kind::App(f, x) => {
            let (head, args) = crate::syntax::strip_app(t);
            if is_const(&head, "pushed") && args.len() == 4 && t.is_closed() {
                if !out.contains(t) {
                    out.push(t.clone());
                }
                return;
            }
            first_heaps(f, out);
            first_heaps(x, out);
        }
        Kind::Abs(_, body) => first_heaps(body, out),
        _ => {}
    }
}

fn ranged(t: &Term) -> bool {
    let text = show(t);
    let last = text.rsplit("==> ").next().unwrap_or("");
    match last.split_once(" < ") {
        Some((value, limit)) => (value.starts_with("v_") || value.starts_with("sq_at ")) && !limit.is_empty() && limit.chars().all(|c| c.is_ascii_digit()),
        None => false,
    }
}

static SIZES: std::sync::Mutex<BTreeMap<(usize, String), (usize, usize)>> = std::sync::Mutex::new(BTreeMap::new());

pub fn clear_stats() {
    SIZES.lock().unwrap_or_else(|e| e.into_inner()).clear();
    TRACE.lock().unwrap_or_else(|e| e.into_inner()).take();
    WAYS.lock().unwrap_or_else(|e| e.into_inner()).take();
}

pub fn sizes() {
    let rows = SIZES.lock().unwrap_or_else(|e| e.into_inner());
    let mut top: Vec<_> = rows.iter().collect();
    top.sort_by(|a, b| b.1 .1.cmp(&a.1 .1));
    for ((line, name), (calls, steps)) in top.iter().take(25) {
        eprintln!("size: line {line} {name} x{calls} {steps} steps");
    }
}

static TRACE: std::sync::Mutex<Option<(std::time::Instant, Vec<(usize, String, usize, f64)>)>> = std::sync::Mutex::new(None);

fn trace(line: usize, name: &str, secs: f64) {
    if secs > 1.0 && std::env::var("PEL_TRACE").is_ok_and(|v| v == "2") {
        eprintln!("done: line {line} {name} {secs:.1}s");
    }
    if std::env::var("PEL_TRACE").is_ok_and(|v| v == "3") {
        static LAST: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let made = pel_hol::thm::made() / 1_000_000;
        if LAST.swap(made, std::sync::atomic::Ordering::Relaxed) != made {
            let rss = std::process::Command::new("ps")
                .args(["-o", "rss=", "-p", &std::process::id().to_string()])
                .output()
                .ok()
                .and_then(|o| String::from_utf8_lossy(&o.stdout).trim().parse::<u64>().ok())
                .unwrap_or(0);
            eprintln!("mem: made {made}M {} MB after line {line} {name} {secs:.1}s", rss / 1024);
        }
    }
    let mut guard = TRACE.lock().unwrap_or_else(|e| e.into_inner());
    let (last, rows) = guard.get_or_insert_with(|| (std::time::Instant::now(), vec![]));
    match rows.iter_mut().find(|r| r.0 == line && r.1 == name) {
        Some(r) => {
            r.2 += 1;
            r.3 += secs;
        }
        None => rows.push((line, name.to_string(), 1, secs)),
    }
    if last.elapsed().as_secs() >= 30 {
        *last = std::time::Instant::now();
        let mut top = rows.clone();
        top.sort_by(|a, b| b.3.total_cmp(&a.3));
        eprintln!("trace: ----");
        for r in top.iter().take(12) {
            eprintln!("trace: line {} {} x{} {:.1}s", r.0, r.1, r.2, r.3);
        }
    }
}

fn fill_cmds(cs: &[Cmd], subs: &[(&str, String)]) -> Vec<Cmd> {
    let mut out = vec![];
    let mut inner = false;
    for c in cs {
        let keep = inner && matches!(c, Cmd::Block(_));
        inner = matches!(c, Cmd::Tac(n, a, _) if n == "at_state" && a.is_empty());
        out.push(if keep { c.clone() } else { fill_cmd(c, subs) });
    }
    out
}

fn fill_cmd(c: &Cmd, subs: &[(&str, String)]) -> Cmd {
    let fill = |t: &str| subs.iter().fold(t.to_string(), |acc, (n, v)| acc.replace(n, v));
    match c {
        Cmd::Tac(n, args, line) => Cmd::Tac(
            n.clone(),
            args.iter()
                .map(|a| match a {
                    Arg::Str(t) => Arg::Str(fill(t)),
                    other => other.clone(),
                })
                .collect(),
            *line,
        ),
        Cmd::Then(a, b) => Cmd::Then(Box::new(fill_cmd(a, subs)), Box::new(fill_cmd(b, subs))),
        Cmd::Or(a, b, id) => Cmd::Or(Box::new(fill_cmd(a, subs)), Box::new(fill_cmd(b, subs)), *id),
        Cmd::Repeat(b) => Cmd::Repeat(fill_cmds(b, subs)),
        Cmd::Once(b) => Cmd::Once(fill_cmds(b, subs)),
        Cmd::Block(b) => Cmd::Block(fill_cmds(b, subs)),
        Cmd::Label(t, b) => Cmd::Label(t.clone(), fill_cmds(b, subs)),
        Cmd::Brief(b) => Cmd::Brief(fill_cmds(b, subs)),
    }
}

struct Run {
    parts: Vec<Term>,
    vars: Vec<Term>,
    pattern: Term,
    open: Thm,
    land: Thm,
    names: Vec<String>,
    counted: bool,
}

fn stuck(g: &Goal, n: usize, now: &Term, why: &str) -> String {
    format!("after {n} steps: {why}\nthe state is {}\n{}", show(now), g.show())
}

fn known(g: &Goal, t: &Term) -> bool {
    g.asms.iter().any(|(_, a)| a == t) || dest_binary("/\\", t).is_some_and(|(a, b)| known(g, &a) && known(g, &b))
}

type Unfolded = (Vec<Term>, Thm, Vec<Thm>);

fn unfolded(th: &Thm, steps: &[Option<Term>]) -> Res<Unfolded> {
    thread_local! {
        static OPEN: std::cell::RefCell<std::collections::HashMap<(Term, usize), Unfolded>> = std::cell::RefCell::new(std::collections::HashMap::new());
    }
    let key = (th.concl().clone(), steps.len());
    if let Some(found) = OPEN.with(|o| o.borrow().get(&key).cloned()) {
        return Ok(found);
    }
    let (mut vars, mut wants, mut th) = (vec![], vec![], th.clone());
    for s in steps {
        if s.is_some() {
            let (x, _) = open_quant("!", th.concl()).ok_or("apply")?;
            th = spec(&x, &th)?;
            vars.push(x);
            continue;
        }
        if dest_unary("~", th.concl()).is_some() {
            th = not_elim(&th)?;
        }
        let (a, _) = dest_binary("==>", th.concl()).ok_or("apply")?;
        let want = Thm::assume(&a)?;
        th = mp(&th, &want)?;
        wants.push(want);
    }
    let made = (vars, pel_hol::trace::seal(&th)?, wants);
    OPEN.with(|o| o.borrow_mut().insert(key, made.clone()));
    Ok(made)
}

fn reach_parts(t: &Term) -> Option<Vec<Term>> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "reaches") && args.len() == 5 {
        return Some(args);
    }
    if (is_const(&head, "spent") || is_const(&head, "spentx")) && args.len() == 7 {
        return Some(args[2..].iter().cloned().chain(args[..2].iter().cloned()).collect());
    }
    match t.kind() {
        Kind::App(a, b) => reach_parts(a).or_else(|| reach_parts(b)),
        Kind::Abs(_, b) => reach_parts(b),
        _ => None,
    }
}

fn exact_run(t: &Term) -> bool {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "spentx") && args.len() == 7 {
        return true;
    }
    match t.kind() {
        Kind::App(a, b) => exact_run(a) || exact_run(b),
        Kind::Abs(_, b) => exact_run(b),
        _ => false,
    }
}

fn mach_pc(t: &Term) -> Option<Term> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "Mach") && args.len() == 7 {
        return Some(args[3].clone());
    }
    match t.kind() {
        Kind::App(a, b) => mach_pc(a).or_else(|| mach_pc(b)),
        Kind::Abs(_, b) => mach_pc(b),
        _ => None,
    }
}

fn scratch(t: &Term) -> bool {
    let mut vars = vec![];
    t.free_vars(&mut vars);
    let call_var = |v: &Term| {
        let n = show(v);
        let digits = |r: &str| !r.is_empty() && r.chars().all(|c| c.is_ascii_digit());
        n.strip_prefix("gz").is_some_and(digits) || n.strip_prefix('g').is_some_and(digits)
    };
    if vars.iter().any(call_var) {
        return true;
    }
    false
}

fn generated(name: &str) -> bool {
    let digits = |r: &str| !r.is_empty() && r.chars().all(|c| c.is_ascii_digit());
    let mut parts = name.splitn(2, '_');
    let head = parts.next().unwrap_or("");
    let tail = parts.next();
    let numbered = |p: char| head.strip_prefix(p).is_some_and(digits) && tail.is_some_and(digits);
    numbered('k') || numbered('c') || (head.strip_prefix('t').is_some_and(digits) && tail.is_none())
}

fn any_bound(t: &Term) -> bool {
    match t.kind() {
        Kind::Bound(_) => true,
        Kind::App(a, b) => any_bound(a) || any_bound(b),
        Kind::Abs(_, b) => any_bound(b),
        _ => false,
    }
}

fn collect_diffs(t: &Term, out: &mut Vec<Term>) {
    match t.kind() {
        Kind::Abs(_, body) => collect_diffs(body, out),
        Kind::App(f, b) => {
            if let Kind::App(op, a) = f.kind() {
                if matches!(op.kind(), Kind::App(..)) {
                    let mut rest = vec![];
                    let mut head = op;
                    while let Kind::App(g, x) = head.kind() {
                        rest.push(x);
                        head = g;
                    }
                    for x in rest.into_iter().rev() {
                        collect_diffs(x, out);
                    }
                }
                collect_diffs(a, out);
                collect_diffs(b, out);
                if is_const(op, "DIFF") && !any_bound(a) && !any_bound(b) && !out.contains(t) {
                    out.push(t.clone());
                }
            } else {
                collect_diffs(b, out);
            }
        }
        _ => {}
    }
}

fn mentions_code(t: &Term) -> bool {
    match t.dest_eq() {
        Some((l, _)) => matches!(l.kind(), Kind::App(f, _) if matches!(f.kind(), Kind::Var(_)) && show(f) == "f"),
        None => false,
    }
}

fn part_of(x: &Term, t: &Term) -> bool {
    x == t
        || match t.kind() {
            Kind::App(f, a) => part_of(x, f) || part_of(x, a),
            Kind::Abs(_, b) => part_of(x, b),
            _ => false,
        }
}

fn within(l: &Term, r: &Term) -> bool {
    l == r
        || match r.kind() {
            Kind::App(f, x) => within(l, f) || within(l, x),
            Kind::Abs(_, b) => within(l, b),
            _ => false,
        }
}

fn has_const(t: &Term, name: &str) -> bool {
    match t.kind() {
        Kind::Const(_) => is_const(t, name),
        Kind::App(a, b) => has_const(a, name) || has_const(b, name),
        Kind::Abs(_, b) => has_const(b, name),
        _ => false,
    }
}

fn wadd_fact(pc: &Term) -> Res<Option<(Term, String)>> {
    let (head, args) = crate::syntax::strip_app(pc);
    if !is_const(&head, "WADD") || args.len() != 2 {
        return Ok(None);
    }
    let (a, b) = (&args[0], &args[1]);
    let Some(off) = crate::arith::dest_numeral(b) else { return Ok(None) };
    let (base, n) = match crate::syntax::strip_app(a) {
        (h, v) if is_const(&h, "+") && v.len() == 2 => match crate::arith::dest_numeral(&v[1]) {
            Some(n) => (Some(v[0].clone()), n),
            None => (Some(a.clone()), 0),
        },
        _ => match crate::arith::dest_numeral(a) {
            Some(n) => (None, n),
            None => (Some(a.clone()), 0),
        },
    };
    let word: u128 = 1 << 64;
    let (m, back) = match off < word / 2 {
        true => (n + off, false),
        false if n >= word - off => (n - (word - off), true),
        false => return Ok(None),
    };
    let c = match (&base, m) {
        (Some(x), 0) => x.clone(),
        (Some(x), m) => {
            let ty = x.ty().clone();
            let plus = Term::constant("+", Type::fun(ty.clone(), Type::fun(ty.clone(), ty)))?;
            Term::app(&Term::app(&plus, x)?, &crate::arith::mk_numeral(m)?)?
        }
        (None, m) => crate::arith::mk_numeral(m)?,
    };
    let eq = binary("=", pc, &c)?;
    let script = match back {
        false => "apply wadd_small >> ARITH".to_string(),
        true => format!(
            "unfold [WADD_def]; apply arith_mod \"{} + {}\" \"WORD\" \"1\" \"{}\" {{ simp [WORD_def]; arith }} {{ arith }}",
            show(a),
            show(b),
            show(&c)
        ),
    };
    Ok(Some((eq, script)))
}

fn inner_cond(t: &Term) -> Option<Term> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "COND") && args.len() == 3 {
        return inner_cond(&args[0]).or_else(|| Some(args[0].clone()));
    }
    match t.kind() {
        Kind::App(a, b) => inner_cond(a).or_else(|| inner_cond(b)),
        _ => None,
    }
}

pub(crate) fn mach_state(t: &Term) -> Option<Term> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "reaches") && args.len() == 5 {
        return Some(args[3].clone());
    }
    if (is_const(&head, "spent") || is_const(&head, "spentx")) && args.len() == 7 {
        return Some(args[5].clone());
    }
    match t.kind() {
        Kind::App(a, b) => mach_state(a).or_else(|| mach_state(b)),
        Kind::Abs(_, b) => mach_state(b),
        _ => None,
    }
}

fn num_op(op: &str, a: &Term, b: &Term) -> Res<Term> {
    let ty = a.ty().clone();
    let c = Term::constant(op, Type::fun(ty.clone(), Type::fun(ty.clone(), ty)))?;
    Term::app(&Term::app(&c, a)?, b)
}

fn word_ops(t: &Term) -> Res<Vec<(Term, Term, String, Option<Term>)>> {
    let mut out = vec![];
    let mut seen = vec![];
    collect_word_ops(t, &mut seen);
    for t in seen {
        let (head, args) = crate::syntax::strip_app(&t);
        let (a, b) = (&args[0], &args[1]);
        if is_const(&head, "WSUB") {
            let d = num_op("DIFF", a, b)?;
            let eq = binary("=", &t, &d)?;
            let extra = binary("=", a, &num_op("+", b, &d)?)?;
            out.push((t.clone(), eq, "apply wsub_diff >> ARITH".to_string(), Some(extra)));
        } else if is_const(&head, "WDIV") {
            let eq = binary("=", &t, &num_op("DIV", a, b)?)?;
            out.push((t.clone(), eq, "apply wdiv_pos >> ARITH".to_string(), None));
        } else if is_const(&head, "WMUL") {
            let value = match (crate::arith::dest_numeral(a), crate::arith::dest_numeral(b)) {
                (Some(x), Some(y)) if x.checked_mul(y).is_some_and(|v| v < 1 << 64) => crate::arith::mk_numeral(x * y)?,
                _ => num_op("*", a, b)?,
            };
            let eq = binary("=", &t, &value)?;
            let script = match crate::nonlinear::products(&[&value]).is_empty() {
                true => "apply wmul_small { simp | arith } { { unfold [WORD_def]; arith } | ARITH }",
                false => "apply wmul_small { simp | arith } { { unfold [WORD_def]; arith } | close | { unfold [WORD_def]; close } | ARITH }",
            };
            out.push((t.clone(), eq, script.to_string(), None));
        } else if let Some((eq, script)) = wadd_fact(&t)? {
            out.push((t.clone(), eq, script, None));
        } else {
            let sum = num_op("+", a, b)?;
            let eq = binary("=", &t, &sum)?;
            let bound = binary("<", &sum, &crate::syntax::term("WORD")?).ok();
            out.push((t.clone(), eq, "apply wadd_plus >> { assumption | ARITH }".to_string(), bound));
        }
    }
    Ok(out)
}

fn collect_word_ops(t: &Term, out: &mut Vec<Term>) -> bool {
    let (head, args) = crate::syntax::strip_app(t);
    let mut inner = false;
    for a in &args {
        inner |= collect_word_ops(a, out);
    }
    if let Kind::Abs(_, b) = t.kind() {
        return collect_word_ops(b, out);
    }
    let word = ["WSUB", "WADD", "WMUL", "WDIV"].iter().any(|n| is_const(&head, n)) && args.len() == 2;
    if word && !inner && !out.contains(t) {
        out.push(t.clone());
    }
    inner || word
}

fn find_update(t: &Term, x: &Term) -> Option<Term> {
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "UPDATE") && args.len() == 4 && args[3].has_free(x) {
        return Some(t.clone());
    }
    match t.kind() {
        Kind::App(a, b) => find_update(a, x).or_else(|| find_update(b, x)),
        _ => None,
    }
}

fn replace_sub(t: &Term, from: &Term, to: &Term) -> Res<Term> {
    if t == from {
        return Ok(to.clone());
    }
    match t.kind() {
        Kind::App(a, b) => Term::app(&replace_sub(a, from, to)?, &replace_sub(b, from, to)?),
        Kind::Abs(name, _) => {
            let ty = t.ty().dest_fun().ok_or("replace: bad abstraction")?.0.clone();
            let v = Term::var(&format!("{name}%sub"), ty)?;
            let body = t.open(&v)?;
            Term::abs(&v, &replace_sub(&body, from, to)?)
        }
        _ => Ok(t.clone()),
    }
}

fn nonzero(g: &Goal) -> Res<Vec<Thm>> {
    let mut out = vec![];
    for (_, t) in &g.asms {
        let x = match dest_unary("~", t).and_then(|n| n.dest_eq().map(|(a, b)| (a.clone(), b.clone()))) {
            Some((x, b)) if crate::arith::dest_numeral(&b) == Some(0) && matches!(x.kind(), Kind::Var(_)) => x,
            _ => continue,
        };
        if Term::eq(&x, &term("0")?).is_ok() {
            out.push(Thm::assume(t)?);
        }
    }
    Ok(out)
}

#[test]
fn differences_keep_left_to_right_order_and_skip_bound_operands() -> Res<()> {
    let boolean = Type::bool();
    let x = Term::var("x", boolean.clone())?;
    let y = Term::var("y", boolean.clone())?;
    pel_hol::thm::define("DIFF", &Term::abs(&x, &Term::abs(&y, &x)?)?)?;
    let a = binary("DIFF", &x, &y)?;
    let b = binary("DIFF", &y, &x)?;
    let c = binary("DIFF", &a, &b)?;
    let mut expr = Term::var("many", Type::fun(boolean.clone(), Type::fun(boolean.clone(), Type::fun(boolean.clone(), boolean))))?;
    for arg in [&b, &c, &a] {
        expr = Term::app(&expr, arg)?;
    }
    let mut out = vec![];
    collect_diffs(&Term::abs(&x, &expr)?, &mut out);
    assert!(out.is_empty());
    collect_diffs(&expr, &mut out);
    collect_diffs(&c, &mut out);
    assert_eq!(out, [b, a, c]);
    Ok(())
}

#[test]
fn explicit_simplification_survives_unrelated_cyclic_hypotheses() -> Res<()> {
    let ctx = Context::new()?;
    let fact = term("(z:'a) = x")?;
    let mut g = Goal { asms: Default::default(), concl: term("(f:'a -> 'a) z = f x")? };
    g.asms.push(("alias".to_string(), fact.clone()));
    g.asms.push(("one".to_string(), term("(x:'a) = (f:'a -> 'a) y")?));
    g.asms.push(("two".to_string(), term("(y:'a) = (f:'a -> 'a) x")?));
    let e = ctx.simplifier(&g, &["alias".into()], true, true)?.conv(&g.concl).err().ok_or("expected cycle")?;
    assert!(Simp::cycle(&e));
    let th = ctx.script(&g, &g.concl, "simp [alias]")?;
    assert_eq!(th.concl(), &g.concl);
    assert_eq!(th.hyps().len(), 1);
    assert!(th.hyps().contains(&fact));
    assert!(ctx.script(&g, &term("(f:'a -> 'a) z = f y")?, "simp [alias]").is_err());
    assert!(ctx.script(&g, &g.concl, "simp [alias, one, two]").is_err());
    assert!(ctx.script(&g, &g.concl, "simp [missing]").is_err());
    Ok(())
}

#[test]
fn adding_a_simplification_rule_replaces_only_future_indexes() -> Res<()> {
    let mut ctx = Context::new()?;
    let base = ctx.base_rules()?;
    assert!(std::rc::Rc::ptr_eq(&base, &ctx.base_rules()?));
    let old = Simp::based(&[], &base)?;
    let input = term("F /\\ T")?;
    assert_eq!(rhs(&old.conv(&input)?)?, term("F")?);
    ctx.add_simp(Thm::assume(&term("(F /\\ T) = T")?)?);
    let next = ctx.base_rules()?;
    assert!(!std::rc::Rc::ptr_eq(&base, &next));
    let new = Simp::based(&[], &next)?;
    assert_eq!(rhs(&new.conv(&input)?)?, term("T")?);
    assert_eq!(rhs(&old.conv(&input)?)?, term("F")?);
    Ok(())
}

#[cfg(test)]
mod order_tests {
    use super::*;

    fn chain(text: &str) -> Vec<Cmd> {
        let parsed = parsed(text).unwrap();
        let mut at = parsed.commands[0].clone();
        let mut out = vec![];
        while let Cmd::Or(a, b, _) = at {
            out.push(*a);
            at = *b;
        }
        out.push(at);
        out
    }

    #[test]
    fn light_alternatives_come_first_and_the_winner_leads_its_group() {
        let alts = chain("assumption | auto | arith | { simp []; meson } | { diffs; arith }");
        let refs: Vec<&Cmd> = alts.iter().collect();
        assert_eq!(sequence(&refs, None, true), vec![0, 2, 4, 1, 3]);
        assert_eq!(sequence(&refs, Some(4), true), vec![4, 0, 2, 1, 3]);
        assert_eq!(sequence(&refs, Some(3), true), vec![0, 2, 4, 3, 1]);
        assert_eq!(sequence(&refs, None, false), vec![0, 1, 2, 3, 4]);
        assert_eq!(sequence(&refs, Some(3), false), vec![3, 0, 1, 2, 4]);
        let plain = chain("assumption | arith");
        let refs: Vec<&Cmd> = plain.iter().collect();
        assert_eq!(sequence(&refs, None, true), vec![0, 1]);
    }

    #[test]
    fn only_quantified_implications_from_an_ensures_go_light_first() {
        let p = Term::var("p", Type::bool()).unwrap();
        pel_hol::thm::define("pel_f_ensures", &Term::abs(&p, &term("T").unwrap()).unwrap()).unwrap();
        assert!(after_call(&term("!p. pel_f_ensures p ==> p").unwrap()));
        assert!(after_call(&term("!p q. pel_f_ensures p ==> q ==> p").unwrap()));
        assert!(!after_call(&term("pel_f_ensures p ==> p").unwrap()));
        assert!(!after_call(&term("!p. p ==> pel_f_ensures p").unwrap()));
        assert!(!after_call(&term("!p. p /\\ pel_f_ensures p").unwrap()));
    }

    #[test]
    fn goal_shapes_ignore_binders_and_deep_terms() {
        let a = term("!x. x + 1 = 1 ==> x < 2").unwrap();
        let b = term("!y. !z. y = 1 ==> y < 2").unwrap();
        let c = term("!x. x + 1 = 1 /\\ x < 2").unwrap();
        let d = term("!y. !z. y + z = 1 ==> y < 2").unwrap();
        assert_eq!(shape_key(&a), shape_key(&d));
        assert_ne!(shape_key(&a), shape_key(&b));
        assert_ne!(shape_key(&a), shape_key(&c));
    }

    #[test]
    fn errors_join_like_the_nested_alternatives() {
        let a = chain("arith")[0].clone();
        let g = Goal { asms: Default::default(), concl: term("T").unwrap() };
        assert_eq!(joined("last".into(), "first".into(), false, &a, &g), "last");
        assert_eq!(joined("the address is not known".into(), "first".into(), false, &a, &g), "first");
        assert!(joined("the address is not known".into(), "first".into(), true, &a, &g).starts_with("first\n"));
        assert!(stops("out of time") && !stops("its own budget ran out: out of time") && stops("x [given: y]"));
    }
}

#[cfg(test)]
mod given {
    use super::*;

    #[test]
    fn a_disjunctive_condition_has_one_positive_branch() -> Res<()> {
        let ctx = Context::new()?;
        let p = Term::var("p", Type::bool())?;
        let q = Term::var("q", Type::bool())?;
        let test = binary("\\/", &p, &q)?;
        let goal = em(&test)?.concl().clone();
        let g = Goal { asms: Default::default(), concl: goal.clone() };
        let th = ctx.script(&g, &goal, "by_cases \"p \\/ q\" { left; assumption } { right; assumption }")?;
        assert!(th.hyps().is_empty());
        assert_eq!(th.concl(), &goal);
        assert!(ctx.script(&g, &goal, "by_cases \"p \\/ q\" { left; left; assumption } { right; assumption }").is_err());
        Ok(())
    }

    #[test]
    fn only_completed_clauses_can_support_selected_goals() -> Res<()> {
        let ctx = Context::new()?;
        let p = Term::var("p", Type::bool())?;
        let fact = Term::eq(&p, &p)?;
        let g = Goal { asms: Default::default(), concl: binary("/\\", &fact, &fact)? };
        for (head, expected) in [("=", true), ("unrelated", false)] {
            let mut count = 0;
            let result = ctx.clause_goals(&g, &g.concl, &[], 0, Some((&[head.into()], &mut vec![])), &mut |sub| {
                count += 1;
                if count == 1 {
                    assert!(sub.asms.is_empty());
                    Thm::refl(&p)
                } else {
                    ctx.script(sub, &sub.concl, "assumption")
                }
            });
            assert_eq!(count, 2);
            assert_eq!(result.is_ok(), expected);
            if let Ok(th) = result {
                assert_eq!(th.concl(), &g.concl);
                assert!(th.hyps().is_empty());
            }
        }
        assert!(ctx.clause_goals(&g, &g.concl, &[], 0, Some((&["=".into()], &mut vec![])), &mut |sub| {
            ctx.script(sub, &sub.concl, "assumption")
        }).is_err());
        Ok(())
    }

    #[test]
    fn only_distinct_searches_need_a_second_attempt() {
        let args = [Arg::Id("300".into()), Arg::List(vec!["arith_diff".into()])];
        assert_eq!(first_path(&args), args);
        assert_eq!(first_path(&[Arg::Id("1200".into()), args[1].clone()]), args);
        assert_eq!(first_path(&[args[0].clone(), Arg::List(vec!["spec_f_def".into(), "arith_diff".into()])]), args);
        assert_eq!(first_path(&[]), [args[0].clone()]);
    }

    #[test]
    fn backchain_requires_a_proof_of_the_matching_premise() -> Res<()> {
        let ctx = Context::new()?;
        let p = Term::var("p", Type::bool())?;
        let q = Term::var("q", Type::bool())?;
        let r = Term::var("r", Type::bool())?;
        let given = binary("==>", &p, &r)?;
        let other = binary("==>", &q, &r)?;
        let mut g = Goal {
            asms: vec![("given".into(), given.clone()), ("other".into(), other)].into(),
            concl: r,
        };
        let prove = |goal: &Goal| ctx.script(goal, &goal.concl, "backchain; assumption");
        assert!(prove(&g).is_err());
        g.asms.push(("known".to_string(), p.clone()));
        let th = prove(&g)?;
        assert_eq!(th.concl(), &g.concl);
        assert_eq!(th.hyps().len(), 2);
        assert!(th.hyps().contains(&given) && th.hyps().contains(&p));
        assert!(prove(&g.to(&q)).is_err());
        Ok(())
    }

    #[test]
    fn applying_boolean_rules_checks_their_conditions() -> Res<()> {
        let ctx = Context::new()?;
        let a = Term::var("a", Type::bool())?;
        let p = Term::var("p", Type::bool())?;
        let q = Term::var("q", Type::bool())?;
        let claim = Term::eq(&a, truth()?.concl())?;
        let first = binary("==>", &q, &claim)?;
        let second = binary("==>", &p, &claim)?;
        let mut g = Goal {
            asms: vec![("first".into(), first), ("second".into(), second.clone())].into(),
            concl: a.clone(),
        };
        let prove = |goal: &Goal| ctx.script(goal, &goal.concl, "apply_true [first, second] >> { assumption }");
        assert!(prove(&g).is_err());
        g.asms.push(("known".to_string(), p.clone()));
        let th = prove(&g)?;
        assert_eq!(th.concl(), &a);
        assert_eq!(th.hyps().len(), 2);
        assert!(th.hyps().contains(&p) && th.hyps().contains(&second));
        assert!(prove(&g.to(&q)).is_err());
        Ok(())
    }

    #[test]
    fn boolean_rules_infer_a_shared_witness_and_check_both_sides() -> Res<()> {
        let ctx = Context::new()?;
        let x = Term::var("x", Type::bool())?;
        let a = Term::var("a", Type::bool())?;
        let b = Term::var("b", Type::bool())?;
        let c = Term::var("c", Type::bool())?;
        let left = Term::eq(&a, &x)?;
        let right = Term::eq(&x, &c)?;
        let goal = Term::eq(&a, &c)?;
        let claim = Term::eq(&goal, truth()?.concl())?;
        let join = quant("!", &x, &binary("==>", &binary("/\\", &left, &right)?, &claim)?)?;
        let first = Term::eq(&a, &b)?;
        let second = Term::eq(&b, &c)?;
        let mut g = Goal {
            asms: vec![("join".into(), join.clone()), ("first".into(), first.clone())].into(),
            concl: goal.clone(),
        };
        let prove = |g: &Goal| ctx.script(g, &g.concl, "apply_true [join] >> { assumption }");
        assert!(prove(&g).is_err());
        g.asms.push(("mismatch".to_string(), Term::eq(&c, &c)?));
        assert!(prove(&g).is_err());
        g.asms.push(("second".to_string(), second.clone()));
        let th = prove(&g)?;
        assert_eq!(*th.concl(), goal);
        assert_eq!(th.hyps().len(), 3);
        assert!([join, first, second].iter().all(|t| th.hyps().contains(t)));
        Ok(())
    }

    #[test]
    fn partial_inference_still_proves_each_premise() -> Res<()> {
        let ctx = Context::new()?;
        let x = Term::var("x", Type::bool())?;
        let y = Term::var("y", Type::bool())?;
        let a = Term::var("a", Type::bool())?;
        let b = Term::var("b", Type::bool())?;
        let first = Term::eq(&y, &x)?;
        let second = Term::eq(&y, &y)?;
        let body = disch(&first, &disch(&second, &Thm::refl(&x)?)?)?;
        let lemma = gen(&x, &gen(&y, &body)?)?;
        let known = Term::eq(&b, &a)?;
        let g = Goal { asms: vec![("given".into(), known.clone())].into(), concl: Term::eq(&a, &a)? };
        let mut goals = Vec::new();
        let th = ctx.apply(&g, &lemma, true, &mut |sub| {
            goals.push(sub.concl.clone());
            if sub.concl == known {
                Thm::assume(&known)
            } else if sub.concl == Term::eq(&b, &b)? {
                Thm::refl(&b)
            } else {
                Err("unexpected premise".into())
            }
        })?;
        assert_eq!(goals, [known.clone(), Term::eq(&b, &b)?]);
        assert_eq!(th.concl(), &g.concl);
        assert!(ctx.apply(&g, &lemma, true, &mut |sub| {
            if sub.concl == known { Thm::assume(&known) } else { Err("missing proof".into()) }
        }).is_err());
        let empty = Goal { asms: Default::default(), concl: g.concl.clone() };
        assert!(ctx.apply(&empty, &lemma, true, &mut |_| panic!()).is_err());
        Ok(())
    }
}
