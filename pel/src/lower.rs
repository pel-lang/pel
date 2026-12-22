pub const DECODE: &str = "apply load_word { compute [decode_def, reg_def, sext_def, word_def] | compute [decode_def, reg_def, sext_def, word_def, Low_def, Lsri_def, Lsli_def, Addw_def, Fmd_def, Fmx_def, Fad_def, Fml_def] | { apply dec_by { simp [word_def, encode_def, vencode_def, aencode_def] } { { apply trip_mov >> simp [sext_def] } | { apply trip_addi >> simp [sext_def] } | { apply trip_strx >> simp [sext_def] } | { apply trip_movz >> simp [sext_def] } | { apply trip_add >> simp [sext_def] } | { apply trip_sub >> simp [sext_def] } | { apply trip_udiv >> simp [sext_def] } | { apply trip_andx >> simp [sext_def] } | { apply trip_orr >> simp [sext_def] } | { apply trip_eor >> simp [sext_def] } | { apply trip_mul >> simp [sext_def] } | { apply trip_lsr8 >> simp [sext_def] } | { apply trip_cmp >> simp [sext_def] } | { apply trip_cseteq >> simp [sext_def] } | { apply trip_csetlo >> simp [sext_def] } | { apply trip_ldrb >> simp [sext_def] } | { apply trip_strb >> simp [sext_def] } | { apply trip_ldrq >> simp [sext_def] } | { apply trip_strq >> simp [sext_def] } | { apply trip_subi >> simp [sext_def] } | { apply trip_subsp >> simp [sext_def] } | { apply trip_addsp >> simp [sext_def] } | { apply trip_spadd >> simp [sext_def] } | { apply trip_blr >> simp [sext_def] } | { apply trip_ret >> simp [sext_def] } | { apply trip_vceq >> simp [sext_def] } | { apply trip_vmin >> simp [sext_def] } | { apply trip_vminv >> simp [sext_def] } | { apply trip_vmov >> simp [sext_def] } | { apply trip_vldr1 >> simp [sext_def] } | { apply trip_vldr4 >> simp [sext_def] } | { apply trip_vldr8 >> simp [sext_def] } | { apply trip_vldr16 >> simp [sext_def] } | { apply trip_ldrx >> simp [sext_def] } | { apply trip_adr >> simp [sext_def] } | { apply trip_cbz >> simp [sext_def] } | { apply trip_branch >> simp [sext_def] } | { apply trip_bne >> simp [sext_def] } | { apply trip_blo >> simp [sext_def] } | { apply trip_bhs >> simp [sext_def] } | { apply trip_ext >> simp [awf_def, sext_def] } } } }";

use crate::syntax::{Expr, ExprKind, FnDef, Item, SpecDef, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::HashMap;
use std::sync::Arc;

pub(crate) static COMPACT_UPDATES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

#[derive(Clone, Debug)]
pub(crate) enum Place {
    Slice(usize, String),
    Unique(usize, String),
    Param(usize),
    Copy(usize, String),
    Literal(i128),
    Local(usize),
    Cell(usize, usize),
    TruthCell(usize, usize),
    Value(String),
    Chain(String),
    Truth(usize),
    Logic,
}

pub(crate) type Scope = HashMap<String, Place>;

type Loop = (String, String, Option<(usize, usize)>);

struct LoopRecord {
    general: Loop,
    plan: Option<LoopPlan>,
}

struct BreakPlan {
    name: String,
    reg: usize,
    kept: Vec<String>,
    measure: String,
}

pub(crate) struct LoopPlan {
    pending: Option<BreakPlan>,
    flags: Vec<usize>,
    kept: Vec<String>,
    known: Vec<String>,
    frame: Vec<String>,
    exits: Vec<(usize, String)>,
}

pub(crate) fn flag(reg: usize) -> u16 {
    if reg < 16 { 1 << reg } else { 0 }
}

impl LoopPlan {
    pub(crate) fn mask(&self) -> u16 {
        self.flags.iter().fold(self.break_mask(), |m, &r| m | flag(r))
    }

    pub(crate) fn is_guard(&self, name: &str) -> bool {
        self.pending.as_ref().is_some_and(|p| p.name == name)
    }

    fn break_mask(&self) -> u16 {
        self.pending.as_ref().map_or(0, |p| flag(p.reg))
    }

    pub(crate) fn measure(&self, erased: u16) -> Option<&str> {
        self.pending.as_ref().filter(|p| erased & flag(p.reg) != 0).map(|p| p.measure.as_str())
    }

    fn active(&self, erased: u16) -> String {
        let mut parts: Vec<String> = self.flags.iter().filter(|&&r| erased & flag(r) == 0)
            .map(|r| format!("s {r} = 0")).collect();
        let terms = self.pending.as_ref().filter(|p| erased & flag(p.reg) != 0)
            .map_or(&self.kept, |p| &p.kept);
        parts.extend(terms.iter().cloned());
        join(&parts, "/\\", "T")
    }

    fn direct(&self, erased: u16) -> String {
        let mut parts = vec![self.active(erased)];
        parts.extend(self.known.iter().cloned());
        join(&parts, "/\\", "T")
    }

    pub(crate) fn formula(&self, erased: u16) -> String {
        let mut parts = self.frame.clone();
        parts.extend(self.known.iter().cloned());
        let mut cases = vec![self.active(erased)];
        for (reg, case) in &self.exits {
            if erased & flag(*reg) == 0 {
                cases.push(case.clone());
            }
        }
        parts.push(match cases.as_slice() {
            [one] => one.clone(),
            _ => format!("({})", cases.join(" \\/\n    ")),
        });
        parts.join(" /\\\n    ")
    }
}

thread_local! {
    static NAMES: std::cell::RefCell<Vec<(usize, String)>> = const { std::cell::RefCell::new(vec![]) };
    static LOOPS: std::cell::RefCell<Vec<LoopRecord>> = const { std::cell::RefCell::new(vec![]) };
    static STOPS: std::cell::RefCell<Vec<Option<usize>>> = const { std::cell::RefCell::new(vec![]) };
    static GHOSTS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(vec![]) };
}

pub fn take_ghosts() -> Vec<String> {
    GHOSTS.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

pub const FLOATS: [(&str, &str); 2] = [("f64_add", "fadd"), ("f64_mul", "fmul")];

pub fn take_stops() -> Vec<Option<usize>> {
    STOPS.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

thread_local! {
    static WIDE: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(vec![]) };
    static LINES: std::cell::RefCell<Vec<(char, u32)>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn is_wide(n: usize) -> bool {
    WIDE.with(|w| w.borrow().contains(&n))
}

pub(crate) fn set_wide(list: &[usize]) {
    WIDE.with(|w| *w.borrow_mut() = list.to_vec());
}

pub(crate) fn note(kind: char, line: u32) {
    LINES.with(|l| l.borrow_mut().push((kind, line)));
}

thread_local! {
    static ARRAY: std::cell::RefCell<Vec<(usize, usize, String, bool)>> = const { std::cell::RefCell::new(vec![]) };
}

thread_local! {
    static LOOSE: std::cell::RefCell<Option<(usize, Vec<usize>)>> = const { std::cell::RefCell::new(None) };
}

thread_local! {
    static HIGH: std::cell::Cell<(bool, bool)> = const { std::cell::Cell::new((false, false)) };
}

fn home(name: usize, high: bool) -> Option<usize> {
    match name {
        0..=9 => Some(name),
        10..=19 if high => Some(name + 9),
        _ => None,
    }
}

pub(crate) fn set_high(on: bool) {
    HIGH.with(|h| h.set((on, false)));
}

pub(crate) fn high() -> bool {
    HIGH.with(|h| h.get().0)
}

pub(crate) fn high_used() -> bool {
    HIGH.with(|h| h.get().1)
}

pub(crate) fn set_loose(v: Option<(usize, Vec<usize>)>) {
    LOOSE.with(|l| *l.borrow_mut() = v);
}

pub(crate) fn loose() -> Option<(usize, Vec<usize>)> {
    LOOSE.with(|l| l.borrow().clone())
}

pub(crate) fn bytes(n: usize, wide: bool) -> usize {
    (if wide { 8 * n } else { n }).div_ceil(16) * 16
}

pub(crate) fn array(base: usize, n: usize, name: &str, wide: bool) -> bool {
    if wide {
        WIDE.with(|w| w.borrow_mut().push(base));
    }
    ARRAY.with(|a| {
        let mut a = a.borrow_mut();
        a.push((base, n, name.to_string(), wide));
        area(&a) <= 3072
    })
}

pub(crate) fn area(arrays: &[(usize, usize, String, bool)]) -> usize {
    arrays.iter().map(|a| bytes(a.1, a.3)).sum()
}

pub(crate) fn take_array() -> Vec<(usize, usize, String, bool)> {
    ARRAY.with(|a| a.take())
}

pub(crate) fn peek_array() -> Vec<(usize, usize, String, bool)> {
    ARRAY.with(|a| a.borrow().clone())
}

thread_local! {
    static KEPT: std::cell::RefCell<Vec<(char, u32)>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn seen_lines() -> Vec<(char, u32)> {
    let now = LINES.with(|n| n.borrow().clone());
    match now.is_empty() {
        true => KEPT.with(|k| k.borrow().clone()),
        false => now,
    }
}

pub(crate) fn take_lines() -> Vec<(char, u32)> {
    let v = LINES.with(|n| std::mem::take(&mut *n.borrow_mut()));
    if !v.is_empty() {
        KEPT.with(|k| *k.borrow_mut() = v.clone());
    }
    v
}

thread_local! {
    static HEADS: std::cell::RefCell<Vec<(u32, Vec<(String, Place)>)>> = const { std::cell::RefCell::new(vec![]) };
}

thread_local! {
    static POINTS: std::cell::RefCell<Vec<(u32, Vec<(String, Place)>)>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn take_points() -> Vec<(u32, Vec<(String, Place)>)> {
    let v = POINTS.with(|h| std::mem::take(&mut *h.borrow_mut()));
    crate::label::points(&v);
    v
}

pub(crate) fn point(line: u32, scope: &Scope) {
    POINTS.with(|h| h.borrow_mut().push((line, scope.iter().map(|(k, v)| (k.clone(), v.clone())).collect())));
}

pub(crate) fn head(line: u32, scope: &Scope) {
    HEADS.with(|h| h.borrow_mut().push((line, scope.iter().map(|(k, v)| (k.clone(), v.clone())).collect())));
}

pub(crate) fn take_heads() -> Vec<(u32, Vec<(String, Place)>)> {
    let v = HEADS.with(|h| std::mem::take(&mut *h.borrow_mut()));
    crate::label::heads(&v);
    v
}

pub(crate) fn record_loop(own: String, measure: String, ret: Option<(usize, usize)>, ghost: String) {
    LOOPS.with(|l| l.borrow_mut().push(LoopRecord { general: (own, measure, ret), plan: None }));
    STOPS.with(|l| l.borrow_mut().push(None));
    GHOSTS.with(|l| l.borrow_mut().push(ghost));
}

fn uses_view(e: &Expr, declared: impl Fn(&str) -> bool) -> bool {
    !crate::value::walk(e, &mut |x| match &x.kind {
        ExprKind::Var(v) => !declared(v.split('.').next().unwrap_or(v)),
        _ => true,
    })
}

pub(crate) fn viewed(e: &Expr, scope: &Scope) -> bool {
    uses_view(e, |name| scope.contains_key(&format!("#view:{name}")))
}

pub(crate) fn views(scope: &Scope, target: &mut Scope) -> Res<()> {
    target.insert("stderr".into(), Place::Value("(s_sys 36)".into()));
    target.insert(crate::observation::ECOUNT.into(), Place::Value("(n_sys 36)".into()));
    let found: Vec<(String, String)> = scope
        .iter()
        .filter_map(|(k, v)| match (k.strip_prefix("#view:"), v) {
            (Some(n), Place::Chain(t)) => Some((n.to_string(), t.clone())),
            _ => None,
        })
        .collect();
    let mut placed: Vec<(String, String, Option<(String, String)>)> = vec![];
    for (name, t) in found {
        let Some((off, at)) = t.split_once(':') else { continue };
        if at == "#any" || at == "#all" {
            target.insert(name.clone(), Place::Value(format!("(anyseq {off} e_sys)")));
            target.insert(format!("{name}.count()"), Place::Value(format!("(anycount {off} e_sys)")));
            continue;
        }
        let kind = match at.parse::<i128>() {
            Ok(n) => ExprKind::Num(n),
            Err(_) => ExprKind::Var(at.to_string()),
        };
        let e = Expr { line: 0, kind };
        let (at, session) = match spec(&e, scope, false) {
            Ok(t) => (t, None),
            Err(_) => match target.get(at) {
                Some(Place::Logic) if target.contains_key(&format!("#ghost:{at}")) => (format!("v_{at}"), Some(format!("n_{at}"))),
                Some(Place::Logic) => (format!("v_{at}"), Some(format!("(DIFF (n_sys (16 * v_{at} + 5)) 1)"))),
                _ => continue,
            },
        };
        placed.push((name.clone(), format!("(16 * {at} + {off})"), session.clone().map(|i| (at.clone(), i))));
        match session {
            Some(i) => {
                target.insert(name.clone(), Place::Value(format!("(x_sys {at} {i} (16 * {at} + {off}))")));
                target.insert(format!("{name}.count()"), Place::Value(format!("(m_sys {at} {i} (16 * {at} + {off}))")));
            }
            None => {
                target.insert(name.clone(), Place::Value(format!("(s_sys (16 * {at} + {off}))")));
                target.insert(format!("{name}.count()"), Place::Value(format!("(n_sys (16 * {at} + {off}))")));
            }
        }
    }
    placed.push(("read".to_string(), "0".to_string(), None));
    placed.push(("write".to_string(), "1".to_string(), None));
    for (a, ka, sa) in &placed {
        for (b, kb, sb) in &placed {
            if sa != sb {
                continue;
            }
            let log = match sa {
                Some((at, i)) => format!("(cut e_sys {at} {i})"),
                None => "e_sys".to_string(),
            };
            target.insert(format!("{a}.before({b})"), Place::Value(format!("(kpre {ka} {kb} {log})")));
        }
    }
    Ok(())
}

pub(crate) fn ghost_split(invariants: &[Expr], scope: &Scope) -> Res<(Vec<String>, String)> {
    let (mut own, mut ghost) = (vec![], vec![]);
    for e in invariants {
        match !scope.contains_key("read") && (crate::observation::mentions(e) || viewed(e, scope)) {
            false => own.push(spec(e, scope, false)?),
            true => {
                let mut seen = scope.clone();
                seen.insert("read".into(), Place::Slice(1000, "(sq_at s_read)".into()));
                seen.insert(crate::observation::COUNT.into(), Place::Value("n_read".into()));
                seen.insert("write".into(), Place::Slice(1001, "(sq_at s_write)".into()));
                seen.insert(crate::observation::WCOUNT.into(), Place::Value("n_write".into()));
                views(scope, &mut seen)?;
                ghost.push(spec(e, &seen, false)?);
            }
        }
    }
    let ghost = join(&ghost, "/\\", "T");
    if ghost != "T" {
        own.push(crate::observation::seen_wrap(&ghost));
    }
    Ok((own, ghost))
}

pub(crate) fn take_plans() -> Vec<Option<LoopPlan>> {
    LOOPS.with(|n| std::mem::take(&mut *n.borrow_mut())).into_iter().map(|record| record.plan).collect()
}

pub fn take_loops() -> Vec<Loop> {
    take_leaf_loops(None)
}

pub(crate) fn take_leaf_loops(used: Option<u32>) -> Vec<Loop> {
    LOOPS.with(|n| std::mem::take(&mut *n.borrow_mut())).into_iter().map(|record| {
        if let (Some(mask), Some(plan)) = (used, record.plan) {
            let erased = plan.mask() & !(mask as u16);
            if erased != 0 {
                let ret = record.general.2.filter(|(reg, _)| erased & flag(*reg) == 0);
                let measure = plan.measure(erased).map(str::to_string).unwrap_or(record.general.1);
                return (plan.direct(erased), measure, ret);
            }
        }
        record.general
    }).collect()
}

pub(crate) fn named(reg: usize, name: &str) {
    NAMES.with(|n| n.borrow_mut().push((reg, crate::flat::shown(name))));
}

pub(crate) fn top_name() -> Option<usize> {
    NAMES.with(|n| n.borrow().iter().map(|p| p.0).max())
}

pub fn take_names() -> Vec<(usize, String)> {
    NAMES.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

pub(crate) fn height(t: &str) -> usize {
    let t = t.trim();
    let Some(inner) = t.strip_prefix('(').and_then(|x| x.strip_suffix(')')) else { return 1 };
    let mut parts: Vec<&str> = vec![];
    let (mut depth, mut from) = (0usize, 0usize);
    for (i, c) in inner.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ' ' | '\n' if depth == 0 => {
                if from < i {
                    parts.push(&inner[from..i]);
                }
                from = i + 1;
            }
            _ => {}
        }
    }
    if from < inner.len() {
        parts.push(&inner[from..]);
    }
    match (parts.first().copied().unwrap_or(""), parts.len()) {
        ("Lit" | "Var" | "Len", _) => 1,
        ("Read" | "Readq", 3) => height(parts[2]),
        ("Shr8", 2) => height(parts[1]),
        ("Rem", 3) => height(parts[1]).max(1 + height(parts[2])).max(3),
        ("Plus" | "Minus" | "Times" | "Quot" | "Band" | "Bor" | "Bxor", 3) => height(parts[1]).max(1 + height(parts[2])),
        _ => 9,
    }
}

pub(crate) fn no<T>(line: u32, what: &str) -> Res<T> {
    Err(format!("line {line}: {what} cannot be lowered yet"))
}

pub(crate) fn join(parts: &[String], op: &str, empty: &str) -> String {
    match parts {
        [] => empty.into(),
        _ => parts.join(&format!(" {op} ")),
    }
}

pub(crate) fn assertion(e: &Expr, scope: &Scope) -> Res<String> {
    let mut inner = scope.clone();
    for (key, place) in inner.iter_mut() {
        if key.starts_with("#view:") {
            continue;
        }
        if let Place::Value(text) | Place::Chain(text) = place {
            *place = Place::Value(format!("(aval {text} s l a)"));
        }
    }
    if !scope.contains_key("read") && (crate::observation::mentions(e) || viewed(e, scope)) {
        inner.insert("read".into(), Place::Slice(1000, "(sq_at s_read)".into()));
        inner.insert(crate::observation::COUNT.into(), Place::Value("n_read".into()));
        inner.insert("write".into(), Place::Slice(1001, "(sq_at s_write)".into()));
        inner.insert(crate::observation::WCOUNT.into(), Place::Value("n_write".into()));
        let wrapped = inner.clone();
        views(&wrapped, &mut inner)?;
        let seen = format!("({} {})", crate::observation::SEEN, spec(e, &inner, false)?);
        return Ok(format!("(Assert (\\s l a. ({seen} = {seen})))"));
    }
    Ok(format!("(Assert (\\s l a. {}))", spec(e, &inner, false)?))
}

fn binder(x: &str, scope: &Scope) -> (String, Place) {
    if !scope.contains_key(x) {
        return (format!("v_{x}"), Place::Logic);
    }
    let taken = |v: &str| {
        scope.iter().any(|(k, p)| {
            let text = match p {
                Place::Value(t) | Place::Chain(t) | Place::Slice(_, t) | Place::Unique(_, t) => t.clone(),
                _ => format!("v_{k}"),
            };
            text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'')).any(|w| w == v)
        })
    };
    let mut v = format!("v_{x}'");
    while taken(&v) {
        v.push('\'');
    }
    (v.clone(), Place::Value(v))
}

pub(crate) fn spec(e: &Expr, scope: &Scope, measure: bool) -> Res<String> {
    let go = |e: &Expr| spec(e, scope, measure);
    Ok(match &e.kind {
        ExprKind::Num(n) if *n >= 0 => n.to_string(),
        ExprKind::Bool(b) => if *b { "T" } else { "F" }.into(),
        ExprKind::Var(x) => match scope.get(x) {
            Some(Place::Local(n)) => format!("(s {n})"),
            Some(Place::Copy(_, source)) => format!("v_{source}"),
            Some(Place::Literal(n)) => n.to_string(),
            Some(Place::Cell(b, k)) => format!("((a {b}) {k})"),
            Some(Place::Truth(n)) => format!("(s {n} = 1)"),
            Some(Place::TruthCell(b, k)) => format!("((a {b}) {k} = 1)"),
            Some(Place::Param(_) | Place::Logic) => format!("v_{x}"),
            Some(Place::Value(text) | Place::Chain(text)) => text.clone(),
            Some(Place::Slice(..) | Place::Unique(..)) => {
                let view = slice(e, scope)?;
                whole(&sq_len(&view.name), &view.text)
            }
            _ => return no(e.line, x),
        },
        ExprKind::Old(_) => {
            let view = slice(e, scope)?;
            whole(&sq_len(&view.name), &view.text)
        }
        ExprKind::Len(x) => match slice(x, scope) {
            Ok(view) => sq_len(&view.name),
            Err(_) => format!("(sq_len {})", go(x)?),
        },
        ExprKind::Index(x, i) => match slice(x, scope) {
            Ok(view) => format!("({} {})", view.text, go(i)?),
            Err(_) => format!("(sq_at {} {})", go(x)?, go(i)?),
        },
        ExprKind::Not(x) => format!("(~{})", go(x)?),
        ExprKind::Cast(x, t) => match crate::syntax::cast_modulus(t) {
            Some(n) => format!("(MOD {} {n})", go(x)?),
            None => go(x)?,
        },
        ExprKind::If(c, x, y) => format!("(if {} then {} else {})", go(c)?, go(x)?, go(y)?),
        ExprKind::Bin("-", x, y) => format!("(DIFF {} {})", go(x)?, go(y)?),
        ExprKind::Bin(op, x, y) => {
            let (x, y) = (go(x)?, go(y)?);
            match *op {
                "+" | "*" | "<" | "<=" | "==>" => format!("({x} {op} {y})"),
                "/" => format!("(DIV {x} {y})"),
                "%" => format!("(MOD {x} {y})"),
                "&" => format!("(BAND {x} {y})"),
                "|" => format!("(BOR {x} {y})"),
                "^" => format!("(BXOR {x} {y})"),
                "<<" => format!("({x} * {})", shift(e.line, &y)?),
                ">>" => format!("(DIV {x} {})", shift(e.line, &y)?),
                ">" => format!("({y} < {x})"),
                ">=" => format!("({y} <= {x})"),
                "==" => format!("({x} = {y})"),
                "!=" => format!("(~({x} = {y}))"),
                "&&" => format!("({x} /\\ {y})"),
                "||" => format!("({x} \\/ {y})"),
                "<==>" => format!("({x} <=> {y})"),
                _ => return no(e.line, &format!("{op} in a specification")),
            }
        }
        ExprKind::Call(f, args) if f == "#lam" => {
            let Some((body, names)) = args.split_last() else { return no(e.line, "a lambda without a body") };
            let mut inner = scope.clone();
            let mut vs = vec![];
            for n in names {
                let ExprKind::Var(x) = &n.kind else { return no(e.line, "a lambda") };
                inner.insert(x.clone(), Place::Logic);
                vs.push(format!("v_{x}"));
            }
            format!("(\\{}. {})", vs.join(" "), spec(body, &inner, measure)?)
        }
        ExprKind::Quant(all, x, lo, _, body) if matches!(&lo.kind, ExprKind::Call(f, _) if f.starts_with("#ty:")) => {
            let ExprKind::Call(f, _) = &lo.kind else { return no(e.line, "this quantifier") };
            let (v, place) = binder(x, scope);
            let mut inner = scope.clone();
            inner.insert(x.clone(), place);
            let q = match (*all, &e.kind) {
                (true, _) => "!",
                (false, ExprKind::Quant(_, _, _, hi, _)) if matches!(hi.kind, ExprKind::Num(1)) => "@",
                _ => "?",
            };
            format!("({q}({v}:{}). {})", crate::spectype::hol(&f[4..]), spec(body, &inner, measure)?)
        }
        ExprKind::Call(f, args) if f.starts_with('#') => {
            let list: Res<Vec<String>> = args.iter().map(go).collect();
            let list = list?;
            match (f.as_str(), list.as_slice()) {
                ("#app", [g, rest @ ..]) => format!("({g} {})", rest.join(" ")),
                ("#set_empty" | "#map_empty", []) => f[1..].to_string(),
                ("#gs_nil", []) => "GNil".into(),
                ("#set_eq", [a, b]) => format!("(!pel_q. set_in pel_q {a} <=> set_in pel_q {b})"),
                ("#map_eq", [a, b]) => format!("(!pel_q. map_get {a} pel_q = map_get {b} pel_q)"),
                ("#gs_eq", [a, b]) => format!("(gs_len {a} = gs_len {b} /\\ (!pel_q. pel_q < gs_len {a} ==> gs_at {a} pel_q = gs_at {b} pel_q))"),
                (
                    "#set_in" | "#set_of" | "#set_insert" | "#set_remove" | "#set_union" | "#set_inter" | "#set_diff" | "#set_subset" | "#map_get" | "#map_set" | "#map_remove" | "#map_dom" | "#gs_len" | "#gs_at"
                    | "#gs_push" | "#gs_cat" | "#gs_sub" | "#sq_gseq",
                    _,
                ) => format!("({} {})", &f[1..], list.join(" ")),
                ("#nil", []) => "SNil".into(),
                ("#push", [s, x]) => format!("(sq_push {s} {x})"),
                ("#cat", [a, b]) => format!("(sq_cat {a} {b})"),
                ("#sub", [s, a, b]) => format!("(sq_sub {s} {a} {b})"),
                ("#put", [s, i, x]) if COMPACT_UPDATES.load(std::sync::atomic::Ordering::Relaxed) => format!("(sq_put {s} {i} {x})"),
                ("#put", [s, i, x]) => format!("(sq_of (sq_len {s}) (\\pel_j. if pel_j = {i} then {x} else sq_at {s} pel_j))"),
                _ => return no(e.line, "this slice expression"),
            }
        }
        ExprKind::Call(f, args) if f == "was_open" && args.len() == 1 => format!("(zheld p_sys {})", go(&args[0])?),
        ExprKind::Call(f, args) if args.len() == 2 && FLOATS.iter().any(|n| n.0 == f) => {
            format!("({} {} {})", FLOATS.iter().find(|n| n.0 == f).map(|n| n.1).unwrap_or_default(), go(&args[0])?, go(&args[1])?)
        }
        ExprKind::Call(f, args) => {
            if let Some(text) = opened(f, args, scope, measure)? {
                return Ok(text);
            }
            let mut out = format!("(spec_{f}");
            let mut rest = args.clone();
            if let Some(Place::Slice(at, g)) = scope.get(&format!("#{f}")) {
                if *at >= rest.len() || go(&rest[*at])? != "v_#" {
                    return no(e.line, "a recursive call that does not count down by one");
                }
                rest.remove(*at);
                out = format!("({g} v_#");
            }
            for a in &rest {
                match slice(a, scope) {
                    Ok(view) => out += &format!(" {}", whole(&sq_len(&view.name), &view.text)),
                    Err(_) => out += &format!(" {}", go(a)?),
                }
            }
            out + ")"
        }
        ExprKind::Make(t, v, args) if crate::spectype::find(t).is_some() => {
            let list: Res<Vec<String>> = args.iter().map(go).collect();
            crate::spectype::make(t, v, &list?)
        }
        ExprKind::Match(..) => crate::spectype::matching(e, scope, measure)?,
        ExprKind::Quant(all, x, lo, hi, body) => {
            let (v, place) = binder(x, scope);
            let (lo, hi) = (go(lo)?, go(hi)?);
            let mut inner = scope.clone();
            inner.insert(x.clone(), place);
            let body = spec(body, &inner, measure)?;
            let (q, op) = if *all { ("!", "==>") } else { ("?", "/\\") };
            format!("({q}{v}. ({lo} <= {v} /\\ {v} < {hi}) {op} {body})")
        }
        _ => return no(e.line, "this specification expression"),
    })
}

thread_local! {
    static OPEN: std::cell::RefCell<Vec<SpecDef>> = const { std::cell::RefCell::new(vec![]) };
    static VOCAB: std::cell::RefCell<Vec<SpecDef>> = const { std::cell::RefCell::new(vec![]) };
    static FRAMED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn set_framed(sets: &[&[Item]]) {
    clear_specs();
    FRAMED.with(|f| *f.borrow_mut() = frame_names(sets));
}

pub(crate) fn framed_names() -> Vec<String> {
    let mut names = FRAMED.with(|f| f.borrow().clone());
    names.sort();
    names.dedup();
    names
}

pub(crate) fn extend_framed(names: &[String]) {
    FRAMED.with(|f| f.borrow_mut().extend_from_slice(names));
}

pub(crate) fn frame_names(sets: &[&[Item]]) -> Vec<String> {
    let mut names: Vec<String> = vec![];
    fn each(body: &[Stmt], see: &mut dyn FnMut(&Expr)) {
        for s in body {
            match &s.kind {
                StmtKind::Assert(e) => see(e),
                StmtKind::If(_, a, b) => {
                    each(a, see);
                    each(b, see);
                }
                StmtKind::While(_, invs, _, b) => {
                    invs.iter().for_each(&mut *see);
                    each(b, see);
                }
                _ => {}
            }
        }
    }
    for item in sets.iter().flat_map(|s| s.iter()) {
        let Item::Fn(f) = item else { continue };
        let written: Vec<&str> = f.params.iter().filter(|p| matches!(&p.1, Type::Slice(true, t, _) if t == "u8")).map(|p| p.0.as_str()).collect();
        let found = std::cell::RefCell::new(vec![]);
        let mut see = |e: &Expr| {
            rebuild(e, &|x| {
                if let ExprKind::Call(g, args) = &x.kind {
                    if args.iter().any(|a| matches!(&a.kind, ExprKind::Var(v) if written.contains(&v.as_str()))) {
                        found.borrow_mut().push(g.clone());
                    }
                }
                None
            });
        };
        each(f.body.as_deref().unwrap_or(&[]), &mut see);
        for g in found.into_inner() {
            if !names.contains(&g) {
                names.push(g);
            }
        }
    }
    names
}

fn framable(d: &SpecDef) -> Option<usize> {
    if !FRAMED.with(|f| f.borrow().contains(&d.name)) {
        return None;
    }
    let Some(Expr { kind: ExprKind::Var(n), .. }) = &d.measure else { return None };
    let ExprKind::If(_, base, step) = &d.body.kind else { return None };
    let slices: Vec<usize> = (0..d.params.len()).filter(|i| matches!(d.params[*i].1, Type::Slice(..))).collect();
    let [at] = slices.as_slice() else { return None };
    let s = &d.params[*at].0;
    let down = |e: &Expr| matches!(&e.kind, ExprKind::Bin("-", x, y) if matches!(&x.kind, ExprKind::Var(v) if v == n) && matches!(y.kind, ExprKind::Num(1)));
    let fine = std::cell::Cell::new(true);
    let seen = |e: &Expr| -> Option<Expr> {
        match &e.kind {
            ExprKind::Index(x, i) if matches!(&x.kind, ExprKind::Var(v) if v == s) => {
                fine.set(fine.get() && down(i));
                Some(e.clone())
            }
            ExprKind::Call(g, args) if *g == d.name => {
                let same = args.len() == d.params.len()
                    && args.iter().zip(&d.params).all(|(a, (p, _))| if p == n { down(a) } else { matches!(&a.kind, ExprKind::Var(v) if v == p) });
                fine.set(fine.get() && same);
                Some(e.clone())
            }
            ExprKind::Var(v) | ExprKind::Old(v) if v == s => {
                fine.set(false);
                None
            }
            ExprKind::Quant(..) => {
                fine.set(false);
                None
            }
            _ => None,
        }
    };
    rebuild(step, &seen);
    rebuild(base, &|e| {
        if matches!(&e.kind, ExprKind::Var(v) if v == s) {
            fine.set(false);
        }
        None
    });
    fine.get().then_some(*at)
}

pub(crate) fn frames(sets: &[&[Item]]) -> Vec<String> {
    let mut out = vec![];
    for item in sets.iter().flat_map(|s| s.iter()) {
        if let Item::Spec(d) = item {
            let name = format!("spec_{}_upd", d.name);
            if framable(d).is_some() && !out.contains(&name) {
                out.push(name);
            }
        }
    }
    out
}

pub(crate) struct Opened;

impl Drop for Opened {
    fn drop(&mut self) {
        OPEN.with(|o| o.borrow_mut().clear());
    }
}

fn open_list(items: &[Item]) -> Vec<SpecDef> {
    let list = items.iter().filter_map(|i| match i {
        Item::Spec(d) if d.measure.is_none() && !d.opaque => Some(d.clone()),
        _ => None,
    });
    list.collect()
}

pub(crate) fn set_vocab(items: &[Item]) {
    VOCAB.with(|o| *o.borrow_mut() = open_list(items));
}

pub(crate) fn set_open(items: &[Item]) -> Opened {
    let mut list = open_list(items);
    VOCAB.with(|v| {
        for d in v.borrow().iter() {
            if !list.iter().any(|o| o.name == d.name) {
                list.push(d.clone());
            }
        }
    });
    OPEN.with(|o| *o.borrow_mut() = list);
    Opened
}

fn bound(e: &Expr) -> Vec<String> {
    let out = std::cell::RefCell::new(vec![]);
    rebuild(e, &|x| {
        if let ExprKind::Quant(_, n, ..) = &x.kind {
            out.borrow_mut().push(format!("v_{n}"));
        }
        None
    });
    out.into_inner()
}

fn opened(f: &str, args: &[Expr], scope: &Scope, measure: bool) -> Res<Option<String>> {
    let Some(d) = OPEN.with(|o| o.borrow().iter().find(|d| d.name == f).cloned()) else { return Ok(None) };
    if d.params.len() != args.len() {
        return Ok(None);
    }
    let views: Vec<Option<View>> = args.iter().map(|a| slice(a, scope).ok()).collect();
    let written = |a: &Expr| matches!(&a.kind, ExprKind::Var(x) if matches!(scope.get(x), Some(Place::Unique(..))));
    if !args.iter().any(written) {
        return Ok(None);
    }
    let taken = bound(&d.body);
    let mut inner = Scope::new();
    let mut lens = vec![];
    for (((x, ty), a), view) in d.params.iter().zip(args).zip(&views) {
        match (ty, view) {
            (Type::Slice(..), Some(v)) => {
                inner.insert(x.clone(), Place::Slice(v.slot, v.text.clone()));
                lens.push((sq_len(x), format!("@L{}@", lens.len()), sq_len(&v.name)));
            }
            (Type::Slice(..), None) => return Ok(None),
            _ => {
                let text = spec(a, scope, measure)?;
                if taken.iter().any(|q| crate::direct::ident_replace(&text, q, "") != text) {
                    return Ok(None);
                }
                inner.insert(x.clone(), Place::Value(text));
            }
        }
    }
    let Ok(mut text) = spec(&d.body, &inner, measure) else { return Ok(None) };
    for (from, mark, _) in &lens {
        text = text.replace(from, mark);
    }
    for (_, mark, to) in &lens {
        text = text.replace(mark, to);
    }
    Ok(Some(text))
}

pub(crate) fn sq_len(x: &str) -> String {
    format!("(sq_len s_{x})")
}

pub(crate) fn sq_at(x: &str) -> String {
    format!("(sq_at s_{x})")
}

pub(crate) fn whole(len: &str, text: &str) -> String {
    match text.strip_prefix("(sq_at ").and_then(|t| t.strip_suffix(')')) {
        Some(s) if s.chars().all(|c| c.is_alphanumeric() || c == '_') => s.to_string(),
        _ => format!("(sq_of {len} {text})"),
    }
}

pub(crate) fn rebind(text: &str, x: &str, len: &str, value: &str) -> String {
    let t = text.replace(&sq_len(x), len);
    if value == sq_at(x) {
        return t;
    }
    let t = t.replace(&sq_at(x), value);
    crate::direct::ident_replace(&t, &format!("s_{x}"), &whole(len, value))
}

pub(crate) struct View {
    pub(crate) name: String,
    pub(crate) slot: usize,
    pub(crate) text: String,
}

pub(crate) fn slice(e: &Expr, scope: &Scope) -> Res<View> {
    let (x, old) = match &e.kind {
        ExprKind::Var(x) => (x, false),
        ExprKind::Old(x) => (x, true),
        _ => return no(e.line, "this slice"),
    };
    match scope.get(x) {
        Some(Place::Slice(n, text) | Place::Unique(n, text)) => {
            let text = if old { sq_at(x) } else { text.clone() };
            Ok(View { name: x.clone(), slot: *n, text })
        }
        _ => no(e.line, "this slice"),
    }
}

fn current(e: &Expr, scope: &Scope) -> Res<usize> {
    match &e.kind {
        ExprKind::Var(_) => Ok(slice(e, scope)?.slot),
        _ => no(e.line, "old in code"),
    }
}

fn shift(line: u32, y: &str) -> Res<String> {
    match y.parse::<u32>() {
        Ok(k) if k < 64 => Ok((1u128 << k).to_string()),
        _ => no(line, "a shift by an amount that is not a literal below 64"),
    }
}

fn literal(n: i128) -> String {
    match n {
        0..65536 => format!("(Lit {n})"),
        _ if n % 4096 == 0 => format!("(Times {} (Lit 4096))", literal(n / 4096)),
        _ => format!("(Plus {} (Lit {}))", literal(n - n % 4096), n % 4096),
    }
}

fn power_of_256(mut k: i128) -> bool {
    while k % 256 == 0 {
        k /= 256;
    }
    k == 1
}

pub(crate) fn byte(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Cast(x, ty) if crate::syntax::cast_modulus(ty).is_some() => byte(x),
        ExprKind::Bin("%", x, y) if matches!(y.kind, ExprKind::Num(256)) => byte(x),
        _ => e,
    }
}

pub(crate) fn number(e: &Expr, scope: &Scope) -> Res<String> {
    Ok(match &e.kind {
        ExprKind::Num(n) if *n >= 0 => literal(*n),
        ExprKind::Var(x) => match scope.get(x) {
            Some(Place::Param(n) | Place::Local(n) | Place::Copy(n, _)) => format!("(Var {n})"),
            Some(Place::Literal(n)) => literal(*n),
            Some(Place::Cell(b, k)) => format!("(Readq {b} (Lit {k}))"),
            Some(Place::Value(text) | Place::Chain(text)) => text.clone(),
            _ => return no(e.line, x),
        },
        ExprKind::Len(x) => format!("(Len {})", current(x, scope)?),
        ExprKind::Index(x, i) => {
            let n = current(x, scope)?;
            let read = if WIDE.with(|w| w.borrow().contains(&n)) { "Readq" } else { "Read" };
            format!("({read} {n} {})", number(i, scope)?)
        }
        ExprKind::Call(f, args) if args.len() == 2 && (f == "f64_add" || f == "f64_mul") => {
            format!("({} {} {})", if f == "f64_add" { "Fplus" } else { "Ftimes" }, number(&args[0], scope)?, number(&args[1], scope)?)
        }
        ExprKind::Bin("+", x, y) => format!("(Plus {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("*", x, y) => format!("(Times {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("-", x, y) => format!("(Minus {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("/", x, y) => match y.kind {
            ExprKind::Num(k) if k > 0 && power_of_256(k) => {
                let (mut out, mut k) = (number(x, scope)?, k);
                while k % 256 == 0 {
                    out = format!("(Shr8 {out})");
                    k /= 256;
                }
                out
            }
            _ => format!("(Quot {} {})", number(x, scope)?, number(y, scope)?),
        },
        ExprKind::Bin("%", x, y) => format!("(Rem {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("&", x, y) => format!("(Band {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("|", x, y) => format!("(Bor {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("^", x, y) => format!("(Bxor {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin(op @ ("<<" | ">>"), x, y) => {
            let ExprKind::Num(k) = y.kind else { return no(e.line, "a shift by an amount that is not a literal") };
            if !(0..64).contains(&k) {
                return no(e.line, "a shift by 64 or more");
            }
            let by = Expr { line: e.line, kind: ExprKind::Num(1i128 << k) };
            let kind = if *op == "<<" { "*" } else { "/" };
            number(&Expr { line: e.line, kind: ExprKind::Bin(kind, x.clone(), Box::new(by)) }, scope)?
        }
        ExprKind::Cast(x, ty) => match crate::syntax::cast_modulus(ty) {
            Some(256) => format!("(Rem {} (Lit 256))", number(byte(x), scope)?),
            Some(n) => {
                let value = number(x, scope)?;
                let fits = match &x.kind {
                    ExprKind::Num(k) => *k < n,
                    ExprKind::Index(s, _) => {
                        let key = current(s, scope)?;
                        !WIDE.with(|w| w.borrow().contains(&key))
                    }
                    ExprKind::Cast(_, t) => crate::syntax::cast_modulus(t).is_some_and(|k| k <= n),
                    ExprKind::Bin("%", _, k) => matches!(k.kind, ExprKind::Num(d) if d <= n),
                    _ => false,
                };
                if fits { value } else { format!("(Rem {value} {})", literal(n)) }
            }
            None => number(x, scope)?,
        },
        _ => return no(e.line, "this expression"),
    })
}

pub(crate) fn test(e: &Expr, scope: &Scope) -> Res<String> {
    let go = |e: &Expr| test(e, scope);
    Ok(match &e.kind {
        ExprKind::Bool(b) => format!("(Equal (Lit 0) (Lit {}))", u8::from(!b)),
        ExprKind::Var(x) => match scope.get(x) {
            Some(Place::Truth(n)) => format!("(Equal (Var {n}) (Lit 1))"),
            Some(Place::TruthCell(b, k)) => format!("(Equal (Readq {b} (Lit {k})) (Lit 1))"),
            _ => return no(e.line, x),
        },
        ExprKind::Not(x) => format!("(Not {})", go(x)?),
        ExprKind::Bin("&&", x, y) => format!("(And {} {})", go(x)?, go(y)?),
        ExprKind::Bin("||", x, y) => format!("(Not (And (Not {}) (Not {})))", go(x)?, go(y)?),
        ExprKind::Bin(op @ ("<" | "<=" | ">" | ">=" | "==" | "!="), x, y) => {
            let (x, y) = (number(x, scope)?, number(y, scope)?);
            match *op {
                "<" => format!("(Less {x} {y})"),
                ">" => format!("(Less {y} {x})"),
                "<=" => format!("(Not (Less {y} {x}))"),
                ">=" => format!("(Not (Less {x} {y}))"),
                "==" => format!("(Equal {x} {y})"),
                _ => format!("(Not (Equal {x} {y}))"),
            }
        }
        _ => return no(e.line, "this condition"),
    })
}

pub(crate) fn fixed(e: &Expr, scope: &Scope) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Bool(_) => true,
        ExprKind::Var(x) => matches!(scope.get(x), Some(Place::Param(_) | Place::Copy(..) | Place::Literal(_))),
        ExprKind::Len(x) => slice(x, scope).is_ok(),
        ExprKind::Index(x, i) => {
            matches!(&x.kind, ExprKind::Var(x) if matches!(scope.get(x), Some(Place::Slice(..))))
                && fixed(i, scope)
        }
        ExprKind::Not(x) => fixed(x, scope),
        ExprKind::Bin(_, x, y) => fixed(x, scope) && fixed(y, scope),
        _ => false,
    }
}

pub(crate) fn may_return(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Return(_) => true,
        StmtKind::If(_, a, b) => a.iter().chain(b).any(may_return),
        StmtKind::While(_, _, _, body) => body.iter().any(may_return),
        _ => false,
    }
}

pub(crate) fn must_return(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Return(_) => true,
        StmtKind::If(_, a, b) => must_return(a) && must_return(b),
        _ => false,
    })
}

fn copied(e: &Expr, scope: &Scope) -> Option<Place> {
    match &e.kind {
        ExprKind::Num(n) if (0..65536).contains(n) => Some(Place::Literal(*n)),
        ExprKind::Var(x) => match scope.get(x)? {
            Place::Param(n) => Some(Place::Copy(*n, x.clone())),
            place @ (Place::Copy(..) | Place::Literal(_)) => Some(place.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn scalar_uses(e: &Expr, name: &str) -> Option<usize> {
    match &e.kind {
        ExprKind::Num(_) => Some(0),
        ExprKind::Var(x) => Some(usize::from(x == name)),
        ExprKind::Cast(a, _) => scalar_uses(a, name),
        ExprKind::Bin("+" | "-" | "*", a, b) => Some(scalar_uses(a, name)? + scalar_uses(b, name)?),
        _ => None,
    }
}

fn scalar_chain(name: &str, init: &Expr, rest: &[Stmt]) -> bool {
    let Some((last, before)) = rest.split_last() else { return false };
    if !matches!(&last.kind, StmtKind::Return(value) if scalar_uses(value, name) == Some(1))
        || scalar_uses(init, name) != Some(0)
    {
        return false;
    }
    let mut stores = 0;
    for stmt in before {
        match &stmt.kind {
            StmtKind::Assign(x, value) if x == name && scalar_uses(value, name) == Some(1) => stores += 1,
            StmtKind::Assert(_) => {}
            _ => return false,
        }
    }
    (1..=8).contains(&stores)
}

fn steady(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Let(_, _, _, e) => !matches!(e.kind, ExprKind::Call(..)),
        StmtKind::If(_, a, b) => a.iter().chain(b).all(steady),
        StmtKind::Return(_) | StmtKind::Assert(_) => true,
        _ => false,
    }
}

pub(crate) struct Lower<'a> {
    pub(crate) items: &'a [Item],
    pub(crate) depth: usize,
    pub(crate) scope: Scope,
    pub(crate) next: usize,
    pub(crate) result: usize,
    pub(crate) done: Option<usize>,
    pub(crate) truth: bool,
    pub(crate) frame: Vec<String>,
    pub(crate) post: String,
    pub(crate) quick: String,
    pub(crate) peak: usize,
    pub(crate) stops: Vec<usize>,
    pub(crate) nest: usize,
    pub(crate) cells: Option<(usize, usize, usize)>,
    pub(crate) pool: Option<(usize, Vec<usize>)>,
    pub(crate) wide: Option<usize>,
    pub(crate) deep: bool,
}

pub(crate) fn may_break(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Break => true,
        StmtKind::If(_, a, b) => a.iter().chain(b).any(may_break),
        _ => false,
    }
}

impl Lower<'_> {
    fn enter(&mut self, name: &str, args: &[Expr], line: u32) -> Res<(Scope, Vec<Stmt>)> {
        let found = self.items.iter().find_map(|item| match item {
            Item::Fn(f) if f.name == name && !f.ghost => Some(f),
            _ => None,
        });
        let Some(FnDef { params, body: Some(body), .. }) = found else {
            return no(line, &format!("a call to {name}"));
        };
        if self.depth == 8 || params.len() != args.len() {
            return no(line, &format!("the call to {name}"));
        }
        let mut scope = Scope::new();
        for ((x, ty), arg) in params.iter().zip(args) {
            let place = match ty {
                Type::Slice(..) => match &arg.kind {
                    ExprKind::Var(y) => match self.scope.get(y) {
                        Some(p @ (Place::Slice(..) | Place::Unique(..))) => p.clone(),
                        _ => return no(line, "this slice argument"),
                    },
                    _ => return no(line, "this slice argument"),
                },
                Type::Name(t, None) if limit(t).is_some() => Place::Value(number(arg, &self.scope)?),
                _ => return no(line, &format!("the type of {x}")),
            };
            scope.insert(x.clone(), place);
        }
        self.depth += 1;
        Ok((std::mem::replace(&mut self.scope, scope), body.clone()))
    }

    fn leave(&mut self, scope: Scope) {
        self.scope = scope;
        self.depth -= 1;
    }

    fn value(&mut self, e: &Expr) -> Res<(Vec<String>, String)> {
        let ExprKind::Call(name, args) = &e.kind else {
            return Ok((vec![], number(e, &self.scope)?));
        };
        let (old, body) = self.enter(name, args, e.line)?;
        let mut code = vec![];
        for (i, s) in body.iter().enumerate() {
            match &s.kind {
                StmtKind::Return(e) if i + 1 == body.len() => {
                    POINTS.with(|h| h.borrow_mut().push((s.line, self.scope.iter().map(|(k, v)| (k.clone(), v.clone())).collect())));
                    let (more, out) = self.value(e)?;
                    code.extend(more);
                    self.leave(old);
                    return Ok((code, out));
                }
                StmtKind::Assert(e) => {
                    note('a', s.line);
                    POINTS.with(|h| h.borrow_mut().push((s.line, self.scope.iter().map(|(k, v)| (k.clone(), v.clone())).collect())));
                    code.push(assertion(e, &self.scope)?)
                }
                _ if may_return(s) => break,
                _ => {
                    let text = self.stmt(s, &[], &body[i + 1..])?;
                    if !text.is_empty() {
                        code.push(text);
                    }
                }
            }
        }
        no(e.line, &format!("the body of {name}"))
    }

    pub(crate) fn cell(&mut self) -> Option<(usize, usize)> {
        let (base, used, cap) = self.cells?;
        if (self.next < 7 && loose().is_none()) || used >= cap {
            return None;
        }
        self.cells = Some((base, used + 1, cap));
        Some((base, used))
    }

    pub(crate) fn fresh(&mut self, line: u32) -> Res<usize> {
        self.next += 1;
        self.peak = self.peak.max(self.next);
        let n = self.next - 1;
        let name = match &self.pool {
            Some((base, names)) if n >= *base => match names.get(n - base) {
                Some(name) => *name,
                None => n - names.len(),
            },
            _ => n,
        };
        match home(name, high()) {
            Some(reg) => {
                if reg != name {
                    HIGH.with(|h| h.set((true, true)));
                }
                Ok(reg)
            }
            None => Err(format!("line {line}: there are not enough registers")),
        }
    }

    pub(crate) fn arg_temp(&mut self, line: u32) -> Res<usize> {
        match self.wide {
            Some(w) if w < 16 => {
                self.wide = Some(w + 1);
                Ok(w)
            }
            _ => self.fresh(line),
        }
    }

    fn block(&mut self, body: &[Stmt], known: &[String]) -> Res<String> {
        let Some((first, rest)) = body.split_first() else { return Ok("Skip".into()) };
        if matches!(first.kind, StmtKind::Break) && !rest.is_empty() {
            return no(rest[0].line, "code after break");
        }
        let head = self.stmt(first, known, rest)?;
        if rest.is_empty() || matches!(first.kind, StmtKind::Return(_) | StmtKind::Break) {
            return Ok(if head.is_empty() { "Skip".into() } else { head });
        }
        if head.is_empty() {
            return self.block(rest, known);
        }
        let mut known = known.to_vec();
        if let StmtKind::If(c, yes, other) = &first.kind {
            if must_return(yes) && other.is_empty() && fixed(c, &self.scope) {
                known.push(format!("~{}", spec(c, &self.scope, false)?));
            }
        }
        let tail = self.block(rest, &known)?;
        let mut guards = vec![];
        if let Some(done) = self.done.filter(|_| may_return(first)) {
            guards.push(format!("(Equal (Var {done}) (Lit 0))"));
        }
        if let Some(stop) = self.stops.last().filter(|_| may_break(first)) {
            guards.push(format!("(Equal (Var {stop}) (Lit 0))"));
        }
        Ok(match guards.as_slice() {
            [] => format!("(Seq {head}\n  {tail})"),
            [g] => format!("(Seq {head}\n  (If {g} {tail} Skip))"),
            [g, h] => format!("(Seq {head}\n  (If (And {g} {h}) {tail} Skip))"),
            _ => unreachable!(),
        })
    }

    fn scoped(&mut self, body: &[Stmt], known: &[String]) -> Res<String> {
        let old = self.scope.clone();
        self.nest += 1;
        let out = self.block(body, known);
        self.nest -= 1;
        self.scope = old;
        out
    }

    pub(crate) fn stmt(&mut self, s: &Stmt, known: &[String], rest: &[Stmt]) -> Res<String> {
        let (result, done) = (self.result, self.done);
        Ok(match &s.kind {
            StmtKind::Let(mutable, x, ty, e) => {
                if ty.as_deref().is_some_and(|t| limit(t).is_none()) {
                    return no(s.line, "the type of this local");
                }
                if self.scope.contains_key(x) {
                    return no(s.line, &format!("the name {x}, which is already in use here,"));
                }
                let (mut code, value) = self.value(e)?;
                let stable = if !mutable && code.is_empty() && !crate::signed::checked(e) {
                    copied(e, &self.scope).filter(|_| matches!(std::env::var("PEL_OPT").as_deref(), Ok("copies" | "registers" | "values" | "lean" | "guided")))
                } else {
                    None
                };
                if let Some(place) = stable {
                    self.scope.insert(x.clone(), place);
                } else if *mutable && code.is_empty() && self.nest == 0 && std::env::var("PEL_OPT").as_deref() == Ok("guided") && scalar_chain(x, e, rest) {
                    self.scope.insert(x.clone(), Place::Chain(value));
                } else if !mutable && rest.iter().all(steady) && !crate::signed::checked(e) {
                    self.scope.insert(x.clone(), Place::Value(value));
                } else if let Some((b, k)) = self.cell() {
                    self.scope.insert(x.clone(), Place::Cell(b, k));
                    code.push(format!("(Writeq {b} (Lit {k}) {value})"));
                } else {
                    let n = self.fresh(s.line)?;
                    named(n, x);
                    self.scope.insert(x.clone(), Place::Local(n));
                    code.push(format!("(Assign {n} {value})"));
                }
                code.iter().rev().fold(String::new(), |rest, first| match rest.is_empty() {
                    true => first.clone(),
                    false => format!("(Seq {first}\n  {rest})"),
                })
            }
            StmtKind::Assign(x, e) => match self.scope.get(x) {
                Some(Place::Chain(_)) => {
                    let value = number(e, &self.scope)?;
                    self.scope.insert(x.clone(), Place::Chain(value));
                    String::new()
                }
                Some(Place::Local(n)) => format!("(Assign {n} {})", number(e, &self.scope)?),
                Some(Place::Cell(b, k)) => format!("(Writeq {b} (Lit {k}) {})", number(e, &self.scope)?),
                _ => return no(s.line, "this assignment"),
            },
            StmtKind::Assert(e) => {
                note('a', s.line);
                POINTS.with(|h| h.borrow_mut().push((s.line, self.scope.iter().map(|(k, v)| (k.clone(), v.clone())).collect())));
                assertion(e, &self.scope)?
            }
            StmtKind::Break => match self.stops.last() {
                Some(stop) => format!("(Assign {stop} (Lit 1))"),
                None => return no(s.line, "a break outside a loop"),
            },
            StmtKind::If(c, yes, other) => {
                let c = test(c, &self.scope)?;
                format!("(If {c}\n  {}\n  {})", self.scoped(yes, known)?, self.scoped(other, known)?)
            }
            StmtKind::While(c, invariants, measure, body) => {
                let cond = test(c, &self.scope)?;
                let breaks = body.iter().any(may_break);
                let after = match breaks {
                    false => None,
                    true if self.nest > 0 || self.depth > 0 => {
                        return no(s.line, "a loop with break that is not at the top of the function");
                    }
                    true => {
                        let saved = (self.scope.clone(), self.next);
                        let tail = self.block(rest, known)?;
                        (self.scope, self.next) = saved;
                        let stop = self.fresh(s.line)?;
                        Some((stop, tail))
                    }
                };
                let flags = done.iter().chain(&self.stops).chain(after.iter().map(|a| &a.0)).copied().collect();
                let (kept, ghost) = ghost_split(invariants, &self.scope)?;
                let returns = done.filter(|_| body.iter().any(may_return));
                let mut exits = vec![];
                if let Some(d) = returns {
                    exits.push((d, format!("s {d} = 1 /\\ {}", self.post)));
                }
                if let Some((stop, tail)) = &after {
                    let quiet = done.map(|d| format!(" /\\ s {d} = 0")).unwrap_or_default();
                    exits.push((*stop, format!("s {stop} = 1{quiet} /\\ wp {tail} (\\s l a. {}) s l a", self.quick)));
                }
                let pending = match crate::flow::continuing(s.line, c, measure) {
                    Some((name, base)) => match self.scope.get(&name) {
                        Some(Place::Local(reg)) if done.is_none() && after.is_none() => {
                            let retained: Vec<_> = invariants.iter().filter(|e| !crate::flow::exit_fact(e, &name)).cloned().collect();
                            let mut active = self.scope.clone();
                            active.insert(name.clone(), Place::Value("0".into()));
                            let (kept, _) = ghost_split(&retained, &active)?;
                            Some(BreakPlan { name, reg: *reg, kept, measure: spec(base, &active, true)? })
                        }
                        _ => None,
                    },
                    None => None,
                };
                let plan = LoopPlan { pending, flags, kept, known: known.to_vec(), frame: self.frame.clone(), exits };
                let facts = plan.formula(0);
                let mut cond = match returns {
                    Some(done) => format!("(And (Equal (Var {done}) (Lit 0)) {cond})"),
                    None => cond,
                };
                if let Some((stop, _)) = &after {
                    cond = format!("(And (Equal (Var {stop}) (Lit 0)) {cond})");
                }
                let mut measure = spec(measure, &self.scope, true)?;
                let ret = returns.map(|d| (d, self.result));
                note('l', s.line);
                HEADS.with(|h| h.borrow_mut().push((s.line, self.scope.iter().map(|(k, v)| (k.clone(), v.clone())).collect())));
                let general = (plan.direct(0), measure.clone(), ret);
                LOOPS.with(|l| l.borrow_mut().push(LoopRecord { general, plan: Some(plan) }));
                GHOSTS.with(|l| l.borrow_mut().push(ghost));
                STOPS.with(|l| l.borrow_mut().push(after.as_ref().map(|a| a.0)));
                if let Some(done) = done {
                    measure = format!("(if s {done} = 1 then 0 else {measure} + 1)");
                }
                if let Some((stop, _)) = &after {
                    measure = format!("(if s {stop} = 1 then 0 else {measure} + 1)");
                }
                if let Some((stop, _)) = &after {
                    self.stops.push(*stop);
                }
                let body = self.scoped(body, known);
                if after.is_some() {
                    self.stops.pop();
                }
                let body = body?;
                let text = format!(
                    "(While {cond}\n  (\\s l a. {facts})\n  (\\s l a. {measure})\n  {body})"
                );
                match &after {
                    Some((stop, _)) => format!("(Seq (Assign {stop} (Lit 0)) {text})"),
                    None => text,
                }
            }
            StmtKind::Return(e) => {
                note('r', s.line);
                POINTS.with(|h| h.borrow_mut().push((s.line, self.scope.iter().map(|(k, v)| (k.clone(), v.clone())).collect())));
                let value = match (self.truth, &e.kind) {
                    (true, ExprKind::Bool(b)) => format!("(Assign {result} (Lit {}))", u8::from(*b)),
                    (true, _) => format!(
                        "(If {} (Assign {result} (Lit 1)) (Assign {result} (Lit 0)))",
                        test(e, &self.scope)?
                    ),
                    (false, _) => format!("(Assign {result} {})", number(e, &self.scope)?),
                };
                match done {
                    Some(done) => format!("(Seq {value} (Assign {done} (Lit 1)))"),
                    None => value,
                }
            }
            StmtKind::Call(name, args) => {
                let (old, body) = self.enter(name, args, s.line)?;
                if body.iter().any(may_return) {
                    return no(s.line, &format!("the body of {name}"));
                }
                let code = self.block(&body, &[])?;
                self.leave(old);
                code
            }
            StmtKind::Store(x, i, e) => match self.scope.get(x) {
                Some(Place::Unique(n, _)) if WIDE.with(|w| w.borrow().contains(n)) => {
                    format!("(Writeq {n} {} {})", number(i, &self.scope)?, number(e, &self.scope)?)
                }
                Some(Place::Unique(n, _)) => {
                    format!("(Write {n} {} {})", number(i, &self.scope)?, number(byte(e), &self.scope)?)
                }
                _ => return no(s.line, "this write"),
            },
            _ => return no(s.line, "this statement"),
        })
    }
}

pub(crate) fn limit(ty: &str) -> Option<&'static str> {
    match ty {
        "usize" | "u64" => Some("WORD"),
        "u32" => Some("4294967296"),
        "u16" => Some("65536"),
        "u8" => Some("256"),
        _ => None,
    }
}

pub(crate) fn rebuild(e: &Expr, f: &dyn Fn(&Expr) -> Option<Expr>) -> Expr {
    if let Some(done) = f(e) {
        return done;
    }
    let go = |x: &Expr| Box::new(rebuild(x, f));
    let kind = match &e.kind {
        ExprKind::Len(x) => ExprKind::Len(go(x)),
        ExprKind::Index(x, i) => ExprKind::Index(go(x), go(i)),
        ExprKind::Not(x) => ExprKind::Not(go(x)),
        ExprKind::Neg(x) => ExprKind::Neg(go(x)),
        ExprKind::Bin(op, x, y) => ExprKind::Bin(op, go(x), go(y)),
        ExprKind::Cast(x, t) => ExprKind::Cast(go(x), t.clone()),
        ExprKind::Call(g, args) => ExprKind::Call(g.clone(), args.iter().map(|a| rebuild(a, f)).collect()),
        ExprKind::Make(t, v, args) => ExprKind::Make(t.clone(), v.clone(), args.iter().map(|a| rebuild(a, f)).collect()),
        ExprKind::Match(s, arms) => ExprKind::Match(go(s), arms.iter().map(|(p, b)| (p.clone(), rebuild(b, f))).collect()),
        ExprKind::If(c, x, y) => ExprKind::If(go(c), go(x), go(y)),
        ExprKind::Quant(all, x, lo, hi, body) => ExprKind::Quant(*all, x.clone(), go(lo), go(hi), go(body)),
        other => other.clone(),
    };
    Expr { line: e.line, kind }
}

fn less(e: &Expr, n: &str) -> Option<Expr> {
    let var = |x: &str| Expr { line: e.line, kind: ExprKind::Var(x.into()) };
    match &e.kind {
        ExprKind::Var(x) if x == n => Some(var("#")),
        ExprKind::Bin("+", x, y) => match less(y, n) {
            Some(y) => Some(Expr { line: e.line, kind: ExprKind::Bin("+", x.clone(), Box::new(y)) }),
            None => less(x, n).map(|x| Expr { line: e.line, kind: ExprKind::Bin("+", Box::new(x), y.clone()) }),
        },
        _ => None,
    }
}

fn recursive(d: &SpecDef, measure: &Expr) -> Res<String> {
    let ExprKind::Var(n) = &measure.kind else { return no(d.line, "a measure that is not a parameter") };
    if let Some(t) = d.params.iter().find(|p| p.0 == *n).and_then(|p| crate::spectype::named(&p.1)).and_then(|t| crate::spectype::find(&t)) {
        return crate::spectype::structural(d, n, &t);
    }
    let ExprKind::If(c, base, step) = &d.body.kind else { return no(d.line, "a recursive spec fn without if n == 0") };
    let zero = matches!(&c.kind, ExprKind::Bin("==", x, y) if matches!(&x.kind, ExprKind::Var(v) if v == n) && matches!(y.kind, ExprKind::Num(0)));
    if !zero {
        return no(d.line, "a recursive spec fn without if n == 0");
    }
    let name = format!("spec_{}", d.name);
    let (mut scope, mut binders, mut typed, mut args) = (Scope::new(), vec![], vec![], vec![]);
    let mut at = None;
    for (i, (x, ty)) in d.params.iter().enumerate() {
        match ty {
            Type::Slice(false, t, _) if t == "u8" || t == "u64" => {
                scope.insert(x.clone(), Place::Slice(0, sq_at(x)));
                binders.push(format!("(s_{x}:seq)"));
                typed.push("seq".to_string());
                args.push(format!("s_{x}"));
            }
            Type::Name(t, None) if t == "int" && x == n => at = Some(i),
            Type::Name(t, None) if crate::spectype::value_type(t) => {
                scope.insert(x.clone(), Place::Logic);
                binders.push(format!("(v_{x}:{})", crate::spectype::hol(t)));
                typed.push(crate::spectype::hol(t));
                args.push(format!("v_{x}"));
            }
            _ => return no(d.line, &format!("the type of {x}")),
        }
    }
    let Some(at) = at else { return no(d.line, "a measure that is not a nat parameter") };
    typed.push(crate::spectype::hol(&d.result));
    let gty = typed.join(" -> ");
    let shift = rebuild(step, &|e| match &e.kind {
        ExprKind::Bin("-", x, y) if matches!(y.kind, ExprKind::Num(1)) => less(x, n),
        _ => None,
    });
    let mut base_scope = scope.clone();
    base_scope.insert(n.clone(), Place::Value("0".into()));
    let a = spec(base, &base_scope, false)?;
    let mut step_scope = scope.clone();
    step_scope.insert(n.clone(), Place::Value("(v_# + 1)".into()));
    step_scope.insert("#".into(), Place::Value("v_#".into()));
    let b = spec(&shift, &step_scope, false)?.replace("v_#", "v_rec");
    let mut pos_scope = scope.clone();
    pos_scope.insert(n.clone(), Place::Value("v_rec".into()));
    pos_scope.insert("#".into(), Place::Value("(DIFF v_rec 1)".into()));
    let p = spec(&shift, &pos_scope, false)?;
    let mut raw_scope = step_scope.clone();
    raw_scope.insert(format!("#{}", d.name), Place::Slice(at, "g".into()));
    let raw = spec(&shift, &raw_scope, false)?.replace("v_#", "v_rec");
    let all = |n: &str| {
        let mut v = args.clone();
        v.insert(at.min(v.len()), n.to_string());
        v.join(" ")
    };
    let mut full = binders.clone();
    full.insert(at.min(full.len()), "(v_rec:num)".into());
    let (bs, list) = (binders.join(" "), args.join(" "));
    let names = &list;
    let quoted = args.iter().map(|x| format!("\"{x}\"")).collect::<Vec<_>>().join(" ");
    let (base_forall, base_lambda, general) = if args.is_empty() {
        (String::new(), String::new(), String::new())
    } else {
        (format!("!{bs}. "), format!("\\{bs}. "), format!("!{names}. "))
    };
    let frame = match framable(d) {
        Some(k) => {
            let s = format!("s_{}", d.params[k].0);
            let with = |v: &str, n: &str| {
                let list: Vec<String> = args.iter().map(|a| if *a == s { v.to_string() } else { a.clone() }).collect();
                let mut list = list;
                list.insert(at.min(list.len()), n.to_string());
                list.join(" ")
            };
            let rest: String = binders.iter().filter(|b| **b != format!("({s}:seq)")).map(|b| format!(" {b}")).collect();
            format!(
                "theorem {name}_same: !v_rec (s_a:seq) (s_b:seq){rest}. (!i. i < v_rec ==> sq_at s_a i = sq_at s_b i) ==> {name} {} = {name} {}\n\
                 proof\n  apply num_induct\n  {{ intro; simp }}\n  {{ intro; unfold_at h2 [sq_suc_plus]; rewrite [sq_suc_plus]\n    \
                 have e1 \"{name} {} = {name} {}\" {{ apply h1; intro; apply h2; arith }}\n    \
                 have e2 \"sq_at s_a n = sq_at s_b n\" {{ apply h2; arith }}\n    simp [e1, e2] }}\nqed\n\n\
                 theorem {name}_upd: !v_rec L (f:num -> num) b a v{rest}. v_rec <= a ==> {name} {} = {name} {}\n\
                 proof\n  intro; apply {name}_same; intro\n  have ne \"~(i = a)\" {{ arith }}\n  simp [UPDATE_def, ne]\nqed\n\n",
                with("s_a", "v_rec"),
                with("s_b", "v_rec"),
                with("s_a", "n"),
                with("s_b", "n"),
                with("(sq_of L (\\i. UPDATE f (b + a) v (b + i)))", "v_rec"),
                with("(sq_of L (\\i. f (b + i)))", "v_rec"),
            )
        }
        None => String::new(),
    };
    Ok(format!(
        "theorem {name}_exists: ?g. ({base_forall}g 0 {list} = {a}) /\\\n  (!v_rec {names}. g (SUC v_rec) {list} = {raw})\n\
         proof\n  use num_rec \"{base_lambda}{a}\" \"\\(g:{gty}) (v_rec:num) {bs}. {}\"\n  \
         exists \"g\"; split >> intro >> simp\nqed\n\n\
         specify {name}_raw_def {name}_raw {name}_exists;\n\n\
         define {name} {} = {name}_raw v_rec {list};\n\n\
         theorem {name}_zero [simp]: {general}{name} {} = {a}\n\
         proof intro; unfold [{name}_def]; simp [{name}_raw_def] qed\n\n\
         theorem {name}_next [simp]: !{names} v_rec. {name} {} = {b}\n\
         proof intro; have e \"v_rec + 1 = SUC v_rec\" {{ apply plus_one_suc }}; unfold [{name}_def]; rewrite [e]; simp [{name}_raw_def, e] qed\n\n\
         theorem {name}_one [simp]: {general}{name} {} = {}\n\
         proof intro; note t {name}_next {quoted} \"0\"; simp_at t; simp; assumption qed\n\n\
         theorem {name}_pos [simp]: !{names} v_rec. ~(v_rec = 0) ==> {name} {} = {p}\n\
         proof intro; have e \"DIFF v_rec 1 + 1 = v_rec\" {{ decide }}; note t {name}_next {quoted} \"(DIFF v_rec 1)\"; unfold_at t [e]; assumption qed\n\n{frame}",
        raw.replace("(g v_rec", "(g"),
        full.join(" "),
        all("0"),
        all("(v_rec + 1)"),
        all("1"),
        b.replace("v_rec", "0"),
        all("v_rec"),
    ))
}

pub(crate) fn induction_on(f: &FnDef) -> Option<String> {
    if let Some(m) = &f.measure {
        return match &m.kind {
            ExprKind::Var(n) => Some(n.clone()),
            _ => None,
        };
    }
    let (last, prefix) = f.body.as_deref().filter(|_| f.ghost)?.split_last()?;
    let StmtKind::Match(Expr { kind: ExprKind::Var(x), .. }, _) = &last.kind else { return counted(f, f.body.as_deref().unwrap_or(&[])) };
    let plain = prefix.iter().all(|s| !matches!(s.kind, StmtKind::Match(..)));
    (plain && f.params.iter().any(|p| p.0 == *x && crate::spectype::named(&p.1).is_some())).then(|| x.clone())
}

fn counted(f: &FnDef, body: &[Stmt]) -> Option<String> {
    body.iter().find_map(|s| match &s.kind {
        StmtKind::If(_, a, b) => counted(f, a).or_else(|| counted(f, b)),
        StmtKind::Call(g, args) if *g == f.name && args.len() == f.params.len() => f.params.iter().zip(args).find_map(|((x, ty), a)| match (&a.kind, ty) {
            (ExprKind::Bin("-", v, one), Type::Name(t, None)) if crate::spectype::find(t).is_none() && matches!(&v.kind, ExprKind::Var(y) if y == x) && matches!(one.kind, ExprKind::Num(1)) => Some(x.clone()),
            _ => None,
        }),
        _ => None,
    })
}

fn picked(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Quant(false, _, lo, hi, _) if matches!(hi.kind, ExprKind::Num(1)) && matches!(&lo.kind, ExprKind::Call(f, _) if f.starts_with("#ty:")))
}

fn bind_lets(body: &[Stmt]) -> Vec<Stmt> {
    type Values = HashMap<String, Expr>;

    fn expand(e: &Expr, values: &Values) -> Expr {
        if values.is_empty() {
            return e.clone();
        }
        let replace = |t: &Expr| match &t.kind {
            ExprKind::Var(x) => values.get(x).cloned(),
            _ => None,
        };
        rebuild(e, &|t| {
            let ExprKind::Quant(..) = &t.kind else { return replace(t) };
            let names = std::cell::RefCell::new(values.keys().cloned().collect::<Vec<_>>());
            let note = |x: &Expr| {
                if let ExprKind::Var(v) | ExprKind::Old(v) | ExprKind::Quant(_, v, ..) = &x.kind {
                    names.borrow_mut().push(v.clone());
                }
                None
            };
            for value in values.values() {
                rebuild(value, &note);
            }
            let held = names.borrow().len();
            rebuild(t, &note);
            Some(rebuild(&apart(t, &names, held), &replace))
        })
    }

    fn block(body: &[Stmt], mut values: Values) -> Vec<Stmt> {
        let mut out = vec![];
        for stmt in body {
            let put = |e: &Expr| expand(e, &values);
            let kind = match &stmt.kind {
                StmtKind::Let(m, x, ty, e) => {
                    let value = put(e);
                    values.insert(x.clone(), value.clone());
                    if !picked(e) {
                        continue;
                    }
                    StmtKind::Let(*m, x.clone(), ty.clone(), value)
                }
                StmtKind::Assert(e) => StmtKind::Assert(put(e)),
                StmtKind::If(c, a, b) => StmtKind::If(put(c), block(a, values.clone()), block(b, values.clone())),
                StmtKind::Call(g, args) => StmtKind::Call(g.clone(), args.iter().map(put).collect()),
                StmtKind::Match(e, arms) => StmtKind::Match(put(e), arms.iter().map(|(p, body)| {
                    let mut inner = values.clone();
                    for name in &p.binds {
                        inner.remove(name);
                    }
                    (p.clone(), block(body, inner))
                }).collect()),
                other => other.clone(),
            };
            out.push(Stmt { line: stmt.line, kind });
        }
        out
    }
    block(body, Values::new())
}

pub(crate) fn lemma(f: &FnDef, defs: &str, known: &[&[Item]]) -> Res<String> {
    let (mut scope, mut binders) = (Scope::new(), vec![]);
    let by = match &f.measure {
        Some(m) => match &m.kind {
            ExprKind::Var(n) => Some(n.clone()),
            _ => return no(f.line, "a measure that is not a parameter"),
        },
        None => induction_on(f),
    };
    let lets = bind_lets(f.body.as_deref().unwrap_or(&[]));
    let f = &FnDef { body: f.body.as_ref().map(|_| lets), ..f.clone() };
    for (x, ty) in &f.params {
        match ty {
            Type::Slice(false, t, _) if t == "u8" || t == "u64" => {
                scope.insert(x.clone(), Place::Slice(0, sq_at(x)));
                binders.push((x.clone(), format!("(s_{x}:seq)")));
            }
            Type::Name(t, None) => {
                scope.insert(x.clone(), Place::Logic);
                let ty = if crate::spectype::find(t).is_some() || crate::poly::generic(t) { crate::spectype::hol(t) } else { "num".into() };
                binders.push((x.clone(), format!("(v_{x}:{ty})")));
            }
            _ => return no(f.line, &format!("the type of {x}")),
        }
    }
    if scope.len() != f.params.len() || f.result.is_some() {
        return no(f.line, "this proof fn (a result, or parameter names that clash)");
    }
    if let Some(n) = &by {
        if !matches!(scope.get(n), Some(Place::Logic)) {
            return no(f.line, "a measure that is not a nat parameter");
        }
        binders.sort_by_key(|(x, _)| x != n);
    }
    let list = binders.iter().map(|(_, b)| b.as_str()).collect::<Vec<_>>().join(" ");
    let all = |list: &[Expr]| -> Res<Vec<String>> { list.iter().map(|e| spec(e, &scope, false)).collect() };
    let (requires, ensures) = (all(&f.requires)?, all(&f.ensures)?);
    if ensures.is_empty() {
        return no(f.line, "a proof fn without ensures");
    }
    let goal = match requires.is_empty() {
        true => join(&ensures, "/\\", "T"),
        false => format!("{} ==> {}", join(&requires, "/\\", "T"), join(&ensures, "/\\", "T")),
    };
    let named = std::cell::RefCell::new(Vec::<String>::new());
    let see = |e: &Expr| {
        rebuild(e, &|x| {
            if let ExprKind::Call(g, _) = &x.kind {
                named.borrow_mut().push(format!("spec_{g}_def"));
            }
            None
        });
    };
    fn each(body: &[Stmt], see: &dyn Fn(&Expr)) {
        for s in body {
            match &s.kind {
                StmtKind::Assert(e) => see(e),
                StmtKind::If(c, a, b) => {
                    see(c);
                    each(a, see);
                    each(b, see);
                }
                StmtKind::Call(_, args) => args.iter().for_each(see),
                StmtKind::Match(_, arms) => arms.iter().for_each(|a| each(&a.1, see)),
                _ => {}
            }
        }
    }
    f.requires.iter().chain(&f.ensures).for_each(&see);
    each(f.body.as_deref().unwrap_or(&[]), &see);
    let named = named.into_inner();
    let updates = COMPACT_UPDATES.load(std::sync::atomic::Ordering::Relaxed) && named.iter().any(|n| n == "spec_#put_def");
    let defs = defs.split(", ").filter(|d| named.iter().any(|n| n == d))
        .chain(updates.then_some("sq_put_def")).collect::<Vec<_>>().join(", ");
    let close = format!("{{ close }} | {{ decide }} | {{ exhibit >> {{ {{ close }} | {{ decide }} | {{ auto 300 [] }} }} }} | {{ auto 300 [] }} | {{ simp [{defs}] }} | {{ meson 20000 }} | {{ auto 300 [{defs}] }} | {{ intro; hfrw; simp [sq_at_cat, sq_len_cat]; ifcases >> {{ {{ simp [diff_cancel, diff_cancel2] }} | arith | {{ auto 300 [diff_cancel, diff_cancel2] }} }} }} | {{ hfrw; simp [sq_at_cat, sq_len_cat]; ifcases >> {{ {{ simp [diff_cancel, diff_cancel2] }} | arith | {{ auto 300 [diff_cancel, diff_cancel2] }} }} }}");
    let mut recursive: Vec<&str> = named.iter().filter_map(|n| n.strip_suffix("_def")).filter(|n| !n.contains('#')).collect();
    recursive.sort();
    recursive.dedup();
    let close = recursive.iter().fold(close, |c, n| format!("{c} | {{ apply {n}_pos; {{ assumption | arith | decide }} }}"));
    #[derive(Clone)]
    struct Ctx<'a, 'decl> {
        me: &'a FnDef,
        arguments: &'a std::cell::OnceCell<crate::spectype::ProofArguments<'decl>>,
        by: Option<String>,
        known: &'a [&'decl [Item]],
        scope: &'a Scope,
        outer: &'a Scope,
        close: String,
        opened: Vec<String>,
        parts: Option<Vec<String>>,
    }
    impl Ctx<'_, '_> {
        fn finish(&self) -> String {
            if self.opened.is_empty() {
                return self.close.clone();
            }
            format!("{{ auto 300 [{o}] }} | {{ {} }} | {{ rewrite [{o}]; ifcases >> {{ arith | {{ auto 300 [] }} }} }}", self.close, o = self.opened.join(", "))
        }
    }
    fn pass(c: &Ctx, line: u32, params: &[(String, Type)], args: &[Expr], first: Option<&str>) -> Res<(String, String)> {
        if args.len() != params.len() {
            return no(line, "a call with the wrong number of arguments");
        }
        let (mut head, mut rest) = (String::new(), String::new());
        for ((x, ty), e) in params.iter().zip(args) {
            if matches!(ty, Type::Slice(true, ..)) {
                return no(line, "a mutable proof argument");
            }
            c.arguments.get_or_init(|| crate::spectype::ProofArguments::new(c.known, &c.me.params)).check(e, ty)?;
            let text = format!(" \"{}\"", spec(e, c.scope, false)?);
            match first == Some(x.as_str()) {
                true => head = text,
                false => rest += &text,
            }
        }
        Ok((head, rest))
    }
    fn steps(c: &Ctx, body: &[Stmt], n: &mut usize) -> Res<String> {
        let Some((first, rest)) = body.split_first() else { return Ok(c.finish()) };
        *n += 1;
        let i = *n;
        match &first.kind {
            StmtKind::Assert(e) => Ok(format!("have a{i} \"{}\" {{ {{ {} }} }}\n  {}", spec(e, c.scope, false)?, c.finish(), steps(c, rest, n)?)),
            StmtKind::Let(_, x, _, e) if picked(e) => {
                let ExprKind::Quant(_, _, lo, _, body) = &e.kind else { return no(first.line, "this choose") };
                let some = Expr { line: e.line, kind: ExprKind::Quant(false, x.clone(), lo.clone(), Box::new(Expr { line: e.line, kind: ExprKind::Num(0) }), body.clone()) };
                Ok(format!("have e{i} \"{}\" {{ {{ {} }} }}\n  pick e{i}\n  {}", spec(&some, c.scope, false)?, c.finish(), steps(c, rest, n)?))
            }
            StmtKind::If(q, a, b) => {
                let (mut yes, mut other) = (a.clone(), b.clone());
                yes.extend(rest.iter().cloned());
                other.extend(rest.iter().cloned());
                Ok(format!("by_cases \"{}\"\n  {{ {} }}\n  {{ {} }}", spec(q, c.scope, false)?, steps(c, &yes, n)?, steps(c, &other, n)?))
            }
            StmtKind::Call(g, args) if *g == c.me.name && c.parts.is_some() => {
                let parts = c.parts.as_deref().unwrap_or(&[]);
                let by = c.by.as_deref().unwrap_or("");
                let at = c.me.params.iter().position(|(x, _)| x == by).unwrap_or(0);
                let k = args.get(at).and_then(|a| match &a.kind {
                    ExprKind::Var(x) => parts.iter().position(|p| p == x),
                    _ => None,
                });
                let Some(k) = k else {
                    return no(first.line, &format!("a call of {g} to itself that does not pass a part of {by} named in the pattern (structural induction)"));
                };
                let (_, list) = pass(c, first.line, &c.me.params, args, Some(by))?;
                Ok(format!("note r{i} h{}{list}\n  {}", k + 1, steps(c, rest, n)?))
            }
            StmtKind::Call(g, args) if *g == c.me.name => {
                let Some(by) = &c.by else { return no(first.line, "a proof fn that calls itself without decreases") };
                let at = c.me.params.iter().position(|(x, _)| x == by).unwrap();
                let (head, list) = pass(c, first.line, &c.me.params, args, Some(by))?;
                let less = format!("{} < v_{by}", spec(&args[at], c.scope, false)?);
                let more = if list.is_empty() { String::new() } else { format!("\n  note c{i} r{i}{list}") };
                Ok(format!("have d{i} \"{less}\" {{ {{ arith }} | {} }}\n  note r{i} h1{head}{more}\n  {}", c.finish(), steps(c, rest, n)?))
            }
            StmtKind::Call(g, args) if c.me.names.iter().any(|n| n.0 == *g) => {
                let at = c.me.names.iter().find(|n| n.0 == *g).map(|n| n.1).unwrap_or(0);
                let fact = spec(&c.me.requires[at], c.outer, false)?;
                let mut list = String::new();
                for e in args {
                    list += &format!(" \"{}\"", spec(e, c.scope, false)?);
                }
                Ok(format!("use_given \"{fact}\"{list}\n  {}", steps(c, rest, n)?))
            }
            StmtKind::Call(g, args) => {
                let found = c.known.iter().flat_map(|s| s.iter()).find_map(|i| match i {
                    Item::Fn(d) if d.ghost && d.name == *g => Some(d),
                    _ => None,
                });
                let opened = c.known.iter().flat_map(|s| s.iter()).find_map(|i| match i {
                    Item::Spec(d) if d.name == *g => Some(d),
                    _ => None,
                });
                if let Some(d) = opened {
                    let (_, list) = pass(c, first.line, &d.params, args, None)?;
                    let mut next;
                    let scope = if d.opaque && d.measure.is_none() {
                        next = c.clone();
                        next.opened.push(format!("u{i}"));
                        &next
                    } else {
                        c
                    };
                    return Ok(format!("note u{i} spec_{g}_def{list}\n  {}", steps(scope, rest, n)?));
                }
                let Some(d) = found else { return no(first.line, &format!("a call to {g}, which is not an earlier proof fn or spec fn")) };
                let first_one = induction_on(d);
                let some = args.len().min(d.params.len());
                let whole = some == d.params.len() || first_one.as_ref().is_some_and(|x| !d.params[..some].iter().any(|p| p.0 == *x));
                let given = if whole { &d.params[..] } else { &d.params[..some] };
                let (head, list) = pass(c, first.line, given, args, first_one.as_deref())?;
                Ok(format!("note c{i} lemma_{g}{head}{list}\n  {}", steps(c, rest, n)?))
            }
            StmtKind::Match(e, _) => {
                let x = match &e.kind {
                    ExprKind::Var(x) => x.clone(),
                    _ => "it".into(),
                };
                no(first.line, &format!("a `match` in a proof fn that is not its whole body with `decreases {x}` (the cases of a spec type come from induction on it)"))
            }
            _ => no(first.line, "this statement in a proof fn"),
        }
    }
    let mut inner = scope.clone();
    for e in &f.ensures {
        if let ExprKind::Quant(true, x, ..) = &e.kind {
            if !inner.contains_key(x) {
                inner.insert(x.clone(), Place::Logic);
            }
        }
    }
    let arguments = std::cell::OnceCell::new();
    let data = by.as_ref().and_then(|n| f.params.iter().find(|p| p.0 == *n)).and_then(|p| crate::spectype::named(&p.1)).and_then(|t| crate::spectype::find(&t));
    let (open, body) = match (&by, data) {
        (Some(n), Some(d)) => {
            let all = f.body.as_deref().unwrap_or(&[]);
            let (arms, lead) = match all.split_last() {
                Some((Stmt { kind: StmtKind::Match(e, arms), .. }, lead)) if matches!(&e.kind, ExprKind::Var(x) if x == n) && !lead.iter().any(|s| matches!(s.kind, StmtKind::Match(..))) => (Some(arms), lead.to_vec()),
                _ if all.iter().any(|s| matches!(s.kind, StmtKind::Match(..))) => return no(f.line, &format!("a proof fn by induction on {n} whose body does not end with its one `match {n} {{ ... }}`")),
                _ => (None, vec![]),
            };
            let mut cases = String::new();
            let mut count = 0;
            for (v, fields) in &d.variants {
                let (binds, todo) = match arms {
                    Some(arms) => match arms.iter().find(|a| a.0.variant == *v) {
                        Some((p, b)) => (p.binds.clone(), lead.iter().chain(b).cloned().collect::<Vec<_>>()),
                        None => return no(f.line, &format!("a match without an arm for {v}")),
                    },
                    None => ((0..fields.len()).map(|j| format!("pel{j}")).collect(), all.to_vec()),
                };
                let mut here = inner.clone();
                let mut names = vec![];
                let mut parts = vec![];
                for (j, (b, t)) in binds.iter().zip(fields).enumerate() {
                    if b == "_" {
                        names.push(format!("any{j}"));
                        continue;
                    }
                    if here.insert(b.clone(), Place::Logic).is_some() {
                        return no(f.line, &format!("the name {b} in a pattern, which is already in use here,"));
                    }
                    names.push(format!("v_{b}"));
                    if *t == d.name {
                        parts.push(b.clone());
                    }
                }
                let own = format!("{todo:?}").contains(&format!("\"{}\"", f.name));
                let bare = match parts.len() {
                    0 => close.clone(),
                    _ if !own => close.clone(),
                    k => format!("clear {} >> {{ {close} }}", (1..=k).map(|j| format!("h{j}")).collect::<Vec<_>>().join(" ")),
                };
                let arm = crate::spectype::ProofArguments::new(known, &f.params).with_pattern(&binds, fields);
                let arguments = std::cell::OnceCell::from(arm);
                let c = Ctx { me: f, arguments: &arguments, by: by.clone(), known, scope: &here, outer: &scope, opened: Vec::new(), close: bare, parts: Some(parts) };
                let intro = match names.is_empty() {
                    true => "intro".to_string(),
                    false => format!("intro_as {}; intro", names.join(" ")),
                };
                cases += &format!("\n  {{ {intro}\n  {} }}", steps(&c, &todo, &mut count)?);
            }
            (format!("apply spec_{}_induct", d.name), cases)
        }
        _ => {
            let own = format!("{:?}", f.body).contains(&format!("\"{}\"", f.name));
            let close = match &by {
                Some(_) if own => format!("clear h1 >> {{ {close} }}"),
                _ => close,
            };
            let c = Ctx { me: f, arguments: &arguments, by: by.clone(), known, scope: &inner, outer: &scope, opened: Vec::new(), close, parts: None };
            let body = steps(&c, f.body.as_deref().unwrap_or(&[]), &mut 0)?;
            let open = match &by {
                Some(n) => format!("apply wf_induct\n  intro_as v_{n}; intro"),
                None => "intro".to_string(),
            };
            (open, body)
        }
    };
    let all = if list.is_empty() { String::new() } else { format!("!{list}. ") };
    let mut text = format!("theorem lemma_{}: {all}{goal}\nproof\n  {open}\n  {body}\nqed\n\n", f.name);
    if let Some((c, a, b, at)) = joined(f) {
        let whole = format!("(sq_cat s_{a} s_{b})");
        let cat = |text: &str| crate::sepgen::rename(text, &format!("s_{c}"), &whole);
        let stated = cat(&join(&ensures, "/\\", "T"));
        let sides: Vec<String> = requires.iter().enumerate().filter(|(k, _)| *k != at).map(|(_, r)| cat(r)).collect();
        let kept: Vec<&str> = binders.iter().filter(|(x, _)| *x != c).map(|(_, bind)| bind.as_str()).collect();
        let args: String = binders.iter().map(|(x, bind)| if *x == c { format!(" \"{whole}\"") } else { format!(" \"{}\"", bind.trim_start_matches('(').split(':').next().unwrap_or_default()) }).collect();
        let (goal, enter) = match sides.is_empty() {
            true => (stated, "intro"),
            false => (format!("{} ==> {stated}", join(&sides, "/\\", "T")), "intro\n  intro"),
        };
        text += &format!(
            "theorem rule_{}: !{}. {goal}\nproof\n  {enter}\n  apply lemma_{}{args} >> {{ assumption | {{ simp [] }} | {{ conjs >> {{ assumption | {{ simp [] }} }} }} }}\nqed\n\n",
            f.name,
            kept.join(" "),
            f.name
        );
    }
    Ok(text)
}

pub(crate) fn joins(f: &FnDef) -> Option<(String, String, String)> {
    joined(f).map(|(c, a, b, _)| (c, a, b))
}

fn joined(f: &FnDef) -> Option<(String, String, String, usize)> {
    if !f.ghost || f.measure.is_some() || f.ensures.len() != 1 || !matches!(f.ensures[0].kind, ExprKind::Bin("==", ..)) {
        return None;
    }
    let slice = |x: &String| f.params.iter().any(|(p, ty)| p == x && matches!(ty, Type::Slice(false, ..)));
    let cat = |e: &Expr| -> Option<(String, String, String)> {
        let ExprKind::Bin("==", l, r) = &e.kind else { return None };
        let (ExprKind::Var(c), ExprKind::Call(op, parts)) = (&l.kind, &r.kind) else { return None };
        let [Expr { kind: ExprKind::Var(a), .. }, Expr { kind: ExprKind::Var(b), .. }] = parts.as_slice() else { return None };
        (op == "#cat" && a != b && a != c && b != c && slice(a) && slice(b) && slice(c)).then(|| (c.clone(), a.clone(), b.clone()))
    };
    let found: Vec<(usize, (String, String, String))> = f.requires.iter().enumerate().filter_map(|(k, e)| cat(e).map(|x| (k, x))).collect();
    let [(at, (c, a, b))] = found.as_slice() else { return None };
    Some((c.clone(), a.clone(), b.clone(), *at))
}

pub(crate) fn join_rules(sets: &[&[Item]]) -> Vec<String> {
    let mut names = vec![];
    for item in sets.iter().flat_map(|s| s.iter()) {
        if let Item::Fn(f) = item {
            let name = format!("rule_{}", f.name);
            if joins(f).is_some() && !names.contains(&name) {
                names.push(name);
            }
        }
    }
    names
}

pub(crate) fn opening(d: &SpecDef) -> FnDef {
    let at = |kind| Expr { line: d.line, kind };
    let args = d.params.iter().map(|(x, _)| at(ExprKind::Var(x.clone()))).collect();
    let call = at(ExprKind::Call(d.name.clone(), args));
    let op = if d.result == "bool" { "<==>" } else { "==" };
    fn cases(e: &Expr, call: &Expr, op: &'static str, guards: &mut Vec<Expr>, out: &mut Vec<Expr>) {
        let at = |kind| Expr { line: e.line, kind };
        if let ExprKind::If(c, a, b) = &e.kind {
            guards.push((**c).clone());
            cases(a, call, op, guards, out);
            guards.pop();
            guards.push(at(ExprKind::Not(c.clone())));
            cases(b, call, op, guards, out);
            guards.pop();
            return;
        }
        let leaf = at(ExprKind::Bin(op, Box::new(call.clone()), Box::new(e.clone())));
        out.push(match guards.iter().cloned().reduce(|a, b| at(ExprKind::Bin("&&", Box::new(a), Box::new(b)))) {
            Some(g) => at(ExprKind::Bin("==>", Box::new(g), Box::new(leaf))),
            None => leaf,
        });
    }
    let mut facts = vec![];
    cases(&d.body, &call, op, &mut vec![], &mut facts);
    FnDef {
        line: d.line,
        name: d.name.clone(),
        public: false,
        ghost: true,
        trusted: true,
        given: None,
        door: None,
        conv: None,
        params: d.params.clone(),
        result: None,
        requires: vec![],
        ensures: facts,
        measure: None,
        within: None,
        reads: None,
        writes: false,
        diverges: false,
        unbounded: false,
        sys: false,
        stderr: false,
        views: vec![],
        orders: vec![],
        throughout: vec![],
        nonnull: vec![],
        uses: vec![],
        proof_scope: None,
        stack: None,
        body: None,
        names: vec![],
        checks: vec![],
        storage_paths: vec![],
        call_refs: vec![],
        signed_abi: None,
        free: vec![],
    }
}

fn instance(d: &FnDef, args: &[Expr], line: u32) -> Res<Expr> {
    if args.len() != d.params.len() {
        return no(line, "a call with the wrong number of arguments");
    }
    let viewed: Vec<Expr> = args
        .iter()
        .map(|e| match &e.kind {
            ExprKind::Part(x, lo, hi, _) => Expr { line: e.line, kind: ExprKind::Call("#sub".into(), vec![Expr { line: e.line, kind: ExprKind::Var(x.clone()) }, (**lo).clone(), (**hi).clone()]) },
            _ => e.clone(),
        })
        .collect();
    let args = &viewed[..];
    for ((_, ty), e) in d.params.iter().zip(args) {
        let named = |a: &Expr| matches!(a.kind, ExprKind::Var(_) | ExprKind::Old(_));
        let view = matches!(&e.kind, ExprKind::Call(op, args) if op == "#sub" && matches!(args.as_slice(), [a, _, _] if named(a)));
        if matches!(ty, Type::Slice(..)) && !view && !named(e) {
            return Err(format!("line {line}: use a named slice or range here. Pass computed sequences inside a proof fn"));
        }
    }
    let names = std::cell::RefCell::new(d.params.iter().map(|(p, _)| p.clone()).collect::<Vec<String>>());
    let note = |e: &Expr| -> Option<Expr> {
        if let ExprKind::Var(y) = &e.kind {
            names.borrow_mut().push(y.clone());
        }
        None
    };
    for a in args {
        rebuild(a, &note);
    }
    let held = names.borrow().len();
    for a in d.requires.iter().chain(&d.ensures) {
        rebuild(a, &note);
    }
    let put = |e: &Expr| -> Option<Expr> {
        match &e.kind {
            ExprKind::Var(x) => d.params.iter().position(|(p, _)| p == x).map(|i| args[i].clone()),
            _ => None,
        }
    };
    let all = |list: &[Expr]| -> Option<Expr> {
        list.iter().map(|e| rebuild(&apart(e, &names, held), &put)).rev().reduce(|b, a| Expr { line, kind: ExprKind::Bin("&&", Box::new(a), Box::new(b)) })
    };
    let Some(then) = all(&d.ensures) else { return no(line, "a proof fn without ensures") };
    Ok(match all(&d.requires) {
        Some(when) => Expr { line, kind: ExprKind::Bin("==>", Box::new(when), Box::new(then)) },
        None => then,
    })
}

fn apart(e: &Expr, names: &std::cell::RefCell<Vec<String>>, held: usize) -> Expr {
    rebuild(e, &|e: &Expr| {
        let ExprKind::Quant(all, x, lo, hi, body) = &e.kind else { return None };
        if !names.borrow()[..held].contains(x) {
            return None;
        }
        let (lo, hi, body) = (apart(lo, names, held), apart(hi, names, held), apart(body, names, held));
        let mut k = 1;
        while names.borrow().contains(&format!("{x}_{k}")) {
            k += 1;
        }
        let y = format!("{x}_{k}");
        names.borrow_mut().push(y.clone());
        let body = rebuild(&body, &|e: &Expr| match &e.kind {
            ExprKind::Var(v) if v == x => Some(Expr { line: e.line, kind: ExprKind::Var(y.clone()) }),
            _ => None,
        });
        Some(Expr { line: e.line, kind: ExprKind::Quant(*all, y, Box::new(lo), Box::new(hi), Box::new(body)) })
    })
}

type Shape = Vec<Option<String>>;

static CALLED: std::sync::Mutex<Vec<(String, u32, String, bool, Shape)>> = std::sync::Mutex::new(vec![]);

pub(crate) fn reset_calls() {
    CALLED.lock().unwrap_or_else(|e| e.into_inner()).clear();
}

pub(crate) fn called(name: &str, line: u32) -> Option<(String, bool, Shape)> {
    let list = CALLED.lock().unwrap_or_else(|e| e.into_inner());
    list.iter().find(|c| c.0 == name && c.1 == line).map(|c| (c.2.clone(), c.3, c.4.clone()))
}

pub(crate) fn lemmas_called(name: &str) -> Vec<String> {
    let list = CALLED.lock().unwrap_or_else(|e| e.into_inner());
    let mut out: Vec<String> = list.iter().filter(|c| c.0 == name).map(|c| c.2.clone()).collect();
    out.dedup();
    out
}

pub(crate) fn lemmas_marked(name: &str) -> Vec<String> {
    let list = CALLED.lock().unwrap_or_else(|e| e.into_inner());
    let mut out: Vec<String> = list
        .iter()
        .filter(|c| c.0 == name)
        .map(|c| match c.3 || c.2.starts_with('=') {
            true => c.2.clone(),
            false => format!("{}~", c.2),
        })
        .collect();
    out.dedup();
    out
}

pub(crate) fn outcome_slots(items: &mut [Item]) {
    fn take(body: &mut Vec<Stmt>, nested: bool, found: &mut Vec<Stmt>) {
        let mut kept = Vec::with_capacity(body.len());
        for mut s in std::mem::take(body) {
            match &mut s.kind {
                StmtKind::Array(x, ..) if nested && x.starts_with("pel__outcome_word_") => {
                    found.push(s);
                    continue;
                }
                StmtKind::If(_, a, b) => {
                    take(a, true, found);
                    take(b, true, found);
                }
                StmtKind::While(_, _, _, inner) => take(inner, true, found),
                StmtKind::Match(_, arms) => arms.iter_mut().for_each(|(_, b)| take(b, true, found)),
                _ => {}
            }
            kept.push(s);
        }
        *body = kept;
    }
    for item in items.iter_mut() {
        let Item::Fn(f) = item else { continue };
        let Some(body) = f.body.as_mut() else { continue };
        let mut found = vec![];
        take(body, false, &mut found);
        let name = |s: &Stmt| match &s.kind {
            StmtKind::Array(x, ..) => Some(x.clone()),
            _ => None,
        };
        let mut once: Vec<Stmt> = vec![];
        for s in found {
            if once.iter().all(|o| name(o) != name(&s)) {
                once.push(s);
            }
        }
        let early: Vec<Option<String>> = once.iter().map(name).collect();
        body.retain(|s| !matches!(&s.kind, StmtKind::Array(x, ..) if x.starts_with("pel__outcome_word_") && early.contains(&Some(x.clone()))));
        for s in once.into_iter().rev() {
            body.insert(0, s);
        }
    }
}

pub(crate) fn byte_literals(items: &mut [Item]) -> Res<()> {
    type Made = std::cell::RefCell<Vec<(String, Vec<Expr>)>>;
    fn found(e: &Expr) -> bool {
        let mut any = false;
        crate::value::walk(e, &mut |x| {
            any |= matches!(&x.kind, ExprKind::Call(n, _) if n == "#bytes");
            true
        });
        any
    }
    fn spell(e: &mut Expr) {
        if !found(e) {
            return;
        }
        *e = rebuild(e, &|x| {
            let ExprKind::Call(n, bytes) = &x.kind else { return None };
            if n != "#bytes" {
                return None;
            }
            let mut s = Expr { line: x.line, kind: ExprKind::Call("#nil".into(), vec![]) };
            for b in bytes {
                s = Expr { line: x.line, kind: ExprKind::Call("#push".into(), vec![s, b.clone()]) };
            }
            Some(s)
        });
    }
    fn lift(e: &mut Expr, fname: &str, count: &std::cell::Cell<usize>, made: &Made) {
        if !found(e) {
            return;
        }
        *e = rebuild(e, &|x| {
            let ExprKind::Call(n, bytes) = &x.kind else { return None };
            if n != "#bytes" {
                return None;
            }
            let name = format!("pel_lit_{fname}_{}", count.get());
            count.set(count.get() + 1);
            made.borrow_mut().push((name.clone(), bytes.clone()));
            let num = |v: usize| Box::new(Expr { line: x.line, kind: ExprKind::Num(v as i128) });
            Some(match bytes.is_empty() {
                true => Expr { line: x.line, kind: ExprKind::Part(name, num(0), num(0), false) },
                false => Expr { line: x.line, kind: ExprKind::Var(name) },
            })
        });
    }
    fn go(body: &mut Vec<Stmt>, fname: &str, count: &std::cell::Cell<usize>, all: &mut Vec<(String, usize, u32)>) -> Res<()> {
        let mut i = 0;
        while i < body.len() {
            let line = body[i].line;
            let made: Made = Default::default();
            match &mut body[i].kind {
                StmtKind::Let(_, x, _, e) => {
                    if matches!(&e.kind, ExprKind::Call(n, _) if n == "#bytes") {
                        return Err(format!("line {line}: a byte string cannot be given the name {x} yet: write it where it is used"));
                    }
                    lift(e, fname, count, &made);
                }
                StmtKind::Assign(_, e) | StmtKind::Return(e) => lift(e, fname, count, &made),
                StmtKind::Store(_, at, e) => {
                    lift(at, fname, count, &made);
                    lift(e, fname, count, &made);
                }
                StmtKind::Call(_, args) => args.iter_mut().for_each(|a| lift(a, fname, count, &made)),
                StmtKind::If(c, yes, no) => {
                    lift(c, fname, count, &made);
                    go(yes, fname, count, all)?;
                    go(no, fname, count, all)?;
                }
                StmtKind::Match(e, arms) => {
                    lift(e, fname, count, &made);
                    for (_, b) in arms.iter_mut() {
                        go(b, fname, count, all)?;
                    }
                }
                StmtKind::While(c, invs, dec, b) => {
                    if found(c) {
                        return Err(format!("line {line}: a byte string cannot be in a loop condition"));
                    }
                    invs.iter_mut().for_each(spell);
                    spell(dec);
                    go(b, fname, count, all)?;
                }
                StmtKind::Assert(e) => spell(e),
                _ => {}
            }
            let mut fill = vec![];
            for (name, bytes) in made.into_inner() {
                all.push((name.clone(), bytes.len(), line));
                for (j, b) in bytes.into_iter().enumerate() {
                    let at = Expr { line, kind: ExprKind::Num(j as i128) };
                    fill.push(Stmt { line, kind: StmtKind::Store(name.clone(), at, b) });
                }
            }
            let n = fill.len();
            body.splice(i..i, fill);
            i += n + 1;
        }
        Ok(())
    }
    for item in items.iter_mut() {
        if let Item::Spec(s) = item {
            spell(&mut s.body);
            s.measure.iter_mut().for_each(spell);
        }
        let Item::Fn(f) = item else { continue };
        let line = f.line;
        f.requires.iter_mut().chain(f.ensures.iter_mut()).for_each(spell);
        let Some(body) = f.body.as_mut() else { continue };
        let count = std::cell::Cell::new(0);
        let mut all = vec![];
        go(body, &f.name, &count, &mut all)?;
        for (name, n, at) in all.into_iter().rev() {
            if n > 4000 {
                return Err(format!("line {at}: a byte string of more than 4000 bytes"));
            }
            crate::flat::array(line, &name, "", 0);
            body.insert(0, Stmt { line, kind: StmtKind::Array(name, n.max(1), false) });
        }
    }
    Ok(())
}

pub(crate) fn guard_arm_ends(items: &mut [Item]) {
    fn names(e: &Expr, out: &mut Vec<String>) {
        crate::value::walk(e, &mut |x| {
            if let ExprKind::Var(v) | ExprKind::Old(v) | ExprKind::Part(v, ..) = &x.kind {
                out.push(v.clone());
            }
            true
        });
    }
    fn calls(e: &Expr) -> bool {
        let mut found = false;
        crate::value::walk(e, &mut |x| {
            found |= matches!(x.kind, ExprKind::Call(..));
            true
        });
        found
    }
    fn touched(e: &Expr, out: &mut Vec<String>) {
        if calls(e) {
            names(e, out);
        }
    }
    fn set(body: &[Stmt], out: &mut Vec<String>, lent: &mut Vec<String>) {
        for s in body {
            match &s.kind {
                StmtKind::Let(_, x, _, e) | StmtKind::Assign(x, e) => {
                    out.push(x.clone());
                    touched(e, lent);
                }
                StmtKind::Store(x, i, e) => {
                    out.push(x.clone());
                    touched(i, lent);
                    touched(e, lent);
                }
                StmtKind::Array(x, ..) => out.push(x.clone()),
                StmtKind::If(c, a, b) => {
                    touched(c, lent);
                    set(a, out, lent);
                    set(b, out, lent);
                }
                StmtKind::While(c, _, _, b) => {
                    touched(c, lent);
                    set(b, out, lent);
                }
                StmtKind::Match(e, arms) => {
                    touched(e, lent);
                    arms.iter().for_each(|(_, b)| set(b, out, lent));
                }
                StmtKind::Call(_, args) => args.iter().for_each(|a| names(a, lent)),
                StmtKind::Return(e) => touched(e, lent),
                _ => {}
            }
        }
    }
    fn held(e: &Expr, out: &mut Vec<String>) {
        crate::value::walk(e, &mut |x| {
            match &x.kind {
                ExprKind::Index(a, _) | ExprKind::Len(a) => {
                    if let ExprKind::Var(v) | ExprKind::Old(v) = &a.kind {
                        out.push(v.clone());
                    }
                }
                ExprKind::Part(v, ..) => out.push(v.clone()),
                _ => {}
            }
            true
        });
    }
    fn under(when: &Expr, fact: &mut Expr) {
        if let ExprKind::Bin("&&", same, rest) = &mut fact.kind {
            if matches!(&same.kind, ExprKind::Bin("==", a, b) if a == b) {
                return under(when, rest);
            }
        }
        let line = fact.line;
        let then = std::mem::replace(fact, Expr { line, kind: ExprKind::Bool(true) });
        *fact = Expr { line, kind: ExprKind::Bin("==>", Box::new(when.clone()), Box::new(then)) };
    }
    fn go(body: &mut [Stmt], guards: Option<&[Expr]>) {
        for s in body.iter_mut() {
            let line = s.line;
            match &mut s.kind {
                StmtKind::If(c, yes, no) => {
                    let (mut read, mut slices, mut written, mut lent) = (vec![], vec![], vec![], vec![]);
                    names(c, &mut read);
                    held(c, &mut slices);
                    set(yes, &mut written, &mut lent);
                    set(no, &mut written, &mut lent);
                    let stable = !calls(c) && !read.iter().any(|v| written.contains(v)) && !slices.iter().any(|v| lent.contains(v));
                    let with = |extra: Expr| guards.filter(|_| stable).map(|g| g.iter().cloned().chain([extra]).collect::<Vec<_>>());
                    let (pos, neg) = (with(c.clone()), with(Expr { line, kind: ExprKind::Not(Box::new(c.clone())) }));
                    go(yes, pos.as_deref());
                    go(no, neg.as_deref());
                }
                StmtKind::While(_, _, _, b) => go(b, Some(&[])),
                StmtKind::Match(_, arms) => arms.iter_mut().for_each(|(_, b)| go(b, None)),
                _ => {}
            }
        }
        let Some(guards) = guards.filter(|g| !g.is_empty()) else { return };
        for s in body.iter_mut().rev() {
            let StmtKind::Assert(fact) = &mut s.kind else { break };
            let line = s.line;
            let mut when = guards[0].clone();
            for g in &guards[1..] {
                when = Expr { line, kind: ExprKind::Bin("&&", Box::new(when), Box::new(g.clone())) };
            }
            under(&when, fact);
        }
    }
    for i in items.iter_mut() {
        if let Item::Fn(f) = i {
            if f.reads.is_some() || f.writes {
                if let Some(body) = f.body.as_mut() {
                    go(body, Some(&[]));
                }
            }
        }
    }
}

pub(crate) fn lemma_calls(items: &mut [Item], lemmas: &[FnDef]) -> Res<()> {
    fn entry(name: &str, label: &str, line: u32, clauses: &[Expr], inputs: &[(String, Type)]) -> Res<Expr> {
        let mut choices = clauses.iter().enumerate().filter(|(i, _)| {
            crate::syntax::label(name, "ensures", 0, i + 1).as_deref() == Some(label)
        });
        let Some((_, Expr { kind: ExprKind::Bin("==>", guard, _), .. })) = choices.next() else {
            return Err(format!("line {line}: under needs a named implication in ensures, got {label}"));
        };
        if choices.next().is_some() {
            return Err(format!("line {line}: ambiguous postcondition {label}"));
        }
        let param = |var: &str| inputs.iter().find(|(p, _)| p == var).map(|(_, t)| t);
        let guard = rebuild(guard, &|e| {
            let ExprKind::Len(x) = &e.kind else { return None };
            let ExprKind::Var(v) = &x.kind else { return None };
            if !matches!(param(v), Some(Type::Slice(true, ..))) {
                return None;
            }
            let old = Expr { line: x.line, kind: ExprKind::Old(v.clone()) };
            Some(Expr { line: e.line, kind: ExprKind::Len(Box::new(old)) })
        });
        fn stable(e: &Expr, inputs: &[(String, Type)], bound: &[&str]) -> bool {
            let input = |v: &str| bound.contains(&v) || inputs.iter().any(|(p, t)| p == v && !matches!(t, Type::Slice(true, ..)));
            let go = |x: &Expr| stable(x, inputs, bound);
            match &e.kind {
                ExprKind::Num(_) | ExprKind::Bool(_) => true,
                ExprKind::Var(v) => input(v),
                ExprKind::Old(v) => inputs.iter().any(|(p, _)| p == v),
                ExprKind::Part(v, a, b, _) => input(v) && go(a) && go(b),
                ExprKind::Len(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) | ExprKind::Not(a) => go(a),
                ExprKind::Bin(_, a, b) | ExprKind::Index(a, b) => go(a) && go(b),
                ExprKind::Call(_, args) | ExprKind::Make(_, _, args) => args.iter().all(go),
                ExprKind::If(t, a, b) => go(t) && go(a) && go(b),
                ExprKind::Match(x, arms) => go(x) && arms.iter().all(|(pat, body)| {
                    let mut inner = bound.to_vec();
                    inner.extend(pat.binds.iter().map(String::as_str));
                    stable(body, inputs, &inner)
                }),
                ExprKind::Quant(_, v, lo, hi, body) => {
                    let mut inner = bound.to_vec();
                    inner.push(v);
                    go(lo) && go(hi) && stable(body, inputs, &inner)
                }
            }
        }
        if !stable(&guard, inputs, &[]) {
            return Err(format!("line {line}: under {label} needs a condition on entry values, use old for mutable slices"));
        }
        Ok(guard)
    }
    fn go(
        body: &mut [Stmt],
        lemmas: &[FnDef],
        name: &str,
        clauses: &[Expr],
        inputs: &[(String, Type)],
        views: &[(String, u8, String)],
        scope: Option<&[String]>,
    ) -> Res<()> {
        for s in body {
            let mut guard = None;
            if let StmtKind::Call(g, args) = &mut s.kind {
                if let Some((label, target)) = g.strip_prefix("#under:").and_then(|g| g.split_once(':')) {
                    guard = Some(entry(name, label, s.line, clauses, inputs)?);
                    s.kind = match target {
                        "#assert" => StmtKind::Assert(args[0].clone()),
                        f if lemmas.iter().any(|d| d.name == f) => StmtKind::Call(f.to_string(), std::mem::take(args)),
                        _ => return Err(format!("line {}: under cannot call executable function {target}", s.line)),
                    };
                }
            }
            match &mut s.kind {
                StmtKind::If(_, a, b) => {
                    go(a, lemmas, name, clauses, inputs, views, scope)?;
                    go(b, lemmas, name, clauses, inputs, views, scope)?;
                }
                StmtKind::While(_, _, _, b) => go(b, lemmas, name, clauses, inputs, views, scope)?,
                StmtKind::Match(_, arms) => {
                    for (_, b) in arms {
                        go(b, lemmas, name, clauses, inputs, views, scope)?;
                    }
                }
                StmtKind::Call(g, args) => {
                    if let Some(d) = lemmas.iter().find(|d| d.name == *g) {
                        if scope.is_some_and(|names| !names.contains(g)) {
                            return Err(format!("line {}: the proof of {name} calls {g}, which is missing from its using clause", s.line));
                        }
                        let fact = instance(d, args, s.line)?;
                        let needed = match &fact.kind {
                            ExprKind::Bin("==>", when, _) if guard.is_some() && !d.requires.is_empty() => Some(when.clone()),
                            _ => None,
                        };
                        let mut shape = vec![];
                        let first = induction_on(d);
                        let first = first.as_deref();
                        let mut order: Vec<usize> = (0..d.params.len().min(args.len())).collect();
                        order.sort_by_key(|i| Some(d.params[*i].0.as_str()) != first);
                        let params: Vec<(String, Type)> = order.iter().map(|i| d.params[*i].clone()).collect();
                        let args: Vec<Expr> = order.iter().map(|i| args[*i].clone()).collect();
                        for ((_, ty), a) in params.iter().zip(args.iter()) {
                            match (ty, &a.kind) {
                                (Type::Slice(..), ExprKind::Var(x)) => shape.push(Some(format!("s_{x}"))),
                                (Type::Slice(..), ExprKind::Old(x)) => shape.push(Some(format!("=s_{x}"))),
                                (Type::Slice(..), _) => shape.push(None),
                                _ => shape.push(None),
                            }
                        }
                        let mut fact = fact;
                        let slices = d.params.iter().any(|(_, ty)| matches!(ty, Type::Slice(..)));
                        let plain: Vec<&Expr> = params.iter().zip(args.iter()).filter(|((_, ty), _)| !matches!(ty, Type::Slice(..))).map(|(_, a)| a).collect();
                        if slices && !d.trusted && !plain.is_empty() && !crate::observation::mentions(&fact)
                            && !uses_view(&fact, |v| views.iter().any(|(x, _, _)| x == v)) {
                            let line = s.line;
                            for a in plain.iter().rev() {
                                let same = Expr { line, kind: ExprKind::Bin("==", Box::new((*a).clone()), Box::new((*a).clone())) };
                                fact = Expr { line, kind: ExprKind::Bin("&&", Box::new(same), Box::new(fact)) };
                            }
                            for ((_, ty), slot) in params.iter().zip(shape.iter_mut()) {
                                if matches!(ty, Type::Slice(..)) && slot.is_none() {
                                    *slot = Some("?".to_string());
                                }
                            }
                            shape.push(Some("+".to_string()));
                        }
                        let row = (name.to_string(), s.line, if d.trusted { format!("={}", d.name) } else { d.name.clone() }, !d.requires.is_empty(), shape);
                        if let Some(pre) = needed {
                            fact = Expr { line: s.line, kind: ExprKind::Bin("&&", pre, Box::new(fact)) };
                        }
                        s.kind = StmtKind::Assert(fact);
                        let mut list = CALLED.lock().unwrap_or_else(|e| e.into_inner());
                        if !list.contains(&row) {
                            list.push(row);
                        }
                    }
                }
                _ => {}
            }
            if let Some(when) = guard {
                let StmtKind::Assert(fact) = &mut s.kind else { return no(s.line, "an unexpanded proof call") };
                let yes = Expr { line: s.line, kind: ExprKind::Bool(true) };
                let value = std::mem::replace(fact, yes.clone());
                *fact = Expr { line: s.line, kind: ExprKind::If(Box::new(when), Box::new(value), Box::new(yes)) };
            }
        }
        Ok(())
    }
    for item in items {
        if let Item::Fn(f) = item {
            if let (false, Some(body)) = (f.ghost, &mut f.body) {
                go(body, lemmas, &f.name, &f.ensures, &f.params, &f.views, f.proof_scope.as_deref())?;
            }
        }
    }
    Ok(())
}

type Rendered = HashMap<String, (SpecDef, bool, Arc<str>)>;

pub(crate) struct Definitions {
    types: Vec<crate::syntax::TypeDef>,
    frames: Vec<String>,
    rendered: Rendered,
}

impl Definitions {
    pub(crate) fn take(items: &[Item]) -> Option<Self> {
        let names: std::collections::HashSet<_> = items.iter().filter_map(|i| match i {
            Item::Spec(d) => Some(d.name.as_str()),
            _ => None,
        }).collect();
        let mut rendered = RENDERED.with_borrow_mut(std::mem::take);
        rendered.retain(|k, _| names.contains(k.as_str()));
        if rendered.is_empty() || rendered.values().map(|(_, _, s)| s.len()).sum::<usize>() > 8 << 20 {
            return None;
        }
        Some(Self { types: crate::spectype::declared(), frames: framed_names(), rendered })
    }

    pub(crate) fn install(self) {
        if self.types == crate::spectype::declared() && self.frames == framed_names() {
            RENDERED.with_borrow_mut(|v| *v = self.rendered);
        }
    }
}

thread_local! {
    static RENDERED: std::cell::RefCell<Rendered> = std::cell::RefCell::default();
}

pub(crate) fn clear_specs() {
    RENDERED.with(|cache| cache.borrow_mut().clear());
}

pub(crate) fn spec_fn(d: &SpecDef) -> Res<Arc<str>> {
    if OPEN.with(|o| !o.borrow().is_empty()) {
        return render_spec(d).map(Arc::from);
    }
    let compact = COMPACT_UPDATES.load(std::sync::atomic::Ordering::Relaxed);
    RENDERED.with(|cache| {
        if let Some((decl, mode, text)) = cache.borrow().get(&d.name) {
            if *mode == compact && decl == d {
                return Ok(text.clone());
            }
        }
        let text: Arc<str> = render_spec(d)?.into();
        cache.borrow_mut().insert(d.name.clone(), (d.clone(), compact, text.clone()));
        Ok(text)
    })
}

fn render_spec(d: &SpecDef) -> Res<String> {
    if let Some(m) = &d.measure {
        return recursive(d, m);
    }
    let (mut scope, mut list) = (Scope::new(), String::new());
    for (x, ty) in &d.params {
        match ty {
            Type::Slice(false, t, _) if t == "u8" || t == "u64" => {
                scope.insert(x.clone(), Place::Slice(0, sq_at(x)));
                list += &format!(" (s_{x}:seq)");
            }
            Type::Name(t, None) if crate::spectype::value_type(t) => {
                scope.insert(x.clone(), Place::Logic);
                list += &format!(" (v_{x}:{})", crate::spectype::hol(t));
            }
            _ => return no(d.line, &format!("the type of {x}")),
        }
    }
    if scope.len() != d.params.len() {
        return no(d.line, "parameter names that clash");
    }
    let body = spec(&d.body, &scope, false)?;
    Ok(format!("define spec_{}{list} =\n  {body};\n\n", d.name))
}

#[derive(Default)]
pub(crate) struct Signature {
    pub(crate) wide: Vec<usize>,
    pub(crate) args: Vec<String>,
    pub(crate) list: String,
    pub(crate) facts: Vec<String>,
    pub(crate) frame: Vec<String>,
    pub(crate) start: Vec<String>,
    pub(crate) entry: Vec<String>,
    pub(crate) entry_start: Vec<String>,
    pub(crate) memory: Vec<String>,
    pub(crate) actual: Vec<String>,
    pub(crate) shared: Vec<usize>,
    pub(crate) unique: Vec<usize>,
    pub(crate) numbers: Vec<usize>,
    pub(crate) before: Scope,
    pub(crate) inside: Scope,
    pub(crate) after: Scope,
    pub(crate) next: usize,
}

pub(crate) const HALF: &str = "9223372036854775808";

pub(crate) fn fits(wide: bool) -> &'static str {
    match wide {
        true => "1152921504606846976",
        false => HALF,
    }
}

pub(crate) fn signature(f: &FnDef) -> Res<Signature> {
    let mut g = Signature::default();
    for (x, ty) in &f.params {
        let n = g.next;
        if g.before.contains_key(x) {
            return no(f.line, "parameter names that clash");
        }
        match ty {
            Type::Slice(unique, t, _) if t == "u8" || t == "u64" => {
                let m = n + 1;
                let wide = t == "u64";
                if wide {
                    g.wide.push(n);
                }
                let (bound, scale) = if wide { ("WORD", "8 * ") } else { ("256", "") };
                let (v, len) = (sq_at(x), sq_len(x));
                let place = |text: String| match unique {
                    true => Place::Unique(n, text),
                    false => Place::Slice(n, text),
                };
                g.before.insert(x.clone(), place(v.clone()));
                let (now, then) = match unique {
                    true => (format!("(a {n})"), format!("(sq_at t_{x})")),
                    false => (v.clone(), v.clone()),
                };
                g.inside.insert(x.clone(), place(now));
                g.after.insert(x.clone(), place(then));
                g.list += &format!(" (s_{x}:seq)");
                g.facts.push(format!("{len} < WORD /\\ (!i. i < {len} ==> {v} i < {bound})"));
                g.frame.push(format!("l {n} = {len}"));
                g.start.extend([format!("l {n} = {len}"), format!("a {n} = {v}")]);
                g.entry_start.extend([format!("l {n} = r {m}"), format!("a {n} = view r h {n}")]);
                g.entry.push(format!("r {n} + {scale}r {m} < WORD"));
                g.memory.push(format!("(!i. i < r {m} ==> R (r {n} + i))"));
                g.memory.push(format!("(!i. i < r {m} ==> h (r {n} + i) < 256)"));
                g.actual.push(format!("(sq_of (r {m}) (view r h {n}))"));
                match unique {
                    true => {
                        g.memory.push(format!("(!i. i < r {m} ==> W (r {n} + i))"));
                        g.unique.push(n);
                    }
                    false => {
                        g.frame.push(format!("a {n} = {v}"));
                        g.shared.push(n);
                    }
                }
                g.args.push(format!("s_{x}"));
                g.next += 2;
            }
            Type::Name(t, None) if limit(t).is_some() => {
                let bound = limit(t).unwrap_or_default();
                for scope in [&mut g.before, &mut g.inside, &mut g.after] {
                    scope.insert(x.clone(), Place::Param(n));
                }
                g.list += &format!(" (v_{x}:num)");
                g.facts.push(format!("v_{x} < {bound}"));
                g.frame.push(format!("s {n} = v_{x}"));
                g.start.push(format!("s {n} = v_{x}"));
                g.entry_start.push(format!("s {n} = r {n}"));
                g.entry.push(format!("r {n} < {bound}"));
                g.actual.push(format!("(r {n})"));
                g.numbers.push(n);
                g.args.push(format!("v_{x}"));
                g.next += 1;
            }
            _ => return no(f.line, &format!("the type of {x}")),
        }
    }
    let ghosts = crate::observation::ghosts(f);
    for (name, off, at) in &f.views {
        if g.before.contains_key(name) || ["read", "write", "stderr"].contains(&name.as_str()) || f.views.iter().filter(|v| &v.0 == name).count() != 1 || ghosts.contains(name) {
            return no(f.line, &format!("the file view {name} takes a name that is already used"));
        }
        let result = f.result.as_ref().is_some_and(|r| &r.0 == at && matches!(&r.1, Type::Name(n, _) if n == "usize"));
        if at != "#any" && at != "#all" && at.parse::<u64>().is_err() && !matches!(g.before.get(at), Some(Place::Param(_))) && !result && !ghosts.contains(at) {
            return no(f.line, &format!("the file of the view {name} is a number, a usize parameter, the usize result or a new name"));
        }
        let hidden = Place::Chain(format!("{off}:{at}"));
        g.before.insert(format!("#view:{name}"), hidden.clone());
        g.inside.insert(format!("#view:{name}"), hidden);
    }
    Ok(g)
}

pub(crate) fn function(items: &[Item], f: &FnDef, leaf: bool) -> Res<(String, Option<usize>)> {
    let name = &format!("pel_{}", f.name);
    let g = signature(f)?;
    let _opened = set_open(items);
    set_wide(&g.wide);
    let body = f.body.as_ref().ok_or_else(|| format!("{} has no body", f.name))?;
    let mut after = g.after.clone();
    let result = match &f.result {
        None => None,
        Some((x, Type::Name(t, None))) if !after.contains_key(x) => {
            after.insert(x.clone(), Place::Logic);
            Some((x, t.as_str()))
        }
        _ => return no(f.line, "the result"),
    };
    let truth = matches!(result, Some((_, "bool")));
    if !truth && result.is_some_and(|(_, t)| limit(t).is_none()) {
        return no(f.line, "the result type");
    }
    if f.ghost || f.measure.is_some() {
        return no(f.line, "this function");
    }
    let clauses = |list: &[Expr], scope: &Scope| -> Res<String> {
        let parts: Res<Vec<_>> = list.iter().map(|e| spec(e, scope, false)).collect();
        Ok(join(&parts?, "/\\", "T"))
    };
    let (requires, ensures) = (clauses(&f.requires, &g.before)?, clauses(&f.ensures, &after)?);
    let reg = g.next;
    let early = match body.split_last() {
        Some((last, rest)) if matches!(last.kind, StmtKind::Return(_)) => rest.iter().any(may_return),
        _ => body.iter().any(may_return),
    };
    let after_args = |args: &[String], fresh: &str| -> String {
        let mut out = args.join(" ");
        if !g.unique.is_empty() {
            out += &format!(" {fresh}");
        }
        out
    };
    let holds = |args: &[String], fresh: &str, value: &str| -> String {
        let args = after_args(args, fresh);
        match result {
            None => format!("{name}_ensures {args}"),
            Some((_, "bool")) => {
                format!("{name}_ensures {args} ({value} = 1) /\\ ({value} = 0 \\/ {value} = 1)")
            }
            Some((_, "usize")) => format!("{name}_ensures {args} {value}"),
            Some((_, t)) => {
                format!("{name}_ensures {args} {value} /\\ {value} < {}", limit(t).unwrap_or("0"))
            }
        }
    };
    let every: Vec<String> = f
        .params
        .iter()
        .filter_map(|(x, _)| match g.before.get(x) {
            Some(Place::Unique(n, _)) => Some(format!("(sq_of {} (a {n}))", sq_len(x))),
            _ => None,
        })
        .collect();
    let finish = |args: &[String], len: &str| -> String {
        match g.unique.first() {
            Some(_) if every.len() >= 2 => holds(args, &every.join(" "), &format!("(s {reg})")),
            Some(n) => holds(args, &format!("(sq_of {len} (a {n}))"), &format!("(s {reg})")),
            None => holds(args, "", &format!("(s {reg})")),
        }
    };
    if !leaf && !g.shared.is_empty() && !g.unique.is_empty() {
        return no(f.line, "a & slice next to a &mut slice outside a module");
    }
    let unique_len = f.params.iter().find(|(_, t)| matches!(t, Type::Slice(true, ..)));
    let first_len = f.params.iter().find(|(_, t)| matches!(t, Type::Slice(..)));
    let len_of = unique_len.or(first_len).map(|(x, _)| sq_len(x)).unwrap_or_default();
    let post = finish(&g.args, &len_of);
    let quick = match g.unique.first() {
        Some(_) if every.len() >= 2 => post.clone(),
        Some(n) => holds(&g.args, &format!("(sq_of {len_of} (a {n}))"), &format!("(s {reg})")),
        None => post.clone(),
    };
    let mut lower = Lower {
        items,
        depth: 0,
        scope: g.inside.clone(),
        next: reg,
        result: reg,
        done: None,
        truth,
        frame: g.frame.clone(),
        post: post.clone(),
        quick,
        peak: 0,
        stops: vec![],
        nest: 0,
        cells: None,
        pool: None,
        wide: None,
        deep: false,
    };
    lower.fresh(f.line)?;
    if early {
        lower.done = Some(lower.fresh(f.line)?);
    }
    let mut code = lower.block(body, &[])?;
    if let Some(done) = lower.done {
        code = format!("(Seq (Assign {done} (Lit 0))\n  {code})");
    }
    code = format!("(Seq (Assign {reg} (Lit 0))\n  {code})");
    let slices: Vec<String> =
        g.shared.iter().chain(&g.unique).map(|n| format!("x = {n}")).collect();
    let mut perms = "(\\y. Dead)".to_string();
    for n in &g.unique {
        perms = format!("(UPDATE {perms} {n} Unique)");
    }
    for n in &g.shared {
        perms = format!("(UPDATE {perms} {n} Shared)");
    }
    let mut result_binders = String::new();
    for (x, ty) in &f.params {
        if matches!(ty, Type::Slice(true, ..)) {
            result_binders += &format!(" (t_{x}:seq)");
        }
    }
    if let Some((x, _)) = result {
        result_binders += &format!(" (v_{x}:{})", if truth { "bool" } else { "num" });
    }
    let (args, list) = (g.args.join(" "), &g.list);
    let mut out = String::new();
    let mut add = |text: String| {
        out += &text;
        out += "\n\n";
    };
    if !leaf {
        add(format!("define {name}_requires{list} =\n  {requires};"));
        add(format!("define {name}_ensures{list}{result_binders} =\n  {ensures};"));
    }
    add(format!("define {name}_com{list} =\n  {code};"));
    add(format!("define {name}_perms = {perms};"));
    add(format!("define {name}_slices x = ({});", if slices.is_empty() { "F".to_string() } else { slices.join(" \\/ ") }));
    add(format!(
        "evaluate {name}_code {name}_compiled = func ({name}_com {args}) {reg}\n  \
         [func_def, {name}_com_def, back_diff, WORD_def];"
    ));
    add(format!(
        "compute {name}_machine = assemble {name}_code [{name}_code_def, Low_def, Lsri_def, Lsli_def, Addw_def, Fmd_def, Fmx_def, Fad_def, Fml_def, split_word_def];"
    ));
    add(format!("evaluate {name}_size {name}_sized = size {name}_code [size_block, {name}_code_def];"));
    let decode = DECODE;
    add(format!(
        "theorem {name}_installed: !mem p.\n  aligned p /\\ loaded {name}_machine mem p ==> \
         installed {name}_code (fetch mem) p\nproof\n  unfold [{name}_machine_def, {name}_code_def]\n  \
         repeat {{\n    {decode}\n  }}\n  \
         intro; apply load_nil >> assumption\nqed"
    ));
    Ok((out, lower.done))
}

#[cfg(test)]
mod guards {
    use super::*;

    fn check(clauses: &str, body: &str) -> Res<Vec<Item>> {
        let code = format!("pub fn select(h: &mut [u64], x: usize) -> (r: usize) ensures {clauses} {{ under valid {{ {body} }} return x; }}");
        let mut items = crate::syntax::parse(&code)?;
        lemma_calls(&mut items, &[])?;
        Ok(items)
    }

    #[test]
    fn guards_are_explicit_and_local_to_the_current_source() -> Res<()> {
        let source = "valid: h.len() == 1 && old(h)[0] == 0 ==> r == x";
        let items = check(source, "assert x == x;")?;
        let Item::Fn(f) = &items[0] else { panic!() };
        let StmtKind::Assert(Expr { kind: ExprKind::If(guard, _, yes), .. }) = &f.body.as_ref().unwrap()[0].kind else { panic!() };
        assert!(matches!(yes.kind, ExprKind::Bool(true)));
        assert!(crate::value::walk(guard, &mut |e| !matches!(&e.kind, ExprKind::Var(v) if v == "h")));
        check("valid: (forall i in 0..x: i < x) ==> r == x", "assert x == x;")?;
        assert!(check("x == 0 ==> r == x", "assert x == 0;").unwrap_err().contains("named implication"));
        assert!(check("valid: r == x", "assert x == x;").unwrap_err().contains("named implication"));
        assert!(check("valid: x == 0 ==> r == x, valid: x == 1 ==> r == x", "assert x == x;").unwrap_err().contains("ambiguous"));
        Ok(())
    }

    #[test]
    fn guards_cannot_depend_on_results_or_mutate_the_program() {
        for condition in ["r == 0", "h[0] == 1"] {
            let expr = format!("valid: {condition} ==> r == x");
            assert!(check(&expr, "assert x == 0;").unwrap_err().contains("entry values"));
        }
        let expr = "valid: x == 0 ==> r == x";
        for statement in ["", "return 0;", "let k = x;", "h[0] = 0;", "run(x);"] {
            assert!(check(expr, statement).is_err(), "{statement}");
        }
    }
}

#[cfg(test)]
mod homes {
    use super::*;

    #[test]
    fn later_locals_use_the_saved_registers_only_when_allowed() {
        for name in 0..10 {
            assert_eq!(home(name, false), Some(name));
            assert_eq!(home(name, true), Some(name));
        }
        for name in 10..40 {
            assert_eq!(home(name, false), None);
        }
        assert_eq!((10..20).map(|n| home(n, true)).collect::<Vec<_>>(), (19..29).map(Some).collect::<Vec<_>>());
        assert_eq!(home(20, true), None);
    }

    #[test]
    fn a_wide_home_is_recorded_until_the_next_request() {
        set_high(true);
        assert!(high() && !high_used());
        HIGH.with(|h| h.set((true, true)));
        assert!(high_used());
        set_high(false);
        assert!(!high() && !high_used());
    }
}

#[cfg(test)]
mod copies {
    use super::*;

    fn expr(kind: ExprKind) -> Expr {
        Expr { line: 1, kind }
    }

    fn var(name: &str) -> Expr {
        expr(ExprKind::Var(name.to_string()))
    }

    #[test]
    fn chains_keep_the_source_register_and_contract_name() -> Res<()> {
        let mut scope = Scope::from([("input".into(), Place::Param(5))]);
        let entry = copied(&var("input"), &scope).unwrap();
        scope.insert("saved".into(), entry);
        let alias = copied(&var("saved"), &scope).unwrap();
        scope.insert("alias".into(), alias);
        assert!(fixed(&var("alias"), &scope));
        assert_eq!(number(&var("alias"), &scope)?, "(Var 5)");
        assert_eq!(spec(&var("alias"), &scope, false)?, "v_input");
        Ok(())
    }

    #[test]
    fn only_small_unsigned_literals_are_rematerialized() -> Res<()> {
        let mut scope = Scope::new();
        for n in [0, 65535] {
            let constant = copied(&expr(ExprKind::Num(n)), &scope).unwrap();
            scope.insert("local".into(), constant);
            assert!(matches!(copied(&var("local"), &scope), Some(Place::Literal(k)) if k == n));
            assert_eq!(number(&var("local"), &scope)?, format!("(Lit {n})"));
            assert_eq!(spec(&var("local"), &scope, false)?, n.to_string());
        }
        for n in [-1, 65536, i128::MAX] {
            assert!(copied(&expr(ExprKind::Num(n)), &scope).is_none());
        }
        Ok(())
    }

    #[test]
    fn mutable_and_computed_sources_require_a_snapshot() {
        let mut scope = Scope::new();
        assert!(copied(&var("x"), &scope).is_none());
        for place in [
            Place::Local(3), Place::Cell(2, 4), Place::Slice(0, "h".into()),
            Place::Unique(1, "h".into()), Place::Value("(Var 4)".into()),
            Place::Logic, Place::Truth(6),
        ] {
            scope.insert("x".into(), place);
            assert!(copied(&var("x"), &scope).is_none());
        }
        assert!(copied(&expr(ExprKind::Call("f".into(), vec![])), &scope).is_none());
    }
}

#[cfg(test)]
mod definitions {
    use super::*;

    fn input() -> Res<Vec<Item>> {
        crate::syntax::parse("spec fn beyond(x: nat) -> nat { x + 1 }")
    }

    fn first(items: &[Item]) -> Res<Arc<str>> {
        let Item::Spec(d) = &items[0] else { panic!() };
        spec_fn(d)
    }

    #[test]
    fn exact_declarations_can_move_between_requests() -> Res<()> {
        let items = input()?;
        let one = first(&items)?;
        let cache = Definitions::take(&items).unwrap();
        assert!(Definitions::take(&items).is_none());
        std::thread::spawn(move || {
            cache.install();
            assert!(Arc::ptr_eq(&one, &first(&items)?));
            let other = crate::syntax::parse("spec fn beyond(x: nat) -> nat { x + 2 }")?;
            assert_ne!(one, first(&other)?);
            assert_eq!(one, first(&items)?);
            Ok(())
        }).join().unwrap()
    }

    #[test]
    fn frames_types_and_local_names_limit_rendered_definitions() -> Res<()> {
        let items = input()?;
        let one = first(&items)?;
        assert!(Definitions::take(&[]).is_none());
        assert!(!Arc::ptr_eq(&one, &first(&items)?));
        let cache = Definitions::take(&items).unwrap();
        extend_framed(&["different".into()]);
        cache.install();
        assert!(Definitions::take(&items).is_none());
        first(&items)?;
        let cache = Definitions::take(&items).unwrap();
        crate::spectype::declare(&crate::syntax::TypeDef {
            line: 1, name: "Extra".into(), params: Vec::new(), variants: vec![("Z".into(), vec![])],
        });
        cache.install();
        assert!(Definitions::take(&items).is_none());
        Ok(())
    }
}

#[cfg(test)]
mod arm_tests {
    use super::*;

    #[test]
    fn a_status_array_moves_to_the_top() {
        let src = "pub fn f(a: usize) -> (r: usize) {\n    let mut i: usize = 0;\n    while i < a\n        invariant i <= a\n        decreases a - i\n    {\n        i = i + 1;\n    }\n    return i;\n}\n";
        let mut p = crate::syntax::lits(src).unwrap();
        {
            let Item::Fn(f) = &mut p[0] else { panic!() };
            let body = f.body.as_mut().unwrap();
            let StmtKind::While(_, _, _, inner) = &mut body[1].kind else { panic!() };
            inner.insert(0, Stmt { line: 6, kind: StmtKind::Array("pel__outcome_word_3".into(), 2, true) });
            inner.insert(1, Stmt { line: 6, kind: StmtKind::Array("other".into(), 2, true) });
        }
        outcome_slots(&mut p);
        let Item::Fn(f) = &p[0] else { panic!() };
        let body = f.body.as_ref().unwrap();
        assert!(matches!(&body[0].kind, StmtKind::Array(x, 2, true) if x == "pel__outcome_word_3"));
        let StmtKind::While(_, _, _, inner) = &body[2].kind else { panic!() };
        assert!(matches!(&inner[0].kind, StmtKind::Array(x, 2, true) if x == "other"));
        assert_eq!(inner.len(), 2);
    }

    #[test]
    fn two_blocks_side_by_side_share_one_status_array() {
        let src = "pub fn f(a: usize) -> (r: usize) {\n    if a < 1 {\n        return 0;\n    }\n    if a < 2 {\n        return 1;\n    }\n    return a;\n}\n";
        let mut p = crate::syntax::lits(src).unwrap();
        {
            let Item::Fn(f) = &mut p[0] else { panic!() };
            let body = f.body.as_mut().unwrap();
            for k in [0, 1] {
                let StmtKind::If(_, inner, _) = &mut body[k].kind else { panic!() };
                inner.insert(0, Stmt { line: 2, kind: StmtKind::Array("pel__outcome_word_4".into(), 2, true) });
            }
            body.push(Stmt { line: 9, kind: StmtKind::Array("pel__outcome_word_4".into(), 2, true) });
        }
        outcome_slots(&mut p);
        let Item::Fn(f) = &p[0] else { panic!() };
        let body = f.body.as_ref().unwrap();
        assert!(matches!(&body[0].kind, StmtKind::Array(x, 2, true) if x == "pel__outcome_word_4"));
        let count = |list: &[Stmt]| list.iter().filter(|s| matches!(s.kind, StmtKind::Array(..))).count();
        assert_eq!(count(body), 1);
        for s in &body[1..] {
            if let StmtKind::If(_, inner, _) = &s.kind {
                assert_eq!(count(inner), 0);
            }
        }
    }

    #[test]
    fn a_concatenation_lemma_gives_a_rule() {
        let src = "proof fn j(a: &[u8], b: &[u8], c: &[u8])\n    requires c == a.concat(b)\n    ensures c.len() == a.len() + b.len()\n{\n}\n\nproof fn k(a: &[u8], b: &[u8], c: &[u8])\n    requires c == a.concat(b), a.len() > 0\n    ensures c.len() == a.len() + b.len()\n{\n}\n";
        let p = crate::syntax::lits(src).unwrap();
        let Item::Fn(f) = &p[0] else { panic!() };
        assert_eq!(joins(f), Some(("c".to_string(), "a".to_string(), "b".to_string())));
        let Item::Fn(g) = &p[1] else { panic!() };
        assert_eq!(joins(g), Some(("c".to_string(), "a".to_string(), "b".to_string())));
        assert_eq!(join_rules(&[&p]), vec!["rule_j".to_string(), "rule_k".to_string()]);
    }

    #[test]
    fn unary_recursion_has_no_empty_quantifiers_or_function_parameters() -> Res<()> {
        let items = crate::syntax::lits(
            "spec fn zeros(n: nat) -> [u8] decreases n {
                 if n == 0 { [] } else { zeros(n - 1).push(0) }
             }",
        )?;
        let Item::Spec(d) = &items[0] else { panic!() };
        let text = recursive(d, d.measure.as_ref().unwrap())?;
        assert!(text.contains("use num_rec \"SNil\" \"\\(g:seq)"), "{text}");
        assert!(!text.contains("!.") && !text.contains("\"\""), "{text}");
        Ok(())
    }

    #[test]
    fn a_proof_call_keeps_both_slices_in_order() -> Res<()> {
        let src = "proof fn measure(s: &[u8]) ensures s.len() >= 0 {}
            proof fn joined(a: &[u8], b: &[u8]) ensures a.len() >= 0 {
                measure(a.concat(b));
            }";
        let items = crate::syntax::lits(src)?;
        let Item::Fn(f) = &items[1] else { panic!() };
        let proof = lemma(f, "", &[&items])?;
        assert!(proof.contains("lemma_measure \"(sq_cat s_a s_b)\""), "{proof}");
        Ok(())
    }

    #[test]
    fn sequence_arguments_retain_the_spec_term_and_its_type() -> Res<()> {
        let prove = |width: &str, value: &str| -> Res<String> {
            let items = crate::syntax::lits(&format!(
                "spec fn wrapped(a: &[u64]) -> [u64] {{ a }}
                 proof fn measure(a: &[{width}]) ensures a.len() >= 0 {{}}
                 proof fn use_it(a: &[u64]) ensures a.len() >= 0 {{ measure({value}); }}"
            ))?;
            let Item::Fn(f) = &items[2] else { panic!() };
            lemma(f, "", &[&items])
        };
        let proof = prove("u64", "wrapped(wrapped(a))")?;
        assert!(proof.contains("lemma_measure \"(spec_wrapped (spec_wrapped s_a))\""), "{proof}");
        assert!(prove("u8", "wrapped(a)").unwrap_err().contains("element type"));
        assert!(prove("u64", "wrapped(a, a)").unwrap_err().contains("takes 1"));
        assert!(prove("u64", "wrapped(a).len()").is_err());
        Ok(())
    }

    #[test]
    fn matched_sequence_fields_keep_their_element_type() -> Res<()> {
        for ty in ["u8", "u64"] {
            let items = crate::syntax::lits(&format!(
                "spec type Batch {{ Payload([{ty}]) }}
                 spec fn id_words(a: &[u64]) -> [u64] {{ a }}
                 proof fn part(a: &[u64]) ensures a.len() >= 0 {{}}
                 proof fn inspect(b: Batch, bytes: &[u8]) ensures 1 == 1 decreases b {{
                     let s = bytes;
                     match b {{ Batch::Payload(s) => {{ part(id_words(s)); }} }}
                 }}"
            ))?;
            let Item::Fn(f) = &items[3] else { panic!() };
            let typed = crate::spectype::check(&[], &items);
            let lowered = lemma(f, "", &[&items]);
            if ty == "u64" {
                typed?;
                lowered?;
            } else {
                assert!(typed.unwrap_err().contains("element type"));
                assert!(lowered.unwrap_err().contains("element type"));
            }
        }
        Ok(())
    }

    #[test]
    fn sequence_substitution_respects_inner_bindings() -> Res<()> {
        let items = crate::syntax::lits(
            "spec fn append(a: &[u64], n: nat) -> [u64] { a.push(n) }
             proof fn part(a: &[u64]) ensures a.len() >= 0 {}
             proof fn use_it(a: &[u64], n: nat) ensures a.len() >= 0 {
                 let b = append(a, n);
                 assert forall n in 0..1: b.len() >= n;
                 let b = append(b, 2);
                 part(b);
             }"
        )?;
        let Item::Fn(f) = &items[2] else { panic!() };
        let proof = lemma(f, "", &[&items])?;
        assert!(proof.contains("sq_len (spec_append s_a v_n)"), "{proof}");
        assert!(proof.contains("lemma_part \"(spec_append (spec_append s_a v_n) 2)\""), "{proof}");
        Ok(())
    }

    #[test]
    fn a_hidden_proof_call_names_the_source_line_and_lemma() -> Res<()> {
        let mut items = crate::syntax::lits(
            "proof fn bound(x: usize) ensures x >= 0 {}
             pub fn identity(x: usize) -> (r: usize) ensures r == x using () {
                 if x == 0 { bound(x); }
                 return x;
             }"
        )?;
        let Item::Fn(lemma) = items.remove(0) else { panic!() };
        let error = lemma_calls(&mut items, &[lemma]).unwrap_err();
        assert_eq!(error, "line 3: the proof of identity calls bound, which is missing from its using clause");
        Ok(())
    }

    #[test]
    fn a_computed_proof_argument_stays_in_proof_functions() -> Res<()> {
        let mut items = crate::syntax::lits(
            "proof fn size(a: &[u8]) ensures a.len() >= 0 {}
             pub fn use_it(a: &[u8]) -> (r: usize) { size(wrapped(a)); return a.len(); }"
        )?;
        let Item::Fn(d) = items.remove(0) else { panic!() };
        let error = lemma_calls(&mut items, &[d]).unwrap_err();
        assert!(error.contains("inside a proof fn"), "{error}");
        Ok(())
    }

    #[test]
    fn an_instantiated_lemma_uses_the_callers_named_stream() -> Res<()> {
        let src = "proof fn bound(bytes: &[u8], n: nat) ensures bytes.len() <= n {}
            pub fn send(f: usize, n: usize) -> (r: usize)
                writes file f as output
            {
                bound(output, n);
                return n;
            }";
        let mut items = crate::syntax::lits(src)?;
        let Item::Fn(d) = &items.remove(0) else { panic!() };
        lemma_calls(&mut items, std::slice::from_ref(d))?;
        let Item::Fn(f) = &items[0] else { panic!() };
        let StmtKind::Assert(fact) = &f.body.as_ref().unwrap()[0].kind else { panic!() };
        assert!(matches!(fact.kind, ExprKind::Bin("<=", ..)));
        assert!(uses_view(fact, |v| v == "output"));
        assert!(!uses_view(fact, |v| v == "out"));
        Ok(())
    }

    #[test]
    fn a_lemma_takes_a_part_of_a_slice() {
        let src = "proof fn l(s: &[u8])\n    ensures s.len() >= 0\n{\n}\n";
        let p = crate::syntax::lits(src).unwrap();
        let Item::Fn(d) = &p[0] else { panic!() };
        let at = |kind| Expr { line: 1, kind };
        let part = at(ExprKind::Part("out".into(), Box::new(at(ExprKind::Num(0))), Box::new(at(ExprKind::Var("n".into()))), false));
        let fact = instance(d, &[part], 1).unwrap();
        let ExprKind::Bin(">=", l, _) = &fact.kind else { panic!("{fact:?}") };
        let ExprKind::Len(inner) = &l.kind else { panic!("{l:?}") };
        assert!(matches!(&inner.kind, ExprKind::Call(op, args) if op == "#sub" && args.len() == 3 && matches!(&args[0].kind, ExprKind::Var(x) if x == "out")));
        let sum = at(ExprKind::Bin("+", Box::new(at(ExprKind::Num(1))), Box::new(at(ExprKind::Num(2)))));
        assert!(instance(d, &[sum], 1).is_err());
    }

    #[test]
    fn a_byte_string_becomes_a_filled_array() {
        let src = "pub fn f(a: usize) -> (r: usize) {\n    if a > 0 {\n        let w = g(b\"a\\n\\x41\\\"\");\n        return w;\n    }\n    let e = g(b\"\");\n    return e;\n}\n";
        let mut p = crate::syntax::lits(src).unwrap();
        byte_literals(&mut p).unwrap();
        let Item::Fn(f) = &p[0] else { panic!() };
        let body = f.body.as_ref().unwrap();
        assert!(matches!(&body[0].kind, StmtKind::Array(x, 4, false) if x == "pel_lit_f_0"));
        assert!(matches!(&body[1].kind, StmtKind::Array(x, 1, false) if x == "pel_lit_f_1"));
        let StmtKind::If(_, yes, _) = &body[2].kind else { panic!() };
        let stored: Vec<i128> = yes.iter().filter_map(|s| match &s.kind {
            StmtKind::Store(x, _, Expr { kind: ExprKind::Num(v), .. }) if x == "pel_lit_f_0" => Some(*v),
            _ => None,
        }).collect();
        assert_eq!(stored, vec![97, 10, 65, 34]);
        assert!(matches!(&yes[4].kind, StmtKind::Let(_, _, _, Expr { kind: ExprKind::Call(_, args), .. }) if matches!(&args[0].kind, ExprKind::Var(x) if x == "pel_lit_f_0")));
        assert!(matches!(&body[3].kind, StmtKind::Let(_, _, _, Expr { kind: ExprKind::Call(_, args), .. }) if matches!(&args[0].kind, ExprKind::Part(x, ..) if x == "pel_lit_f_1")));
        let bad = "pub fn f(a: usize) -> (r: usize) {\n    while g(b\"x\") > a {\n    }\n    return 0;\n}\n";
        assert!(byte_literals(&mut crate::syntax::lits(bad).unwrap()).unwrap_err().contains("loop condition"));
    }

    fn last_assert(body: &[Stmt]) -> &Expr {
        match &body.last().unwrap().kind {
            StmtKind::Assert(e) => e,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn an_assert_that_ends_an_arm_carries_the_way_there() {
        let src = "pub fn f(out: &mut [u8], a: usize) -> (r: usize)\n    ensures r == 0\n    writes\n{\n    let mut b: usize = a;\n    if a > 3 {\n        let w = g(&out[0..a]);\n        if w == 0 {\n            assert a > 3;\n        } else {\n            assert w != 0;\n        }\n    }\n    if b > 3 {\n        b = 0;\n        assert b == 0;\n    }\n    if out[0] > 3 {\n        let n = h(&mut out[0..1]);\n        assert n == n;\n    }\n    return 0;\n}\n";
        let mut items = crate::syntax::parse(src).unwrap();
        guard_arm_ends(&mut items);
        let Item::Fn(f) = &items[0] else { panic!() };
        let body = f.body.as_ref().unwrap();
        let StmtKind::If(_, outer, _) = &body[1].kind else { panic!() };
        let StmtKind::If(_, yes, no) = &outer[1].kind else { panic!() };
        let ExprKind::Bin("==>", when, _) = &last_assert(yes).kind else { panic!("{:?}", last_assert(yes)) };
        assert!(matches!(&when.kind, ExprKind::Bin("&&", ..)));
        let ExprKind::Bin("==>", when, _) = &last_assert(no).kind else { panic!() };
        let ExprKind::Bin("&&", _, not) = &when.kind else { panic!() };
        assert!(matches!(&not.kind, ExprKind::Not(_)));
        let StmtKind::If(_, changed, _) = &body[2].kind else { panic!() };
        assert!(!matches!(&last_assert(changed).kind, ExprKind::Bin("==>", ..)));
        let StmtKind::If(_, lent, _) = &body[3].kind else { panic!() };
        assert!(!matches!(&last_assert(lent).kind, ExprKind::Bin("==>", ..)));
    }
}
