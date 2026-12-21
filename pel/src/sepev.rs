use super::{alts, clauses, feet, actual_of, lens, list_text, pulls_to, reg_of, rename, subst_r, use_lemma, wcases, flowgen, Ctx, Fr, Pt, Shape, Val};
use crate::observation::{Descriptor, FrameEvent};
use crate::syntax::Item;
use crate::Res;
use std::path::Path;

pub fn shape(items: &[Item], face: &str) -> Res<String> {
    let q = crate::modular::shape(items, face)?;
    if q.is_empty() {
        return Ok(q);
    }
    let at = q.find("(Q:num -> (num -> num) -> bool) =\n  ?").ok_or("sep: spec2 head")?;
    let end = at + q[at..].find(";\n\n").ok_or("sep: spec2 end")?;
    let body = &q[at + "(Q:num -> (num -> num) -> bool) =\n  ".len()..end];
    let mut out = format!("{}(t:elog) (Q:num -> (num -> num) -> elog -> bool) =\n  evlog t /\\ ({body}){}", &q[..at], &q[end..]);
    let (h0, h1) = (" !U V r h Q. ", " U V r h Q <=> ");
    let e = out.find("_spec2_eq:").ok_or("sep: spec2_eq")?;
    let (a, b) = out.split_at(e);
    let b = b.replacen(h0, " !U V r h t Q. ", 1).replacen(h1, " U V r h t Q <=> ", 1).replacen("_spec2 U V r h Q\n", "_spec2 U V r h t Q\n", 1).replacen("afar_def]\n  ", "afar_def, evlog_def]\n  apply and_iff_r; intro\n  ", 1);
    out = format!("{a}{b}");
    Ok(out)
}


fn quiet_fact(label: &str, k: &str, e: &str, theirs: Option<&Vec<String>>) -> Option<String> {
    let Some(ts) = theirs else {
        return Some(format!("have {label} \"kcount {k} {e} = 0 /\\ klen {k} {e} = 0\" {{ {{ apply io_quietk >> {{ assumption | arith }} }} | {{ apply ro_quietk >> {{ assumption | arith }} }} }}\n    cases {label}"));
    };
    if ts.iter().any(|t| crate::observation::kinds_differ(t, k) == Some(false)) {
        return None;
    }
    let unsure: Vec<String> = ts
        .iter()
        .filter(|t| crate::observation::kinds_differ(t, k).is_none())
        .filter_map(|t| Some(format!("~({} = {})", crate::observation::kind_parts(t)?.0, crate::observation::kind_parts(k)?.0)))
        .collect();
    let body = format!("have a \"scount {e} {k} = 0\" {{ apply ef{e}; conjs >> {{ arith | assumption | {{ intro; arith }} }} }}; unfold_at a [scount_def]; split >> {{ assumption | {{ apply klen_none; assumption }} }}");
    Some(match unsure.is_empty() {
        true => format!("have {label} \"kcount {k} {e} = 0 /\\ klen {k} {e} = 0\" {{ {body} }}\n    cases {label}"),
        false => format!("have {label} \"{} ==> kcount {k} {e} = 0 /\\ klen {k} {e} = 0\" {{ intro; {body} }}", unsure.join(" /\\ ")),
    })
}

fn quiet_proof(k: &str, e: &str) -> Option<String> {
    let (theirs, wide) = with(|x| (x.theirs.clone(), x.wide.clone()))?;
    let ts = theirs.iter().find(|t| t.0 == e).filter(|_| wide.iter().any(|w| w == e)).map(|t| &t.1);
    let body = match ts {
        Some(ts) => {
            if ts.iter().any(|t| crate::observation::kinds_differ(t, k) == Some(false)) {
                return None;
            }
            format!("{{ have a \"scount {e} {k} = 0\" {{ apply ef{e}; conjs >> {{ arith | assumption | {{ intro; arith }} }} }}; unfold_at a [scount_def]; assumption }}")
        }
        None => format!("{{ have a \"kcount {k} {e} = 0 /\\ klen {k} {e} = 0\" {{ {{ apply io_quietk >> {{ assumption | arith }} }} | {{ apply ro_quietk >> {{ assumption | arith }} }} }}; cases a; assumption }}"),
    };
    Some(format!("{{ assumption | {body} }}"))
}

fn opening_live(f: &str, e: &str, j: &str, lemma: &str) -> Option<String> {
    let pc = quiet_proof(&format!("(16 * {f} + 6)"), e)?;
    let nz = format!("{{ have one \"kcount (16 * {f} + 5) (cut {e} {f} {j}) = 1\" {{ {{ simp [] }} | {{ simp []; arith }} | {{ byiff; {{ assumption | arith }} }} }}; arith }}");
    Some(format!("apply {lemma} >> {{ {pc} | {nz} }}"))
}

fn fresh_result(a: &str, f: &str, j: &str, base: &str, before: &str, res: &str, les: &str) -> String {
    format!("apply held_apart \"{a}\" \"{f}\" \"{j}\" \"{base}\" \"{before}\" \"{res}\"; conjs >> {{ assumption | {{ arith [WORD_def] }} | {{ simp [{les}eapp_assoc, eapp_nil_left] }} }}")
}

#[derive(Clone)]
enum SessionOrigin {
    Returned,
    Ghost(String),
}

#[derive(Clone)]
pub(crate) struct Session {
    file: String,
    event: String,
    origin: SessionOrigin,
}

impl Session {
    fn returned(&self) -> bool {
        matches!(self.origin, SessionOrigin::Returned)
    }

    fn index(&self) -> String {
        match &self.origin {
            SessionOrigin::Returned => format!("(DIFF (kcount (16 * {} + 5) {}) 1)", self.file, self.event),
            SessionOrigin::Ghost(witness) => witness.clone(),
        }
    }
}

fn call_events(site: usize, frame: &[FrameEvent], ghosts: &[String], scalars: &[(String, String)], inst: &dyn Fn(&str) -> String) -> (Vec<String>, Vec<Session>) {
    let result = format!("(k{site} 0)");
    let ghost = |name: &str| format!("gw{site}_{name}");
    let bind = |d: &Descriptor| match d {
        Descriptor::Result(_) => result.clone(),
        Descriptor::Ghost(g) => ghost(g),
        Descriptor::Parameter(p) => {
            let formal = format!("v_{p}");
            let term = scalars.iter().find(|(name, _)| name == &formal).map(|(_, t)| t).unwrap_or(&formal);
            inst(term)
        }
    };
    let kinds = frame.iter().map(|event| {
        let k = event.kind(&bind);
        crate::observation::kind_value(&k).map(|n| n.to_string()).unwrap_or(k)
    }).collect();
    let mut sessions = vec![];
    let opens = || frame.iter().filter_map(FrameEvent::opening);
    if opens().any(|d| matches!(d, Descriptor::Result(_))) {
        sessions.push(Session { file: result, event: format!("e{site}"), origin: SessionOrigin::Returned });
    }
    for g in ghosts {
        if opens().any(|d| matches!(d, Descriptor::Ghost(name) if name == g)) {
            sessions.push(Session { file: ghost(g), event: format!("e{site}"), origin: SessionOrigin::Ghost(format!("gn{site}_{g}")) });
        }
    }
    (kinds, sessions)
}

fn call_apart(site: usize) -> String {
    let Some((path, sess)) = with(|e| (e.sess.len() >= 2).then(|| (e.path.clone(), e.sess.clone()))).flatten() else { return String::new() };
    let opens: Vec<_> = path.iter().enumerate().filter_map(|(t, (_, b))| {
        let (e, _) = b.as_ref()?;
        sess.iter().find(|s| e == &s.event && s.returned()).map(|s| (t, s))
    }).collect();
    let Some(&(last, _)) = opens.last() else { return String::new() };
    let mut x = String::new();
    for &(s, session) in &opens {
        if s == last {
            break;
        }
        let (f, es, j) = (&session.file, &session.event, &session.index());
        let Some(live) = opening_live(f, es, j, "last_alive") else { continue };
        let base = if s == 0 { "t" } else { &path[s - 1].0 };
        let mut log = es.clone();
        let mut les = String::new();
        let label = format!("ca{site}s{s}");
        x.push_str(&format!("once {{ have {label}a{s} \"alive {log} {f} {j}\" {{ {live} }} }}; "));
        for t in s + 1..=last {
            let before = &path[t - 1].0;
            les.push_str(&format!("le{}, ", before.trim_start_matches("lg")));
            if let Some((_, next)) = opens.iter().find(|(at, _)| *at == t) {
                let res = &next.file;
                let proof = fresh_result(&log, f, j, base, before, res, &les);
                x.push_str(&format!("once {{ have {label}h{t} \"~({res} = {f})\" {{ {proof} }} }}; "));
            }
            if t == last {
                break;
            }
            let Some((e, _)) = &path[t].1 else { break };
            if e == "Enil" {
                continue;
            }
            let Some(po) = quiet_proof(&format!("(16 * {f} + 5)"), e) else { break };
            let Some(pc) = quiet_proof(&format!("(16 * {f} + 6)"), e) else { break };
            log = format!("eapp {e} ({log})");
            x.push_str(&format!("once {{ have {label}a{t} \"alive ({log}) {f} {j}\" {{ apply alive_kept >> {{ assumption | {po} | {pc} }} }} }}; "));
        }
    }
    x
}

fn session_facts(i: usize, session: Option<&Session>, names: &[String], kinds: &[String], pairs: &[(String, String)], befores: &[(String, String)], les: &str) -> (String, String, String) {
    let nl = "\n    ";
    let mut p: Vec<String> = vec![];
    for (t, n) in names.iter().enumerate() {
        let next = match t {
            0 => n.clone(),
            _ => format!("eapp {n} ({})", p[t - 1]),
        };
        p.push(next);
    }
    let Some(session) = session else {
        return match p.last() {
            Some(all) => {
                let full = format!("kcount 5 ({all})");
                let w = format!("pw{i}");
                let mut x = format!("have s{i}e \"?pw. {full} = pw\" {{ exists \"{full}\"; simp [] }}{nl}choose s{i}e \"{w}\"{nl}");
                x.push_str(&format!("have s{i}n \"cut ({all}) 0 {w} = Enil\" {{ have x \"kcount (16 * 0 + 5) ({all}) <= {full} ==> cut ({all}) 0 ({full}) = Enil\" {{ apply cut_none }}; have y \"cut ({all}) 0 ({full}) = Enil\" {{ apply x; {{ arith | {{ simp [] }} | {{ simp []; arith }} }} }}; unfold_at y [s{i}e_at]; assumption }}{nl}"));
                ("0".to_string(), w, x)
            }
            None => ("0".to_string(), "0".to_string(), String::new()),
        };
    };
    let (f, es, j) = (&session.file, &session.event, &session.index());
    let Some(s) = names.iter().position(|n| n == es) else { return (f.clone(), "0".to_string(), String::new()) };
    let (o, c) = (format!("(16 * {f} + 5)"), format!("(16 * {f} + 6)"));
    let full = match s {
        0 => j.clone(),
        _ => format!("kcount {o} ({}) + {j}", p[s - 1]),
    };
    let w = match s {
        0 => j.clone(),
        _ => format!("pw{i}"),
    };
    let cut = |t: usize| format!("cut ({}) {f} ({w})", p[t]);
    let alive = |t: usize| format!("alive ({}) {f} ({w})", p[t]);
    let atom = format!("cut {es} {f} {j}");
    let try3 = "{ assumption | arith | { simp [] } | { simp []; arith } }";
    let mut x = String::new();
    if s > 0 {
        x.push_str(&format!("have s{i}e \"?pw. {full} = pw\" {{ exists \"{full}\"; simp [] }}{nl}choose s{i}e \"{w}\"{nl}"));
        x.push_str(&format!("have s{i}b \"{} = {atom}\" {{ have x \"cut ({}) {f} ({full}) = {atom}\" {{ apply cut_new }}; unfold_at x [s{i}e_at]; assumption }}{nl}", cut(s), p[s]));
    }
    if session.returned() {
        let x1 = format!("kcount {o} ({atom})");
        let zero = format!("{{ have n1 \"~({x1} = 1)\" {{ {{ simp [] }} | {{ simp []; arith }} | {{ byiff; {{ assumption | arith }} }} }}; arith }}");
        let (la, ld) = if s == 0 { ("last_alive", "last_dead") } else { ("alive_at", "dead_at") };
        let (pre, post) = match s {
            0 => (String::new(), String::new()),
            _ => (format!("have x \"PELGOAL\" {{ "), format!(" }}; unfold_at x [s{i}e_at]; assumption")),
        };
        let wide = |neg: bool| {
            let a = format!("alive ({}) {f} ({full})", p[s]);
            pre.replace("PELGOAL", &if neg { format!("~({a})") } else { a })
        };
        if let Some(live) = opening_live(f, es, j, la) {
            x.push_str(&format!("once {{ have s{i}a{s} \"{}\" {{ {}{live}{post} }} }}{nl}", alive(s), wide(false)));
        }
        x.push_str(&format!("once {{ have s{i}d{s} \"~({})\" {{ {}apply {ld}; {zero}{post} }} }}{nl}", alive(s), wide(true)));
    } else {
        let rw = if s > 0 { format!("rewrite [s{i}b]; ") } else { String::new() };
        x.push_str(&format!("once {{ have s{i}z{s} \"~(kcount {c} ({}) = 0)\" {{ {rw}{{ assumption | arith | {{ simp [] }} | {{ simp []; arith }} | {{ paths 300 [] }} }} }} }}{nl}", cut(s)));
    }
    for (jx, k) in kinds.iter().enumerate() {
        if let Some(pk) = quiet_proof(k, es) {
            x.push_str(&format!("once {{ have s{i}u{jx} \"kcount {k} ({atom}) = 0 /\\ klen {k} ({atom}) = 0\" {{ apply cut_quiet; {pk} }}; cases s{i}u{jx} }}{nl}"));
        }
    }
    for (jx, (k, j2)) in pairs.iter().enumerate() {
        if let Some(pj) = quiet_proof(j2, es) {
            let rw = if s > 0 { format!("rewrite [s{i}b]; ") } else { String::new() };
            x.push_str(&format!("once {{ have s{i}o{s}p{jx}a \"kpre {k} {j2} ({atom}) = 0\" {{ apply pre_cut_none; {pj} }} }}{nl}"));
            if s > 0 {
                x.push_str(&format!("once {{ have s{i}o{s}p{jx} \"kpre {k} {j2} ({}) = 0\" {{ {rw}assumption }} }}{nl}", cut(s)));
            }
        }
    }
    for t in s + 1..names.len() {
        let e = &names[t];
        let (ct, cp, at) = (cut(t), cut(t - 1), alive(t));
        if let Some((_, tp)) = befores.iter().rfind(|b| &b.0 == e) {
            let res = format!("(k{} 0)", e.trim_start_matches('e'));
            let proof = fresh_result(&p[t - 1], f, &w, "t", tp, &res, les);
            x.push_str(&format!("once {{ have s{i}h{t} \"~({res} = {f})\" {{ {proof} }} }}{nl}"));
        }
        x.push_str(&format!("once {{ have s{i}z{t} \"~(kcount {c} ({ct}) = 0) /\\ ~({at}) /\\ {ct} = {cp}\" {{ apply sealed_keep; assumption }}; cases s{i}z{t} }}{nl}"));
        let Some(po) = quiet_proof(&o, e) else { continue };
        let pc = quiet_proof(&c, e);
        x.push_str(&format!("once {{ have s{i}d{t} \"~({at}) /\\ {ct} = {cp}\" {{ apply dead_keep >> {{ assumption | {po} }} }}; cases s{i}d{t} }}{nl}"));
        for (jx, (k, j2)) in pairs.iter().enumerate() {
            let name = format!("s{i}o{t}p{jx}");
            match (quiet_proof(j2, e), &pc) {
                (Some(pj), _) => x.push_str(&format!("once {{ have {name} \"kpre {k} {j2} ({ct}) = kpre {k} {j2} ({cp})\" {{ {{ apply pre_quiet_step >> {{ {po} | {pj} }} }} | {{ apply pre_live_step >> {{ assumption | {pj} }} }} }} }}{nl}")),
                (None, Some(pc)) => {
                    let own = match quiet_proof(k, e) {
                        Some(pk) => {
                            x.push_str(&format!("once {{ have {name}z \"kpre {k} {j2} {e} = 0\" {{ apply kpre_quiet; {pk} }} }}{nl}"));
                            "0".to_string()
                        }
                        None => format!("kpre {k} {j2} {e}"),
                    };
                    x.push_str(&format!("once {{ have {name} \"kpre {k} {j2} ({ct}) = (if kcount {j2} {e} = 0 then kpre {k} {j2} ({cp}) else klen {k} ({cp}) + {own})\" {{ have x \"kpre {k} {j2} ({ct}) = (if kcount {j2} {e} = 0 then kpre {k} {j2} ({cp}) else klen {k} ({cp}) + kpre {k} {j2} {e})\" {{ apply pre_live_app >> {{ assumption | {po} | {pc} }} }}; {{ assumption | {{ unfold_at x [{name}z]; assumption }} }} }} }}{nl}"));
                }
                _ => {}
            }
        }
        let mut whole = false;
        let zk = "{ assumption | { simp [] } | { simp []; arith } }";
        for (jx, k) in kinds.iter().enumerate() {
            let same = format!("kcount {k} ({ct}) = kcount {k} ({cp}) /\\ klen {k} ({ct}) = klen {k} ({cp}) /\\ kseq {k} ({ct}) = kseq {k} ({cp})");
            let from = format!("kcount {k} ({ct}) = kcount {k} {e} /\\ klen {k} ({ct}) = klen {k} {e} /\\ kseq {k} ({ct}) = kseq {k} {e}");
            let name = format!("s{i}q{t}k{jx}");
            match quiet_proof(k, e) {
                Some(pk) => {
                    let live = match crate::observation::kinds_differ(k, &o) == Some(false) {
                        true => "{ apply cut_live_open; assumption }".to_string(),
                        false => format!("{{ apply cut_live_step >> {{ assumption | {pk} }} }}"),
                    };
                    x.push_str(&format!("once {{ have {name} \"{same}\" {{ {{ apply cut_quiet_step >> {{ {po} | {pk} }} }} | {live} }}; cases {name} }}{nl}"));
                }
                None if crate::observation::kinds_differ(k, &c) == Some(false) => {
                    x.push_str(&format!("once {{ have {name} \"{from}\" {{ apply cut_live_shut >> {{ assumption | {po} | {try3} }} }}; cases {name} }}{nl}"));
                }
                None => match (names[s..t].iter().any(|y| quiet_proof(k, y).is_none()), &pc) {
                    (false, Some(pc)) => x.push_str(&format!("once {{ have {name} \"{from}\" {{ apply cut_live_only >> {{ assumption | {po} | {pc} | {zk} }} }}; cases {name} }}{nl}")),
                    _ => whole = true,
                },
            }
        }
        if whole {
            x.push_str(&format!("once {{ have s{i}x{t} \"{ct} = eapp (live {e} {f}) ({cp})\" {{ have x \"!a. cut (eapp a ({})) {f} ({w}) = eapp (live a {f}) ({cp})\" {{ apply cut_ext; assumption }}; apply x }} }}{nl}", p[t - 1]));
            if let Some(pc) = &pc {
                x.push_str(&format!("once {{ have s{i}l{t} \"live {e} {f} = {e}\" {{ apply live_all >> {{ {po} | {pc} }} }} }}{nl}"));
            }
        }
        if pc.is_none() {
            x.push_str(&format!("once {{ have s{i}y{t} \"~(kcount {c} ({ct}) = 0)\" {{ apply shut_sealed >> {{ assumption | {po} | {try3} }} }} }}{nl}"));
        }
        if let Some(pc) = &pc {
            x.push_str(&format!("once {{ have s{i}a{t} \"{at}\" {{ apply alive_kept >> {{ assumption | {po} | {pc} }} }} }}{nl}"));
        }
    }
    (f.clone(), w, x)
}

#[derive(Clone, Default)]
pub(crate) struct CallerFrame {
    known: Vec<String>,
    complete: Option<Vec<String>>,
    late: Vec<FrameEvent>,
    orders: Vec<(usize, String, String)>,
    pairs: Vec<(FrameEvent, FrameEvent)>,
    throughout: Vec<crate::observation::Watch>,
}

impl CallerFrame {
    pub(crate) fn new(f: &crate::syntax::FnDef) -> Self {
        let before = crate::lower::signature(f).map(|g| g.before).unwrap_or_default();
        let bind = |descriptor: &Descriptor| {
            let Descriptor::Parameter(name) = descriptor else { return None };
            let crate::lower::Place::Param(n) = before.get(name)? else { return None };
            Some(format!("(r {n})"))
        };
        let mut frame = vec![];
        let mut known = vec![];
        let mut late = vec![];
        for event in crate::observation::frame_events(f) {
            if let Some(k) = event.try_kind(&bind) {
                if !matches!(event, FrameEvent::Any(_)) {
                    known.push(k.clone());
                }
                frame.push(k);
            } else {
                late.push(event);
            }
        }
        let pairs = crate::observation::order_pairs(f);
        let orders = pairs.iter().enumerate().filter_map(|(i, (a, b))| {
            Some((i, a.try_kind(&bind)?, b.try_kind(&bind)?))
        }).collect();
        Self { known, complete: late.is_empty().then_some(frame), late, orders, pairs, throughout: f.throughout.clone() }
    }

    fn session_views(&self, ghost: &str, session: Option<&Session>) -> (Vec<String>, Vec<(String, String)>) {
        let Some(session) = session else { return Default::default() };
        let bind = |event: &FrameEvent| match event {
            FrameEvent::File(_, Descriptor::Ghost(g)) if g == ghost => Some(event.kind(&|_| session.file.clone())),
            _ => None,
        };
        let kinds = self.late.iter().filter_map(bind).collect();
        let pairs = self.pairs.iter().filter_map(|(a, b)| Some((bind(a)?, bind(b)?))).collect();
        (kinds, pairs)
    }
}

fn late_kind(event: &FrameEvent, ghosts: &[String], sessions: &[Session]) -> Option<(usize, String)> {
    let FrameEvent::File(_, Descriptor::Ghost(name)) = event else { return None };
    let slot = ghosts.iter().position(|g| g == name)?;
    let session = sessions.get(slot)?;
    let k = event.kind(&|_| session.file.clone());
    Some((slot, crate::observation::kind_value(&k).map(|n| n.to_string()).unwrap_or(k)))
}

fn eager_facts(site: usize, opened_here: usize, before: &[String]) -> (String, Vec<String>) {
    let Some((ghosts, late, sessions, theirs, wide, done)) = with(|e| (e.ghosts.clone(), e.frame.late.clone(), e.sess.clone(), e.theirs.clone(), e.wide.clone(), e.done.clone())) else { return (String::new(), vec![]) };
    if ghosts.is_empty() {
        return (String::new(), vec![]);
    }
    let me = format!("e{site}");
    let fresh = sessions.len().saturating_sub(opened_here);
    let (mut text, mut keys) = (String::new(), vec![]);
    for (i, event) in late.iter().enumerate() {
        let Some((slot, k)) = late_kind(event, &ghosts, &sessions) else { continue };
        let mut events = vec![me.clone()];
        if slot >= fresh {
            events.extend(before.iter().cloned());
        }
        for (j, e) in events.iter().enumerate() {
            let key = format!("{k}@{e}");
            if done.contains(&key) || keys.contains(&key) {
                continue;
            }
            let ts = theirs.iter().find(|t| &t.0 == e).filter(|_| wide.contains(e)).map(|t| &t.1);
            if let Some(f) = quiet_fact(&format!("kq{site}k{i}n{j}"), &k, e, ts) {
                text.push_str(&f);
                text.push_str("\n        ");
                keys.push(key);
            }
        }
    }
    (text, keys)
}

pub struct Ev {
    pub head: String,
    pub counted: bool,
    pub io: bool,
    pub sys: bool,
    pub open: bool,
    pub quiet: Vec<String>,
    pub wide: Vec<String>,
    pub classes: Vec<String>,
    pub ghosts: Vec<String>,
    pub theirs: Vec<(String, Vec<String>)>,
    pub done: Vec<String>,
    pub cghosts: Vec<(String, Vec<String>)>,
    pub(crate) sess: Vec<Session>,
    pub clauses: Vec<String>,
    pub(crate) frame: CallerFrame,
    pub(crate) frames: Vec<(String, Vec<FrameEvent>)>,
    pub own: (String, String),
    pub kids: Vec<(String, Option<(Vec<String>, String, String)>)>,
    pub path: Vec<(String, Option<(String, String)>)>,
    pub befores: Vec<(String, String)>,
    pub name: String,
    pub xk: Vec<String>,
}

static EV: std::sync::Mutex<Option<Ev>> = std::sync::Mutex::new(None);

pub fn set(e: Option<Ev>) {
    if let Ok(mut g) = EV.lock() {
        *g = e;
    }
}

pub fn on() -> bool {
    EV.lock().map(|g| g.is_some()).unwrap_or(false)
}

fn with<T>(f: impl FnOnce(&mut Ev) -> T) -> Option<T> {
    EV.lock().ok().and_then(|mut g| g.as_mut().map(f))
}

pub(super) fn counted() -> bool {
    with(|e| e.counted).unwrap_or(false)
}

pub fn budgeted(text: &str, name: &str, allowed: bool) -> String {
    let exit = format!("(\\a h t y. espent bud y /\\ pel_{name}_allowed a h t y)");
    let guard = if allowed { format!("pel_{name}_allowed") } else { "anyl".to_string() };
    let tail = format!(" {guard} pel_{name}_spec q");
    let Some(at) = text.rfind("meets2 tlog") else { return text.to_string() };
    let Some(end) = text[at..].find(&tail).map(|e| at + e + tail.len() - 2) else { return text.to_string() };
    let text = format!("{}meets2x tlog{} {exit}{}", &text[..at], &text[at + 11..end], &text[end..]);
    text.replacen(" q n. ", " q n bud. ", 1)
}

pub fn nox() -> String {
    "(\\(a:num -> num) (h:num -> num) (t:elog) (y:elog). F)".to_string()
}

pub fn exit_of(name: &str) -> String {
    format!("(\\a h t y. espent bud y /\\ pel_{name}_allowed a h t y)")
}

pub fn xk_text(z: &str, opens: &[String]) -> String {
    let mut out = String::new();
    let mut rest = z;
    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix("(liftq ") {
            let end = after.find(')').unwrap_or(after.len());
            out += &nox();
            rest = after.get(end + 1..).unwrap_or("");
            continue;
        }
        let word = rest.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(rest.len());
        if word == 0 {
            out.push_str(&rest[..rest.chars().next().map_or(1, |c| c.len_utf8())]);
            rest = &rest[rest.chars().next().map_or(1, |c| c.len_utf8())..];
            continue;
        }
        let w = &rest[..word];
        match w.strip_prefix("pel_").and_then(|x| x.strip_suffix("_spec")) {
            Some(n) if opens.iter().any(|o| o == n) => out += &exit_of(n),
            Some(_) => out += &nox(),
            None if w == "pick2" => out += "pickA",
            None if w == "pick2_8" => out += "pickA8",
            None => out += w,
        }
        rest = &rest[word..];
    }
    out
}

pub fn xdeps(text: &str, opens: &[String]) -> String {
    if opens.is_empty() {
        return text.to_string();
    }
    let key = "meets2 tlog (sys_conv lo hi m0) n ";
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(key) {
        let after = &rest[at + key.len()..];
        let Some(a) = after.find(" anyl ") else { break };
        let z0 = a + 6;
        let mut depth = 0i32;
        let mut end = None;
        for (i, c) in after[z0..].char_indices() {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                ' ' if depth == 0 => {
                    end = Some(z0 + i);
                    break;
                }
                _ => {}
            }
        }
        let Some(end) = end else { break };
        let z = &after[z0..end];
        out += &rest[..at];
        out += "meets2x tlog (sys_conv lo hi m0) n ";
        out += &after[..end];
        out += " ";
        out += &xk_text(z, opens);
        rest = &after[end..];
    }
    out + rest
}

pub(super) fn opens() -> Vec<String> {
    with(|e| e.xk.clone()).unwrap_or_default()
}

fn exit_alt(c: &str, tp: &str) -> String {
    let upd = "UPDATE_def, kregs_def, clob_def";
    let name = with(|e| e.name.clone()).unwrap_or_default();
    if !opens().iter().any(|o| o == c) {
        return format!("{{ unfold [pickA_def]; simp [{upd}] }} | {{ simp [{upd}] }} | {{ intro; simp_at h1 [pickA_def, {upd}]; absurd }}");
    }
    let pass = if watching() {
        format!("{{ once {{ unfold [pickA_def] }}; once {{ simp [{upd}] }}; unfold [pel_{name}_allowed_def, pel_{name}_may_def, pel_{c}_allowed_def, pel_{c}_may_def]; intro; conjs >> assumption }} | ")
    } else {
        String::new()
    };
    let path = with(|e| e.path.clone()).unwrap_or_default();
    let quiet = with(|e| e.quiet.clone()).unwrap_or_default();
    let mut w = "Enil".to_string();
    let mut les = vec![];
    let s = sys();
    let mut only = vec![if s { "{ apply sys_nil }" } else { "{ apply any_nil }" }.to_string(), "assumption".to_string()];
    if s {
        only.push("{ apply io_sys; assumption }".to_string());
        only.push("{ apply ro_sys; assumption }".to_string());
    }
    for (lg, b) in &path {
        les.push(format!("le{}", lg.trim_start_matches("lg")));
        let x = b.as_ref().map(|b| b.0.clone()).unwrap_or_else(|| "Enil".to_string());
        if quiet.contains(&x) {
            only.push("{ apply ro_io1; assumption }".to_string());
        }
        w = match w.as_str() {
            "Enil" => x,
            _ => format!("eapp {x} ({w})"),
        };
    }
    les.reverse();
    let rw: String = les.iter().map(|l| format!("{l}, ")).collect();
    let only = only.join(" | ");
    let (ae, od, ap, lift) = match s {
        true => ("sys_app_eq", "sys_only_def", "sys_app", "{ apply io_sys_of; assumption } | { apply ok_sys_of; assumption } | { apply rd_sys_of; assumption }"),
        false => ("io_app_eq", "io_only_def", "any_app", "{ apply io_any_of; assumption } | { apply rd_any; assumption }"),
    };
    let step = |lemma: &str| format!(
        "intro1; intro1; apply {lemma} \"{w}\" \"{tp}\" >> {{ {{ simp [{rw}eapp_assoc, eapp_def] }} | {{ simp [{ae}, {od}]; conjs >> {{ {only} }} }} | {{ repeat {{ apply {ap} >> {{ {only} }} }} }} | {only} | {{ unfold [pel_{c}_allowed_def, pel_{c}_may_def]; intro; {{ assumption | {lift} }} }} | {{ simp [pel_{c}_allowed_def, pel_{c}_may_def] }} | {{ simp [pel_{c}_allowed_def, pel_{c}_may_def, {upd}]; intro; assumption }} }}"
    );
    let (s1, s2) = match s {
        true => (step("exit_sys"), step("exit_sys2")),
        false => (step("exit_any"), step("exit_any2")),
    };
    format!("{pass}{{ unfold [pickA_def, pel_{name}_allowed_def, pel_{name}_may_def]; simp [{upd}]; {{ {{ {s1} }} | {{ {s2} }} }} }} | {{ unfold [pel_{name}_allowed_def, pel_{name}_may_def]; simp [{upd}]; {{ {{ {s1} }} | {{ {s2} }} }} }} | {{ unfold [pel_{name}_allowed_def, pel_{name}_may_def]; {s1} }}")
}

pub(super) fn open() -> bool {
    with(|e| e.open).unwrap_or(false)
}

fn kont(log: &str) -> String {
    match open() {
        true => format!("(kontx lo hi m0 {log} (\\y. espent bud y /\\ pel_{}_allowed r hx t y) (\\u y. fpost r (\\v h. G v h y) u))", with(|e| e.name.clone()).unwrap_or_default()),
        false => format!("(kont lo hi m0 {log} (\\u y. fpost r (\\v h. G v h y) u))"),
    }
}

fn xmode() -> &'static str {
    if open() { "x" } else { "" }
}

fn io() -> bool {
    with(|e| e.io).unwrap_or(false)
}

pub(super) fn sys() -> bool {
    with(|e| e.sys).unwrap_or(false)
}

pub fn empty_views() -> &'static str {
    if sys() {
        "gread_none, gwrote_none, elen_nil, wlen_nil, sview_def, kseq_nil, zview_def, anyseq_len, anyview_nil"
    } else {
        "gread_none, gwrote_none, elen_nil, wlen_nil"
    }
}

pub fn ksplit() -> &'static str {
    if sys() { ", kseq_split, klen_app, kseq_len, anyseq_split, anylen_app, anyseq_len" } else { "" }
}

fn frame_alt() -> String {
    if !sys() {
        return String::new();
    }
    let (path, complete) = with(|e| (e.path.clone(), e.frame.complete.is_some())).unwrap_or_default();
    let wide = with(|e| e.wide.clone()).unwrap_or_default();
    let mut fz = String::new();
    for (_, b) in &path {
        let Some((e, _)) = b.as_ref().filter(|b| b.0 != "Enil") else { continue };
        if !complete && e.starts_with("ev") {
            return String::new();
        }
        if wide.contains(e) || e.starts_with("ev") {
            fz.push_str(&format!("have fz{e} \"kcount pel_k {e} = 0\" {{ {{ have a \"scount {e} pel_k = 0\" {{ apply ef{e}; conjs >> {{ assumption | arith | {{ apply anyk_out >> {{ arith | assumption }} }} }} }}; unfold_at a [scount_def]; assumption }} | {{ apply ef{e}; conjs >> {{ assumption | arith | {{ apply anyk_out >> {{ arith | assumption }} }} }} }} }}; "));
        } else {
            fz.push_str(&format!("have fz{e} \"kcount pel_k {e} = 0\" {{ have a \"!K. 2 <= K ==> kcount K {e} = 0 /\\ klen K {e} = 0\" {{ apply io_none; {{ assumption | {{ apply ro_io1; assumption }} }} }}; have b \"kcount pel_k {e} = 0 /\\ klen pel_k {e} = 0\" {{ apply a; arith }}; cases b; assumption }}; "));
        }
    }
    format!("{{ intro; {fz}{{ arith | {{ simp [scount_def, kcount_app, kcount_nil, eapp_nil_left]; arith }} }} }}")
}

pub fn kv() -> &'static str {
    if sys() { ", sview_def, scount_def, zview_def, zcount_def, kcount_app, klen_app, kcount_nil, klen_nil, kpre_nil, kpre_app, k0_count, k0_len, k1_count, k1_len, anycount_app, anylen_app, anyseq_len, anyview_nil, cut_nil, kseq_len" } else { "" }
}

fn joins() -> (&'static str, String) {
    if sys() {
        return ("sys_only", "{ rewrite [sys_app_eq]; conjs >> { assumption | { apply io_sys; assumption } | { apply ro_sys; assumption } | { apply sys_nil } } } | { apply sys_nil } | { apply io_sys; assumption } | { apply ro_sys; assumption } | { apply elen_quiet; { assumption | arith | { simp_all [ecount_app, ecount_nil]; arith } } }".to_string());
    }
    match io() {
        true => ("io_only", "{ rewrite [io_app_eq]; conjs >> { assumption | { apply ro_io1; assumption } | { apply io_nil } } } | { apply io_nil } | { apply ro_io1; assumption } | { apply elen_quiet; { assumption | arith | { simp_all [ecount_app, ecount_nil]; arith } } }".to_string()),
        false => ("reads_only", "{ rewrite [ro_app_eq]; conjs >> { assumption | { apply ro_nil } } } | { apply ro_nil }".to_string()),
    }
}

fn sizes() -> String {
    match io() {
        true => format!("gread_len, gwrote_len, elen_app, elen_nil, ecount_app, ecount_nil, wlen_app, wlen_nil, wcount_app, wcount_nil{}", kv()),
        false => "gread_len, elen_app, elen_nil, ecount_app, ecount_nil".to_string(),
    }
}

fn log() -> String {
    with(|e| e.path.last().map(|p| p.0.clone())).flatten().unwrap_or_else(|| "t".to_string())
}

fn may(c: &str) -> Option<(Vec<String>, String, String)> {
    with(|e| e.kids.iter().find(|k| k.0 == c).and_then(|k| k.1.clone())).flatten()
}

fn select(i: usize, m: usize, inner: &str, upd: &str) -> String {
    match m {
        1 => inner.to_string(),
        _ => format!("unfold [pick2_def]; {}", crate::sepclose::select(i, m, inner, upd)),
    }
}


pub(super) fn call(cx: &Ctx, pc: usize, regs: Vec<Val>, list: Vec<Pt>) -> Res<String> {
    let site = cx.sites.get();
    cx.sites.set(site + 1);
    let selector = super::selector(&cx.z);
    let idx = match cx.callees.len() {
        1 => 0,
        _ => match regs[selector] {
            Val::Num(k) => k as usize,
            _ => return Err("sep: cannot tell which function is called".into()),
        },
    };
    let c = cx.callees.get(idx).ok_or("sep: callee index")?.clone();
    let tp = log();
    let cs = super::shape(cx.out, &c)?;
    let mv = may(&c).map(|(params, k, n)| {
        let (k, n) = crate::observation::bounds(k, n, cs.scalars.iter().map(|(x, v)| (x, v)));
        (params, k, n)
    });
    if cs.outs.len() != cs.pieces.iter().filter(|p| p.mutable).count() {
        return Err(format!("sep: the outputs of {c} are not its mutable pieces"));
    }
    let mut regs = regs;
    let named_args = cs.name_arguments(&mut regs, site);
    let val = |k: usize| {
        regs.get(k).and_then(Val::text).ok_or_else(|| format!("sep: argument register {k} of {c} is not known"))
    };
    let mut list = list;
    let named = crate::sepsub::name_seqs(&mut list, site);
    let (mut pre, mut splits) = (vec![], vec![]);
    let mine = crate::sepsub::select(&mut list, &cs.pieces, &regs, &c, &mut pre, &mut splits, false)?;
    let order: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).chain((0..cs.pieces.len()).filter(|j| !cs.pieces[*j].mutable)).collect();
    let nm = cs.outs.len();
    let mut l = list.clone();
    let mut pulls = vec![];
    for j in order.iter().rev() {
        let y = &mine[*j];
        let k = l.iter().position(|x| x.text() == y.text()).unwrap_or(0);
        let t = l.remove(k);
        pulls.push((k, t.text(), list_text(&l)));
        l.insert(0, t);
    }
    let ys: Vec<Pt> = l[..nm].to_vec();
    let ws: Vec<Pt> = l[nm..].to_vec();
    let rest: Vec<Pt> = l[order.len()..].to_vec();
    let os: Vec<String> = (0..nm).map(|j| format!("o{site}_{j}")).collect();
    let zs: Vec<Pt> = ys.iter().zip(&os).map(|(y, o)| Pt { seq: o.clone(), ..y.clone() }).collect();
    let mut act = cs.actual.clone();
    for (j, p) in cs.pieces.iter().enumerate() {
        act = rename(&act, &p.seq, &format!("SEQ{j}Q"));
    }
    let mut act = subst_r(&act, &|k| val(k).ok().map(|t| format!("({t})")));
    for j in 0..cs.pieces.len() {
        act = act.replace(&format!("SEQ{j}Q"), &crate::sepsub::wrap(&mine[j].seq));
    }
    let mpos: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).collect();
    let ord: Vec<usize> = cs.outs.iter().map(|o| mpos.iter().position(|j| cs.pieces[*j].base == o.1).unwrap_or(0)).collect();
    let outs_o: String = ord.iter().map(|j| format!(" {}", os[*j])).collect();
    let vt = |v: &str| if cs.value { format!(" {}", rename(&cs.vt, "v", v)) } else { String::new() };
    let ex = match os.is_empty() {
        true => String::new(),
        false => format!("?{}. ", os.join(" ")),
    };
    let inst = |t: &str| {
        let mut a = t.to_string();
        for (j, p) in cs.pieces.iter().enumerate() {
            a = rename(&a, &p.seq, &format!("SEQ{j}Q"));
        }
        let mut a = subst_r(&a, &|k| val(k).ok().map(|t| format!("({t})")));
        for j in 0..cs.pieces.len() {
            a = a.replace(&format!("SEQ{j}Q"), &crate::sepsub::wrap(&mine[j].seq));
        }
        a
    };
    let read = cs.observation.args(&format!("e{site}"), &tp);
    let only = cs.observation.only();
    let post = match &mv {
        Some((_, k, _)) if k.is_empty() => format!(
            "\\v zs t1. ?{}e{site}. zs = {} /\\ t1 = eapp e{site} {tp} /\\ {only} e{site} /\\ pel_{c}_ensures {act}{outs_o}{}{read}{}",
            os.iter().map(|o| format!("{o} ")).collect::<String>(),
            list_text(&zs),
            vt("v"),
            cs.vb
        ),
        Some((_, k, n)) => format!(
            "\\v zs t1. ?{}e{site}. zs = {} /\\ t1 = eapp e{site} {tp} /\\ {only} e{site} /\\ ecount e{site} <= {} /\\ elen e{site} <= {} /\\ pel_{c}_ensures {act}{outs_o}{}{read}{}",
            os.iter().map(|o| format!("{o} ")).collect::<String>(),
            list_text(&zs),
            inst(k),
            inst(n),
            vt("v"),
            cs.vb
        ),
        None => format!("\\v zs t1. {ex}zs = {} /\\ t1 = eapp Enil {tp} /\\ pel_{c}_ensures {act}{outs_o}{}{}", list_text(&zs), vt("v"), cs.vb),
    };
    let upd = "UPDATE_def, kregs_def, clob_def";
    let mut args = vec![];
    for y in &mine {
        args.push(format!("\"{}\" \"{}\" \"{}\"", y.base, y.len, y.seq));
    }
    args.push(format!("\"{}\" \"U\" \"V\"", list_text(&rest)));
    for (_, a) in &cs.scalars {
        let k = reg_of(a).ok_or("sep: scalar argument")?;
        args.push(format!("\"{}\"", val(k)?));
    }
    let lemma = format!("pel_{}_use{site}_{c}", cx.n);
    let made = match &mv {
        Some(m) => use_ev(&lemma, &c, &cs, &mine, &order, m)?,
        None => use_lemma(cx.out, &lemma, &c, &cs, &mine, &order)?,
    };
    cx.uses.borrow_mut().push_str(&made);
    let wz: Vec<Pt> = ys.iter().enumerate().map(|(j, y)| Pt { seq: format!("w{j}"), ..y.clone() }).collect();
    let wsn: Vec<String> = (0..nm).map(|j| format!("\"w{j}\"")).collect();
    let mut wsn = wsn;
    if mv.is_some() {
        wsn.push("\"e\"".to_string());
    }
    let post_ex = match wsn.len() {
        0 => "conjs >> { simp [] | assumption | { simp [eapp_def] } }".to_string(),
        _ => format!("exists {}; conjs >> {{ simp [] | assumption | {{ simp [eapp_def] }} }}", wsn.join(" ")),
    };
    let apart = if cs.scalars.len() >= 2 { call_apart(site) } else { String::new() };
    let prepare = if apart.is_empty() { format!("simp [{upd}]; ") } else { format!("once {{ simp [{upd}] }}; {apart}") };
    let use_ = format!(
        "apply {lemma} {} >> {{ assumption | arith | {{ diffs; arith }} | {{ diffs; fits }} | {{ simp [{upd}]; apply wadd_small >> {{ arith | {{ simp_all [sq_len_sub]; arith }} }} }} | {{ simp [{upd}] }} | {{ simp [{upd}]; assumption }} | {{ simp [{upd}]; arith }} | {{ simp [{upd}]; diffs; arith }} | {{ unfold [pel_{c}_requires_def]; {prepare}conjs >> {{ assumption | arith | {{ diffs; arith }} | {{ focus [h]; relevant; auto }} }} }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}]; auto }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}, sq_at_put_if, sq_len_put] }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}, sq_at_put_if, sq_len_put]; auto }} | {{ unfold [pel_{c}_requires_def]; simp_all [holds_stars, all_ok_def, pok_def, {upd}]; auto }} | {{ intro; exists \"{}\"; split {{ {post_ex} }} {{ assumption }} }} }}",
        args.join(" "),
        list_text(&wz),
    );
    let use_ = match mv {
        Some(_) => use_,
        None => format!("apply liftq_use >> {{ assumption | {{ {use_} }} }}"),
    };
    let zalt = format!("{{ repeat {{ rewrite [pcat_def] }}; intro; {} }}", select(idx, cx.callees.len(), &use_, upd));
    let mut rest_regs: Vec<Val> = (0..regs.len()).map(|y| if (16..64).contains(&y) && y != 30 { regs[y].clone() } else { Val::Unk }).collect();
    rest_regs[0] = Val::T(format!("k{site} 0"));
    let mut after_list = zs.clone();
    after_list.extend(ws.iter().cloned());
    let mut joins = crate::sepsub::outs(&after_list, zs.len());
    joins.extend(crate::sepsub::unsplit(&mut after_list, &splits)?);
    let (back, after_list) = pulls_to(&after_list, &cx.canon, "%NEXT%");
    cx.fl.depth.set(cx.fl.depth.get() + 1);
    let bound = Some(mv.as_ref().map(|m| (format!("e{site}"), inst(&m.2))).unwrap_or(("Enil".to_string(), String::new())));
    if mv.is_some() && !cs.observation.io() {
        with(|e| e.quiet.push(format!("e{site}")));
    }
    if mv.is_some() && cs.observation.sys() {
        with(|e| e.wide.push(format!("e{site}")));
    }
    let callee_ghosts: Vec<String> = with(|e| e.cghosts.iter().find(|f| f.0 == c).map(|f| f.1.clone())).flatten().unwrap_or_default();
    let (site_kinds, sessions) = if mv.is_some() && cs.observation.sys() {
        let frame = with(|e| e.frames.iter().find(|f| f.0 == c).map(|f| f.1.clone())).flatten().unwrap_or_default();
        let (theirs, sessions) = call_events(site, &frame, &callee_ghosts, &cs.scalars, &inst);
        with(|e| e.theirs.push((format!("e{site}"), theirs.clone())));
        (Some(theirs), sessions)
    } else {
        (None, vec![])
    };
    let opened_here = sessions.len();
    with(|e| e.sess.extend(sessions));
    let before: Vec<String> = with(|e| e.path.iter().filter_map(|p| p.1.as_ref().map(|b| b.0.clone())).filter(|n| n != "Enil" && n.starts_with('e') && !n.starts_with("ev")).collect()).unwrap_or_default();
    let (eager, keys) = match mv.is_some() {
        true => eager_facts(site, opened_here, &before),
        false => (String::new(), vec![]),
    };
    let kept = with(|e| e.done.len()).unwrap_or(0);
    with(|e| e.done.extend(keys));
    with(|e| e.path.push((format!("lg{site}"), bound)));
    with(|e| e.befores.push((format!("e{site}"), tp.clone())));
    let next = alts(cx, pc + 4, rest_regs, after_list);
    with(|e| e.path.pop());
    with(|e| e.done.truncate(kept));
    with(|e| {
        let n = e.sess.len().saturating_sub(opened_here);
        e.sess.truncate(n)
    });
    if site_kinds.is_some() {
        with(|e| e.theirs.pop());
    }
    cx.fl.depth.set(cx.fl.depth.get() - 1);
    let next = next?;
    let next_sx = crate::sepsub::wrap_all(&joins, &back.replace("%NEXT%", &format!("symex [kregs_def, clob_def] >> {{ {next} }}")));
    let et = format!("pel_{c}_ensures {act}{outs_o}{}{}", vt(&format!("(k{site} 0)")), if mv.is_some() { read } else { String::new() });
    let le = match &mv {
        Some(_) if sys() && !cs.observation.sys() => {
            let mut s = format!("have le{site} \"lg{site} = eapp e{site} {tp}\" {{ assumption }}\n        ");
            for (i, k) in with(|e| e.frame.known.clone()).unwrap_or_default().iter().enumerate() {
                s.push_str(&format!("have kz{site}k{i} \"kcount {k} e{site} = 0 /\\ klen {k} e{site} = 0\" {{ {{ apply io_quietk >> {{ assumption | arith }} }} | {{ apply ro_quietk >> {{ assumption | arith }} }} }}\n        cases kz{site}k{i}\n        "));
            }
            s
        }
        Some(_) => format!("have le{site} \"lg{site} = eapp e{site} {tp}\" {{ assumption }}\n        "),
        None => format!("have le{site} \"lg{site} = eapp Enil {tp}\" {{ assumption }}\n        "),
    };
    let mut ef = String::new();
    if let Some(theirs) = site_kinds {
        let clause = crate::observation::frame_clause(&theirs, &format!("scount e{site}"));
        match callee_ghosts.is_empty() {
            true => ef.push_str(&format!("have efe{site} \"{clause}\" {{ have x \"{et}\" {{ assumption }}; unfold_at x [pel_{c}_ensures_def]; {{ {{ cases x; assumption }} | assumption }} }}\n        ")),
            false => ef.push_str(&format!("have efe{site} \"{clause}\" {{ {{ unfold [scount_def]; assumption }} | assumption }}\n        ")),
        }
        {
            for (i, k) in with(|e| e.frame.known.clone()).unwrap_or_default().iter().enumerate() {
                let apart: Vec<Option<bool>> = theirs.iter().map(|t| crate::observation::kinds_differ(t, k)).collect();
                let have = format!("have kf{site}k{i} \"kcount {k} e{site} = 0 /\\ klen {k} e{site} = 0\" {{ have a \"scount e{site} {k} = 0\" {{ apply efe{site}; conjs >> {{ arith | assumption | {{ simp [anyk_def] }} | {{ unfold [anyk_def]; arith }} | {{ unfold [anyk_def]; decide }} | {{ intro; arith }} }} }}; unfold_at a [scount_def]; split >> {{ assumption | {{ apply klen_none; assumption }} }} }}");
                if apart.iter().all(|d| *d == Some(true)) {
                    ef.push_str(&format!("{have}\n        cases kf{site}k{i}\n        "));
                } else if apart.iter().all(|d| *d != Some(false)) {
                    ef.push_str(&format!("once {{ {have} }}\n        once {{ cases kf{site}k{i} }}\n        "));
                }
            }
        }
    }
    let extra = match (mv.is_some(), cs.observation.io()) {
        (true, true) if cs.observation.sys() => ", sq_len_sub, gread_len, gwrote_len, sview_def, scount_def, zview_def, zcount_def, kseq_len, anyseq_len, diff_none",
        (true, true) => ", sq_len_sub, gread_len, gwrote_len, diff_none",
        (true, false) => ", sq_len_sub, gread_len",
        _ => "",
    };
    let hn = match mv.is_some() && cs.observation.sys() {
        true => format!("once {{ have hn{site} \"~(zheld {tp} (k{site} 0))\" {{ have x \"{et}\" {{ assumption }}; unfold_at x [pel_{c}_ensures_def]; cases x; assumption }} }}\n        "),
        false => String::new(),
    };
    let cont = format!(
        "{{ intro_as \"k{site}\" \"z{site}\" \"c{site}\" \"zs{site}\" \"s{site}\" \"lg{site}\"; intro\n        \
         {le}have ez{site} \"zs{site} = {}\" {{ assumption }}\n        \
         have et{site} \"{et}\" {{ assumption }}\n        \
         {hn}{}\
         rewrite [ez{site}, pcat_def]\n        \
         {next_sx} }}",
        list_text(&zs),
        match callee_ghosts.is_empty() {
            true => {
                let mine = with(|e| e.classes.clone()).unwrap_or_default();
                let other: Vec<String> = (3..=8)
                    .map(|k| k.to_string())
                    .filter(|k| cs.observation.sys() && !mine.contains(k))
                    .flat_map(|k| ["anyseq", "anycount", "anylen"].map(|v| format!("\"{v} {k} e{site}\"")))
                    .collect();
                let drop = match other.is_empty() {
                    true => String::new(),
                    false => format!("without {}\n        ", other.join(" ")),
                };
                let heads = crate::sepgen::plain_heads(&c);
                let whole = match heads.is_empty() {
                    true => String::new(),
                    false => format!("have ew{site} \"{et}\" {{ assumption }}\n        unfold_at ew{site} [pel_{c}_ensures_def{extra}]\n        "),
                };
                format!("{ef}{eager}{whole}unfold_at et{site} [pel_{c}_ensures_def{heads}{extra}]\n        {drop}")
            }
            false => {
                let mut s = format!("have eg{site} \"{et}\" {{ assumption }}\n        unfold_last [pel_{c}_ensures_def{extra}]\n        ");
                let mut name = format!("eg{site}");
                for g in &callee_ghosts {
                    s.push_str(&format!("choose {name} \"gw{site}_{g}\"\n        "));
                    name.push_str("_at");
                    s.push_str(&format!("choose {name} \"gn{site}_{g}\"\n        "));
                    name.push_str("_at");
                }
                s.push_str(&format!("unfold_at {name} [diff_none]\n        "));
                format!("{s}{ef}{eager}")
            }
        },
    );
    let std = [
        "{ simp [pcat_def] }".to_string(),
        "assumption".to_string(),
        format!("{{ simp [{upd}] }}"),
        format!("{{ simp [{upd}]; arith }}"),
        "{ apply wadd_small; arith }".to_string(),
        format!("{{ simp [{upd}]; diffs; arith }}"),
        format!("{{ simp [pickm_def, {}{upd}, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; auto }}", cx.writes),
    ];
    let mut std = std.to_vec();
    if !cs.pieces.iter().any(|p| p.mutable) {
        std.insert(2, format!("{{ simp [pickm_def, {}owned_def] }}", cx.writes));
    }
    let heavy = |std: &Vec<String>| std.iter().position(|s| s.ends_with("; auto }")).unwrap_or(std.len());
    let at = heavy(&std);
    std.insert(at, crate::sepclose::dead(&cx.writes, upd));
    if cs.pieces.is_empty() {
        let at = heavy(&std);
        std.insert(at, flowgen::no_writes(&cx.writes, upd));
    }
    if let Some(w) = wcases(cx.out, &c, upd, &cx.writes) {
        let at = heavy(&std);
        std.insert(at, w);
    }
    let x = cx.code[pc / 4].1.first().copied().unwrap_or(29);
    let (rule, xarg, xalt) = match opens().is_empty() {
        true => (format!("cs_callpt{}", xmode()), String::new(), String::new()),
        false => ("cs_callptq".to_string(), format!(" \"{}\"", xk_text(&cx.z, &opens())), format!("{} | ", exit_alt(&c, &tp))),
    };
    let mut text = format!(
        "{{ apply {rule} \"{}\" \"{}\" \"{post}\" \"q + {}\" \"n\" \"{}\" \"{}\"{xarg} \"q + {}\" \"{x}\"\n      >> {{ {zalt} | {cont} | {xalt}{} }} }}",
        list_text(&ys),
        list_text(&ws),
        cx.size,
        cx.m,
        cx.z,
        pc + 4,
        std.join(" | "),
    );
    for (k, y, rest) in pulls.iter().rev() {
        text = format!("{{ apply cs_pull \"{k}\" \"{y}\" \"{rest}\" >> {{ {{ simp [pcount_def] }} | {{ simp [pnth_def, pdel_def] }} | {text} }} }}");
    }
    if selector == 8 {
        text = text.replace("pick2_def", "pick2_8_def").replace("pickm_def", "pickm8_def").replace("pickA_def", "pickA8_def");
    }
    Ok(crate::sepsub::wrap_all(&named_args, &crate::sepsub::wrap_all(&named, &crate::sepsub::wrap_all(&pre, &text))))
}

fn use_ev(lemma: &str, c: &str, cs: &Shape, mine: &[Pt], order: &[usize], m: &(Vec<String>, String, String)) -> Res<String> {
    let mut vars = vec![];
    let mut eqs = vec![];
    let mut map = std::collections::HashMap::new();
    for (j, p) in cs.pieces.iter().enumerate() {
        vars.push(format!("a{j} l{j} s{j}"));
        eqs.push(format!("r {} = a{j}", p.base));
        eqs.push(format!("r {} = l{j}", p.len));
        map.insert(p.base, format!("a{j}"));
        map.insert(p.len, format!("l{j}"));
    }
    vars.push("ws U V".to_string());
    for (_, a) in &cs.scalars {
        let k = reg_of(a).ok_or("sep: scalar argument")?;
        vars.push(format!("x{k}"));
        eqs.push(format!("r {k} = x{k}"));
        map.insert(k, format!("x{k}"));
    }
    let sub = |t: &str| subst_r(t, &|k| map.get(&k).cloned());
    let held: Vec<Pt> = order.iter().map(|j| Pt { base: format!("a{j}"), len: format!("l{j}"), seq: format!("s{j}"), regs: None, ..mine[*j].clone() }).collect();
    let nm = cs.outs.len();
    let ys: Vec<Pt> = held[..nm].to_vec();
    let zs: Vec<Pt> = ys.iter().enumerate().map(|(j, y)| Pt { seq: format!("w{j}"), ..y.clone() }).collect();
    let yt = list_text(&ys);
    let hr = list_text(&held);
    let chain = held.iter().rev().fold("ws".to_string(), |acc, p| format!("Pcons ({}) ({acc})", p.text()));
    let mut act = cs.actual.clone();
    for (j, p) in cs.pieces.iter().enumerate() {
        act = rename(&act, &p.seq, &format!("s{j}"));
    }
    let act = sub(&act);
    let mut kn = format!("ecount e <= {} ==> elen e <= {}", m.1, m.2);
    for (j, p) in cs.pieces.iter().enumerate() {
        kn = rename(&kn, &p.seq, &format!("s{j}"));
    }
    let kn = match m.1.is_empty() {
        true => "T".to_string(),
        false => sub(&kn),
    };
    let mpos: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).collect();
    let ord: Vec<usize> = cs.outs.iter().map(|o| mpos.iter().position(|j| cs.pieces[*j].base == o.1).unwrap_or(0)).collect();
    let outs: String = ord.iter().map(|j| format!(" w{j}")).collect();
    let vt = if cs.value { format!(" {}", cs.vt) } else { String::new() };
    let vb = cs.vb.replacen(" /\\ ", " ==> ", 1);
    let bounds = match cs.bounds.is_empty() {
        true => "T".to_string(),
        false => sub(&cs.bounds),
    };
    let ws: Vec<String> = (0..nm).map(|j| format!("w{j}")).collect();
    let read = cs.observation.args("e", "t");
    let defs = cs.observation.definitions();
    let only = cs.observation.only();
    let cont = format!("!{} v e h1. {only} e ==> {kn} ==> pel_{c}_ensures {act}{outs}{vt}{read}{vb} ==> stars ({}) U V (feet_d ({yt})) (feet_e ({yt})) h1 ==> (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e t)", ws.join(" "), list_text(&zs)).replace("!  v e h1", "!v e h1").replace("! v e h1", "!v e h1");
    let mut ex = vec![];
    for p in &cs.params {
        let j = cs.pieces.iter().position(|x| x.seq == *p).ok_or("sep: param")?;
        ex.push(format!("\"s{j}\""));
    }
    let names: Vec<String> = (0..eqs.len()).map(|i| format!("e{i}")).collect();
    let haves: String = eqs.iter().zip(&names).map(|(e, k)| format!("have {k} \"{e}\" {{ assumption }}\n  ")).collect();
    let apply_k = match nm {
        0 => "apply kq \"v\" \"e\"".to_string(),
        1 => "apply kq \"w\" \"v\" \"e\"".to_string(),
        _ => format!("apply kq {}", (0..nm).map(|i| format!("\"w {i}\"")).collect::<Vec<_>>().join(" ") + " \"v\" \"e\""),
    };
    let lay = "holds_stars, all_ok_def, pok_def, readq_def, reads_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, afar_def, cond_true, cond_false";
    Ok(format!(
        "theorem {lemma}: !{} r U1 V1 h t (Q:num -> (num -> num) -> elog -> bool). {} ==>\n  \
         evlog t ==> holds (stars ({chain}) U V) h ==>\n  \
         (!q. feet_d ({chain}) q ==> U1 q /\\ V1 q) ==> (!q. feet_e ({chain}) q ==> U1 q) ==>\n  \
         {bounds} ==> pel_{c}_requires {act} ==>\n  \
         ({cont}) ==>\n  \
         pel_{c}_spec U1 V1 r h t Q\n\
         proof\n  \
         intro\n  \
         have ho \"holds (stars ({hr}) U V) h\" {{ apply holds_lhs \"{hr}\" \"ws\"; rewrite [pcat_def]; assumption }}\n  \
         have hs \"holds (stars ({hr}) U1 V1) h\" {{ apply holds_sub \"{hr}\" \"ws\" \"U\" \"V\" >> {{ {{ rewrite [pcat_def]; assumption }} | {{ intro; rewrite [pcat_def]; assumption }} | {{ rewrite [pcat_def]; assumption }} }} }}\n  \
         {haves}have kq \"{cont}\" {{ assumption }}\n  \
         unfold_at ho [{lay}]\n  \
         unfold_at hs [{lay}]\n  \
         rewrite [pel_{c}_spec2_eq, pel_{c}_spec2_def, pel_{c}_layout_def, pel_{c}_pieces_def, pel_{c}_call_def, {defs}, {lay}{}]\n  \
         split\n  \
         {{ assumption }}\n  \
         {{ {}\n  \
         conjs >> {{ assumption | {{ simp [] }} | {{ intro; {apply_k} >> {{ assumption | {{ conjs >> {{ assumption | {{ simp []; assumption }} }} }} | {{ simp []; assumption }} | {{ conjs >> assumption }} | {{ rewrite [stars_iff, all_ok_def, pok_def, readq_def, reads_def, spread_def, sunders_def, sunder_def, afar_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def]; conjs >> {{ assumption | simp [] | auto }} }} }} }} }} }}\n\
         qed\n\n",
        vars.join(" "),
        if eqs.is_empty() { "T".to_string() } else { eqs.join(" ==> ") },
        names.iter().map(|n| format!(", {n}")).collect::<String>(),
        if ex.is_empty() { String::new() } else { format!("exists {}", ex.join(" ")) }
    ))
}

pub(super) fn quiet_head(head: &str, name: &str) -> String {
    let key = "meets2 tlog (sys_conv lo hi m0) n ";
    if !on() {
        return head.to_string();
    }
    let Some((_, rest)) = head.split_once(key) else { return head.to_string() };
    let mz = rest.split(" ==> meets2 tlog ").next().unwrap_or_default();
    let mz = mz.trim_end().strip_suffix(&format!("(q + pel_{name}_size)")).unwrap_or(mz).trim_end().replacen(" anyl ", " ", 1);
    with(|e| {
        e.head = head.to_string();
        e.name = name.to_string();
    });
    format!("meets f (q + pel_{name}_size) n {mz} ==> meets f q ")
}

fn class_facts(names: &[String], sep: &str) -> String {
    let mut class_text = String::new();
    let theirs_all = with(|e| e.theirs.clone()).unwrap_or_default();
    let wide_all = with(|e| e.wide.clone()).unwrap_or_default();
    for c in with(|e| e.classes.clone()).unwrap_or_default() {
        for e in names.iter().filter(|n| n.as_str() != "Enil" && !n.starts_with("ev")) {
            let Some(ts) = theirs_all.iter().find(|t| &t.0 == e).filter(|_| wide_all.contains(e)).map(|t| &t.1) else {
                class_text.push_str(&format!("once {{ have ay{e}c{c} \"anycount {c} {e} = 0 /\\ anylen {c} {e} = 0\" {{ apply anyview_quiet; intro; have g \"3 <= k\" {{ apply anyk_ge \"{c}\"; assumption }}; have a \"!K. 2 <= K ==> kcount K {e} = 0 /\\ klen K {e} = 0\" {{ apply io_none; {{ assumption | {{ apply ro_io1; assumption }} }} }}; have b \"kcount k {e} = 0 /\\ klen k {e} = 0\" {{ apply a; arith }}; cases b; assumption }}; cases ay{e}c{c} }}{sep}once {{ have aq{e}c{c} \"!x. anyseq {c} (eapp {e} x) = anyseq {c} x\" {{ intro; apply anyseq_quiet; arith }} }}{sep}"));
                continue;
            };
            if ts.iter().any(|t| t == &format!("ANY{c}")) {
                continue;
            }
            let same: Vec<&String> = ts.iter().filter(|t| crate::observation::kind_parts(t).is_some_and(|p| p.1.to_string() == c)).collect();
            let apart: String = ts
                .iter()
                .filter(|t| crate::observation::kind_value(t).is_some())
                .filter_map(|t| crate::observation::kind_parts(t))
                .filter(|p| p.1.to_string() != c)
                .map(|(d, c2)| format!(" | {{ have nk \"~(k = 16 * {d} + {c2})\" {{ apply anyk_ne \"{c}\" >> {{ assumption | arith }} }}; arith }}"))
                .collect();
            let side = format!("{{ assumption | {{ apply anyk_ge \"{c}\"; assumption }} | {{ apply anyk_ne \"{c}\" >> {{ assumption | arith }} }} | {{ apply anyk_out >> {{ arith | assumption }} }} | arith{apart} }}");
            let frame = format!("have a \"scount {e} k = 0\" {{ apply ef{e}; conjs >> {side} }}; unfold_at a [scount_def]; assumption");
            match same.as_slice() {
                [] => class_text.push_str(&format!("once {{ have ay{e}c{c} \"anycount {c} {e} = 0 /\\ anylen {c} {e} = 0\" {{ apply anyview_quiet; intro; {frame} }}; cases ay{e}c{c} }}{sep}")),
                [k] => {
                    let Some((d, _)) = crate::observation::kind_parts(k) else { continue };
                    class_text.push_str(&format!("once {{ have ay{e}c{c} \"anycount {c} {e} = kcount (16 * {d} + {c}) {e} /\\ anylen {c} {e} = klen (16 * {d} + {c}) {e} /\\ anyseq {c} {e} = kseq (16 * {d} + {c}) {e}\" {{ apply anyview_one >> {{ arith | {{ intro; {frame} }} }} }}; cases ay{e}c{c} }}{sep}"));
                }
                _ => {}
            }
        }
    }
    class_text
}

fn order_facts<'a>(events: impl Iterator<Item = &'a String> + Clone, sep: &str) -> String {
    let mut out = String::new();
    let zero = |kind: &str| match kind {
        "0" | "1" => "{ assumption | { simp [k0_count, k1_count]; assumption } }",
        _ => "assumption",
    };
    for (i, k, j) in &with(|e| e.frame.orders.clone()).unwrap_or_default() {
        for e in events.clone().filter(|n| n.as_str() != "Enil") {
            let proof = if k == j {
                format!("{{ apply kpre_single; {{ assumption | {{ have a \"scount {e} {k} <= 1\" {{ assumption }}; unfold_at a [scount_def]; assumption }} }} }} | {{ apply kpre_single_read; assumption }} | {{ apply kpre_single_write; assumption }}")
            } else {
                format!("{{ apply kpre_quiet; {} }} | {{ apply kpre_none; {} }}", zero(k), zero(j))
            };
            out.push_str(&format!("once {{ have og{e}p{i} \"kpre {k} {j} {e} = 0\" {{ {proof} }} }}{sep}"));
        }
    }
    out
}

pub(super) fn close(text: String) -> String {
    if !on() {
        return text;
    }
    let path = with(|e| e.path.clone()).unwrap_or_default();
    let les: Vec<String> = path.iter().enumerate().map(|(i, _)| format!("le{}", path[i].0.trim_start_matches("lg"))).rev().collect();
    let es: Vec<(String, String)> = path.iter().filter_map(|p| p.1.clone()).collect();
    let n = with(|e| e.name.clone()).unwrap_or_default();
    let mut step = String::new();
    let mut still = String::new();
    for (e, b) in es.iter().filter(|x| !x.1.is_empty()) {
        step.push_str(&format!("have b{e} \"elen {e} <= {b}\" {{ assumption }}\n    "));
        if b.trim_matches(|c| c == '(' || c == ')') == "0" {
            step.push_str(&format!("have gq{e} \"!x. gread (eapp {e} x) = gread x\" {{ intro; apply gread_quiet; assumption }}\n    "));
            still.push_str(&format!("gq{e}, "));
        }
    }
    if io() {
        let quiet = with(|e| e.quiet.clone()).unwrap_or_default();
        for (e, _) in es.iter().filter(|x| quiet.contains(&x.0)) {
            step.push_str(&format!("have wz{e} \"io_only {e} /\\ wcount {e} = 0 /\\ wlen {e} = 0\" {{ apply ro_io; assumption }}\n    cases wz{e}\n    "));
        }
    }
    if !les.is_empty() {
        step.push_str(&format!("rewrite [{}]\n    ", les.join(", ")));
    }
    if es.iter().any(|x| x.0 == "Enil") {
        step.push_str("rewrite [eapp_nl]\n    ");
    }
    let es: Vec<(String, String)> = es.into_iter().filter(|x| x.0 != "Enil").collect();
    match es.is_empty() {
        true => step.push_str(&format!("apply kont{}_nil\n    ", xmode())),
        false => {
            if es.len() > 1 {
                step.push_str("rewrite [eapp_back]\n    ");
            }
            step.push_str(&format!("apply kont{}_ret\n    ", xmode()));
        }
    }
    let upd = "UPDATE_def, kregs_def, clob_def";
    let joined = match (es.len() > 1, io()) { (true, true) if sys() => "gread_split, gwrote_split, kseq_split, anyseq_split, diff_none, ", (true, true) => "gread_split, gwrote_split, ", (true, false) => "gread_split, ", _ => "" };
    let ks = ksplit();
    let joined = format!("{still}{joined}");
    let values = if counted() {
        " | { intro; ifs; { assumption | arith | { seqs; { assumption | arith | simp [] } } } } | { focus [h]; relevant; auto [sq_at_put_if] }"
    } else {
        ""
    };
    let fa = frame_alt();
    let values = match fa.is_empty() {
        true => values.to_string(),
        false => format!("{values} | {fa}"),
    };
    let (ghosts, sess, frame) = with(|e| {
        (!e.ghosts.is_empty()).then(|| (e.ghosts.clone(), e.sess.clone(), e.frame.clone()))
    }).flatten().unwrap_or_default();
    let names: Vec<String> = es.iter().map(|x| x.0.clone()).collect();
    let mut picks: Vec<String> = vec![];
    let mut session_parts: Vec<(usize, String)> = vec![];
    let befores = with(|e| e.befores.clone()).unwrap_or_default();
    let les: String = with(|e| e.path.iter().map(|p| format!("le{}, ", p.0.trim_start_matches("lg"))).collect()).unwrap_or_default();
    for (i, g) in ghosts.iter().enumerate() {
        let (kinds, pairs) = frame.session_views(g, sess.get(i));
        let (f, w, x) = session_facts(i, sess.get(i), &names, &kinds, &pairs, &befores, &les);
        picks.push(format!("\"{f}\" \"{w}\""));
        session_parts.push((sess.get(i).and_then(|s| names.iter().position(|n| n == &s.event)).unwrap_or(usize::MAX), x));
    }
    session_parts.sort_by_key(|p| p.0);
    let session_text: String = session_parts.into_iter().map(|p| p.1).collect();
    let pick = match ghosts.is_empty() {
        true => String::new(),
        false => format!("exists {}; repeat {{ rewrite [eapp_assoc] }}; ", picks.join(" ")),
    };
    if !ghosts.is_empty() {
        let theirs = with(|e| e.theirs.clone()).unwrap_or_default();
        let wide = with(|e| e.wide.clone()).unwrap_or_default();
        let done = with(|e| e.done.clone()).unwrap_or_default();
        for (i, event) in frame.late.iter().enumerate() {
            let Some((_, k)) = late_kind(event, &ghosts, &sess) else { continue };
            for (e, _) in es.iter().filter(|x| x.0 != "Enil" && !x.0.starts_with("ev")) {
                if done.contains(&format!("{k}@{e}")) {
                    continue;
                }
                let ts = theirs.iter().find(|t| &t.0 == e).filter(|_| wide.contains(e)).map(|t| &t.1);
                if let Some(f) = quiet_fact(&format!("kg{e}k{i}"), &k, e, ts) {
                    step.push_str(&f);
                    step.push_str("\n    ");
                }
            }
        }
        step.push_str(&session_text);
    }
    let class_text = class_facts(&names, "\n    ");
    step.push_str(&class_text);
    step.push_str(&order_facts(names.iter(), "\n    "));
    let mut silent = String::new();
    if io() && !super::specs().is_empty() {
        for e in names.iter().filter(|n| n.as_str() != "Enil") {
            step.push_str(&format!("once {{ have gz{e} \"gwrote {e} = SNil\" {{ apply gwrote_none; {{ assumption | arith }} }} }}\n    once {{ have gy{e} \"gread {e} = SNil\" {{ apply gread_none; {{ assumption | arith }} }} }}\n    "));
            silent.push_str(&format!("maybe_gz{e}, maybe_gy{e}, "));
        }
    }
    let mut tails = String::new();
    if names.iter().filter(|n| n.as_str() != "Enil").count() > 1 {
        for (i, k) in with(|e| e.frame.known.clone()).unwrap_or_default().iter().enumerate() {
            for e in names.iter().filter(|n| n.as_str() != "Enil") {
                step.push_str(&format!("once {{ have kt{e}k{i} \"!a. kseq {k} (eapp a {e}) = kseq {k} a\" {{ intro; apply kseq_tail; {{ assumption | arith }} }} }}\n    once {{ have kh{e}k{i} \"!b. kseq {k} (eapp {e} b) = kseq {k} b\" {{ intro; apply kseq_quiet; {{ assumption | arith }} }} }}\n    "));
                tails.push_str(&format!("maybe_kt{e}k{i}, maybe_kh{e}k{i}, "));
            }
        }
    }
    let values = if io() || sys() {
        format!("{values} | {{ once {{ intro }}; apply sq_ext {{ once {{ simp [sq_len_sub, sq_len_cat, gread_len, gwrote_len{kv}] }}; {{ assumption | arith }} }} {{ intro; once {{ simp_all [sq_at_sub, sq_len_sub, sq_at_cat, sq_len_cat, gread_len, gwrote_len{kv}] }}; via; {{ assumption | arith }} }} }}", kv = kv())
    } else {
        values
    };
    let one = format!("seqsame; split {{ simp [sq_len_sub, sq_len_cat, gread_len, gwrote_len{kv}]; {{ arith | {{ diffs; arith }} | {{ ifs; arith }} | {{ focus [h]; relevant; auto }} }} }} {{ intro; intro; simp_all [sq_at_sub, sq_len_sub, sq_at_cat, sq_len_cat, gread_len, gwrote_len{kv}]; {{ {{ paths 300 [] }} | {{ focus [h]; relevant; auto }} }} }}", kv = kv());
    let values = match super::specs().is_empty() {
        true => values,
        false => {
            let args = format!("assumption | arith | {{ unfold [zview_def, sview_def]; rewrite [kseq_len]; arith }} | {{ simp [gread_len, gwrote_len{kv}]; {{ arith | {{ diffs; arith }} }} }}", kv = kv());
            let whole = format!("simp [{silent}gwrote_app, gread_app, sq_cat_nil, sq_nil_cat, gwrote_len, gread_len]; conjs >> {{ assumption | arith | {{ matched >> {{ {args} }} }} }}");
            format!("{values} | {{ {one} }} | {{ intro; {one} }} | {{ hfrw; {one} }} | {{ intro; hfrw; {one} }} | {{ {whole} }} | {{ intro; {whole} }}")
        }
    };
    let tags: String = with(|e| e.clauses.clone()).unwrap_or_default().iter().map(|c| format!(" \"{c}\"")).collect();
    let base = format!("{tails}{joined}{}, {upd}, sq_at_put_if, sq_len_put", sizes());
    let lend = "borrow; conjs >> { assumption | arith | fits \"{ assumption | arith | link | { seqs; { assumption | arith | link } } }\" }".to_string();
    let plain = format!("assumption | arith | {{ intro; arith }} | {{ diffs; arith }} | {{ wordsr []; arith }}{values}");
    let near = match fa.is_empty() {
        true => "near".to_string(),
        false => format!("near | {fa}"),
    };
    let cheap = format!("assumption | arith | {{ intro; arith }} | {{ diffs; arith }} | {{ ifs; arith }} | {{ intro; ifs; arith }} | {{ intro; once {{ intro }}; tabled >> {{ assumption | arith }} }} | {{ intro; once {{ intro }}; via; {{ arith | {{ simp [sq_at_sub, sq_len_sub]; {{ arith | {{ ifs; arith }} | {{ diffs; arith }} }} }} }} }} | {near} | {{ {lend} }} | {{ intro; {lend} }}");
    let lined = format!("{tails}{still}{}, {upd}, sq_at_put_if, sq_len_put, eapp_assoc, eapp_nil_left, diff_cancel, diff_cancel2, arith_add_0l", sizes());
    let mut rungs = vec![format!("{{ once {{ simp [{base}] }}; conjs >> {{ {cheap} }} }}"), format!("{{ once {{ simp [{lined}] }}; conjs >> {{ {cheap} }} }}")];
    let project = || format!("{{ once {{ simp [{base}, eapp_nil_left, diff_cancel] }}; conjs >> {{ once {{ intro }}; once {{ simp_all [sview_def, scount_def, kseq_len, sq_len_sub, diff_none] }}; {{ assumption | arith | {{ paths 90 [] }} }} }} }}");
    let context = || format!("{{ once {{ simp_all [{base}] }}; conjs >> {{ {plain} }} }}");
    if watching() {
        rungs.insert(0, context());
    }
    if sys() {
        rungs.insert(0, "{ apply sq_prefix_frame >> { assumption | arith | { once { simp [sview_def, kseq_len, klen_app, sq_at_sub] }; assumption } } }".to_string());
        if ghosts.is_empty() {
            rungs.insert(0, project());
        }
    }
    if !super::specs().is_empty() {
        if sys() {
            rungs.insert(0, "{ intro; once { simp_all [sview_def, scount_def, kseq_len] }; backchain; conjs >> { assumption | arith | { paths 60 [] } } }".to_string());
            rungs.insert(0, "{ rewrite [sview_def]; matched >> { assumption | { apply sq_ext { simp [sq_len_sub, sq_len_cat, diff_none]; arith } { intro; rewrite [sq_at_sub, sq_len_sub, sq_at_cat, sq_len_cat, arith_add_0l, diff_none]; ifs >> { assumption | { apply sq_at_index; diffs; arith } } } } } }".to_string());
        }
        let ranges = "once { intro }; matched >> { assumption | arith | { simp [al_sub_sub0, arith_add_0l]; assumption } | { apply sq_ext { simp [sq_len_sub, sq_len_cat, diff_none]; arith } { intro; simp [sq_at_sub, sq_len_sub, sq_at_cat, sq_len_cat, arith_add_0l]; ifs >> { assumption | arith | { diffs; arith } } } } }";
        rungs.push(format!("{{ once {{ simp [{base}] }}; conjs >> {{ {ranges} }} }}"));
        rungs.push(format!("{{ unfold [{}diff_cancel]; once {{ simp [{base}] }}; conjs >> {{ {cheap} }} }}", super::specs()));
    }
    if !pick.is_empty() {
        rungs.push(format!("{{ numbers; once {{ simp [{base}] }}; conjs >> {{ {cheap} }} }}"));
        rungs.push(format!("{{ numbers; once {{ simp [{base}] }}; conjs >> {{ assumption | arith | {{ intro; arith }} | {{ diffs; arith }}{values} }} }}"));
    }
    rungs.push(format!("{{ once {{ simp [{base}] }}; conjs >> {{ {plain} }} }}"));
    rungs.push(format!(
        "{{ once {{ simp [{still}{sz}, {upd}, sq_at_put_if, sq_len_put, eapp_assoc, eapp_nil_left, diff_cancel, diff_cancel2, arith_add_0l] }}; conjs >> {{ assumption | arith | {near} | {{ diffs; arith }} | {{ intro; arith }} | {{ simp [gwrote_split, gread_split, wlen_app, elen_app{ks}, sq_at_sub, sq_len_sub, sq_at_cat, sq_len_cat]; {{ paths 300 [] }} }} | {{ intro; simp_all [gwrote_split, gread_split, wlen_app, elen_app{ks}, sq_at_sub, sq_len_sub, sq_at_cat, sq_len_cat, diff_cancel]; {{ paths 300 [] }} }} | {{ intro; {{ paths 300 [] }} }} | {{ intro; simp_all [{sz}, {upd}, sq_at_put_if, sq_len_put, eapp_assoc, eapp_nil_left, diff_cancel, diff_cancel2, arith_add_0l]; {{ paths 300 [] }} }} }} }}",
        sz = sizes()
    ));
    if !super::specs().is_empty() {
        rungs.push(format!("{{ unfold [{}diff_cancel]; once {{ simp [{base}] }}; conjs >> {{ {plain} }} }}", super::specs()));
    }
    if !pick.is_empty() {
        let search = format!("assumption | arith | {{ intro; arith }} | {{ diffs; arith }} | {{ paths 300 [] }}{values}");
        rungs.push(format!("{{ numbers; once {{ simp_all [{base}] }}; conjs >> {{ {search} }} }}"));
        rungs.push(format!("{{ once {{ simp_all [{base}] }}; conjs >> {{ {search} }} }}"));
    }
    rungs.push(format!("{{ once {{ simp_all [{base}] }}; conjs >> {{ {cheap} }} }}"));
    if sys() && !ghosts.is_empty() {
        rungs.push(project());
    }
    if !watching() {
        rungs.push(context());
    }
    rungs.push(format!("{{ once {{ simp [{silent}{upd}, sq_at_put_if, sq_len_put, gwrote_app, gread_app, sq_cat_nil, sq_nil_cat, gwrote_len, gread_len, sq_at_sub, sq_len_sub] }}; conjs >> {{ assumption | arith | {{ intro; ifcases >> {{ akin | arith | decide | auto }} }} | {{ intro; akin }} }} }}"));
    if io() && !super::specs().is_empty() {
        if sys() {
            let lengths = "sview_def, zview_def, cut_nil, kseq_nil, gread_nil, gwrote_nil, gread_len, gwrote_len, kseq_len, elen_nil, wlen_nil, klen_nil, elen_app, wlen_app, klen_app, eapp_assoc, anyseq_len, anyview_nil";
            let project = format!("once {{ rewrite [eapp_assoc] }}; once {{ simp [{lengths}, gwrote_app, gread_app, gwrote_none, gread_none, sq_nil_cat, sq_cat_nil] }}");
            let empty = format!("apply sq_ext {{ once {{ simp [{lengths}] }}; {{ assumption | arith }} }} {{ intro; once {{ simp_all [{lengths}] }}; arith }}");
            rungs.push(format!("{{ matched >> {{ assumption | {{ {project}; {{ assumption | arith }} }} | {{ {empty} }} }} }}"));
            rungs.push(format!("{{ once {{ simp [{upd}, sq_at_put_if, sq_len_put, eapp_assoc, eapp_nil_left] }}; once {{ intro }}; {project}; {{ assumption | {{ paths 300 [] }} }} }}"));
        }
        let out = format!("{silent}gwrote_app, gread_app, sq_nil_cat, sq_cat_nil");
        rungs.push(format!("{{ once {{ simp [{upd}] }}; conjs >> {{ once {{ intro }}; once {{ simp_all [{out}] }}; hfrw; simp [] }} }}"));
        if es.len() > 1 {
            let named = if sys() { "sview_def, zview_def, kseq_len, klen_app, " } else { "" };
            let views = format!("{tails}{named}{out}, sq_len_sub, diff_cancel, gread_len, gwrote_len");
            rungs.push(format!("{{ once {{ simp [{upd}] }}; conjs >> {{ once {{ intro }}; once {{ simp_all [{views}] }}; hfrw; {{ akin | {{ paths 300 [] }} }} }} }}"));
        }
    }
    if watching() {
        rungs.insert(0, prefix_steps());
    }
    let alts = format!(
        "{} | arith | {{ simp [ecount_app, ecount_nil]; arith }} | {{ simp [elen_app, elen_nil, sq_len_sub]; arith }} | {{ simp_all [elen_app, elen_nil, sq_len_sub]; arith }} | {{ unfold [pel_{n}_ensures_def, diff_cancel]; {pick}clauses{tags} >> {{ {} }} }} | ",
        joins().1,
        rungs.join(" | ")
    );
    let e = format!("unfold [pel_{n}_ensures_def, ");
    text.replace(&e, &format!("{e}{}, ", sizes()))
        .replacen("unfold [fpost_def, ", &format!("{step}unfold [fpost_def, "), 1).replacen("{ apply_some cq >> { assumption | ", &format!("{{ apply_some cq >> {{ assumption | {alts}"), 1)
}

fn post_ev(name: &str, s: &Shape, args: &[String], k: &str, n: &str) -> String {
    let ts: Vec<String> = s.outs.iter().map(|o| format!(" {}", o.0)).collect();
    let v = match s.value {
        true => format!(" {}", s.vt),
        false => String::new(),
    };
    let cl = match s.outs.is_empty() {
        true => String::new(),
        false => format!("{} ==> ", clauses(s)),
    };
    let read = s.observation.args("e", "t");
    let mut kn = match k.is_empty() {
        true => String::new(),
        false => format!("ecount e <= {k} ==> elen e <= {n} ==> "),
    };
    for (p, a) in s.params.iter().zip(args) {
        kn = rename(&kn, p, &format!("SEQ{a}Q"));
    }
    for a in args {
        kn = kn.replace(&format!("SEQ{a}Q"), a);
    }
    let only = s.observation.only();
    format!(
        "(!e{} v h1. {only} e ==> {kn}{cl}pel_{name}_ensures {}{}{v}{read}{} ==> G v h1 (eapp e t))",
        ts.concat(),
        actual_of(s, args),
        ts.concat(),
        s.vb.replacen(" /\\ ", " ==> ", 1)
    )
}

pub(super) fn build(out: &Path, name: &str, fr: Fr) -> Res<String> {
    let s = super::shape(out, name)?;
    let (head, own) = with(|e| (e.head.clone(), e.own.clone())).ok_or("sep: no event state")?;
    let head = if open() { budgeted(&head, name, false) } else { head };
    let params = s.params.join(" ");
    let typed: String = s.params.iter().map(|p| format!(" ({p}:seq)")).collect();
    let xs: Vec<String> = (0..s.params.len()).map(|k| format!("(x {k})")).collect();
    let bounds = match s.bounds.is_empty() {
        true => "T".to_string(),
        false => s.bounds.clone(),
    };
    let lens_p = match s.pieces.is_empty() {
        true => "T".to_string(),
        false => lens(&s, &s.params),
    };
    let lens_x = match s.pieces.is_empty() {
        true => "T".to_string(),
        false => lens(&s, &xs),
    };
    let post_p = post_ev(name, &s, &s.params, &own.0, &own.1);
    let post_x = post_ev(name, &s, &xs, &own.0, &own.1);
    let n = name;
    let act = actual_of(&s, &s.params);
    let w = fr.words;
    let fprem = format!(
        "code_is f lo hi m0 ==> meets2 tlog (sys_conv lo hi m0) n {} anyl {} (q + pel_{name}_size) ==> r 31 = b + n + 8 * {w} ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = {w} ==>\n  ",
        fr.m, fr.z
    );
    let state = format!("stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) {w} fr) (pel_{name}_pieces r {params}))) U V");
    let fhave = format!(
        "have sp0 \"DIFF (r 31) {} = b + n\" {{ diffs; arith }}\n  have md \"MOD (b + n) 16 = 0\" {{ arith }}\n  have mt \"meets2 tlog (sys_conv lo hi m0) n {} anyl {} (q + pel_{name}_size)\" {{ assumption }}\n  unfold_at mt [pel_{name}_size_def]\n  ",
        fr.bytes, fr.m, fr.z
    );
    let wd = crate::sepclose::facts(out, n, &s.scalars, &super::specs()) + &crate::sepclose::words(&act, &s.pieces.iter().flat_map(|p| [p.base, p.len]).collect::<Vec<_>>());
    let start = crate::sepsub::wrap_all(&fr.carve, &format!("symex >> {{ {} }}", fr.alts));
    let tri = format!(
        "theorem pel_{n}_tri: !f lo hi m0 q (r:num -> num) z c (U:num -> bool) (V:num -> bool) (t:elog) (G:num -> (num -> num) -> elog -> bool){typed} n b cs fr{bud}.\n  \
         {fprem}installed pel_{n}_code f q ==> q + pel_{n}_size < WORD ==> {lens_p} ==> {bounds} ==>\n  \
         pel_{n}_requires {act} ==> evlog t ==>\n  \
         {post_p} ==>\n  \
         tri f (cst q r z c ({state})) {kt}\n\
         proof\n  \
         intro\n  \
         have ti \"installed pel_{n}_code f q\" {{ assumption }}\n  \
         unfold_at ti [pel_{n}_code_def, installed_def, add_assoc]\n  \
         have sz \"q + pel_{n}_size < WORD\" {{ assumption }}\n  \
         unfold_at sz [pel_{n}_size_def]\n  \
         have rq \"pel_{n}_requires {act}\" {{ assumption }}\n  \
         unfold_at rq [pel_{n}_requires_def]\n  \
         have cq \"{post_p}\" {{ assumption }}\n  \
         {fhave}{wd}rewrite [pel_{n}_pieces_def]\n  \
         {}{start}\n\
         qed\n",
        fr.cuts,
        bud = if open() { " (bud:num) (hx:num -> num)" } else { "" },
        kt = kont("t"),
    );
    let x = {
        let mut x = s.params.last().cloned().unwrap_or_default();
        for (k, p) in s.params.iter().enumerate().rev().skip(1) {
            x = format!("if j = {k} then {p} else {x}");
        }
        match s.params.is_empty() {
            true => "@y:'a. T".to_string(),
            false => format!("\\j. {x}"),
        }
    };
    let feet = feet(n, &s, &xs.join(" "));
    let ensw = match s.outs.len() {
        1 => "w".to_string(),
        k => (0..k).map(|i| format!("(w {i})")).collect::<Vec<_>>().join(" "),
    };
    let wn = match s.outs.len() {
        1 => s.outs[0].0.clone(),
        _ => {
            let mut w = s.outs.last().map(|o| o.0.clone()).unwrap_or_default();
            for (k, o) in s.outs.iter().enumerate().rev().skip(1) {
                w = format!("if j = {k} then {} else {w}", o.0);
            }
            format!("\\j. {w}")
        }
    };
    let v = match s.value {
        true => format!(" {}", s.vt),
        false => String::new(),
    };
    let read = s.observation.args("e", "t");
    let defs = s.observation.definitions();
    let only = s.observation.only();
    let lim = match own.0.is_empty() {
        true => String::new(),
        false => format!(" ecount e <= {} /\\ elen e <= {} /\\", own.0, own.1),
    };
    let (cw, wv) = match s.outs.is_empty() {
        true => (format!("!e (w:num) v. {only} e /\\{lim} pel_{n}_ensures {act}{v}{read}{} ==> (!h1. G v h1 (eapp e t))", s.vb), "\"e\" \"0\" \"v\"".to_string()),
        false => (format!("!e w v. {only} e /\\{lim} pel_{n}_ensures {act} {ensw}{v}{read}{} ==> (!h1. {} ==> G v h1 (eapp e t))", s.vb, s.body), format!("\"e\" \"{wn}\" \"v\"")),
    };
    let act_x = actual_of(&s, &xs);
    let contract = format!(
        "{head}\n\
         proof\n  \
         intro\n  \
         apply meets2{xm}_eqn \"tlog\" \"sys_conv lo hi m0\" \"n + 8 * {w}\" >> {{ arith | {{\n  \
         apply tri_fnt{xm} \"within lo hi (fetch m0)\" \"lo\" \"hi\" \"m0\" \"q\" \"n\" \"{w}\" \"pel_{n}_writes\" \"pel_{n}_spec\" \"\\r x. pel_{n}_pieces r {xsj}\" \"\\r x t G. {lens_x} /\\ {bounds} /\\ pel_{n}_requires {act_x} /\\ evlog t /\\ {post_x}\"\n  \
         {{ simp [code_is_def] }}\n  \
         {{ intro; apply pel_{n}_tri >> {{ assumption | simp [] | {{ simp [code_is_def] }} }} }}\n  \
         {{ intro\n    \
         have sp \"pel_{n}_spec U V r h t G\" {{ assumption }}\n    \
         unfold_at sp [pel_{n}_spec2_eq, pel_{n}_spec2_def, pel_{n}_layout_def, pel_{n}_call_def, {defs}]\n    \
         have hl \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption | {{ unfold [holds_stars, pel_{n}_pieces_def, all_ok_def, spread_def]; simp [] }} }}\n    \
         have ln \"{lens_p}\" {{ {{ have y \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption }}; unfold_at y [holds_stars, pel_{n}_pieces_def, all_ok_def, pok_def, spread_def]; conjs >> assumption }} | simp [] }}\n    \
         have cw \"{cw}\" {{ assumption }}\n    \
         exists \"{x}\"\n    \
         simp []\n    \
         conjs >> {{ assumption | {{ intro; apply cw {wv} >> {{ assumption | {{ conjs >> assumption }} | {{ simp []; assumption }} | {{ intro; simp []; auto }} | auto }} }} }} }}\n  \
         {{ intro; apply pel_{n}_spec_log \"U\" \"V\" \"r\" \"h\" \"t\" \"G\"; assumption }}\n  \
         {{ {feet} }} }} }}\n\
         qed\n",
        xsj = xs.join(" "),
        xm = xmode(),
    );
    let bytes = format!("theorem pel_{n}_bytes: blen pel_{n}_machine = pel_{n}_size\nproof simp [blen_block, pel_{n}_machine_def, pel_{n}_size_def] qed\n");
    Ok(format!("{tri}\n{bytes}\n{contract}"))
}

static GH: std::sync::Mutex<(Vec<String>, Vec<u64>, Vec<bool>)> = std::sync::Mutex::new((vec![], vec![], vec![]));

pub fn loops(g: &[String], kr: &[u64], open: &[bool]) {
    if let Ok(mut x) = GH.lock() {
        *x = (g.to_vec(), kr.to_vec(), open.to_vec());
    }
}

pub(super) struct Head {
    pub var: String,
    pub prem: String,
    pub post: String,
    pub le: String,
    saved: Vec<(String, Option<(String, String)>)>,
}

fn bare(x: &str) -> &str {
    let mut x = x.trim();
    loop {
        let Some(y) = x.strip_prefix('(').and_then(|y| y.strip_suffix(')')) else { return x };
        let mut depth = 0i32;
        let whole = y.chars().all(|c| {
            depth += match c {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            depth >= 0
        }) && depth == 0;
        if !whole {
            return x;
        }
        x = y.trim();
    }
}

fn rounds(mes: &str) -> String {
    let inner = bare(mes);
    let Some((cond, body)) = inner.strip_prefix("if ").and_then(|x| x.split_once(" then 0 else ")) else { return mes.to_string() };
    let Some(flag) = bare(cond).strip_suffix(" = 1") else { return mes.to_string() };
    let Some(body) = bare(body).strip_suffix(" + 1") else { return mes.to_string() };
    if flag.contains(" then ") {
        return mes.to_string();
    }
    format!("(if {flag} = 1 then 0 else {})", rounds(body))
}

pub(super) fn head(pc: usize, l: usize, mes: &str, tr: &dyn Fn(&str) -> String, seen: Option<String>) -> Option<Head> {
    if !on() {
        return None;
    }
    let mes = &rounds(mes);
    let (g, kr) = GH.lock().ok().map(|x| (x.0.get(l).cloned().unwrap_or_default(), x.1.get(l).copied().unwrap_or(0)))?;
    let g = seen.unwrap_or(g);
    let own = with(|e| e.own.0.clone())?;
    let ev = format!("ev{pc}");
    let only = joins().0;
    let mut prem = match kr {
        _ if own.is_empty() => format!("lg{pc} = eapp {ev} t /\\ {only} {ev}"),
        0 => format!("lg{pc} = eapp {ev} t /\\ {only} {ev} /\\ ecount {ev} <= {own}"),
        _ => format!("lg{pc} = eapp {ev} t /\\ {only} {ev} /\\ ecount {ev} + {kr} * ({mes}) <= {own}"),
    };
    if !g.is_empty() && g != "T" {
        let gt = crate::observation::instantiate(&tr(&g), &format!("(elen {ev})"), &ev);
        prem.push_str(&format!(" /\\ {gt}"));
    }
    let mut le = format!("have le{pc} \"lg{pc} = eapp {ev} t\" {{ assumption }}\n    ");
    if let Some((true, Some(own))) = with(|e| (e.sys, e.frame.complete.clone())) {
        let clause = crate::observation::frame_clause(&own, &format!("scount {ev}"));
        prem.push_str(&format!(" /\\ {clause}"));
        le.push_str(&format!("have ef{ev} \"{clause}\" {{ assumption }}\n    "));
    }
    for monitor in with(|e| e.frame.throughout.clone())? {
        prem.push_str(&format!(" /\\ ({})", monitor.check(&ev)));
    }
    let saved = with(|e| std::mem::replace(&mut e.path, vec![(format!("lg{pc}"), Some((ev.clone(), String::new())))]))?;
    Some(Head {
        var: format!("lg{pc}"),
        prem: format!("evlog lg{pc} ==> (?{ev}. {prem})"),
        post: kont(&format!("lg{pc}")),
        le,
        saved,
    })
}

pub(super) fn looping(l: usize) -> bool {
    GH.lock().ok().is_some_and(|x| x.2.get(l).copied().unwrap_or(false))
}

pub(super) fn exit(pc: usize) -> String {
    let name = with(|e| e.name.clone()).unwrap_or_default();
    if watching() {
        return format!("apply tri_now; intro; apply kontx_exit; have xe{pc} \"lg{pc} = eapp ev{pc} t\" {{ assumption }}; have xs{pc} \"espent bud lg{pc}\" {{ assumption }}; once {{ simp [] }}; conjs >> {{ assumption | {{ unfold_at xs{pc} [xe{pc}]; assumption }} | {{ unfold [pel_{name}_allowed_def, pel_{name}_may_def]; once {{ rewrite [xe{pc}] }}; conjs >> {{ {{ unfold [sys_any_def]; exists \"ev{pc}\"; split {{ simp }} {{ assumption }} }} | {{ apply watch_ok; assumption }} }} }} }}");
    }
    let bound = if sys() { "sys_any" } else if with(|e| e.own.0.is_empty()).unwrap_or(false) { "io_any" } else if io() { "io_ok" } else { "rd_ok" };
    format!(
        "apply tri_now; intro; apply kontx_exit; have xe{pc} \"lg{pc} = eapp ev{pc} t\" {{ assumption }}; have xs{pc} \"espent bud lg{pc}\" {{ assumption }}; simp []; {{ assumption | {{ unfold_at xs{pc} [xe{pc}]; assumption }} | {{ split >> {{ assumption | {{ unfold_at xs{pc} [xe{pc}]; assumption }} | {{ unfold [pel_{name}_allowed_def, pel_{name}_may_def, {bound}_def]; obtain \"?ev{pc}x. lg{pc} = eapp ev{pc}x t\" {{ exists \"ev{pc}\"; assumption }}; exists \"ev{pc}\"; conjs >> {{ assumption | arith | {{ simp []; arith }} | {{ apply elen_quiet; arith }} | {{ apply io_sys; assumption }} | {{ apply ro_sys; assumption }} | {{ focus [h]; auto }} }} }} }} }} | {{ unfold [pel_{name}_allowed_def, pel_{name}_may_def, {bound}_def]; obtain \"?ev{pc}x. lg{pc} = eapp ev{pc}x t\" {{ exists \"ev{pc}\"; assumption }}; exists \"ev{pc}\"; conjs >> {{ assumption | arith | {{ simp []; arith }} | {{ apply elen_quiet; arith }} | {{ apply io_sys; assumption }} | {{ apply ro_sys; assumption }} | {{ focus [h]; auto }} }} }} }}"
    )
}

pub(super) fn head_done(h: Head) {
    with(|e| e.path = h.saved);
}

pub(super) fn progress() -> Option<String> {
    if !open() {
        return None;
    }
    let path = with(|e| e.path.clone())?;
    let quiet = with(|e| e.quiet.clone()).unwrap_or_default();
    let (wide, kinds) = with(|e| (e.wide.clone(), e.frame.known.clone())).unwrap_or_default();
    let mut les = vec![];
    let mut facts = String::new();
    let mut sizes = vec![];
    if let Some((lg, Some((e, _)))) = path.first() {
        facts.push_str(&format!("have zl{e} \"esize {lg} = esize {e} + esize t\" {{ simp [le{}, esize_len] }}; ", lg.trim_start_matches("lg")));
        sizes.push(format!("zl{e}"));
    }
    for (lg, b) in path.iter().skip(1) {
        les.push(format!("le{}", lg.trim_start_matches("lg")));
        if let Some((e, _)) = b.as_ref().filter(|b| b.0 != "Enil" && wide.contains(&b.0)) {
            facts.push_str(&format!("have zc{e} \"ecount {e} + wcount {e} <= esize {e}\" {{ apply count_size }}; "));
            facts.push_str(&format!("have zp{e} \"elen {e} = 0 \\/ 0 < ecount {e}\" {{ apply elen_some }}; "));
            for (i, k) in kinds.iter().enumerate() {
                facts.push_str(&format!("have zk{i}{e} \"klen {k} {e} = 0 \\/ 0 < kcount {k} {e}\" {{ apply klen_some }}; "));
                facts.push_str(&format!("have zn{i}{e} \"kcount {k} {e} <= esize {e}\" {{ apply kcount_size }}; "));
            }
            continue;
        }
        if let Some((e, _)) = b.as_ref().filter(|b| b.0 != "Enil") {
            let io = if quiet.contains(e) { "apply ro_io1; assumption" } else { "assumption" };
            facts.push_str(&format!("have zs{e} \"esize {e} = ecount {e} + wcount {e}\" {{ apply io_size; {io} }}; "));
            sizes.push(format!("zs{e}"));
            facts.push_str(&format!("have zp{e} \"elen {e} = 0 \\/ 0 < ecount {e}\" {{ apply elen_some }}; "));
        }
    }
    les.reverse();
    let rw: String = les.iter().map(|l| format!("{l}, ")).collect();
    let zs: String = sizes.iter().map(|l| format!("{l}, ")).collect();
    let upd = "UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put";
    let kv = if sys() { ", sview_def, scount_def, zview_def, zcount_def, kseq_len" } else { "" };
    Some(format!(
        "{{ unfold [eprog_def]; {facts}simp_all [{rw}eprog_def, esize_len, eapp_nil_left, {zs}{upd}{kv}]; {{ arith | {{ left; arith }} | {{ right; split >> {{ arith | assumption | {{ paths 300 [] }} | {{ wordsr []; {{ paths 300 [] }} }} | {{ focus [h]; relevant; auto }} }} }} | {{ left; wordsr []; {{ paths 300 [] }} }} | {{ left; focus [h]; relevant; auto }} | {{ paths 300 [] }} | {{ wordsr []; {{ paths 300 [] }} }} | {{ focus [h]; relevant; auto }} }} }}"
    ))
}

fn silent_views(caller: &[String], calls: &[(String, Vec<String>)]) -> (String, String) {
    let mut facts = String::new();
    let mut rules = String::new();
    for (event, effects) in calls {
        for (i, k) in caller.iter().enumerate() {
            if effects.iter().any(|t| crate::observation::kinds_differ(t, k) == Some(false)) {
                continue;
            }
            let name = format!("empty{event}k{i}");
            facts.push_str(&format!("once {{ have {name} \"kseq {k} {event} = SNil\" {{ apply sq_len_zero_nil; rewrite [kseq_len]; assumption }} }}; "));
            rules.push_str(&format!(", maybe_{name}"));
        }
    }
    if !rules.is_empty() {
        rules.push_str(", sq_nil_cat, sq_cat_nil");
    }
    (facts, rules)
}

fn watching() -> bool {
    with(|e| !e.frame.throughout.is_empty()).unwrap_or(false)
}

fn prefix_steps() -> String {
    let counts = "once { simp [kcount_app, kcount_nil] }; once { simp_all [scount_def] }; arith";
    let claims = with(|e| e.frame.throughout.clone()).unwrap_or_default();
    let mut rules = String::new();
    let mut definitions = Vec::new();
    super::SPECS.with(|s| {
        let specs = s.borrow();
        for (head, lemma) in &specs.lemmas {
            if claims.iter().any(|c| &c.predicate == head) {
                rules.push_str(&format!("{{ apply_given {lemma}; conjs >> {{ assumption | arith }} }} | "));
            }
        }
        for claim in &claims {
            let head = format!("spec_{}", claim.predicate);
            let def = format!("{head}_def");
            if specs.uses.contains_key(&head) && !definitions.contains(&def) {
                definitions.push(def);
            }
        }
    });
    let simple = match definitions.is_empty() {
        true => String::new(),
        false => format!(" | {{ unfold [{}]; once {{ simp_all [kseq_len, klen_app, klen_nil] }}; conjs >> {{ assumption | arith }} }}", definitions.join(", ")),
    };
    let now = format!("once {{ simp [eapp_assoc] }}; once {{ simp_all [sview_def] }}; {{ assumption | {rules}{{ backchain; conjs >> {{ assumption | arith }} }} | {{ fwd; assumption }}{simple} }}");
    let extend = format!("apply prefixes_step {{ {counts} }} {{ intro; {{ {{ {counts} }} | {{ {now} }} }} }}");
    format!("{{ simp [prefixes_def] }} | {{ once {{ rewrite [eapp_assoc] }}; repeat {{ {extend} }}; {{ assumption | {{ apply prefixes_idle; {counts} }} | {{ apply prefixes_single {{ {counts} }} {{ {now} }} }} }} }}")
}

pub(super) fn witness() -> Option<String> {
    if !on() {
        return None;
    }
    let path = with(|e| e.path.clone())?;
    let mut w = "Enil".to_string();
    let mut les = vec![];
    for (lg, b) in &path {
        les.push(format!("le{}", lg.trim_start_matches("lg")));
        let x = b.as_ref().map(|b| b.0.clone()).unwrap_or_else(|| "Enil".to_string());
        w = match w.as_str() {
            "Enil" => x,
            _ => format!("eapp {x} ({w})"),
        };
    }
    les.reverse();
    let rw = les.iter().map(|l| format!("{l}, ")).collect::<String>();
    let upd = "UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put";
    let observed = if counted() {
        format!("{{ simp [ecount_app, elen_app, elen_def, ecount_def, gread_len, {upd}]; focus [h]; relevant; auto }} | ")
    } else {
        String::new()
    };
    let only = joins().0;
    let eq = if sys() { "sys_app_eq" } else if io() { "io_app_eq" } else { "ro_app_eq" };
    let kv = kv();
    let ks = if sys() { ", kseq_split, anyseq_split" } else { "" };
    let mut facts = String::new();
    let mut lengths = String::new();
    let mut wrote = String::new();
    let mut still = String::new();
    if sys() {
        let through: Vec<String> = path.iter().filter_map(|(_, b)| b.as_ref().map(|b| b.0.clone())).collect();
        facts.push_str(&class_facts(&through, "; "));
        facts.push_str(&order_facts(through.iter().filter(|e| !e.starts_with("ev")), "; "));
    }
    if !crate::sepgen::join_rules().is_empty() {
        for (_, b) in &path {
            if let Some((e, bound)) = b.as_ref().filter(|b| b.0 != "Enil" && b.1.trim_matches(|c| c == '(' || c == ')') == "0") {
                facts.push_str(&format!("have gq{e} \"!x. gread (eapp {e} x) = gread x\" {{ intro; apply gread_quiet; {{ assumption | arith }} }}; "));
                still.push_str(&format!("gq{e}, "));
                let _ = bound;
            }
        }
    }
    if io() {
        let quiet = with(|e| e.quiet.clone()).unwrap_or_default();
        for (_, b) in &path {
            if let Some((e, _)) = b.as_ref().filter(|b| quiet.contains(&b.0)) {
                facts.push_str(&format!("have wz{e} \"io_only {e} /\\ wcount {e} = 0 /\\ wlen {e} = 0\" {{ apply ro_io; assumption }}; cases wz{e}; "));
                if !crate::sepgen::join_rules().is_empty() {
                    facts.push_str(&format!("have wq{e} \"!x. gwrote (eapp {e} x) = gwrote x\" {{ intro; apply gwrote_quiet; arith }}; "));
                    still.push_str(&format!("wq{e}, "));
                }
            }
        }
        if !crate::sepgen::join_rules().is_empty() {
            for (_, b) in &path {
                let Some((e, _)) = b.as_ref().filter(|b| b.0 != "Enil" && !b.0.starts_with("ev") && !quiet.contains(&b.0)) else { continue };
                facts.push_str(&format!("once {{ have wq{e} \"!x. gwrote (eapp {e} x) = gwrote x\" {{ intro; apply gwrote_quiet; {{ assumption | arith }} }} }}; "));
                still.push_str(&format!("maybe_wq{e}, "));
            }
        }
        let sizes = format!("wlen_app, wlen_def, wcount_app, wcount_def, elen_app, elen_def, ecount_app, ecount_def, gread_len, gwrote_len{kv}");
        lengths = format!("{{ simp [{sizes}, {upd}]; {{ arith | {{ diffs; arith }} }} }} | ");
        wrote = format!("{{ simp [{sizes}, {upd}]; focus [h]; relevant; auto }} | {{ simp [{sizes}, {upd}]; wordsr []; {{ paths 300 [] }} }} | {{ simp_all [{sizes}, {upd}, diff_cancel]; {{ arith | {{ diffs; arith }} | {{ paths 300 [] }} | {{ wordsr []; {{ paths 300 [] }} }} | {{ focus [h]; relevant; auto }} }} }} | ");
    }
    let counts = format!(" | {{ intro; simp_all [{upd}, eapp_nil_left, elen_app, ecount_app, wlen_app, wcount_app{kv}, diff_cancel]; paths 300 [al_mod_lt] }} | {{ simp_all [{upd}, eapp_nil_left, elen_app, ecount_app, wlen_app, wcount_app{kv}, diff_cancel]; paths 300 [al_mod_lt] }}");
    let counts = format!("{counts} | {{ simp [{upd}, eapp_nil_left]; intro; akin }} | {{ intro; akin }}");
    let rules = crate::sepgen::join_rules();
    let prior = if watching() { "[prefixes] " } else { "" };
    let prefix = if watching() { format!("{} | ", prefix_steps()) } else { String::new() };
    let forward = "once { fwd }; ";
    let (shared, local) = if watching() && !rules.is_empty() { (forward, "") } else { ("", forward) };
    let mut direct = String::new();
    let counts = match rules.is_empty() {
        true => counts,
        false => {
            let (empty, erase) = if sys() {
                with(|e| silent_views(&e.frame.known, &e.theirs)).unwrap_or_default()
            } else {
                Default::default()
            };
            let views = if sys() { ", sview_def, zview_def, kseq_app, anyseq_app" } else { "" };
            let parts = format!("elen_join, wlen_join, gread_app, gwrote_app{views}{erase}");
            let laws = rules.join(", ");
            let join = format!("{parts}, {laws}");
            let lengths = format!("gwrote_len, gread_len, diff_cancel, diff_none{kv}");
            let substitute = if sys() { "substs [kseq, anyseq]" } else { "substs" };
            let apply = format!("once {{ intro }}; simp_all [{parts}]; {local}once {{ {substitute} }}; apply_true [{laws}]");
            if !empty.is_empty() {
                facts.push_str(&empty);
                let known = "assumption | { backchain; simp [] }";
                let guard = format!("once {{ take condition; simp_at condition [{upd}] }}");
                let finish = format!("{{ {known} | {{ apply_true [{laws}] >> {{ {known} }} }} | {{ rewrite [{laws}]; once {{ simp_all [kseq_len] }}; {{ {known} }} }} }}");
                direct.push_str(&format!("{{ {guard}; simp_all [{parts}]; {local}once {{ {substitute} }}; {finish} }} | "));
                if with(|e| !e.frame.orders.is_empty()).unwrap_or(false) {
                    let project = "sview_def, scount_def, kseq_len";
                    direct.push_str(&format!("{{ simp [{upd}, {project}, kcount_app, klen_app, kpre_app, kcount_nil, klen_nil, kpre_nil]; once {{ intro }}; simp_all [{project}]; {local}ifcases >> {{ assumption | arith | {{ backchain; conjs >> {{ assumption | arith }} }} | {{ relevant; auto }} }} }} | "));
                }
            }
            let apply = format!("{{ {apply} >> {{ assumption | {{ simp_all [gread_len, gwrote_len, {upd}, eapp_nil_left, diff_cancel]; {{ assumption | paths 300 [] }} }} }} }}");
            let rewrite = format!("{{ simp_all [{join}]; once {{ simp [{upd}, eapp_nil_left, diff_cancel] }}; once {{ intro }}; once {{ simp_all [{lengths}] }}; {{ simp [] | {{ hfrw; simp [] }} | {{ paths 300 [] }} }} }}");
            let counts = if direct.is_empty() {
                format!("{counts} | {apply} | {rewrite}")
            } else {
                direct.push_str(&format!("{apply} | {rewrite} | "));
                counts
            };
            format!(
                "{counts} | {{ intro; simp_all [{upd}, eapp_nil_left, diff_cancel, {still}gread_app, gwrote_app{kv}, {r}]; {{ paths 300 [al_mod_lt] | {{ wordsr []; paths 300 [al_mod_lt] }} }} }} | {{ simp_all [{upd}, eapp_nil_left, diff_cancel, {still}gread_app, gwrote_app{kv}, {r}]; {{ paths 300 [al_mod_lt] | {{ wordsr []; paths 300 [al_mod_lt] }} }} }}",
                r = rules.join(", ")
            )
        }
    };
    let wsplit = match io() {
        false => String::new(),
        true => format!(" | {{ intro; simp [{upd}, gwrote_split{ks}, gread_split, wlen_app, wlen_def, elen_app, elen_def, gread_len, gwrote_len{kv}, sq_at_cat, sq_len_cat, sq_at_sub, sq_len_sub]; {{ {{ paths 300 [] }} | {{ brief {{ auto }} }} | {{ ifs; {{ {{ focus [h]; relevant; auto }} | {{ brief {{ auto }} }} }} }} }} }} | {{ intro; simp_all [{upd}, diff_cancel, gwrote_split{ks}, gread_split, wlen_app, elen_app, gread_len, gwrote_len{kv}]; {{ paths 300 [] }} }} | {{ intro; simp_all [{upd}, eapp_nil_left, diff_cancel, gwrote_split{ks}, gread_split, wlen_app, elen_app, gread_len, gwrote_len{kv}, sq_at_cat, sq_len_cat, sq_at_sub, sq_len_sub]; {{ {{ paths 300 [] }} | {{ ifcases >> {{ paths 300 [] }} }} | {{ paths 1200 [] }} }} }}"),
    };
    let basic = format!("assumption | {{ simp [{upd}]; {{ arith | {{ diffs; arith }} }} }} | ");
    let checks = if direct.is_empty() {
        format!("{observed}{lengths}{wrote}{basic}")
    } else {
        format!("{lengths}{basic}{direct}{observed}{wrote}")
    };
    Some(format!(
        "{{ {facts}exists \"{w}\"; {shared}clauses {prior}\"loop\" >> {{ {prefix}{{ simp [{rw}eapp_assoc, eapp_def] }} | {{ simp [{eq}, {only}_def]; conjs >> {{ assumption | {{ apply ro_io1; assumption }} | {{ apply io_sys; assumption }} | {{ apply ro_sys; assumption }} }} }} | {{ simp [ecount_app, ecount_def, {upd}]; {{ arith | {{ diffs; arith }} }} }} | {{ simp [elen_app, elen_def, gread_len, {upd}]; {{ arith | {{ diffs; arith }} }} }} | {checks}{{ simp [UPDATE_def, kregs_def, clob_def]; intro; simp [gread_split, elen_app, elen_def, gread_len, sq_at_cat, sq_len_cat, sq_at_sub, sq_len_sub, sq_at_put_if, sq_len_put]; {{ paths 300 [] }} }} | {{ intro; simp [{upd}, gread_split, elen_app, elen_def, gread_len, sq_at_cat, sq_len_cat, sq_at_sub, sq_len_sub]; brief {{ auto }} }}{wsplit}{counts}{fa} }} }}",
        fa = match frame_alt() { f if f.is_empty() => f, f => format!(" | {f}") }
    ))
}


#[cfg(test)]
mod tests {
    use super::*;

    fn observations(views: &str) -> crate::syntax::FnDef {
        let src = format!("pub fn examine(xPELRESPELHERE: usize) -> (answer: usize) {views} {{ return xPELRESPELHERE; }}");
        let Item::Fn(f) = crate::syntax::lits(&src).unwrap().pop().unwrap() else { panic!() };
        f
    }

    #[test]
    fn stream_joins_require_a_proved_empty_projection() {
        let views = vec!["51".into(), "52".into(), "67".into(), "68".into()];
        let calls = vec![("e1".into(), vec!["51".into(), "ANY4".into()]), ("e2".into(), vec!["67".into(), "68".into()])];
        let (facts, rules) = silent_views(&views, &calls);
        assert_eq!(facts.matches("apply sq_len_zero_nil; rewrite [kseq_len]; assumption").count(), 3);
        assert!(facts.contains("kseq 67 e1 = SNil"));
        assert!(facts.contains("kseq 51 e2 = SNil"));
        assert!(facts.contains("kseq 52 e2 = SNil"));
        assert_eq!(rules, ", maybe_emptye1k2, maybe_emptye2k0, maybe_emptye2k1, sq_nil_cat, sq_cat_nil");
        let same = [("e3".into(), vec!["ANY3".into(), "ANY4".into()])];
        assert_eq!(silent_views(&views, &same), Default::default());
    }

    #[test]
    fn opening_identity_ignores_markers_and_non_open_views() {
        let f = observations("writes stderr opens file 3 as base opens any file as a opens any file as b
            views opens as all opens file xPELRESPELHERE as p closes file answer as c writes file hidden as d");
        let frame = crate::observation::frame_events(&f);
        let ghosts = crate::observation::ghosts(&f);
        assert_eq!(crate::observation::frame_kinds(&f), [
            "36", "53", "ANY5", "(16 * v_xPELRESPELHERE + 5)", "(16 * v_answer + 6)", "(16 * v_hidden + 4)",
        ]);
        let args = [("v_xPELRESPELHERE".to_string(), "(r 0)".to_string())];
        let (kinds, sessions) = call_events(3, &frame, &ghosts, &args, &|term| {
            assert_eq!(term, "(r 0)");
            "7".into()
        });
        assert_eq!(kinds, ["36", "53", "ANY5", "117", "(16 * (k3 0) + 6)", "(16 * gw3_hidden + 4)"]);
        assert!(sessions.is_empty());
    }

    #[test]
    fn caller_binds_only_the_exact_ghost_and_keeps_order_indices() {
        let mut f = observations("opens file f as fa closes file f as fc opens file file as fb closes file file as fd
            opens file answer as resultview reads file xPELRESPELHERE as named");
        f.orders = [("fa", "fc"), ("fa", "fd"), ("fb", "fd"), ("named", "named"), ("read", "write")]
            .into_iter().map(|(a, b)| (a.into(), b.into())).collect();
        let ghosts = crate::observation::ghosts(&f);
        let frame = CallerFrame::new(&f);
        assert_eq!(ghosts, ["f", "file"]);
        assert!(frame.complete.is_none());
        let read = "(16 * (r 0) + 3)";
        assert_eq!(frame.known, [read]);
        assert_eq!(frame.orders, [(3, read.to_string(), read.to_string()), (4, "0".into(), "1".into())]);
        let sessions = [
            Session { file: "gw4_file".into(), event: "e4".into(), origin: SessionOrigin::Ghost("gn4_file".into()) },
            Session { file: "0".into(), event: "e7".into(), origin: SessionOrigin::Returned },
        ];
        let (kinds, pairs) = frame.session_views("f", sessions.first());
        assert_eq!(kinds, ["(16 * gw4_file + 5)", "(16 * gw4_file + 6)"]);
        assert_eq!(pairs, [(kinds[0].clone(), kinds[1].clone())]);
        assert_eq!(late_kind(&frame.late[0], &ghosts, &sessions), Some((0, kinds[0].clone())));
        assert_eq!(late_kind(&frame.late[2], &ghosts, &sessions[..1]), None);
        assert_eq!(late_kind(&frame.late[2], &ghosts, &sessions), Some((1, "5".into())));
        assert_eq!(late_kind(&frame.late[4], &ghosts, &sessions), None);
        let (kinds, pairs) = frame.session_views("file", None);
        assert!(kinds.is_empty() && pairs.is_empty());
        let (_, witness, proof) = session_facts(1, None, &["e4".into()], &kinds, &pairs, &[], "");
        assert_eq!(witness, "pw1");
        assert!(proof.contains("cut (e4) 0 pw1 = Enil"));
    }

    #[test]
    fn caller_keeps_numeric_width_and_distinguishes_class_views() {
        let mut f = observations("writes stderr opens any file as a opens any file as b views opens as all
            opens file 18446744073709551615 as base closes file xPELRESPELHERE as p");
        f.orders = [("a", "p"), ("all", "p"), ("base", "p"), ("base", "p")]
            .into_iter().map(|(a, b)| (a.into(), b.into())).collect();
        let frame = CallerFrame::new(&f);
        let open = (16 * u128::from(u64::MAX) + 5).to_string();
        let close = "(16 * (r 0) + 6)";
        assert_eq!(frame.known, ["36", open.as_str(), close]);
        assert_eq!(frame.complete.unwrap(), ["36", "ANY5", open.as_str(), close]);
        assert_eq!(frame.orders, [(0, open, close.into())]);
        assert!(frame.late.is_empty());
    }

    #[test]
    fn returned_session_precedes_ghosts_in_binder_order() {
        let f = observations("reads file outer as data opens file inner as first opens file outer as second
            opens file answer as third opens file answer as again closes file inner as end");
        let frame = crate::observation::frame_events(&f);
        let ghosts = crate::observation::ghosts(&f);
        let (_, sessions) = call_events(14, &frame, &ghosts, &[], &str::to_string);
        let actual: Vec<_> = sessions.iter().map(|s| (s.file.as_str(), s.event.as_str(), s.returned(), s.index())).collect();
        assert_eq!(actual, [
            ("(k14 0)", "e14", true, "(DIFF (kcount (16 * (k14 0) + 5) e14) 1)".to_string()),
            ("gw14_outer", "e14", false, "gn14_outer".to_string()),
            ("gw14_inner", "e14", false, "gn14_inner".to_string()),
        ]);
    }

    #[test]
    fn witness_text_does_not_select_returned_session_lemmas() {
        let session = Session { file: "f".into(), event: "e7".into(), origin: SessionOrigin::Ghost("(DIFF k 1)".into()) };
        let (_, index, proof) = session_facts(0, Some(&session), &["e7".into()], &[], &[], &[], "");
        assert_eq!(index, "(DIFF k 1)");
        assert!(proof.contains("have s0z0"));
        assert!(!proof.contains("last_dead"));
    }

    #[test]
    fn rounds_drops_the_flag_step() {
        assert_eq!(rounds("((if ((r1 6) = 1) then 0 else ((DIFF 64 (r1 3)) + 1)))"), "(if (r1 6) = 1 then 0 else (DIFF 64 (r1 3)))");
        assert_eq!(rounds("DIFF 64 (r1 3)"), "DIFF 64 (r1 3)");
        assert_eq!(rounds("(a + 1)"), "(a + 1)");
    }

    #[test]
    fn exit_predicates_follow_the_callee_picks() {
        let opens = vec!["pump".to_string()];
        let z = "(pick2 (liftq pel_fill_spec) (pick2 pel_pump_spec pel_write_all_spec))";
        assert_eq!(xk_text(z, &opens), format!("(pickA {} (pickA {} {}))", nox(), exit_of("pump"), nox()));
        let text = "a ==> meets2 tlog (sys_conv lo hi m0) n (pickm x y) anyl (pick2 pel_pump_spec pel_w_spec) (q + s) ==> meets2x tlog (sys_conv lo hi m0) (n + 96) w";
        let out = xdeps(text, &opens);
        assert!(out.contains(&format!("meets2x tlog (sys_conv lo hi m0) n (pickm x y) anyl (pick2 pel_pump_spec pel_w_spec) (pickA {} {}) (q + s)", exit_of("pump"), nox())));
        assert_eq!(xdeps(text, &[]), text);
    }
}
