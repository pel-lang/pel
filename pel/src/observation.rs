use crate::syntax::{Expr, ExprKind, FnDef};

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Watch {
    pub predicate: String,
    pub first: u128,
    pub second: u128,
}

impl Watch {
    pub fn check(&self, e: &str) -> String {
        format!("prefixes {e} {} {} spec_{}", self.first, self.second, self.predicate)
    }

    pub fn allowed(&self) -> String {
        format!("watches {} {} spec_{} t t1", self.first, self.second, self.predicate)
    }
}

pub(crate) fn watches(line: u32, views: &[(String, u8, String)], clauses: Vec<(String, String, String)>) -> crate::Res<Vec<Watch>> {
    let kind = |name: &str| {
        views.iter().find(|(n, off, _)| n == name && matches!(off, 3 | 4))
            .and_then(|(_, off, at)| at.parse::<u64>().ok().map(|d| 16 * u128::from(d) + u128::from(*off)))
            .ok_or_else(|| format!("line {line}: throughout needs a read or write on a fixed file, found {name}"))
    };
    let mut out = vec![];
    for (predicate, a, b) in clauses {
        let watch = Watch { predicate, first: kind(&a)?, second: kind(&b)? };
        if watch.first == watch.second || out.contains(&watch) {
            return Err(format!("line {line}: throughout needs two different streams and a distinct claim"));
        }
        out.push(watch);
    }
    Ok(out)
}

pub(crate) const COUNT: &str = "read.count()";
pub(crate) const WCOUNT: &str = "write.count()";
pub(crate) const ECOUNT: &str = "stderr.count()";
pub(crate) const SEEN: &str = "\\(s_read:seq) (n_read:num) (s_write:seq) (n_write:num) (s_sys:num -> seq) (n_sys:num -> num) (x_sys:num -> num -> num -> seq) (m_sys:num -> num -> num -> num) (e_sys:elog).";
const IO: &str = " (s_read:seq) (n_read:num) (s_write:seq) (n_write:num)";
const SYS: &str = " (s_read:seq) (n_read:num) (s_write:seq) (n_write:num) (s_sys:num -> seq) (n_sys:num -> num) (x_sys:num -> num -> num -> seq) (m_sys:num -> num -> num -> num) (p_sys:elog) (e_sys:elog)";

pub(crate) fn ghosts(f: &FnDef) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for (_, _, at) in &f.views {
        let bound = at == "#any" || at == "#all" || at.parse::<u64>().is_ok() || f.params.iter().any(|p| &p.0 == at) || f.result.as_ref().is_some_and(|r| &r.0 == at);
        if !bound && !out.contains(at) {
            out.push(at.clone());
        }
    }
    out
}

pub(crate) fn kind_parts(text: &str) -> Option<(String, u64)> {
    if let Some(c) = text.strip_prefix("ANY") {
        return Some(("#any".to_string(), c.parse().ok()?));
    }
    if let Some(n) = kind_value(text) {
        return (n >= 3).then(|| (((n - 3) / 16).to_string(), 3 + ((n - 3) % 16) as u64));
    }
    let t = bare(text);
    let rest = t.strip_prefix("16 * ")?;
    let cut = rest.rfind(" + ")?;
    let off = rest[cut + 3..].trim().parse::<u64>().ok()?;
    Some((bare(&rest[..cut]).to_string(), off))
}

fn bare(text: &str) -> &str {
    let mut t = text.trim();
    loop {
        let Some(inner) = t.strip_prefix('(').and_then(|x| x.strip_suffix(')')) else { return t };
        let mut depth = 0i32;
        for c in inner.chars() {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => {}
            }
            if depth < 0 {
                return t;
            }
        }
        t = inner.trim();
    }
}

pub(crate) fn kinds_differ(a: &str, b: &str) -> Option<bool> {
    let (x, y) = (kind_parts(a)?, kind_parts(b)?);
    if x.1 != y.1 {
        return Some(true);
    }
    if x.0 == y.0 || x.0 == "#any" || y.0 == "#any" {
        return Some(false);
    }
    match (x.0.parse::<u64>(), y.0.parse::<u64>()) {
        (Ok(_), Ok(_)) => Some(true),
        _ => None,
    }
}

pub(crate) fn frame_kinds(f: &FnDef) -> Vec<String> {
    frame_kinds_with(f, &|at| format!("v_{at}"))
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) enum Descriptor {
    Parameter(String),
    Result(String),
    Ghost(String),
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) enum FrameEvent {
    Fixed(u128),
    Any(u8),
    File(u8, Descriptor),
}

impl FrameEvent {
    fn file(f: &FnDef, off: u8, at: &str) -> Self {
        if let Ok(n) = at.parse::<u64>() {
            return Self::Fixed(16 * u128::from(n) + u128::from(off));
        }
        let descriptor = if f.result.as_ref().is_some_and(|r| r.0 == at) {
            Descriptor::Result(at.into())
        } else if f.params.iter().any(|p| p.0 == at) {
            Descriptor::Parameter(at.into())
        } else {
            Descriptor::Ghost(at.into())
        };
        Self::File(off, descriptor)
    }

    pub(crate) fn opening(&self) -> Option<&Descriptor> {
        match self {
            Self::File(5, d) => Some(d),
            _ => None,
        }
    }

    pub(crate) fn kind(&self, bind: &dyn Fn(&Descriptor) -> String) -> String {
        self.try_kind(&|d| Some(bind(d))).expect("total descriptor binding")
    }

    pub(crate) fn try_kind(&self, bind: &dyn Fn(&Descriptor) -> Option<String>) -> Option<String> {
        Some(match self {
            Self::Fixed(k) => k.to_string(),
            Self::Any(off) => format!("ANY{off}"),
            Self::File(off, d) => format!("(16 * {} + {off})", bind(d)?),
        })
    }
}

pub(crate) fn frame_kinds_with(f: &FnDef, name: &dyn Fn(&str) -> String) -> Vec<String> {
    let bind = |d: &Descriptor| match d {
        Descriptor::Parameter(at) | Descriptor::Result(at) | Descriptor::Ghost(at) => name(at),
    };
    frame_events(f).iter().map(|e| e.kind(&bind)).collect()
}

pub(crate) fn frame_events(f: &FnDef) -> Vec<FrameEvent> {
    let mut kinds = vec![];
    if f.stderr {
        kinds.push(FrameEvent::Fixed(36));
    }
    for (_, off, at) in &f.views {
        if at == "#all" {
            continue;
        }
        if at == "#any" {
            if !kinds.contains(&FrameEvent::Any(*off)) {
                kinds.push(FrameEvent::Any(*off));
            }
            continue;
        }
        kinds.push(FrameEvent::file(f, *off, at));
    }
    kinds
}

pub(crate) fn order_pairs(f: &FnDef) -> Vec<(FrameEvent, FrameEvent)> {
    let kind = |view: &str| {
        if view == "read" || view == "write" {
            return Some(FrameEvent::Fixed(if view == "read" { 0 } else { 1 }));
        }
        f.views.iter().find(|v| v.0 == view && !v.2.starts_with('#'))
            .map(|(_, off, at)| FrameEvent::file(f, *off, at))
    };
    let mut pairs = vec![];
    for (a, b) in &f.orders {
        if let (Some(ka), Some(kb)) = (kind(a), kind(b)) {
            if !pairs.contains(&(ka.clone(), kb.clone())) {
                pairs.push((ka, kb));
            }
        }
    }
    pairs
}

pub(crate) fn frame_clause(kinds: &[String], count: &str) -> String {
    let mut prem = "3 <= pel_k".to_string();
    for k in kinds {
        match k.strip_prefix("ANY") {
            Some(c) => prem.push_str(&format!(" /\\ ~(anyk {c} pel_k)")),
            None => prem.push_str(&format!(" /\\ ~(pel_k = {k})")),
        }
    }
    format!("(!pel_k. {prem} ==> {count} pel_k = 0)")
}

pub(crate) fn framed(f: &FnDef, ensures: String) -> String {
    if !f.sys {
        return ensures;
    }
    let mut clause = frame_clause(&frame_kinds(f), "n_sys");
    for watch in &f.throughout {
        clause.push_str(&format!(" /\\ ({})", watch.check("e_sys")));
    }
    let body = match ensures.as_str() {
        "T" => clause,
        _ => format!("{ensures} /\\ {clause}"),
    };
    match ghosts(f) {
        g if g.is_empty() => body,
        g => format!("(?{}. {body})", g.iter().map(|x| format!("(v_{x}:num) (n_{x}:num)")).collect::<Vec<_>>().join(" ")),
    }
}

pub(crate) fn kind_value(text: &str) -> Option<u128> {
    let t: String = text.chars().filter(|c| !c.is_whitespace() && *c != '(' && *c != ')').collect();
    if let Ok(n) = t.parse::<u128>() {
        return Some(n);
    }
    let rest = t.strip_prefix("16*")?;
    let (n, off) = rest.split_once('+')?;
    Some(16 * u128::from(n.parse::<u64>().ok()?) + u128::from(off.parse::<u64>().ok()?))
}

pub(crate) fn mentions(e: &Expr) -> bool {
    !crate::value::walk(e, &mut |x| !matches!(&x.kind, ExprKind::Var(v) if matches!(v.split('.').next(), Some("read" | "write" | "stderr"))))
}

pub(crate) const OPENED: &str = "was_open#";

pub(crate) fn asks_open(e: &Expr) -> bool {
    !crate::value::walk(e, &mut |x| !matches!(&x.kind, ExprKind::Call(f, _) if f == "was_open"))
}

pub(crate) fn plain_open(e: &Expr) -> Expr {
    crate::lower::rebuild(e, &|x| match &x.kind {
        ExprKind::Call(f, args) if f == "was_open" && args.len() == 1 => {
            let at = |kind| Expr { line: x.line, kind };
            let cell = at(ExprKind::Index(Box::new(at(ExprKind::Var(OPENED.into()))), Box::new(plain_open(&args[0]))));
            Some(at(ExprKind::Bin("!=", Box::new(cell), Box::new(at(ExprKind::Num(0))))))
        }
        _ => None,
    })
}

#[derive(Clone, Copy)]
pub(crate) enum Observation {
    Bytes,
    Counted,
    Io,
    Any,
    Sys,
}

impl Observation {
    pub(crate) fn of(f: &FnDef) -> Self {
        if f.sys {
            Self::Sys
        } else if f.unbounded {
            Self::Any
        } else if f.writes {
            Self::Io
        } else if f.reads.is_some() && f.ensures.iter().any(|e| {
            !crate::value::walk(e, &mut |x| !matches!(&x.kind, ExprKind::Var(v) if v == COUNT))
        }) {
            Self::Counted
        } else {
            Self::Bytes
        }
    }

    pub(crate) fn from_header(header: &str) -> Self {
        if header.ends_with(SYS) {
            Self::Sys
        } else if header.ends_with(IO) {
            Self::Io
        } else if header.ends_with(" (s_read:seq) (n_read:num)") {
            Self::Counted
        } else {
            Self::Bytes
        }
    }

    pub(crate) fn io(&self) -> bool {
        matches!(self, Self::Io | Self::Any | Self::Sys)
    }

    pub(crate) fn sys(&self) -> bool {
        matches!(self, Self::Sys)
    }

    pub(crate) fn bound(&self) -> &'static str {
        match self {
            Self::Sys => "sys_any",
            Self::Any => "io_any",
            Self::Io => "io_ok",
            _ => "rd_ok",
        }
    }

    pub(crate) fn only(&self) -> &'static str {
        if self.sys() { "sys_only" } else if self.io() { "io_only" } else { "reads_only" }
    }

    pub(crate) fn counted(self) -> bool {
        matches!(self, Self::Counted | Self::Io | Self::Any | Self::Sys)
    }

    pub(crate) fn binders(self) -> &'static str {
        match self {
            Self::Bytes => " (s_read:seq)",
            Self::Counted => " (s_read:seq) (n_read:num)",
            Self::Io | Self::Any => IO,
            Self::Sys => SYS,
        }
    }

    pub(crate) fn args(self, log: &str, before: &str) -> String {
        match self {
            Self::Bytes => format!(" (gread {log})"),
            Self::Counted => format!(" (gread {log}) (ecount {log})"),
            Self::Io | Self::Any => format!(" (gread {log}) (ecount {log}) (gwrote {log}) (wcount {log})"),
            Self::Sys => format!(" (gread {log}) (ecount {log}) (gwrote {log}) (wcount {log}) (sview {log}) (scount {log}) (zview {log}) (zcount {log}) {before} {log}"),
        }
    }

    pub(crate) fn contract(self, many: bool) -> &'static str {
        match self {
            Self::Counted => "contract_observed",
            Self::Io => "contract_io",
            Self::Any => "contract_any",
            Self::Sys => "contract_sys",
            Self::Bytes if many => "contract_evn",
            Self::Bytes => "contract_ev",
        }
    }

    pub(crate) fn definitions(self) -> &'static str {
        match self {
            Self::Bytes => "contract_ev_def, contract_evn_def",
            Self::Counted => "contract_observed_def",
            Self::Io | Self::Any => "contract_io_def, contract_any_def",
            Self::Sys => "contract_sys_def",
        }
    }
}

pub(crate) fn bounds<'a>(
    mut times: String,
    mut bytes: String,
    arguments: impl Iterator<Item = (&'a String, &'a String)>,
) -> (String, String) {
    for (name, actual) in arguments {
        if name != actual {
            times = crate::direct::ident_replace(&times, name, actual);
            bytes = crate::direct::ident_replace(&bytes, name, actual);
        }
    }
    (times, bytes)
}

pub(crate) fn seen_wrap(g: &str) -> String {
    format!("(({SEEN} {g}) = ({SEEN} {g}))")
}

pub(crate) fn seen_split(inv: &str) -> (String, Option<String>) {
    let head = format!("(({SEEN} ");
    let Some(at) = inv.find(&head) else { return (inv.to_string(), None) };
    let mut depth = 0usize;
    let mut end = None;
    for (i, c) in inv[at..].char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    end = Some(at + i + 1);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(end) = end else { return (inv.to_string(), None) };
    let inner = &inv[at + 1..end - 1];
    let half = &inner[..(inner.len().saturating_sub(3)) / 2];
    let body = half.strip_prefix(&format!("({SEEN} ")).and_then(|x| x.strip_suffix(')'));
    match body.filter(|_| inner == format!("{half} = {half}")) {
        Some(g) => (format!("{}T{}", &inv[..at], &inv[end..]), Some(g.to_string())),
        None => (inv.to_string(), None),
    }
}

pub(crate) fn instantiate(text: &str, size: &str, log: &str) -> String {
    use crate::direct::ident_replace;
    let text = text.replace("(sq_len s_read)", size);
    let text = ident_replace(&text, "s_read", &format!("(gread {log})"));
    let text = ident_replace(&text, "n_read", &format!("(ecount {log})"));
    let text = text.replace("(sq_len s_write)", &format!("(wlen {log})"));
    let text = ident_replace(&text, "s_write", &format!("(gwrote {log})"));
    let text = ident_replace(&text, "n_write", &format!("(wcount {log})"));
    let text = ident_replace(&text, "s_sys", &format!("(sview {log})"));
    let text = ident_replace(&text, "n_sys", &format!("(scount {log})"));
    let text = ident_replace(&text, "x_sys", &format!("(zview {log})"));
    let text = ident_replace(&text, "m_sys", &format!("(zcount {log})"));
    ident_replace(&text, "e_sys", log)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn event_kinds_preserve_the_full_descriptor() {
        let fd = u64::MAX;
        let literal = (16 * u128::from(fd) + 6).to_string();
        assert_eq!(kind_parts(&literal), Some((fd.to_string(), 6)));
        assert_eq!(kind_parts(&format!("(16 * {fd} + 6)")), kind_parts(&literal));
        assert_eq!(kinds_differ(&literal, "6"), Some(true));
    }

    #[test]
    fn seen_facts_survive_the_loop_text() {
        let g = "((sq_len s_write) <= (sq_len s_read))";
        let inv = format!("((s 3) <= 4096) /\\ {}", seen_wrap(g));
        let (rest, seen) = seen_split(&inv);
        assert_eq!(rest, "((s 3) <= 4096) /\\ T");
        assert_eq!(seen.as_deref(), Some(g));
        assert_eq!(seen_split("((s 3) <= 4096)"), ("((s 3) <= 4096)".to_string(), None));
    }

    #[test]
    fn scalar_limits_use_the_entry_registers() {
        let params = ["v_n", "s_buf", "v_n1"].map(String::from);
        let args = ["(r 0)", "s_buf", "(r 3)"].map(String::from);
        let (k, n) = bounds("v_n".into(), "sq_len s_buf + v_n1 * v_n".into(), params.iter().zip(&args));
        assert_eq!(k, "(r 0)");
        assert_eq!(n, "sq_len s_buf + (r 3) * (r 0)");
    }

    #[test]
    fn substitutions_respect_user_identifiers() {
        assert_eq!(
            instantiate("s_reading v_n_read n_reader s_read n_read (sq_len s_read)", "len", "ev"),
            "s_reading v_n_read n_reader (gread ev) (ecount ev) len"
        );
    }
}
