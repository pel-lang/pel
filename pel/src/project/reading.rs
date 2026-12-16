use super::{modular, Unit};
use crate::lower::{self, Place, Signature};
use crate::syntax::{descriptor, instance, own, FnDef};
use crate::Res;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::Path;

type Rules = BTreeMap<(String, String), (String, String)>;

fn ident(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn config(text: &str) -> Res<Option<Rules>> {
    let mut result = None;
    for (line, raw) in text.lines().enumerate() {
        let entry = raw.split('#').next().unwrap_or("").trim();
        let (key, value) = entry.split_once('=').unwrap_or((entry, ""));
        if key.trim() != "read_windows" {
            continue;
        }
        if result.is_some() {
            return Err(format!("pel.toml:{}: duplicate read_windows", line + 1));
        }
        let bad = || format!("pel.toml:{}: expected read_windows = [\"function.slice[start..start+count]\"]", line + 1);
        let values = value.trim().strip_prefix('[').and_then(|v| v.strip_suffix(']')).ok_or_else(bad)?;
        let mut rules = Rules::new();
        if !values.trim().is_empty() {
            for v in values.split(',') {
                let v = v.trim().strip_prefix('"').and_then(|v| v.strip_suffix('"')).ok_or_else(bad)?;
                let (name, rest) = v.split_once('.').ok_or_else(bad)?;
                let (arg, range) = rest.split_once('[').ok_or_else(bad)?;
                let (lo, hi) = range.strip_suffix(']').and_then(|r| r.split_once("..")).ok_or_else(bad)?;
                let bound = |b: &str| b.split('+').all(|n| ident(n) || (!n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) && n.parse::<u64>().is_ok()));
                if !ident(name) || !arg.split('.').all(ident) || !bound(lo) || !bound(hi) {
                    return Err(bad());
                }
                if rules.insert((name.to_owned(), arg.to_owned()), (lo.to_owned(), hi.to_owned())).is_some() {
                    return Err(format!("pel.toml:{}: duplicate read window for {name}.{arg}", line + 1));
                }
            }
        }
        result = Some(rules);
    }
    Ok(result)
}

pub(super) fn requested(root: &Path) -> Res<Option<Rules>> {
    match std::fs::read_to_string(root.join("pel.toml")) {
        Ok(text) => config(&text),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("pel.toml: {e}")),
    }
}

fn bound(v: &str, g: &Signature) -> Res<String> {
    if v.split('+').count() > 32 {
        return Err("read_windows: expected at most 32 terms per bound".into());
    }
    let mut terms = vec![];
    let mut constant = 0u64;
    for t in v.split('+') {
        match (t.parse::<u64>(), g.before.get(t)) {
            (Ok(n), _) => constant = constant.checked_add(n).ok_or("read_windows: constant bound exceeds u64")?,
            (_, Some(Place::Param(k))) if !t.starts_with("pel__") => terms.push(format!("r {k}")),
            _ => return Err(format!("read_windows: expected a scalar parameter or constant, got {t}")),
        }
    }
    if constant > 0 || terms.is_empty() {
        terms.push(constant.to_string());
    }
    Ok(match terms.len() {
        1 => terms.remove(0),
        _ => format!("({})", terms.join(" + ")),
    })
}

#[derive(Default)]
pub(crate) struct Windows(BTreeMap<String, Window>);

struct Header {
    base: usize,
    index: usize,
    offset: usize,
}

struct Region {
    base: usize,
    wide: bool,
    seq: String,
}

pub(crate) struct Window {
    pub(crate) external: String,
    internal: String,
    regions: Vec<Region>,
    headers: Vec<Header>,
}

impl Window {
    fn new(f: &FnDef, rules: &Rules, used: &mut BTreeSet<(String, String)>) -> Res<Self> {
        let g = lower::signature(f)?;
        let mut regions = Vec::new();
        let mut headers = Vec::new();
        let mut descriptors = BTreeMap::new();
        let mut clauses = vec![];
        let mut reduced = vec![];
        for (arg, _) in &f.params {
            let (base, writable) = match g.before[arg] {
                Place::Slice(n, _) => (n, false),
                Place::Unique(n, _) => (n, true),
                _ => continue,
            };
            let wide = g.wide.contains(&base);
            let size = if wide { "8 * " } else { "" };
            let mut clause = format!(r"r {base} <= p /\ p < r {base} + {size}r {}", base + 1);
            if let Some((words, owner, _)) = descriptor::header(arg) {
                descriptors.insert(owner, (base, words, regions.len()));
            } else if let Some((offset, owner, _)) = descriptor::storage(arg) {
                let &(addr, words, index) = descriptors.get(&owner).ok_or("read_windows: missing record header")?;
                if offset + 2 >= words {
                    return Err("read_windows: field outside its record".into());
                }
                let i = offset + 1;
                write!(clause, r" /\ p < r {base} + {size}load 8 h (r {addr} + {})", i * 8).unwrap();
                headers.push(Header { base: addr, index, offset: i });
            } else if let Some(owner) = own::param_owner(arg) {
                let Some(Place::Param(length)) = g.before.get(&format!("pel__len_{owner}")) else {
                    return Err(format!("read_windows: missing length for {owner}"));
                };
                write!(clause, r" /\ p < r {base} + {size}r {length}").unwrap();
            }
            let mut local = clause.clone();
            if writable && descriptor::header(arg).is_none() {
                let path = f.storage_paths.iter().find(|(s, _)| s == arg).map(|(_, path)| path.as_str())
                    .or_else(|| own::param_owner(arg)).unwrap_or(arg);
                let key = (instance::template(&f.name).to_string(), path.to_string());
                if let Some((lo, hi)) = rules.get(&key) {
                    used.insert(key);
                    let lo = bound(lo, &g)?;
                    let hi = bound(hi, &g)?;
                    let reduce = |b: &str| match b.parse::<u64>() {
                        Ok(n) if wide => (8 * u128::from(n)).to_string(),
                        _ => format!("{size}{b}"),
                    };
                    write!(local, r" /\ r {base} + {} <= p /\ p < r {base} + {}", reduce(&lo), reduce(&hi)).unwrap();
                    write!(clause, r" /\ r {base} + {size}{lo} <= p /\ p < r {base} + {size}{hi}").unwrap();
                }
            }
            regions.push(Region { base, wide, seq: format!("s_{arg}") });
            clauses.push(clause);
            reduced.push(local);
        }
        let predicate = if clauses.is_empty() { "F".to_string() } else { clauses.join(r" \/ ") };
        let external = format!(r"(\(r:num -> num) (h:num -> num) p. {predicate})");
        let reduced = if reduced.is_empty() { "F".to_string() } else { reduced.join(r" \/ ") };
        let mut internal = format!(r"(\(g:num -> num) p. {reduced})");
        for h in &headers {
            internal = internal.replace(&format!("load 8 h (r {} + {})", h.base, 8 * h.offset), &format!("sq_at {} {}", regions[h.index].seq, h.offset));
        }
        Ok(Window { external, internal, regions, headers })
    }

    pub(crate) fn frame(&self, words: usize) -> String {
        let sum = 8 * words;
        format!("rtri f (rlive {} (n + {sum}) r)", self.internal)
    }

    pub(crate) fn setup(&self, name: &str, pieces: &[crate::sepgen::Piece], xs: &str, args: &str) -> Res<String> {
        if pieces.len() != self.regions.len() || pieces.iter().any(|p| !self.regions.iter().any(|a| (p.base, p.len, p.wide, &p.seq) == (a.base, a.base + 1, a.wide, &a.seq))) {
            return Err(format!("read_windows: {name} has a different layout in the proof"));
        }
        if self.headers.is_empty() {
            return Ok(format!("intro; unfold [pel_{name}_window_def]; "));
        }
        let mut text = format!("intro; unfold [pel_{name}_window_def]\n    have req0 \"pel_{name}_requires {args}\" {{ assumption }}\n");
        for Header { base, index, offset } in &self.headers {
            let i = offset;
            let k = index;
            let slot = pieces.iter().position(|p| p.base == *base).ok_or("read_windows: missing descriptor piece")?;
            let b = base;
            let l = base + 1;
            let bytes = offset * 8;
            writeln!(text, r#"    have field{b}_{i} "load 8 h (r {b} + 8 * {i}) = sq_at (x {k}) {i}" {{
      apply rheld_word "pel_{name}_pieces r {xs}" "{slot}" "r {b}" "r {l}" "x {k}" "{i}" "U" "V" "h" >> {{ assumption | {{ simp [pel_{name}_pieces_def, pnth_def] }} | {{ unfold_at req0 [pel_{name}_requires_def]; arith }} }} }}
    have value{b}_{i} "load 8 h (r {b} + {bytes}) = sq_at (x {k}) {i}" {{ revert field{b}_{i}; simp [] }}
    rewrite [value{b}_{i}]"#).unwrap();
        }
        text.push_str("    ");
        Ok(text)
    }

    pub(crate) fn plain(&self) -> String {
        let alternatives = self.regions.iter().map(|reg| {
            let kind = if reg.wide { "word" } else { "byte" };
            format!(r#"{{ apply reads_{kind}_range "U" "h'" "r {}" "r {}" "sq_at {}" >> assumption }}"#, reg.base, reg.base + 1, reg.seq)
        }).collect::<Vec<_>>().join(" | ");
        let allowed = if self.regions.is_empty() { "auto".to_owned() } else {
            format!(r#"intro1; intro1; intro1; intro1; intro1; intro1; intro1; take "allowed"
    have z "pel_main_spec U V r h' Q" {{ assumption }}; unfold_at z [pel_main_spec_def]
    cases allowed >> {{ {alternatives} }}"#)
        };
        format!(r#"proof
  intro; apply rmask_plain "pel_main_window" >> {{ apply pel_main_spec_grows | {{ apply program_read_window >> assumption }} | {{
    unfold [pel_main_window_def]; {allowed} }} }}
qed"#)
    }
}

impl Windows {
    pub(super) fn new(units: &[Unit], rules: &Rules) -> Res<Self> {
        let mut windows = BTreeMap::new();
        let mut used = BTreeSet::new();
        for u in units {
            let f = modular::declared(&u.face)?;
            if u.trusted || u.given.is_some() || u.again || !u.cycle.is_empty() || u.back.is_some() || f.signed_abi.is_some() {
                return Err(format!("{}: read_windows requires nonrecursive compiled unsigned functions", u.file));
            }
            windows.insert(u.name.clone(), Window::new(f, rules, &mut used).map_err(|e| format!("{}: {e}", u.file))?);
        }
        for (name, arg) in rules.keys().filter(|key| !used.contains(*key)) {
            return Err(format!("pel.toml: read_windows: {name}.{arg} must refer to a reachable mutable slice"));
        }
        if windows.get("main").is_none_or(|w| w.regions.is_empty()) {
            return Err("read_windows requires a main with at least one memory parameter".into());
        }
        Ok(Windows(windows))
    }

    pub(crate) fn window(&self, name: &str) -> &Window {
        &self.0[name]
    }

    pub(crate) fn contracts(&self, text: String) -> String {
        let mut out = String::with_capacity(text.len());
        let mut last = "";
        for token in text.split_inclusive(|c: char| c != '_' && !c.is_ascii_alphanumeric()) {
            let word = token.trim_end_matches(|c: char| c != '_' && !c.is_ascii_alphanumeric());
            let masked = word.strip_prefix("pel_").and_then(|n| n.strip_suffix("_spec"))
                .filter(|&name| last == "lift_z" || last == "pick" || last.ends_with("_spec") || last.strip_prefix("pel_").and_then(|n| n.strip_suffix("_writes")) == Some(name))
                .and_then(|name| self.0.get(name));
            if masked.is_some() {
                let key = word.strip_suffix("_spec").unwrap();
                write!(out, "(rmask {key}_window {word})").unwrap();
            } else {
                out.push_str(word);
            }
            out.push_str(&token[word.len()..]);
            last = if token.ends_with(' ') { word } else { "" };
        }
        out
    }
}

impl Window {
    pub(crate) fn machine(&self, tail: &str, need: usize) -> String {
        let mask = "(rmask pel_main_window pel_main_spec)";
        let stack = format!("stack R W r {need} /\\");
        let proof = tail.replace("==> R ", "==> cup R W ")
            .replace("safe R r", "safe (cup R W) r")
            .replace(&stack, &format!("{stack}\n  (!a. {} r h a ==> R a) /\\", self.external))
            .replacen("  intro\n", "  intro; simp_at h7 []\n", 1)
            .replace("pel_main_writes pel_main_spec\"", &format!("pel_main_writes {mask}\""))
            .replace("apply program_contract", "apply program_read_window")
            .replace("\"pel_main_spec\" \"r\"", &format!("\"{mask}\" \"r\""))
            .replace("apply run >> assumption", "apply run >> { assumption | { apply rmask_intro >> { assumption | { unfold [pel_main_window_def]; simp []; assumption } } } }");
        format!("\ntheorem program_read_code:{proof}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn absent_and_empty_have_distinct_meanings() -> Res<()> {
        assert!(config("exact = true\n# read_windows = []")?.is_none());
        assert_eq!(config("read_windows = []\n")?, Some(Rules::new()));
        assert!(config("read_windows = []\nread_windows = []").is_err());
        Ok(())
    }

    #[test]
    fn parsed_rules_retain_the_template_and_field() -> Res<()> {
        let rules = config(r#"read_windows = ["main.v.items[i..i+1]", "read.b[0..count]"]"#)?.unwrap();
        assert_eq!(rules[&("main".into(), "v.items".into())], ("i".into(), "i+1".into()));
        assert_eq!(rules[&("read".into(), "b".into())], ("0".into(), "count".into()));
        assert_eq!(rules.len(), 2);
        Ok(())
    }

    #[test]
    fn malformed_or_ambiguous_windows_are_rejected() {
        for rule in ["a.v[0+a..]", "a.b[0..1+]", "a.b[-1..0]", "a.b[0..1]z", "a.b[0..1..2]",
            "1.b[0..1]", "a.b.[0..1]", "a.b[0..18446744073709551616]", "a.b[0..a*b]"] {
            assert!(config(&format!("read_windows = [\"{rule}\"]")).is_err(), "{rule}");
        }
        assert!(config(r#"read_windows = ["a.v[0..1]", "a.v[1..3]"]"#).is_err());
    }
}
