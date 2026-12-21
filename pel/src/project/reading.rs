use super::{modular, Unit};
use crate::lower::{self, Place, Signature};
use crate::syntax::{descriptor, instance, own, FnDef};
use crate::Res;
use pel_optimizer::{Offset, ReadSpan};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Rule {
    Range(String, String),
    Field { layout: String, path: String, args: Vec<String> },
}

pub(super) type Rules = BTreeMap<(String, String), Rule>;

fn ident(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn atom(n: &str) -> bool {
    ident(n) || (!n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) && n.parse::<u64>().is_ok())
}

struct Bounds {
    lo: String,
    hi: String,
    guard: String,
    tags: Vec<(String, u8)>,
    span: Option<ReadSpan>,
}

impl Bounds {
    fn new(lo: &str, hi: &str, g: &Signature, base: usize, guard: String, tags: Vec<(String, u8)>) -> Res<Self> {
        let (lo, start) = resolve(lo, g)?;
        let (hi, end) = resolve(hi, g)?;
        let span = start.zip(end).and_then(|(start, end)| {
            let bytes = usize::try_from(end.constant.checked_sub(start.constant)?).ok()?;
            (start.coefficients == end.coefficients && matches!(bytes, 1 | 2 | 4 | 8)
                && tags.is_empty() && base < 8).then_some(ReadSpan {base, start, bytes})
        });
        Ok(Self {lo, hi, guard, tags, span})
    }
}

impl Rule {
    fn parse(text: &str) -> Option<Self> {
        if let Some((lo, hi)) = text.split_once("..") {
            return (lo.split('+').all(atom) && hi.split('+').all(atom))
                .then(|| Self::Range(lo.into(), hi.into()));
        }
        let (layout, body) = text.strip_suffix(')')?.split_once("::field(")?;
        let mut args = body.split(',').map(str::trim);
        let at = args.next()?;
        let path = args.next()?;
        let args: Vec<String> = std::iter::once(at).chain(args).map(str::to_owned).collect();
        if !ident(layout) || !path.split('.').all(ident) || !args.iter().all(|s| atom(s)) {
            return None;
        }
        Some(Self::Field { layout: layout.into(), path: path.into(), args })
    }

    fn bounds(&self, g: &Signature, wide: bool, base: usize) -> Res<Bounds> {
        match self {
            Self::Range(lo, hi) => Bounds::new(lo, hi, g, base, String::new(), vec![]),
            Self::Field { layout, path, args } => {
                if wide {
                    return Err("read_windows: field ranges require a byte slice".into());
                }
                let field = crate::syntax::field_bytes(layout, path)
                    .map_err(|e| format!("read_windows: {e} in the shared layouts"))?;
                if field.axes.len() + 1 != args.len() {
                    return Err(format!("read_windows: {layout}.{path} needs {} indices", field.axes.len()));
                }
                let mut guard = String::new();
                if let Ok(at) = args[0].parse::<u64>() {
                    if at % field.align != 0 {
                        return Err(format!("read_windows: unaligned {layout} offset"));
                    }
                    let end = at.checked_add(field.size).ok_or("read_windows: layout extent exceeds u64")?;
                    write!(guard, r" /\ {end} <= r {}", base + 1).unwrap();
                } else {
                    let at = bound(&args[0], g)?;
                    write!(guard, r" /\ {at} + {} <= r {}", field.size, base + 1).unwrap();
                    if field.align > 1 {
                        write!(guard, r" /\ MOD ({at}) {} = 0", field.align).unwrap();
                    }
                }
                let mut terms = vec![args[0].clone()];
                for (n, (count, stride)) in args[1..].iter().zip(field.axes) {
                    if let Ok(i) = n.parse::<u64>() {
                        if i >= count {
                            return Err(format!("read_windows: index {i} outside {layout}.{path}"));
                        }
                        terms.push((i * stride).to_string());
                    } else {
                        let index = bound(n, g)?;
                        write!(guard, r" /\ {index} < {count}").unwrap();
                        terms.push(if stride == 1 { n.clone() } else { format!("{stride}*{n}") });
                    }
                }
                let mut tags = vec![];
                if field.tags.len() > 32 {
                    return Err("read_windows: more than 32 nested variant tags".into());
                }
                for tag in field.tags {
                    let prefix = terms[..=tag.depth].join("+");
                    tags.push((bound(&format!("{prefix}+{}", tag.offset), g)?, tag.value));
                }
                let start = terms.join("+");
                let end = field.offset + field.width;
                Bounds::new(&format!("{start}+{}", field.offset), &format!("{start}+{end}"), g, base, guard, tags)
            }
        }
    }
}

pub(super) fn config(text: &str) -> Res<Option<Rules>> {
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
        let mut remaining = values.trim();
        while !remaining.is_empty() {
            let (v, tail) = remaining.strip_prefix('"').and_then(|v| v.split_once('"')).ok_or_else(bad)?;
            let (name, rest) = v.split_once('.').ok_or_else(bad)?;
            let (arg, range) = rest.split_once('[').ok_or_else(bad)?;
            let rule = range.strip_suffix(']').and_then(Rule::parse).ok_or_else(bad)?;
            if !ident(name) || !arg.split('.').all(ident) {
                return Err(bad());
            }
            if rules.insert((name.to_owned(), arg.to_owned()), rule).is_some() {
                return Err(format!("pel.toml:{}: duplicate read window for {name}.{arg}", line + 1));
            }
            remaining = tail.trim_start();
            if !remaining.is_empty() {
                remaining = remaining.strip_prefix(',').ok_or_else(bad)?.trim_start();
                if remaining.is_empty() {
                    return Err(bad());
                }
            }
        }
        result = Some(rules);
    }
    Ok(result)
}

fn bound(v: &str, g: &Signature) -> Res<String> {
    Ok(resolve(v, g)?.0)
}

fn resolve(v: &str, g: &Signature) -> Res<(String, Option<Offset>)> {
    let mut offset = Some(Offset::default());
    if v.split('+').count() > 32 {
        return Err("read_windows: expected at most 32 terms per bound".into());
    }
    let mut terms = vec![];
    let mut constant = 0u64;
    for t in v.split('+') {
        let (scale, t) = t.split_once('*').map_or(("", t), |(m, n)| (m, n));
        let factor = if scale.is_empty() { String::new() } else { format!("{scale} * ") };
        match (t.parse::<u64>(), g.before.get(t)) {
            (Ok(n), _) => constant = constant.checked_add(n).ok_or("read_windows: constant bound exceeds u64")?,
            (_, Some(Place::Param(k))) if !t.starts_with("pel__") => {
                terms.push(format!("{factor}r {k}"));
                offset = offset.and_then(|mut offset| {
                    let coefficient = offset.coefficients.get_mut(*k)?;
                    let n = if scale.is_empty() { 1 } else { scale.parse::<u64>().ok()? };
                    *coefficient = coefficient.checked_add(n)?;
                    Some(offset)
                });
            }
            _ => return Err(format!("read_windows: expected a scalar parameter or constant, got {t}")),
        }
    }
    if constant > 0 || terms.is_empty() {
        terms.push(constant.to_string());
    }
    if let Some(offset) = &mut offset {
        offset.constant = constant;
    }
    let text = match terms.len() {
        1 => terms.remove(0),
        _ => format!("({})", terms.join(" + ")),
    };
    Ok((text, offset))
}

#[derive(Default)]
pub(crate) struct Windows(BTreeMap<String, Window>);

struct Header {
    base: usize,
    index: usize,
    offset: usize,
}

struct Discriminant {
    base: usize,
    index: usize,
    offset: String,
}

struct Region {
    base: usize,
    wide: bool,
    seq: String,
}

pub(crate) struct Window {
    pub(crate) external: String,
    pub(super) read_span: Option<(ReadSpan, String)>,
    internal: String,
    regions: Vec<Region>,
    headers: Vec<Header>,
    tags: Vec<Discriminant>,
}

impl Window {
    fn new(f: &FnDef, rules: &Rules, used: &mut BTreeSet<(String, String)>) -> Res<Self> {
        let mut g = lower::signature(f)?;
        if let Some(abi) = &f.signed_abi {
            if abi.args.len() != f.params.len() {
                return Err("read_windows: inconsistent signed signature".into());
            }
            for ((name, _), signed) in f.params.iter().zip(&abi.args) {
                if *signed {
                    g.before.remove(name);
                }
            }
        }
        let mut regions = Vec::new();
        let mut headers = Vec::new();
        let mut tags = Vec::new();
        let mut read_span = None;
        let mut descriptors = BTreeMap::new();
        let mut clauses = vec![];
        let mut reduced = vec![];
        for (arg, _) in &f.params {
            let base = match g.before.get(arg) {
                Some(Place::Slice(n, _) | Place::Unique(n, _)) => *n,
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
            if descriptor::header(arg).is_none() {
                let path = f.storage_paths.iter().find(|(s, _)| s == arg).map(|(_, path)| path.as_str())
                    .or_else(|| own::param_owner(arg)).unwrap_or(arg);
                let key = (instance::template(&f.name).to_string(), path.to_string());
                if let Some(rule) = rules.get(&key) {
                    used.insert(key);
                    let Bounds { lo, hi, guard, tags: tests, span } = rule.bounds(&g, wide, base)?;
                    if !wide && g.shared.as_slice() == [base] && g.unique.is_empty() {
                        read_span = span.filter(|fact| fact.bytes > 1 || f.signed_abi.as_ref().is_some_and(|abi| abi.returns))
                            .map(|fact| (fact, lo.clone()));
                    }
                    let reduce = |b: &str| match b.parse::<u64>() {
                        Ok(n) if wide => (8 * u128::from(n)).to_string(),
                        _ => format!("{size}{b}"),
                    };
                    let mut interval = format!(r"r {base} + {size}{lo} <= p /\ p < r {base} + {size}{hi}");
                    if tests.is_empty() {
                        write!(local, r" /\ r {base} + {} <= p /\ p < r {base} + {}{guard}", reduce(&lo), reduce(&hi)).unwrap();
                    } else {
                        for (offset, value) in tests.into_iter().rev() {
                            let at = format!("r {base} + {offset}");
                            interval = format!(r"(p = {at} \/ h ({at}) = {value} /\ {interval})");
                            tags.push(Discriminant { base, index: regions.len(), offset });
                        }
                        write!(local, r" /\ {interval}{guard}").unwrap();
                    }
                    write!(clause, r" /\ {interval}{guard}").unwrap();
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
        for tag in &tags {
            let seq = &regions[tag.index].seq;
            internal = internal.replace(&format!("h (r {} + {})", tag.base, tag.offset), &format!("sq_at {seq} ({})", tag.offset));
        }
        Ok(Window { external, read_span, internal, regions, headers, tags })
    }

    pub(crate) fn frame(&self, words: usize) -> String {
        let sum = 8 * words;
        format!("rtri f (rlive {} (n + {sum}) r)", self.internal)
    }

    pub(crate) fn setup(&self, name: &str, pieces: &[crate::sepgen::Piece], xs: &str, args: &str) -> Res<String> {
        if pieces.len() != self.regions.len() || pieces.iter().any(|p| !self.regions.iter().any(|a| (p.base, p.len, p.wide, &p.seq) == (a.base, a.base + 1, a.wide, &a.seq))) {
            return Err(format!("read_windows: {name} has a different layout in the proof"));
        }
        if self.headers.is_empty() && self.tags.is_empty() {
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
        for (j, tag) in self.tags.iter().enumerate() {
            let b = tag.base;
            let l = b + 1;
            let k = tag.index;
            let i = &tag.offset;
            let slot = pieces.iter().position(|p| p.base == b).ok_or("read_windows: missing tag piece")?;
            let side = if pieces[slot].mutable { "left" } else { "right" };
            writeln!(text, r#"    have tag{j} "h (r {b} + {i}) = sq_at (x {k}) ({i})" {{
      apply rheld_byte "pel_{name}_pieces r {xs}" "{slot}" "r {b}" "r {l}" "x {k}" "{i}" "U" "V" "h" >> {{ assumption | {{ {side}; simp [pel_{name}_pieces_def, pnth_def] }} | {{ unfold_at req0 [pel_{name}_requires_def]; arith }} }} }}
    rewrite [tag{j}]"#).unwrap();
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
            if u.trusted || u.given.is_some() || u.again || !u.cycle.is_empty() || u.back.is_some() {
                return Err(format!("{}: read_windows requires nonrecursive compiled functions", u.file));
            }
            windows.insert(u.name.clone(), Window::new(f, rules, &mut used).map_err(|e| format!("{}: {e}", u.file))?);
        }
        for (name, arg) in rules.keys().filter(|key| !used.contains(*key)) {
            return Err(format!("pel.toml: read_windows: {name}.{arg} must refer to a reachable slice or owner"));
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
                .filter(|&name| last == "lift_z" || last == "pick" || last == "pick8" || last.ends_with("_spec") || last.strip_prefix("pel_").and_then(|n| n.strip_suffix("_writes")) == Some(name))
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
        assert_eq!(rules[&("main".into(), "v.items".into())], Rule::Range("i".into(), "i+1".into()));
        assert_eq!(rules[&("read".into(), "b".into())], Rule::Range("0".into(), "count".into()));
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

    #[test]
    fn field_windows_separate_layout_path_from_ordered_axes() {
        assert_eq!(
            Rule::parse("Tree::field(base,rows.pairs.y,i,0,k)"),
            Some(Rule::Field {
                layout: "Tree".into(),
                path: "rows.pairs.y".into(),
                args: vec!["base".into(), "i".into(), "0".into(), "k".into()],
            })
        );
        for field in [
            "Tree::field(base,rows..leaf,i)",
            "Tree::field(base,rows.leaf.,i)",
            "Tree::field(base,rows.leaf,i+1)",
            "Tree::field(base,,i)",
            "Tree::field(base,rows.leaf,i,)",
            "Tree::field(base,rows.leaf,-1)",
            "Tree::field(base,rows.leaf,i)extra",
            "Tree::read(base,rows.leaf,i)",
        ] {
            assert!(Rule::parse(field).is_none(), "{field}");
        }
    }
}
