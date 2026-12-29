use crate::flow::data::literal;
use crate::flow::Unit;
use crate::model::{Region, SHADES};
use crate::module::rename;
use crate::parse::Function;
use std::collections::HashMap;

const NOWHERE: &str = "nowhere";
const RULES: &str = include_str!("shade/rules.thy");
const LOW: [&str; 5] = ["admitted", "agreed", "expected", "request", "exact_image"];
const PLACES: &str = "(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num)";

pub(crate) fn cell(k: usize) -> String {
    match k % 2 {
        0 => NOWHERE.into(),
        _ => format!("shade{}", k / 2),
    }
}

pub(crate) fn memory(region: Region, plain: String) -> String {
    match region.shade() {
        true => format!("shade{}_bytes", (region.0 - SHADES) / 2),
        false => plain,
    }
}

pub(crate) fn dark(text: &str) -> bool {
    let mut words = text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
    words.any(|w| {
        w.strip_prefix("shade")
            .is_some_and(|k| k.starts_with(|c: char| c.is_ascii_digit()))
    })
}

struct Name {
    inner: String,
    outer: String,
    bytes: bool,
}

pub struct Shade {
    answers: usize,
    names: Vec<Name>,
    data: bool,
}

fn parts(text: &str) -> Vec<String> {
    let (mut depth, mut from, mut out) = (0usize, 0, Vec::new());
    for (at, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            '/' if depth == 0 && text[at..].starts_with("/\\ ") => {
                out.push(text[from..at].trim().to_string());
                from = at + 3;
            }
            _ => {}
        }
    }
    out.push(text[from..].trim().to_string());
    out
}

fn body<'a>(text: &'a str, name: &str) -> Result<(&'a str, &'a str), String> {
    let open = format!("define {name} ");
    let line = text.lines().find(|l| l.starts_with(&open));
    let line = line.and_then(|l| l.strip_suffix(';'));
    let split = line.and_then(|l| l.split_once(" = "));
    split.ok_or_else(|| format!("missing definition of {name}"))
}

fn joined(all: &[String]) -> String {
    match all.is_empty() {
        true => "T".into(),
        false => all.join(" /\\ "),
    }
}

impl Shade {
    pub fn of(function: &Function) -> Option<Self> {
        let own = &function.signature;
        let mut names = Vec::new();
        for b in own.buffers.iter().filter(|b| b.shade()) {
            let k = (b.region.0 - SHADES) / 2;
            let name = format!("g_{}", b.name);
            names.push((k, format!("shade{k}_bytes"), name.clone(), true));
            names.push((k, format!("shade{k}"), format!("{name}_len"), false));
        }
        for s in own.scalars.iter().filter(|s| s.shade()) {
            let k = (s.slot - SHADES) / 2;
            let name = format!("g_{}", s.name.replace('.', "_"));
            names.push((k, format!("shade{k}"), name, false));
        }
        names.sort_by_key(|n| (n.0, !n.3));
        let mut used = std::collections::BTreeSet::new();
        let names = names.into_iter().map(|(_, inner, mut outer, bytes)| {
            while !used.insert(outer.clone()) {
                outer.push('_');
            }
            Name {
                inner,
                outer,
                bytes,
            }
        });
        let data = !function.tables.is_empty();
        let names = names.collect::<Vec<_>>();
        (!names.is_empty()).then_some(Self {
            names,
            data,
            answers: function.others.len() + 1,
        })
    }

    fn binders(&self, from: usize) -> String {
        let kind = |n: &Name| match n.bytes {
            true => format!("({}:num -> num)", n.outer),
            false => format!("({}:num)", n.outer),
        };
        let all = self.names[from..].iter().map(kind);
        all.collect::<Vec<_>>().join(" ")
    }

    fn listed(&self) -> String {
        let all = self.names.iter().map(|n| n.outer.as_str());
        all.collect::<Vec<_>>().join(" ")
    }

    fn outer(&self, text: &str) -> String {
        let all = self.names.iter();
        let mut map = all
            .map(|n| (n.inner.as_str(), n.outer.clone()))
            .collect::<HashMap<_, _>>();
        map.insert(NOWHERE, "0".into());
        let list = self.listed();
        for name in ["admitted", "agreed", "expected", "laws"] {
            map.insert(name, format!("({name} {list})"));
        }
        rename(&map, text)
    }

    fn kind(&self) -> &'static str {
        match self.data {
            true => "_data",
            false => "",
        }
    }

    pub fn chosen(&self, reference: &str) -> Result<Vec<String>, String> {
        let all = parts(body(reference, "admitted")?.1);
        let own = |p: &String| dark(p) && p.starts_with(['(', '~']);
        Ok(all.into_iter().filter(own).collect())
    }

    fn typed(&self, part: &str) -> String {
        let Some(rest) = part.strip_prefix("ordinary ") else {
            return self.outer(part);
        };
        let bytes = rest.rsplit(' ').next().unwrap_or_default();
        self.outer(&format!("(!i. {bytes} i < 256)"))
    }

    fn reference(&self, text: &str) -> Result<String, String> {
        let at = text.find("define admitted ").ok_or("missing claim")?;
        let (b, list) = (self.binders(0), self.listed());
        let all = parts(body(text, "admitted")?.1);
        let (dark, light): (Vec<_>, Vec<_>) = all.into_iter().partition(|p| dark(p));
        let (chosen, typed): (Vec<_>, Vec<_>) =
            dark.into_iter().partition(|p| p.starts_with(['(', '~']));
        let typed = typed.iter().map(|p| self.typed(p)).collect::<Vec<_>>();
        let mut out = text[..at].to_string();
        out += &format!("define plain_start {PLACES} = {};\n", joined(&light));
        out += &format!("define ghosts_typed {b} = {};\n", joined(&typed));
        let mut last = String::new();
        if !chosen.is_empty() {
            let chosen = self.outer(&joined(&chosen));
            out += &format!("define ghosts_chosen {b} (r:num -> num) (h:num -> num) = {chosen};\n");
            last = format!(" /\\ ghosts_chosen {list} r h");
        }
        out += &format!(
            "define admitted {b} {PLACES} = plain_start R W r h /\\ ghosts_typed {list}{last};\n\n"
        );
        for name in ["agreed", "expected"] {
            let (head, body) = body(text, name)?;
            let formals = &head[7 + name.len()..];
            out += &format!("define {name} {b}{formals} = {};\n", self.outer(body));
        }
        let asked = self.outer(body(text, "request")?.1);
        out += &format!("define request image = !{b}. {asked};\n");
        Ok(out)
    }

    fn demands(&self, text: &str) -> Result<String, String> {
        let b = self.binders(0);
        let (head, laws) = body(text, "laws")?;
        let formals = &head["define laws".len()..];
        let mut out = format!("define laws {b}{formals} = {};\n", self.outer(laws));
        for line in text.lines().filter(|l| !l.starts_with("define laws ")) {
            out += &match line.strip_prefix("define possible = ?r h. ") {
                Some(rest) => format!("define possible = ?{b} r h. {}", self.outer(rest)),
                None => match line.strip_prefix("define guaranteed image = ") {
                    Some(rest) => {
                        format!("define guaranteed image = !{b}. {}", self.outer(rest))
                    }
                    None => line.to_string(),
                },
            };
            out.push('\n');
        }
        Ok(out)
    }

    fn asked(&self, reference: &str) -> Result<String, String> {
        Ok(self.outer(body(reference, "request")?.1))
    }

    fn source(&self, text: &str, reference: &str) -> Result<String, String> {
        let head = "theorem same: !r h";
        let (before, rest) = text.split_once(head).unwrap_or((text, ""));
        let (line, rest) = rest.split_once('\n').unwrap_or((rest, ""));
        let start = "  unfold [offered_def, guaranteed_def, request_def]; intro\n";
        let asked = self.asked(reference)?;
        let given = format!("{start}  have own \"{asked}\" {{ apply h1 }}\n");
        Ok(format!(
            "{before}theorem same: !{} r h{}\n{}",
            self.binders(0),
            self.outer(line),
            rest.replace(start, &given)
        ))
    }

    fn low(text: &str) -> String {
        let names = LOW.iter().map(|&n| (n, format!("{n}_low")));
        rename(&names.collect::<HashMap<_, _>>(), text)
    }

    fn head(&self, unit: &Unit) -> Result<String, String> {
        let (b, kind) = (self.binders(0), self.kind());
        let asked = self.asked(&unit.reference)?;
        let claim = asked.strip_suffix("image").ok_or("missing claim")?;
        let mut out = format!(
            "define shade_image = {};\ndefine shade_claim {b} = {claim}shade_image;\ndefine {NOWHERE} = 0;\n",
            literal(&unit.image)
        );
        let mut done = String::new();
        for (k, name) in self.names.iter().enumerate() {
            let rest = self.names[k..].iter().map(|n| n.outer.as_str());
            let rest = rest.collect::<Vec<_>>().join(" ");
            let more = match self.binders(k + 1) {
                more if more.is_empty() => more,
                more => format!("!{more}. "),
            };
            out += &format!(
                "define {} = @{}. ~({more}shade_claim{done} {rest});\n",
                name.inner, name.outer
            );
            done += &format!(" {}", name.inner);
        }
        let at = unit.reference.find("define admitted ");
        out += &Self::low(&unit.reference[at.ok_or("missing claim")?..]);
        let names = HashMap::from([
            ("conforms", format!("conforms{kind}")),
            ("shade_weaker", format!("shade_weaker{kind}")),
        ]);
        out += &rename(&names, RULES);
        Ok(out)
    }

    fn tail(&self, reference: &str) -> Result<String, String> {
        let chosen = !self.chosen(reference)?.is_empty();
        let (head, _) = body(reference, "agreed")?;
        let formals = &head["define agreed".len()..];
        let also = (1..self.answers)
            .map(|k| format!("exists \"also{k}\"; "))
            .collect::<String>();
        let plain = (1..self.answers).fold("answer".to_string(), |s, k| format!("{s} answer{k}"));
        let chosen = if chosen { ", ghosts_chosen_def" } else { "" };
        let kind = self.kind();
        let calm = body(reference, "request")?.1.starts_with("covered ");
        let (weaker, last) = match calm {
            true => (
                "covered_weaker \"16\" \"admitted_low\" \"expected_low\" \"LAW\"".replace("LAW", if self.answers > 1 { "(\\r h answer after. T)" } else { "agreed_low" }),
                format!("intro; unfold_at h2 [expected_low_def, promises_def, agreed_same]; unfold [expected_def, promises_def]; split {{ exists \"v\"; {also}exists \"m\"; conjs >> assumption }} {{ exists \"v\"; exists \"m\"; conjs >> {{ assumption | simp }} }}"),
            ),
            false => (
                format!("shade_weaker{kind} \"admitted_low\" \"expected_low\""),
                format!("intro; unfold_at h2 [expected_low_def, promises_def, agreed_same]; unfold [expected_def, promises_def]; exists \"v\"; {also}exists \"m\"; conjs >> assumption"),
            ),
        };
        let inner = self.names.iter().map(|n| n.inner.as_str());
        let inner = inner.collect::<Vec<_>>();
        let all = inner.join(" ");
        let mut steps = String::new();
        for k in (0..inner.len()).rev() {
            let done = inner[..k].join(" ");
            let own = &self.names[k];
            let rest = self.names[k + 1..].iter().map(|n| n.outer.as_str());
            let rest = rest.collect::<Vec<_>>().join(" ");
            let more = match self.binders(k + 1) {
                more if more.is_empty() => more,
                more => format!("!{more}. "),
            };
            let rule = match own.bytes {
                true => "shade_bytes_all",
                false => "shade_all",
            };
            steps += &format!(
                "  have every{k} \"!{}. shade_claim {done} {} {rest}\" {{ apply {rule} \"\\{}. {more}shade_claim {done} {} {rest}\" \"{}\" {{ apply {}_def }} {{ assumption }} }}\n",
                self.binders(k), own.outer, own.outer, own.outer, own.inner, own.inner
            );
        }
        Ok(format!(
            r#"

theorem agreed_same: !{formals}. agreed_low r h {plain} after = agreed {all} r h {plain} after
proof intro; rewrite [agreed_low_def, agreed_def, nowhere_def, reflexive] qed

theorem exact_image: request body
proof
  have whole "body = shade_image" {{ rewrite [body_def, shade_image_def] }}
  note done exact_image_low; unfold_at done [request_low_def, whole]
  have last "shade_claim {all}"
  {{ unfold [shade_claim_def]
    apply {weaker}
    {{ assumption }}
    {{ intro; unfold_at h2 [admitted_def, plain_start_def, ghosts_typed_def{chosen}]; unfold [admitted_low_def]; conjs >> {{ assumption | {{ apply shade_typed >> {{ assumption | {{ unfold [WORD_def]; arith }} }} }} | {{ rewrite [nowhere_def]; assumption }} }} }}
    {{ {last} }} }}
{steps}  unfold [request_def]; rewrite [whole]; intro
  have own "shade_claim {}" {{ apply every0 }}
  unfold_at own [shade_claim_def]; assumption
qed
"#,
            self.listed()
        ))
    }

    pub fn unit(&self, unit: Unit) -> Result<Unit, String> {
        let mut out = unit;
        if out.reference.is_empty() {
            return Ok(out);
        }
        if !out.candidate.is_empty() {
            let head = self.head(&out)?;
            for file in &mut out.files {
                file.text = Self::low(&file.text);
            }
            out.candidate = Self::low(&out.candidate) + &self.tail(&out.reference)?;
            let first = match out.files.first_mut() {
                Some(file) => &mut file.text,
                None => &mut out.candidate,
            };
            first.insert_str(0, &head);
        }
        out.source = self.source(&out.source, &out.reference)?;
        out.demands = self.demands(&out.demands)?;
        out.reference = self.reference(&out.reference)?;
        Ok(out)
    }
}
