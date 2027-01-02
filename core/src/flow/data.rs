use super::solve::{Known, Solver};
use super::spec::{Actual, Walk};
use super::{emit, sample, wipe, Cmp, Fact, Flow, Node, Part};
use crate::arm::Insn;
use crate::model::{Size, TABLES};
use crate::parse::Function;
use std::fmt::Write;

const WIDE: usize = 1 << 24;

pub(super) struct Block {
    pub name: String,
    pub label: String,
    pub slot: usize,
    pub size: Size,
    pub offset: usize,
    pub beside: Option<u64>,
    pub values: Vec<u64>,
}

#[derive(Default)]
pub(super) struct Data {
    pub blocks: Vec<Block>,
    pub entry: Vec<Insn>,
    pub code: usize,
    pub order: Vec<usize>,
    pub gaps: std::collections::BTreeMap<usize, Vec<u8>>,
    pub bytes: Vec<u8>,
    pub checked: bool,
}

impl Data {
    pub fn inner(&self) -> bool {
        self.blocks.iter().any(|b| b.beside.is_none())
    }

    pub fn new(function: &Function, flow: &Flow, checked: bool) -> Result<Self, String> {
        let mut out = Self {
            checked,
            entry: wipe::entry(&function.signature, 1 + function.others.len()),
            ..Self::default()
        };
        let owners = [function].into_iter().chain(&function.helpers);
        for (owner, table) in owners.flat_map(|f| f.tables.iter().map(move |t| (f, t))) {
            let buffer = owner.signature.buffer(&table.name);
            let slot = buffer.ok_or("missing table")?.region.0;
            if out.blocks.iter().any(|b| b.slot == slot) {
                continue;
            }
            let mut values = Vec::new();
            for i in 0..table.count {
                let found = sample::constant(flow, table.spec, i);
                let value = found.ok_or_else(|| format!("cannot compute '{}[{i}]'", table.name))?;
                if u128::from(value) >= table.size.limit() {
                    let bits = 8 * table.size.bytes();
                    return Err(format!(
                        "'{}[{i}]' is {value}, above {bits} bits",
                        table.name
                    ));
                }
                values.push(value);
            }
            let beside = &owner.signature.beside;
            let held = beside.all.iter().position(|x| x.1 == table.name);
            let label = held.map_or(format!("data{}", out.blocks.len()), |k| format!("held{k}"));
            out.blocks.push(Block {
                label,
                name: table.name.clone(),
                slot,
                size: table.size,
                offset: 0,
                beside: beside.of(&table.name),
                values,
            });
        }
        Ok(out)
    }

    pub fn place(&mut self, parts: &mut [Part]) -> Result<(), String> {
        let most = if self.checked { WIDE } else { emit::CODE };
        emit::layout(parts, 4 * self.entry.len(), most)?;
        self.code = parts[0].code.size;
        if !self.inner() {
            return Ok(());
        }
        for block in &mut self.blocks {
            while !block.values.is_empty() && !(self.code + self.bytes.len()).is_multiple_of(8) {
                self.bytes.push(0);
            }
            block.offset = self.code + self.bytes.len();
            for value in &block.values {
                let bytes = value.to_le_bytes();
                self.bytes.extend(&bytes[..block.size.bytes() as usize]);
            }
        }
        while !(self.code + self.bytes.len()).is_multiple_of(4) {
            self.bytes.push(0);
        }
        let size = self.code + self.bytes.len();
        if size >= most {
            return Err("the tables do not fit in the image".into());
        }
        for part in parts {
            part.code.size = size;
            self.aim(part);
        }
        Ok(())
    }

    fn aim(&self, part: &mut Part) {
        let base = part.code.base;
        for segment in part.code.segments.values_mut() {
            let from = base + segment.offset;
            for i in 0..segment.code.len() {
                let Insn::Table(d, k, _) = segment.code[i] else {
                    continue;
                };
                let slot = TABLES + 2 * usize::from(k);
                let block = self.blocks.iter().find(|b| b.slot == slot);
                let to = block.expect("the values of a table").offset;
                let distance = (to - from - 4 * i) as u32;
                if self.checked {
                    let pages = 0x91400000 | (distance >> 12) << 10 | u32::from(d) << 5;
                    segment.code[i] = Insn::Table(d, k, distance & 4095);
                    segment.code[i + 1] = Insn::Word(pages | u32::from(d));
                } else {
                    segment.code[i] = Insn::Table(d, k, distance);
                }
            }
        }
    }

    pub fn list(&self, parts: &[Part]) -> Vec<Insn> {
        if !self.order.is_empty() {
            let mut out = Vec::with_capacity(self.code / 4);
            for &i in &self.order {
                if let Some(bytes) = self.gaps.get(&i) {
                    let words = bytes.as_chunks::<4>().0;
                    out.extend(words.iter().map(|w| Insn::Word(u32::from_le_bytes(*w))));
                }
                out.extend(parts[i].list());
            }
            return out;
        }
        let code = parts.iter().rev().flat_map(Part::list);
        self.entry.iter().copied().chain(code).collect()
    }

    pub fn image(&self, parts: &[Part]) -> Vec<u8> {
        let mut out = crate::arm::bytes(&self.list(parts));
        out.extend(&self.bytes);
        out
    }
}

pub(crate) fn literal(bytes: &[u8]) -> String {
    prefix(bytes, "End")
}

pub(super) fn prefix(bytes: &[u8], rest: &str) -> String {
    let mut out = bytes
        .iter()
        .map(|b| format!("Byte {b} ("))
        .collect::<String>();
    out.push_str(rest);
    out.push_str(&")".repeat(bytes.len()));
    out
}

impl Block {
    pub fn place(&self) -> String {
        match self.beside {
            Some(far) => format!("(WADD p {far})"),
            None => place(self.offset),
        }
    }

    pub fn held(&self) -> Vec<u8> {
        let size = self.size.bytes() as usize;
        let each = self.values.iter().map(|v| v.to_le_bytes());
        each.flat_map(|v| v.into_iter().take(size)).collect()
    }

    fn bytes(&self) -> usize {
        self.values.len() * self.size.bytes() as usize
    }

    fn reached(&self, flow: &Flow) -> Vec<String> {
        let mut names = vec![format!("spec_{}", self.name)];
        let mut at = 0;
        while let Some(name) = names.get(at).cloned() {
            at += 1;
            let Some(def) = flow.specs.iter().find(|d| d.name == name) else {
                continue;
            };
            let text = flow.formula(&def.step, &super::plain);
            let word = |c: char| !c.is_ascii_alphanumeric() && c != '_';
            for word in text.split(word).filter(|w| w.starts_with("spec_")) {
                if !names.iter().any(|n| n == word) {
                    names.push(word.to_string());
                }
            }
        }
        names
    }

    fn unrolled(&self, flow: &Flow) -> bool {
        let names = self.reached(flow);
        let mut specs = flow.specs.iter().filter(|d| names.contains(&d.name));
        specs.any(|d| d.descent.is_some())
    }

    fn found(&self, flow: &Flow, i: usize, value: u64) -> Option<String> {
        let mut flow = flow.clone();
        let name = format!("spec_{}", self.name);
        let k = flow.specs.iter().position(|d| d.name == name)?;
        let at = flow.constant(i as u64);
        let list = flow.list(vec![Actual::Scalar(at)]);
        let call = flow.term(Node::Spec(k, list));
        let goal = Fact(call, Cmp::Eq, flow.constant(value)).into();
        Solver::first(&flow, &Known::default(), &[], &goal, None).filter(super::solve::told)
    }

    fn rows(&self, k: usize, flow: &Flow) -> String {
        let (name, w, whole) = (&self.name, self.size.bytes() as usize, self.formula());
        let spec = format!("spec_{name}");
        let mut out = String::new();
        let mut leaves = Vec::new();
        let unrolled = self.unrolled(flow);
        let rules = self.reached(flow).join("_def, ");
        let def = flow.specs.iter().find(|d| d.name == spec);
        if let Some(def) = def.filter(|_| !unrolled) {
            let walk = Walk {
                flow,
                every: "!a0. ".into(),
                call: format!("({spec} a0)"),
                open: format!("unfold [{spec}_def]"),
            };
            for step in walk.steps(&def.step) {
                let name = format!("{spec}_part_{}", step.at);
                let above = step.above.map(|k| format!("{spec}_part_{k}"));
                out.push_str(&walk.theorem(&name, above.as_deref(), &step));
                if step.last {
                    leaves.push(name);
                }
            }
        }
        let mut steps = String::new();
        for (i, v) in self.values.iter().enumerate() {
            let bytes = v.to_le_bytes()[..w]
                .iter()
                .map(|b| format!("Byte {b} ("))
                .collect::<String>();
            let close = ")".repeat(w);
            let found = unrolled.then(|| self.found(flow, i, *v)).flatten();
            let find = match leaves.get(i) {
                _ if found.is_some() => format!("\n{}  ", found.unwrap_or_default()),
                Some(leaf) if leaves.len() == self.values.len() => format!("apply {leaf} >> arith"),
                _ => format!("simp [{rules}_def]"),
            };
            writeln!(
                out,
                "theorem row{k}_{i}: !t. every t {whole} {} ==> every ({bytes}t{close}) {whole} {}\nproof\n  intro\n  have v \"{spec} {i} = {v}\" {{ {find} }}\n  simp [every_def, stored_def, table_digit_def, pow2_num, v]\nqed",
                (i + 1) * w,
                i * w,
            )
            .unwrap();
            writeln!(steps, "  apply row{k}_{i}").unwrap();
        }
        writeln!(
            out,
            "theorem fixed{k}: every {0} {whole} 0\nproof\n  unfold [{0}_def]\n{steps}  simp [every_def]\nqed\n",
            self.label
        )
        .unwrap();
        out
    }

    fn formula(&self) -> String {
        match self.size {
            Size::Byte => format!("spec_{}", self.name),
            size => format!("(stored spec_{} {})", self.name, size.bytes()),
        }
    }
}

impl Data {
    fn pieces(&self) -> Vec<(String, usize, &[u8])> {
        let mut out = Vec::new();
        let mut at = self.code;
        for (k, block) in self.blocks.iter().enumerate() {
            if block.offset > at {
                out.push((format!("pad{k}"), at, block.offset - at));
            }
            out.push((format!("data{k}"), block.offset, block.bytes()));
            at = block.offset + block.bytes();
        }
        let end = self.code + self.bytes.len();
        if end > at {
            out.push(("pad".into(), at, end - at));
        }
        out.into_iter()
            .map(|(name, at, n)| (name, at, &self.bytes[at - self.code..at - self.code + n]))
            .collect()
    }

    pub fn header(&self, tails: &str) -> String {
        let code = self.name();
        let lead = format!("compute {code} = assemble code_image [{tails}, split_word_def];\n");
        lead + &self.tail()
    }

    pub fn name(&self) -> &'static str {
        match self.inner() {
            false => "body",
            true => "code_bytes",
        }
    }

    pub fn tail(&self) -> String {
        if !self.inner() {
            return String::new();
        }
        let pieces = self.pieces();
        let mut out = String::new();
        for (name, _, bytes) in &pieces {
            writeln!(out, "define {name} = {};", literal(bytes)).unwrap();
        }
        let whole = |from: usize| {
            let rest = pieces[from..].iter().rev();
            rest.fold("End".to_string(), |rest, x| {
                format!("(join {} {rest})", x.0)
            })
        };
        let names = pieces.iter().map(|x| format!("{}_def, ", x.0));
        let rules = format!("code_bytes_def, {}join_def", names.collect::<String>());
        let all = whole(0);
        writeln!(out, "compute body = join code_bytes {all} [{rules}];").unwrap();
        let mut facts = vec!["loaded code_bytes h p".to_string()];
        let mut steps = vec![("code_bytes".to_string(), 0, self.code)];
        steps.extend(pieces.iter().map(|x| (x.0.clone(), x.1, x.2.len())));
        let mut proof = format!("  have ready \"loaded (join code_bytes {all}) h p\" {{ have same \"join code_bytes {all} = body\" {{ simp [body_def, {rules}] }}; rewrite [same]; assumption }}\n");
        for (i, (name, from, size)) in steps.iter().enumerate() {
            let here = place(*from);
            if name.starts_with("data") {
                facts.push(format!("loaded {name} h {here}"));
            }
            let (rest, next) = (whole(i), place(from + size));
            writeln!(proof, "  have size{i} \"extent {name} = {size}\" {{ simp [{name}_def, extent_def] }}\n  have cut{i} \"loaded {name} h {here} /\\ loaded {rest} h ({here} + extent {name})\" {{ apply grouped_load; assumption }}\n  have move{i} \"{here} + extent {name} = {next}\" {{ rewrite [size{i}]; arith }}\n  unfold_at cut{i} [move{i}]").unwrap();
        }
        writeln!(
            out,
            "\ntheorem body_loaded: !h p. loaded body h p ==> {}\nproof\n  intro\n{proof}  conjs >> assumption\nqed\n",
            facts.join(" /\\ ")
        )
        .unwrap();
        out
    }

    pub fn fixed(&self, flow: &Flow) -> String {
        let defs = flow.specs.iter();
        let defs = defs.filter(|d| d.descent.is_none() && !d.least());
        let defs = defs.map(|d| format!("{}_def", d.name)).collect::<Vec<_>>();
        let mut out = String::new();
        for (k, block) in self.blocks.iter().enumerate() {
            if block.size != Size::Byte && block.values.len() > 64 || block.unrolled(flow) {
                out.push_str(&block.rows(k, flow));
                continue;
            }
            writeln!(
                out,
                "theorem fixed{k}: every {0} {1} 0\nproof simp [{0}_def, every_def, stored_def, table_digit_def, pow2_num, {2}] qed\n",
                block.label,
                block.formula(),
                defs.join(", ")
            )
            .unwrap();
        }
        out
    }

    pub fn entry(&self, n: usize) -> String {
        let tables = self.addresses();
        format!(
            r#"
theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> granted{tables} R W r h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  have all "meets0{tables} f p" {{ apply placed0 >> assumption }}
  unfold_last [meets0_def]; apply all >> assumption
qed
"#
        )
    }
}

fn place(at: usize) -> String {
    match at {
        0 => "p".into(),
        at => format!("(p + {at})"),
    }
}

impl Data {
    pub fn views(&self, law: &crate::model::Declaration, n: usize) -> String {
        let mut steps = String::new();
        for (k, block) in self.blocks.iter().enumerate() {
            let (at, bytes, own) = (block.place(), block.bytes(), block.formula());
            let own_name = &block.label;
            let (from, to) = match block.beside {
                Some(_) => (at.clone(), format!("{at} + {bytes}")),
                None => ("p".into(), format!("p + {n}")),
            };
            if block.beside.is_some() {
                writeln!(steps, "  have lies{k} \"constant_at {at} {own_name} R W h\" {{ assumption }}\n  unfold_at lies{k} [constant_at_def]").unwrap();
            }
            writeln!(steps, "  have size{k} \"extent {own_name} = {bytes}\" {{ simp [{own_name}_def, extent_def] }}\n  have here{k} \"loaded {own_name} h {at}\" {{ assumption }}\n  note every{k} every_byte \"{own_name}\" \"{own}\" \"0\" \"h\" \"{at}\"\n  have value{k} \"!i. i < {bytes} ==> h ({at} + i) = {own} (0 + i) /\\ h ({at} + i) < 256\" {{ intro; apply every{k} >> {{ apply fixed{k} | assumption | {{ rewrite [size{k}]; assumption }} }} }}\n  have span{k} \"ordinary {at} {bytes} h\" {{ have whole \"ordinary {at} (extent {own_name}) h\" {{ apply table_ordinary \"{own_name}\" \"{own}\" >> {{ apply fixed{k} | assumption | {{ rewrite [size{k}]; arith }} }} }}; unfold_at whole [size{k}]; assumption }}\n  {}", match block.beside {
                Some(_) => format!("have view{k} \"permits R {at} {bytes}\" {{ have open{k} \"permits R {at} (extent {own_name})\" {{ assumption }}; unfold_at open{k} [size{k}]; assumption }}\n  have free{k} \"untouched W {at} ({at} + {bytes})\" {{ have dry{k} \"untouched W {at} ({at} + extent {own_name})\" {{ assumption }}; unfold_at dry{k} [size{k}]; assumption }}"),
                None => format!("have view{k} \"permits R {at} {bytes}\" {{ apply table_permits \"R\" \"p\" \"{n}\" >> {{ assumption | arith }} }}"),
            }).unwrap();
            if block.size != Size::Byte {
                let (w, count, spec) = (block.size.bytes(), block.values.len(), &block.name);
                writeln!(steps, "  have word{k} \"!i. i < {count} ==> load {w} h ({at} + i * {w}) = spec_{spec} i\" {{ intro; note turn arith_mult_comm \"i\" \"{w}\"; rewrite [turn]; apply table_word \"spec_{spec}\" \"{w}\" \"{count}\" {{ arith }} {{ have total \"{w} * {count} = {bytes}\" {{ arith }}; rewrite [total]; assumption }} {{ assumption }} }}").unwrap();
            }
            if let Some(bound) = law.signature.stack {
                let area = format!("(DIFF (r 31) {bound})");
                writeln!(steps, "  have under{k} \"separate {at} {bytes} {area} {bound} /\\ separate {area} {bound} {at} {bytes}\" {{ apply table_apart \"W\" \"{from}\" \"{to}\" >> {{ assumption | arith }} }}").unwrap();
            }
            for b in &law.signature.buffers {
                if b.access != crate::model::Access::Write {
                    continue;
                }
                let (r, room) = (b.region.0, law.signature.room(b.region));
                writeln!(steps, "  have apart{k}_{r} \"separate {at} {bytes} (r {r}) ({room}) /\\ separate (r {r}) ({room}) {at} {bytes}\" {{ apply table_apart \"W\" \"{from}\" \"{to}\" >> {{ assumption | arith }} }}").unwrap();
            }
        }
        let placed = self.facts().join(" /\\ ");
        let here = match law.signature.beside.all.is_empty() {
            true => "",
            false => "    have here \"admitted_here p R W r h\" { assumption }\n  unfold_at here [admitted_here_def, beside_def]\n",
        };
        let loaded = match self.inner() {
            true => format!(
                "  have placed \"{placed}\" {{ apply body_loaded; assumption }}\n  cases placed\n"
            ),
            false => String::new(),
        };
        format!(
            r#"{here}{loaded}  have open "readable_image R p body" {{ assumption }}
  unfold_at open [readable_image_def, len]
  have given "admitted R W r h" {{ assumption }}
  unfold_at given [admitted_def]
{steps}"#
        )
    }

    pub fn finish(&self, law: &crate::model::Declaration, n: usize, calm: Option<usize>) -> String {
        let steps = self.views(law, n);
        if let (Some(answers), Some(bound)) = (calm, law.signature.stack) {
            let beside = !law.signature.beside.all.is_empty();
            let paged = law.signature.beside.page.map_or("", |_| " { assumption }");
            let met = format!("apply implements {{ apply install_image >> assumption }} {{ assumption }}{paged}\n      unfold [granted_def]; conjs >> {{ assumption | arith | simp | {{ intro; close }} }}");
            return super::proof::calm::exact(
                &self.image_claim(n),
                answers,
                bound,
                &steps,
                &met,
                beside,
            );
        }
        format!(
            r#"
theorem exact_image: request body
proof
  have len "extent body = {n}" {{ simp [body_def, extent_def] }}
  unfold [request_def, conforms_data_def]; rewrite [len]; intro
{steps}  apply from_returns {{ assumption }}
  apply implements {{ apply install_image >> assumption }} {{ assumption }}
  unfold [granted_def]; conjs >> {{ assumption | arith | simp | {{ intro; close }} }}
qed
"#
        )
    }

    fn facts(&self) -> Vec<String> {
        let mut facts = vec!["loaded code_bytes h p".to_string()];
        for (k, block) in self.blocks.iter().enumerate() {
            if block.beside.is_none() {
                facts.push(format!("loaded data{k} h {}", place(block.offset)));
            }
        }
        facts
    }
}
