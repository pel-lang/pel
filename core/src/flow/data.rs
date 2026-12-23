use super::solve::{Known, Solver};
use super::spec::{Actual, Tree};
use super::{emit, sample, Cmp, Fact, Flow, Node, Part};
use crate::arm::{input, Insn};
use crate::model::Size;
use crate::parse::Function;
use std::fmt::Write;

pub(super) struct Block {
    pub name: String,
    pub slot: usize,
    pub size: Size,
    pub offset: usize,
    pub values: Vec<u64>,
}

#[derive(Default)]
pub(super) struct Data {
    pub blocks: Vec<Block>,
    pub stub: Vec<Insn>,
    pub code: usize,
    pub bytes: Vec<u8>,
    pub full: bool,
}

impl Data {
    pub fn new(function: &Function, flow: &Flow) -> Result<Self, String> {
        let mut out = Self {
            full: function.signature.stack.is_some(),
            ..Self::default()
        };
        for table in &function.tables {
            let buffer = function.signature.buffer(&table.name);
            let slot = buffer.ok_or("missing table")?.region.0;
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
            out.blocks.push(Block {
                name: table.name.clone(),
                slot,
                size: table.size,
                offset: 0,
                values,
            });
        }
        Ok(out)
    }

    pub fn place(&mut self, parts: &mut [Part]) -> Result<(), String> {
        let each = self.each();
        let lead = each * self.blocks.len();
        emit::layout(parts, 4 * lead)?;
        self.code = parts[0].code.size;
        if lead == 0 {
            return Ok(());
        }
        for (k, block) in self.blocks.iter_mut().enumerate() {
            while !(self.code + self.bytes.len()).is_multiple_of(8) {
                self.bytes.push(0);
            }
            block.offset = self.code + self.bytes.len();
            for value in &block.values {
                let bytes = value.to_le_bytes();
                self.bytes.extend(&bytes[..block.size.bytes() as usize]);
            }
            let distance = (block.offset - 4 * each * k) as u32;
            self.stub.push(Insn::Adr(input(block.slot), distance));
            if self.full {
                let count = u16::try_from(block.values.len());
                let count = count.map_err(|_| "a table has more than 65535 entries")?;
                self.stub.push(Insn::Movz(input(block.slot + 1), count));
            }
        }
        while !(self.code + self.bytes.len()).is_multiple_of(4) {
            self.bytes.push(0);
        }
        let size = self.code + self.bytes.len();
        if size >= 1 << 20 {
            return Err("the tables do not fit in the image".into());
        }
        for part in parts {
            part.code.size = size;
        }
        Ok(())
    }

    pub fn each(&self) -> usize {
        1 + usize::from(self.full)
    }

    pub fn list(&self, parts: &[Part]) -> Vec<Insn> {
        let code = parts.iter().rev().flat_map(Part::list);
        self.stub.iter().copied().chain(code).collect()
    }

    pub fn image(&self, parts: &[Part]) -> Vec<u8> {
        let mut out = crate::arm::bytes(&self.list(parts));
        out.extend(&self.bytes);
        out
    }
}

pub(super) fn literal(bytes: &[u8]) -> String {
    let mut out = bytes
        .iter()
        .map(|b| format!("Byte {b} ("))
        .collect::<String>();
    out.push_str("End");
    out.push_str(&")".repeat(bytes.len()));
    out
}

struct Walk<'a> {
    flow: &'a Flow,
    spec: &'a str,
    out: &'a mut String,
    leaves: &'a mut Vec<String>,
    count: usize,
}

impl Walk<'_> {
    fn visit(
        &mut self,
        tree: &Tree,
        guards: &mut Vec<(Fact, bool)>,
        from: Option<(String, &Tree)>,
    ) {
        let (spec, plain) = (self.spec, &super::plain);
        let name = format!("{spec}_part_{}", self.count);
        self.count += 1;
        if let (Some((above, whole)), Some((_, side))) = (&from, guards.last()) {
            let premises = guards
                .iter()
                .map(|(f, side)| self.flow.side(*f, *side, plain) + " ==> ")
                .collect::<String>();
            let whole = self.flow.formula(whole, plain);
            let open = match above.is_empty() {
                true => format!("unfold [{spec}_def]"),
                false => format!("have up \"({spec} a0) = {whole}\" {{ apply {above} >> assumption }}; rewrite [up]"),
            };
            let rule = if *side { "take_yes" } else { "take_no" };
            writeln!(
                self.out,
                "theorem {name}: !a0. {premises}({spec} a0) = {}\nproof intro; {open}; apply {rule} {{ assumption }}; rewrite [reflexive] qed",
                self.flow.formula(tree, plain)
            )
            .unwrap();
        }
        match tree {
            Tree::Leaf(_) => self.leaves.push(name),
            Tree::Test(fact, yes, no) => {
                let above = if from.is_some() { name } else { String::new() };
                for (side, next) in [(true, yes), (false, no)] {
                    guards.push((*fact, side));
                    self.visit(next, guards, Some((above.clone(), tree)));
                    guards.pop();
                }
            }
        }
    }
}

impl Block {
    fn bytes(&self) -> usize {
        self.values.len() * self.size.bytes() as usize
    }

    fn assigned(&self) -> [String; 2] {
        let slot = self.slot;
        let first = format!("(p + {})", self.offset);
        [
            format!("{slot} {first}"),
            format!("{} {}", slot + 1, self.values.len()),
        ]
    }

    fn unrolled(&self, flow: &Flow) -> bool {
        let mut names = vec![format!("spec_{}", self.name)];
        let mut at = 0;
        while let Some(name) = names.get(at).cloned() {
            at += 1;
            let Some(def) = flow.specs.iter().find(|d| d.name == name) else {
                continue;
            };
            if def.descent.is_some() {
                return true;
            }
            let text = flow.formula(&def.step, &super::plain);
            let word = |c: char| !c.is_ascii_alphanumeric() && c != '_';
            for word in text.split(word).filter(|w| w.starts_with("spec_")) {
                if !names.iter().any(|n| n == word) {
                    names.push(word.to_string());
                }
            }
        }
        false
    }

    fn found(&self, flow: &Flow, i: usize, value: u64) -> Option<String> {
        let mut flow = flow.clone();
        let name = format!("spec_{}", self.name);
        let k = flow.specs.iter().position(|d| d.name == name)?;
        let at = flow.constant(i as u64);
        let list = flow.list(vec![Actual::Scalar(at)]);
        let call = flow.term(Node::Spec(k, list));
        let goal = Fact(call, Cmp::Eq, flow.constant(value)).into();
        Solver::fully(&flow, &Known::default(), &[], &goal)
    }

    fn rows(&self, k: usize, flow: &Flow) -> String {
        let (name, w, whole) = (&self.name, self.size.bytes() as usize, self.formula());
        let spec = format!("spec_{name}");
        let mut out = String::new();
        let mut leaves = Vec::new();
        let unrolled = self.unrolled(flow);
        let def = flow.specs.iter().find(|d| d.name == spec);
        if let Some(def) = def.filter(|_| !unrolled) {
            let mut walk = Walk {
                flow,
                spec: &spec,
                out: &mut out,
                leaves: &mut leaves,
                count: 0,
            };
            walk.visit(&def.step, &mut Vec::new(), None);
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
                _ => format!("simp [{spec}_def]"),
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
            "theorem fixed{k}: every data{k} {whole} 0\nproof\n  unfold [data{k}_def]\n{steps}  simp [every_def]\nqed\n"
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
            out.push((format!("pad{k}"), at, block.offset - at));
            out.push((format!("data{k}"), block.offset, block.bytes()));
            at = block.offset + block.bytes();
        }
        out.push(("pad".into(), at, self.code + self.bytes.len() - at));
        let own = out.into_iter().filter(|x| x.2 > 0);
        own.map(|(name, at, n)| (name, at, &self.bytes[at - self.code..at - self.code + n]))
            .collect()
    }

    pub fn header(&self, tails: &str) -> String {
        let code = self.name();
        let lead = format!("compute {code} = assemble code_image [{tails}, split_word_def];\n");
        lead + &self.tail()
    }

    pub fn name(&self) -> &'static str {
        match self.blocks.is_empty() {
            true => "body",
            false => "code_bytes",
        }
    }

    pub fn tail(&self) -> String {
        if self.blocks.is_empty() {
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
        let defs = flow.specs.iter().filter(|d| d.descent.is_none());
        let defs = defs.map(|d| format!("{}_def", d.name)).collect::<Vec<_>>();
        let mut out = String::new();
        for (k, block) in self.blocks.iter().enumerate() {
            if block.size != Size::Byte && block.values.len() > 64 || block.unrolled(flow) {
                out.push_str(&block.rows(k, flow));
                continue;
            }
            writeln!(
                out,
                "theorem fixed{k}: every data{k} {} 0\nproof simp [data{k}_def, every_def, stored_def, table_digit_def, pow2_num, {}] qed\n",
                block.formula(),
                defs.join(", ")
            )
            .unwrap();
        }
        out
    }

    pub fn given(&self) -> String {
        self.blocks.iter().fold("r".to_string(), |rest, block| {
            let [base, size] = block.assigned();
            format!("(UPDATE (UPDATE {rest} {base}) {size})")
        })
    }

    pub fn walk(&self) -> (String, String) {
        let each = 4 * self.each();
        let mut now = "r".to_string();
        let mut steps = String::new();
        for (k, block) in self.blocks.iter().enumerate() {
            let [base, size] = block.assigned();
            now = format!("(UPDATE {now} {base})");
            let (here, next) = (place(each * k), place(each * k + 4));
            let distance = block.offset - each * k;
            writeln!(steps, "  have pc{k} \"WADD {here} 4 = {next}\" {{ apply wadd_small >> arith }}\n  have spot{k} \"WADD {here} {distance} = {}\" {{ apply wadd_small >> arith }}\n  apply enter \"Adr {} {distance}\" {{ assumption }}\n  rewrite [go_def, pc{k}, spot{k}]", place(block.offset), block.slot).unwrap();
            if self.full {
                now = format!("(UPDATE {now} {size})");
                let after = place(each * k + 8);
                writeln!(steps, "  have next{k} \"WADD {next} 4 = {after}\" {{ apply wadd_small >> arith }}\n  apply enter \"Movz {size}\" {{ assumption }}\n  rewrite [go_def, next{k}]").unwrap();
            }
        }
        (now, steps)
    }

    pub fn entry(
        &self,
        first: usize,
        known: usize,
        live: usize,
        n: usize,
        own: usize,
        pair: bool,
    ) -> String {
        let each = 4 * self.each();
        let (now, steps) = self.walk();
        let then = self.given();
        let ends = " { simp [UPDATE_def] }".repeat(live);
        let close = "{ assumption | arith | simp | { simp [UPDATE_def] } }";
        let start = place(each * self.blocks.len());
        let last = if self.full {
            "  apply settled >> assumption".to_string()
        } else {
            let known = format!(" {close}").repeat(known);
            format!("  have all \"ready0 f {start}\" {{ apply placed0 >> assumption }}\n  have room \"{start} + {own} < WORD\" {{ arith }}\n  have allowed \"granted R W {then} h\" {{ assumption }}\n  unfold_at allowed [granted_def]\n  apply go{first} \"f\" \"R\" \"W\" \"{then}\" \"h\" \"{start}\" {{ assumption }} {{ assumption }} {{ assumption }}{known} {{ apply arrive{first}{ends} {{ intro; simp [UPDATE_def] >> {{ ifs >> {{ arith | simp }} }} }} }}")
        };
        let (claim, rules, both, second, also) = match pair {
            true => (
                "expected",
                "expected_def",
                " exists \"also1\";",
                " { assumption }",
                " also1",
            ),
            false => ("promises 16 agreed", "promises_def", "", "", ""),
        };
        let opened = match pair {
            true => "",
            false => "unfold_at got [expected_def]; unfold [expected_def]; ",
        };
        format!(
            r#"
theorem same_view: !r h t p. {claim} {then} h t ==> {claim} r h t
proof
  intro; unfold_at h1 [{rules}]; unfold [{rules}]; exists "v";{both} exists "m"; conjs
  {{ apply same_observation "t" "{then}" "v" "m" "r" "16" "16" >> {{ assumption | arith | {{ intro; simp [UPDATE_def] >> {{ ifs >> {{ arith | simp }} }} }} }} }}{second}
  {{ have seen "agreed {then} h v{also} m" {{ assumption }}; have same "agreed {then} h v{also} m = agreed r h v{also} m" {{ simp [agreed_def, UPDATE_def] }}; unfold_at seen [same]; assumption }}
qed

theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> granted R W {then} h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  note parts located1 "f" "p"
  cases parts
  have lead "stub f p" {{ assumption }}
  unfold_at lead [stub_def]
{steps}  apply returns_weaken "f" "R" "W" "Mach {now} z c {start} h nf vf" "expected {then} h"
  {{ intro; have got "expected {then} h t" {{ assumption }}; {opened}apply same_view "r" "h" "t" "p"; assumption }}
{last}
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
            let (at, bytes, own) = (place(block.offset), block.bytes(), block.formula());
            writeln!(steps, "  have size{k} \"extent data{k} = {bytes}\" {{ simp [data{k}_def, extent_def] }}\n  have here{k} \"loaded data{k} h {at}\" {{ assumption }}\n  note every{k} every_byte \"data{k}\" \"{own}\" \"0\" \"h\" \"{at}\"\n  have value{k} \"!i. i < {bytes} ==> h ({at} + i) = {own} (0 + i) /\\ h ({at} + i) < 256\" {{ intro; apply every{k} >> {{ apply fixed{k} | assumption | {{ rewrite [size{k}]; assumption }} }} }}\n  have span{k} \"ordinary {at} {bytes} h\" {{ have whole \"ordinary {at} (extent data{k}) h\" {{ apply table_ordinary \"data{k}\" \"{own}\" >> {{ apply fixed{k} | assumption | {{ rewrite [size{k}]; arith }} }} }}; unfold_at whole [size{k}]; assumption }}\n  have view{k} \"permits R {at} {bytes}\" {{ apply table_permits \"R\" \"p\" \"{n}\" >> {{ assumption | arith }} }}").unwrap();
            if block.size != Size::Byte {
                let (w, count, spec) = (block.size.bytes(), block.values.len(), &block.name);
                writeln!(steps, "  have word{k} \"!i. i < {count} ==> load {w} h ({at} + i * {w}) = spec_{spec} i\" {{ intro; note turn arith_mult_comm \"i\" \"{w}\"; rewrite [turn]; apply table_word \"spec_{spec}\" \"{w}\" \"{count}\" {{ arith }} {{ have total \"{w} * {count} = {bytes}\" {{ arith }}; rewrite [total]; assumption }} {{ assumption }} }}").unwrap();
            }
            if let Some(bound) = law.signature.stack {
                let area = format!("(DIFF (r 31) {bound})");
                writeln!(steps, "  have under{k} \"separate {at} {bytes} {area} {bound} /\\ separate {area} {bound} {at} {bytes}\" {{ apply table_apart \"W\" \"p\" \"p + {n}\" >> {{ assumption | arith }} }}").unwrap();
            }
            for b in &law.signature.buffers {
                if b.access != crate::model::Access::Write {
                    continue;
                }
                let (r, room) = (b.region.0, law.signature.room(b.region));
                writeln!(steps, "  have apart{k}_{r} \"separate {at} {bytes} (r {r}) ({room}) /\\ separate (r {r}) ({room}) {at} {bytes}\" {{ apply table_apart \"W\" \"p\" \"p + {n}\" >> {{ assumption | arith }} }}").unwrap();
            }
        }
        let placed = self.facts().join(" /\\ ");
        format!(
            r#"  have placed "{placed}" {{ apply body_loaded; assumption }}
  cases placed
  have open "readable_image R p body" {{ assumption }}
  unfold_at open [readable_image_def, len]
  have given "admitted R W r h" {{ assumption }}
  unfold_at given [admitted_def]
{steps}"#
        )
    }

    pub fn finish(&self, law: &crate::model::Declaration, n: usize) -> String {
        let steps = self.views(law, n);
        format!(
            r#"
theorem exact_image: request body
proof
  have len "extent body = {n}" {{ simp [body_def, extent_def] }}
  unfold [request_def, conforms_data_def]; rewrite [len]; intro
{steps}  apply from_returns {{ assumption }}
  apply implements {{ apply install_image >> assumption }} {{ assumption }}
  unfold [granted_def, UPDATE_def]; simp; conjs >> {{ assumption | arith | simp | {{ intro; close }} }}
qed
"#
        )
    }

    fn facts(&self) -> Vec<String> {
        let mut facts = vec!["loaded code_bytes h p".to_string()];
        for (k, block) in self.blocks.iter().enumerate() {
            facts.push(format!("loaded data{k} h {}", place(block.offset)));
        }
        facts
    }
}
