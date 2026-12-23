use super::{emit, sample, Flow, Part};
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
}

impl Data {
    pub fn new(function: &Function, flow: &Flow) -> Result<Self, String> {
        let mut out = Self::default();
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
        let lead = self.blocks.len();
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
            let distance = (block.offset - 4 * k) as u32;
            self.stub.push(Insn::Adr(input(block.slot), distance));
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

fn literal(bytes: &[u8]) -> String {
    let mut out = bytes
        .iter()
        .map(|b| format!("Byte {b} ("))
        .collect::<String>();
    out.push_str("End");
    out.push_str(&")".repeat(bytes.len()));
    out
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
            out.push((format!("gap{k}"), at, block.offset - at));
            out.push((format!("data{k}"), block.offset, block.bytes()));
            at = block.offset + block.bytes();
        }
        out.push(("gap".into(), at, self.code + self.bytes.len() - at));
        let own = out.into_iter().filter(|x| x.2 > 0);
        own.map(|(name, at, n)| (name, at, &self.bytes[at - self.code..at - self.code + n]))
            .collect()
    }

    pub fn header(&self) -> String {
        if self.blocks.is_empty() {
            return "compute body = assemble code_image [code_image_def, split_word_def];\n".into();
        }
        let pieces = self.pieces();
        let mut out =
            "compute code_bytes = assemble code_image [code_image_def, split_word_def];\n"
                .to_string();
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

    pub fn entry(&self, first: usize, known: usize, live: usize, n: usize) -> String {
        let mut now = "r".to_string();
        let mut then = "r".to_string();
        let mut steps = String::new();
        for (k, block) in self.blocks.iter().enumerate() {
            let [base, size] = block.assigned();
            now = format!("(UPDATE {now} {base})");
            then = format!("(UPDATE (UPDATE {then} {base}) {size})");
            let (here, next) = (place(4 * k), place(4 * k + 4));
            let distance = block.offset - 4 * k;
            writeln!(steps, "  have pc{k} \"WADD {here} 4 = {next}\" {{ apply wadd_small >> arith }}\n  have spot{k} \"WADD {here} {distance} = {}\" {{ apply wadd_small >> arith }}\n  apply enter \"Adr {} {distance}\" {{ assumption }}\n  rewrite [go_def, pc{k}, spot{k}]", place(block.offset), block.slot).unwrap();
        }
        let ends = " { simp [UPDATE_def] }".repeat(live);
        let close = "{ assumption | arith | simp | { simp [UPDATE_def] } }";
        format!(
            r#"
theorem same_view: !r h t p. promises 16 agreed {then} h t ==> promises 16 agreed r h t
proof
  intro; unfold_at h1 [promises_def]; unfold [promises_def]; exists "v"; exists "m"; split
  {{ apply same_observation "t" "{then}" "v" "m" "r" "16" "16" >> {{ assumption | arith | {{ intro; simp [UPDATE_def] >> {{ ifs >> {{ arith | simp }} }} }} }} }}
  {{ have seen "agreed {then} h v m" {{ assumption }}; have same "agreed {then} h v m = agreed r h v m" {{ simp [agreed_def, UPDATE_def] }}; unfold_at seen [same]; assumption }}
qed

theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {n} < WORD ==> granted R W {then} h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro
  have all "whole f p" {{ apply separate_parts; assumption }}
  have lead "stub f p" {{ unfold_at all [whole_def]; have near "batch0 f p" {{ assumption }}; unfold_at near [batch0_def]; assumption }}
  unfold_at lead [stub_def]
{steps}  apply returns_weaken "f" "R" "W" "Mach {now} z c {start} h nf vf" "expected {then} h"
  {{ intro; have got "expected {then} h t" {{ assumption }}; unfold_at got [expected_def]; unfold [expected_def]; apply same_view "r" "h" "t" "p"; assumption }}
  have allowed "granted R W {then} h" {{ assumption }}
  unfold_at allowed [granted_def]
  apply go{first} "f" "R" "W" "{then}" "h" "p" {{ assumption }} {{ assumption }} {{ assumption }}{known} {{ apply arrive{first}{ends} {{ intro; simp [UPDATE_def] >> {{ ifs >> {{ arith | simp }} }} }} }}
qed
"#,
            known = format!(" {close}").repeat(known),
            start = place(4 * self.blocks.len()),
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
    pub fn finish(&self, law: &crate::model::Declaration, n: usize) -> String {
        let mut steps = String::new();
        let mut then = "r".to_string();
        for (k, block) in self.blocks.iter().enumerate() {
            let [base, size] = block.assigned();
            then = format!("(UPDATE (UPDATE {then} {base}) {size})");
            let (at, bytes, own) = (place(block.offset), block.bytes(), block.formula());
            writeln!(steps, "  have size{k} \"extent data{k} = {bytes}\" {{ simp [data{k}_def, extent_def] }}\n  have here{k} \"loaded data{k} h {at}\" {{ assumption }}\n  note every{k} every_byte \"data{k}\" \"{own}\" \"0\" \"h\" \"{at}\"\n  have value{k} \"!i. i < {bytes} ==> h ({at} + i) = {own} (0 + i) /\\ h ({at} + i) < 256\" {{ intro; apply every{k} >> {{ apply fixed{k} | assumption | {{ rewrite [size{k}]; assumption }} }} }}\n  have span{k} \"ordinary {at} {bytes} h\" {{ have whole \"ordinary {at} (extent data{k}) h\" {{ apply table_ordinary \"data{k}\" \"{own}\" >> {{ apply fixed{k} | assumption | {{ rewrite [size{k}]; arith }} }} }}; unfold_at whole [size{k}]; assumption }}\n  have view{k} \"permits R {at} {bytes}\" {{ apply table_permits \"R\" \"p\" \"{n}\" >> {{ assumption | arith }} }}").unwrap();
            if block.size != Size::Byte {
                let (w, count, spec) = (block.size.bytes(), block.values.len(), &block.name);
                writeln!(steps, "  have word{k} \"!i. i < {count} ==> load {w} h ({at} + i * {w}) = spec_{spec} i\" {{ intro; note turn arith_mult_comm \"i\" \"{w}\"; rewrite [turn]; apply table_word \"spec_{spec}\" \"{w}\" \"{count}\" {{ arith }} {{ have total \"{w} * {count} = {bytes}\" {{ arith }}; rewrite [total]; assumption }} {{ assumption }} }}").unwrap();
            }
            for b in &law.signature.buffers {
                if b.access != crate::model::Access::Write {
                    continue;
                }
                let (r, room) = (b.region.0, law.signature.room(b.region));
                writeln!(steps, "  have apart{k}_{r} \"separate {at} {bytes} (r {r}) ({room}) /\\ separate (r {r}) ({room}) {at} {bytes}\" {{ apply table_apart \"W\" \"p\" \"p + {n}\" >> {{ assumption | arith }} }}").unwrap();
            }
        }
        format!(
            r#"
theorem exact_image: request body
proof
  have len "extent body = {n}" {{ simp [body_def, extent_def] }}
  unfold [request_def, conforms_data_def]; rewrite [len]; intro
  have placed "{}" {{ apply body_loaded; assumption }}
  cases placed
  have open "readable_image R p body" {{ assumption }}
  unfold_at open [readable_image_def, len]
  have given "admitted R W r h" {{ assumption }}
  unfold_at given [admitted_def]
{steps}  apply from_returns {{ assumption }}
  apply implements {{ apply install_image >> assumption }} {{ assumption }}
  unfold [granted_def, UPDATE_def]; simp; conjs >> {{ assumption | arith | simp | {{ intro; close }} }}
qed
"#,
            self.facts().join(" /\\ ")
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
