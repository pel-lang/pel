use super::{FnDef, Res, Signature, Type};
use crate::syntax::descriptor::{header, storage};
use std::fmt::Write;
use crate::project::reading::Window;

#[derive(Clone, Copy)]
struct Span {
    reg: usize,
    from: usize,
    words: usize,
}

struct Step {
    ins: String,
    to: usize,
    value: String,
    load: Option<(usize, usize)>,
}

impl Step {
    fn imm(to: usize, n: usize) -> Self {
        Self { ins: format!("Movz {to} {n}"), to, value: n.to_string(), load: None }
    }

    fn copy(to: usize, from: usize) -> Self {
        Self { ins: format!("Mov {to} {from}"), to, value: format!("(r {from})"), load: None }
    }

    fn word(to: usize, base: Span, offset: usize) -> Self {
        Self {
            ins: format!("Ldrq {to} {} {to}", base.reg),
            to,
            value: format!("(load 8 h (r {} + 8 * {offset}))", base.from),
            load: Some((base.from, offset)),
        }
    }
}

pub(crate) fn used(f: &FnDef) -> bool {
    f.params.iter().any(|(x, _)| header(x).is_some())
}

struct Entry {
    spans: Vec<Span>,
    steps: Vec<Step>,
}

impl Entry {
    fn read(f: &FnDef) -> Res<Self> {
        let mut spans = vec![];
        let mut moves = vec![];
        let mut expand = vec![];
        let mut dest = 0;
        let mut src = 0;
        let mut current: Option<(usize, Span)> = None;
        for (name, ty) in &f.params {
            if let Some((offset, pos, _)) = storage(name) {
                let Some((owner, span)) = current else {
                    return Err(format!("no header for {name}"));
                };
                if pos != owner || offset + 2 >= span.words || !matches!(ty, Type::Slice(true, x, _) if x == "u8" || x == "u64") {
                    return Err(format!("inconsistent owner slot for {name}"));
                }
                for (to, at) in [(dest, offset), (dest + 1, offset + 2)] {
                    expand.push(Step::imm(to, at));
                    expand.push(Step::word(to, span, at));
                }
                dest += 2;
            } else if let Some((words, pos, _)) = header(name) {
                if !matches!(ty, Type::Slice(true, x, _) if x == "u64") || !(3..=65535).contains(&words) {
                    return Err(format!("invalid owner header {name}"));
                }
                let span = Span { reg: dest, from: src, words };
                current = Some((pos, span));
                spans.push(span);
                if dest != src {
                    moves.push(Step::copy(dest, src));
                }
                expand.push(Step::imm(dest + 1, words));
                src += 1;
                dest += 2;
            } else {
                current = None;
                let width = if matches!(ty, Type::Slice(..)) { 2 } else { 1 };
                for i in 0..width {
                    if dest != src {
                        moves.push(Step::copy(dest + i, src + i));
                    }
                }
                src += width;
                dest += width;
            }
        }
        if dest > 8 {
            return Err("the expanded record parameters need more than eight registers".into());
        }
        moves.reverse();
        moves.extend(expand);
        Ok(Self { spans, steps: moves })
    }

    fn prefix(&self) -> String {
        let code = self.steps.iter().rev().fold("Nil".to_string(), |rest, s| format!("(Cons ({}) {rest})", s.ins));
        let regs = self.steps.iter().fold("r".to_string(), |r, s| format!("(UPDATE {r} {} {})", s.to, s.value));
        let size = self.steps.len() * 4;
        let mut decode = String::new();
        let mut fine = String::from("    assumption\n");
        let mut conditions = String::new();
        let mut facts = String::new();
        let mut body = String::new();
        for s in &self.spans {
            let (b, n) = (s.from, s.words);
            let access = format!(r"!q. r {b} <= q /\ q < r {b} + 8 * {n} ==> R q");
            writeln!(conditions, r"  r {b} + 8 * {n} < WORD /\ ({access}) /\").unwrap();
            writeln!(facts, "  have reads{b} \"{access}\" {{ assumption }}").unwrap();
        }
        for (k, step) in self.steps.iter().enumerate() {
            let ins = &step.ins;
            let op = ins.split_whitespace().next().unwrap().to_lowercase();
            writeln!(decode, "  apply load_word {{ apply dec_by {{ simp [word_def, encode_def] }} {{ apply trip_{op} >> simp }} }}").unwrap();
            let rule = match op.as_str() {
                "ldrq" => "apply loadq_word \"r\"; assumption",
                "mov" => "apply regs",
                _ => "arith [WORD_def]",
            };
            fine = format!("  apply fine_update\n  {{\n{fine}  }} {{ {rule} }}\n");
            let pc = if k == 0 { "p".into() } else { format!("(p + {})", k * 4) };
            let next = 4 * (k + 1);
            writeln!(facts, "  have ins{k} \"fetch h {pc} = {ins}\" {{ assumption }}").unwrap();
            writeln!(facts, "  have next{k} \"WADD {pc} 4 = p + {next}\" {{ apply wadd_small {{ arith }} {{ arith }} }}").unwrap();
            writeln!(body, "  apply runs_rule2; rewrite [dstep_def, ins{k}, go_def, next{k}]").unwrap();
            if let Some((b, i)) = step.load {
                let addr = if i == 0 { format!("r {b}") } else { format!("r {b} + {}", 8 * i) };
                writeln!(facts, r#"  have guard{k} "{addr} + 8 < WORD /\ (!j. j < 8 ==> R ({addr} + j))"
    {{ split {{ arith }} {{ intro; apply reads{b} >> arith }} }}"#).unwrap();
                writeln!(body, "  simp [UPDATE_def, guard{k}]").unwrap();
            }
        }
        format!(r#"
define buffer_regs (r:num -> num) (h:num -> num) = {regs};

evaluate buffer_stub buffer_compiled = assemble {code}
  [assemble_def, encode_def, split_word_def];

theorem buffer_installed: !mem p. aligned p /\ loaded buffer_stub mem p ==>
  installed {code} (fetch mem) p
proof
  rewrite [buffer_stub_def]
{decode}  intro; apply load_nil >> assumption
qed

theorem buffer_bytes: blen buffer_stub = {size}
proof simp [buffer_stub_def, blen_def] qed

theorem buffer_keeps: !r h. abi (buffer_regs r h) r
proof
  intro; unfold [buffer_regs_def]
  repeat {{ apply abi_low {{ arith }} }}
  apply abi_same
qed

theorem buffer_fine: !r h. fine r h ==> fine (buffer_regs r h) h
proof
  intro
  have regs "!i. r i < WORD" {{ unfold_at h1 [fine_def]; assumption }}
  unfold [buffer_regs_def]
{fine}qed

theorem buffer_step: !R W h p r z w nf vf t.
  loaded buffer_stub h p /\ aligned p /\ p + {size} < WORD /\
{conditions}  runs R W (Mach (buffer_regs r h) z w (p + {size}) h nf vf) t ==>
  runs R W (Mach r z w p h nf vf) t
proof
  intro
  have run "runs R W (Mach (buffer_regs r h) z w (p + {size}) h nf vf) t" {{ assumption }}
  have installed0 "installed {code} (fetch h) p" {{ apply buffer_installed >> assumption }}
  unfold_at installed0 [installed_def, add_assoc]
{facts}{body}  simp_at run [buffer_regs_def, UPDATE_def]; assumption
qed
"#)
    }

    fn link(&self, need: usize, pre: &str, written: &str, preserved: &str, values: &str, window: Option<&Window>) -> String {
        let size = 4 * self.steps.len();
        let r = "(buffer_regs r h)";
        let mut setup = String::new();
        let mut pre = pre.to_owned();
        let (proof, intro, discharge) = if let Some(window) = window {
            pre = format!("(!a. {} {r} h a ==> R a) /\\\n  {}", window.external, pre.replace("==> R ", "==> cup R W "));
            ("read_code", "intro; simp_at h7 []", "{ assumption | { simp []; assumption } }")
        } else {
            ("machine_code", "intro", "assumption")
        };
        writeln!(setup, "  have al0 \"aligned (p + 4)\" {{ apply aligned_next; assumption }}").unwrap();
        for k in 1..self.steps.len() {
            let (at, next) = (k * 4, (k + 1) * 4);
            writeln!(setup, r#"  have al{k} "aligned (p + {next})" {{ have e "p + {next} = p + {at} + 4" {{ arith }}; rewrite [e]; apply aligned_next; assumption }}"#).unwrap();
        }
        for span in &self.spans {
            let (b, index, length, n) = (span.from, span.reg, span.reg + 1, span.words);
            if window.is_some() {
                pre = format!("{pre} /\\\n  (!q. r {b} <= q /\\ q < r {b} + 8 * {n} ==> R q)");
                writeln!(setup, r#"  have upper{b} "{r} {index} + 8 * {r} {length} < WORD" {{ assumption }}
  simp_at upper{b} [buffer_regs_def, UPDATE_def]
  have bound{b} "r {b} + 8 * {n} < WORD" {{ arith }}"#).unwrap();
                continue;
            }
            writeln!(setup, r#"  have upper{b} "{r} {index} + 8 * {r} {length} < WORD" {{ assumption }}
  have access{b} "!x. {r} {index} <= x /\ x < {r} {index} + 8 * {r} {length} ==> R x /\ W x /\ ~({r} 31 <= x + {need} /\ x < {r} 31)" {{ assumption }}
  simp_at upper{b} [buffer_regs_def, UPDATE_def]
  have bound{b} "r {b} + 8 * {n} < WORD" {{ arith }}
  have readable{b} "!q. r {b} <= q /\ q < r {b} + 8 * {n} ==> R q"
    {{ intro
      have inside "{r} {index} <= q /\ q < {r} {index} + 8 * {r} {length}" {{ simp [buffer_regs_def, UPDATE_def]; arith }}
      cases inside; use access{b} "q"; assumption }}"#).unwrap();
        }
        format!(r#"
theorem buffer_{proof}: !R W h p r z w nf vf.
  loaded buffer_machine h p /\ aligned p /\ p + buffer_size < WORD /\ untouched W p (p + buffer_size) /\
  fine r h /\ stack R W r {need} /\
  {pre} ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\
    {written} /\ abi k r /\ {preserved}
proof
  {intro}
  have image "loaded (join buffer_stub program_machine) h p" {{ rewrite [buffer_made]; assumption }}
  unfold_at image [loaded_join, buffer_bytes]
  have sizeb "buffer_size = {size} + program_size" {{ simp [buffer_size_def, program_size_def] }}
  have bound "p + {size} < WORD" {{ arith }}
  have bounded "p + {size} + program_size < WORD" {{ arith }}
  have text "untouched W (p + {size}) (p + {size} + program_size)"
    {{ unfold [untouched_def]; unfold_at h4 [untouched_def]; intro; apply h4 "q" >> {{ assumption | arith }} }}
{setup}  have stable "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> {r} y = r y"
    {{ have kept "abi {r} r" {{ apply buffer_keeps }}; unfold_at kept [abi_def]; assumption }}
  have sp "{r} 31 = r 31" {{ apply stable; arith }}
  have lr "{r} 30 = r 30" {{ apply stable; arith }}
  have stackb "stack R W {r} {need}" {{ apply stack_same "r" >> assumption }}
  have fineb "fine {r} h" {{ apply buffer_fine; assumption }}
  obtain "?k z1 w1 h1 nf1 vf1. runs R W (Mach {r} z w (p + {size}) h nf vf) (Mach k z1 w1 ({r} 30) h1 nf1 vf1) /\ {written} /\ abi k {r} /\ {preserved}"
    {{ apply program_{proof} >> {discharge} }}
  exists "k" "z1" "w1" "h1" "nf1" "vf1"
  split
  {{ have body "runs R W (Mach {r} z w (p + {size}) h nf vf) (Mach k z1 w1 ({r} 30) h1 nf1 vf1)" {{ assumption }}
    unfold_at body [lr]; apply buffer_step >> assumption }}
  {{ split {{ exists {values}; conjs >> assumption }}
    {{ split
      {{ have high "abi k {r}" {{ assumption }}; unfold_at high [abi_def]
         have stable2 "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = {r} y" {{ assumption }}
         unfold [abi_def]; intro
         have one "k y = {r} y" {{ apply stable2; assumption }}
         rewrite [one]; apply stable; assumption }}
      {{ assumption }} }} }}
qed
"#)
    }
}

fn map_regs(s: &str) -> String {
    let mut out = String::new();
    for x in s.split_inclusive(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        let word = x.trim_end_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        out.push_str(if word == "r" { "(buffer_regs r h)" } else { word });
        out.push_str(&x[word.len()..]);
    }
    out
}

pub(super) fn entry(f: &FnDef, g: &Signature, need: usize, pre: &[String], actual: &str, window: Option<&Window>) -> Res<String> {
    let steps = Entry::read(f)?;
    let outputs = super::outputs::Outputs::new(g, need);
    let written = outputs.goal(f, actual, "(k 0)")?;
    let requires = map_regs(&pre.join(" /\\\n  "));
    let mut out = steps.prefix();
    out += r#"
evaluate buffer_machine buffer_made = join buffer_stub program_machine
  [buffer_stub_def, program_machine_def];

evaluate buffer_size buffer_sized = blen buffer_machine [buffer_machine_def];
"#;
    for allowed in std::iter::once(None).chain(window.map(Some)) {
        out += &steps.link(need, &requires, &map_regs(&written), &map_regs(&outputs.frame), &outputs.values, allowed);
    }
    Ok(out)
}
