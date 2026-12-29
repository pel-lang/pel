use super::array::Wrapper;
use super::{answer, place, plain, Manner, Simulation, Writer, TRY};
use crate::arm::{word, Insn};
use std::fmt::Write;

pub(super) fn calmed(text: &str) -> String {
    let mut parts = text.split("\ntheorem ");
    let mut out = parts.next().map(rezoned).unwrap_or_default();
    for part in parts {
        out.push_str("\ntheorem ");
        match ["sift", "prime", "lemma"]
            .iter()
            .any(|n| part.starts_with(n))
        {
            true => out.push_str(part),
            false => out.push_str(&rezoned(part)),
        }
    }
    out
}

fn rezoned(text: &str) -> String {
    let text = text
        .replace("!f R W", "!Z f R W")
        .replace("\"f\" \"R\" \"W\"", "\"Z\" \"f\" \"R\" \"W\"")
        .replace("returns f R W", "calms Z f R W");
    let mut out = String::with_capacity(text.len() + text.len() / 16);
    let mut rest = text.as_str();
    while let Some(at) = rest.find(['n', 'h']) {
        let (before, here) = rest.split_at(at);
        out.push_str(before);
        let named = ["need", "hold"].iter().find_map(|stem| {
            let digits = here.strip_prefix(stem)?;
            let end = digits.find(|c: char| !c.is_ascii_digit())?;
            let fresh = !out.ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
            (fresh && end > 0 && digits[end..].starts_with(' ')).then_some(stem.len() + end)
        });
        let Some(end) = named else {
            let end = here.chars().next().map_or(0, char::len_utf8);
            out.push_str(&here[..end]);
            rest = &here[end..];
            continue;
        };
        let (name, after) = here.split_at(end);
        let defined = out.ends_with("define ");
        let stated = out.ends_with("have ") || out.ends_with("apply ");
        out.push_str(name);
        if defined {
            out.push_str(" (Z:num -> bool)");
        } else if !stated && !after.starts_with(" \"") && !after.starts_with("  ") {
            out.push_str(" Z");
        }
        rest = after;
    }
    out.push_str(rest);
    out
}

impl Writer<'_> {
    pub(super) fn quiet(&self) -> bool {
        self.manner == Manner::Calm
    }

    pub(super) fn zone(&self) -> (&'static str, &'static str) {
        match self.quiet() {
            true => ("Z ", " \"Z\""),
            false => ("", ""),
        }
    }

    fn sinks(&self) -> Vec<(String, u64, String)> {
        let (base, frame) = (self.base(), self.frame());
        let code = &self.code.segments[&self.flow.order[0]].code;
        let lowers = code.iter().map_while(|op| match op {
            Insn::Lower(n) => Some(u64::from(*n)),
            _ => None,
        });
        let mut left = frame;
        let steps = lowers.map(|n| {
            let above = |left: u64| match left {
                0 => base.clone(),
                left if left == frame => "(r 31)".into(),
                left => format!("({base} + {left})"),
            };
            let from = above(left);
            left -= n;
            (from, n, above(left))
        });
        steps.collect()
    }

    pub(super) fn sunk(&self) -> bool {
        self.quiet() && self.code.frame > 0
    }

    pub(super) fn guarded_room(&self) -> &'static str {
        match self.quiet() {
            true => "H H H",
            false => "H R W",
        }
    }

    pub(super) fn grown(&self, side: char) -> String {
        format!("(with_frame {side} {} (r 31))", self.base())
    }

    pub(super) fn inner_hold(&mut self, tag: usize) {
        if !self.sunk() || self.arrays {
            return;
        }
        let (base, frame, tables) = (self.base(), self.frame(), self.addresses());
        writeln!(
            self.out,
            "define hold{tag} (H:num -> bool) (G:num -> num){} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = need{tag} H G{tables} R W r h /\\ usable H R W {base} {frame} /\\ usable Z Z Z {base} {frame};",
            self.spots()
        )
        .unwrap();
    }

    pub(super) fn level(&mut self, tag: usize, ends: &str) {
        if !self.quiet() {
            return;
        }
        writeln!(
            self.out,
            r#"
theorem level{tag}: !H G r h t. done{tag} H G r h t ==> stack_top t = r 31
proof
  intro; unfold_at h1 [done{tag}_def]
  have down "?u x1 x2 x3 x4. t = Mach u x1 x2 (r 30) (veil H g m) x3 x4 /\ {ends}" {{ apply landed "t" "\u. {ends}" "(veil H g m)" "r 30"; assumption }}
  cases down
  have shape "t = Mach u x1 x2 (r 30) (veil H g m) x3 x4" {{ assumption }}
  have all "!j. 16 <= j ==> ~scratch j ==> u j = r j" {{ assumption }}
  rewrite [shape, stack_top_def]; apply all {{ arith }} {{ simp [scratch_def] }}
qed
theorem regain{tag}: !H i G r h t. done{tag} H i r h t ==> (!x. r 31 <= x ==> i x = G x) ==> done{tag} H G r h t
proof
  intro; unfold_at h1 [done{tag}_def]; unfold [done{tag}_def]
  {}exists "m"; exists "g"
  split {{ assumption }} {{ split {{ apply still_back "H" "r 31" "g" "i" >> assumption }} {{ assumption }} }}
qed"#,
            self.flow
                .replies()
                .into_iter()
                .map(|k| format!("exists \"{}\"; ", answer(k)))
                .collect::<String>(),
        )
        .unwrap();
    }

    pub(super) fn hushed(&mut self, k: usize) {
        let segment = &self.code.segments[&k];
        let (offset, code) = (segment.offset, segment.code.clone());
        for (i, op) in code.iter().enumerate() {
            let at = place(offset + 4 * i);
            let term = match op {
                Insn::Lower(_) | Insn::Raise(_) => continue,
                Insn::Call(_) => "Ext (Bl dist)".to_string(),
                Insn::Table(d, ..) => format!("Adr {d} to{}", offset + 4 * i),
                op => op.term(),
            };
            self.settled(i, &at, &term);
        }
    }

    pub(super) fn settled(&mut self, i: usize, at: &str, term: &str) {
        self.line(format!("have still{i} \"hushed f {at} = {term}\" {{ apply hushed_is {{ assumption }} {{ simp [keeps_sp_def, vkeeps_sp_def, akeeps_sp_def, wkeeps_sp_def] }} }}"));
    }

    pub(super) fn plunge(&mut self, tag: usize) -> Result<(), String> {
        let first = self.flow.order[0];
        let (base, frame, size) = (self.base(), self.frame(), self.code.own);
        let (tables, spots) = (self.addresses(), self.spots());
        let given = self.given().replace(" \"H\" \"G\"", "");
        let whole = self.whole();
        let need = format!("need{tag} H G{tables} R W r h ==>");
        let past = self.past();
        let held = past
            .as_ref()
            .map_or(String::new(), |p| format!("\n  {p} ==>"));
        let open = format!("have allowed \"need{tag} H G{tables} R W r h\" {{ assumption }}\n  unfold_at allowed [need{tag}_def]");
        let more = " { assumption }".repeat(3 + usize::from(past.is_some()));
        let go = |cover: &str, state: &str, memory: &str| {
            format!("apply go{first} \"f\" \"R\" \"W\" \"{cover}\" \"G\"{given} \"{state}\" \"{memory}\" \"p\"{more}")
        };
        let body = if self.arrays {
            let Wrapper {
                before,
                after,
                arrive,
                known,
            } = self.wrap(tag)?;
            let given = format!(" {TRY}").repeat(known);
            let run = go("K", "q", "e");
            let run = match &past {
                Some(past) => format!("{} {{ intro; have past \"{past}\" {{ assumption }}; apply past >> {{ assumption | arith }} }}", run.trim_end_matches(" { assumption }").to_string() + " { assumption } { assumption } { assumption }"),
                None => run,
            };
            format!("{open}\n{before}  {{ {run}{given} {arrive} }}\n{after}")
        } else {
            let known = self.known(first).texts(self.flow, &plain).len();
            let count = self.code.segments[&first].entry.len() + self.kept().len();
            let given = format!(" {TRY}").repeat(known);
            let arrive = " { simp [UPDATE_def] }".repeat(count);
            let run = go("H", "r", "h");
            let initial = self.start_execution();
            format!("have ready \"hold{tag} H G{tables} R W r h\" {{ unfold [hold{tag}_def]; conjs >> assumption }}\n  {open}\n  {run}{given} {{ apply arrive{first}{initial}{arrive} {{ intro; have away \"~(j = 31)\" {{ assumption }}; simp [UPDATE_def, away] }} {{ simp [UPDATE_def] }} {{ apply still_same; assumption }} }}\n")
        };
        let steps = self.sinks();
        let start = place(4 * steps.len());
        writeln!(
            self.out,
            r#"
theorem body{tag}: !f R W (H:num -> bool) (G:num -> num){spots} (r:num -> num) z c p (h:num -> num) nf vf.
  {whole} ==> p + {size} < WORD ==> {need} usable H R W {base} {frame} ==> usable Z Z Z {base} {frame} ==>{held}
  returns f R W (Mach (UPDATE r 31 {base}) z c {start} (veil H G h) nf vf) (done{tag} H G r h)
proof
  intro
  {body}qed"#
        )
        .unwrap();
        let mut text = format!("  {open}\n");
        for line in self.raw_grounds() {
            writeln!(text, "  {line}").unwrap();
        }
        let (r, w) = (self.grown('R'), self.grown('W'));
        let again = match (&past, self.measured("i")) {
            (Some(past), Some(next)) => {
                let past = past.replace("returns f R W", &format!("calms Z f {r} {w}"));
                let past = past.replace(" R W ", &format!(" {r} {w} "));
                format!("  have past \"{past}\" {{ intro_as \"I\" \"i\" \"z1\" \"c1\" \"g1\" \"m1\" \"nf1\" \"vf1\"; take \"less\"; take \"given\"; note next smaller \"{next}\"; apply next >> {{ arith | assumption | simp }} }}\n")
            }
            _ => String::new(),
        };
        let named = self
            .tables()
            .into_iter()
            .map(|k| format!(" \"table{k}\""))
            .collect::<String>();
        let mine = self.picked(first);
        let (mut downs, mut zones, mut dive) = (String::new(), String::new(), String::new());
        let last = steps.len() - 1;
        for (k, (from, n, to)) in steps.iter().enumerate() {
            let tag = match last {
                0 => String::new(),
                _ => k.to_string(),
            };
            let (at, next) = (place(4 * k), place(4 * k + 4));
            let given = " { assumption }";
            if last == 0 {
                writeln!(downs, "  have down \"WSUB {from} {n} = {to}\" {{ apply checked_sub >> {{ assumption | arith }} }}").unwrap();
            } else {
                writeln!(downs, "  have down{k} \"WSUB {from} {n} = {to}\" {{ have flat \"WSUB {from} {n} = DIFF {from} {n}\" {{ apply checked_sub >> arith }}; have part \"{from} = {n} + DIFF {from} {n}\" {{ apply diff_spec; arith }}; arith }}").unwrap();
                writeln!(downs, "  have back{k} \"{to} + {n} = {from}\" {{ arith }}").unwrap();
                writeln!(zones, "  have zone{k} \"!x. {to} <= x ==> x < {from} ==> Z x /\\ H x\" {{ intro; apply seen >> arith }}").unwrap();
            }
            writeln!(
                downs,
                "  have pc{tag} \"WADD {at} 4 = {next}\" {{ apply wadd_small >> arith }}"
            )
            .unwrap();
            let name = match k == last {
                true => "i".into(),
                false => format!("i{k}"),
            };
            let rule = match k {
                0 => format!("apply calms_sink \"{n}\" \"{to}\" \"{next}\"{}", given.repeat(6)),
                _ => format!("apply calms_sink_on \"{from}\" \"(r 31)\" \"G\" \"{n}\" \"{to}\" \"{next}\"{}{{ arith }}{}", given.repeat(3) + " ", given.repeat(4)),
            };
            write!(
                dive,
                "{rule}\n  {{ intro_as \"{name}\"; take \"over{tag}\"; take \"mild{tag}\"; "
            )
            .unwrap();
        }
        let rise = ["}\n  { arith }"].repeat(steps.len()).join(" ");
        write!(
            text,
            r#"  {mine}
  unfold_at mine [part{first}_def]
{downs}  have house "houses Z H" {{ assumption }}
  unfold_at house [houses_def]
  have own "usable H H H {base} {frame}" {{ assumption }}
  have spread "usable H {r} {w} {base} {frame}" {{ apply usable_with >> assumption }}
  have inside "!x. {base} <= x ==> x < r 31 ==> H x /\ H x /\ H x" {{ unfold_at own [usable_def]; intro; have all "!x. {base} <= x ==> x < {base} + {frame} ==> H x /\ H x /\ H x" {{ assumption }}; apply all >> arith }}
  have seen "!x. {base} <= x ==> x < r 31 ==> Z x /\ H x" {{ intro; have in "H x /\ H x /\ H x" {{ apply inside >> assumption }}; cases in; have all "!x. H x ==> Z x" {{ assumption }}; split {{ apply all; assumption }} {{ assumption }} }}
  have zone "usable Z Z Z {base} {frame}" {{ unfold [usable_def]; intro; have both "Z x /\ H x" {{ apply seen >> arith }}; cases both; conjs >> assumption }}
{zones}{again}  {dive}apply calms_weaken "done{tag} H i r h"
  {{ apply body{tag} "Z" "f" "{r}" "{w}" "H" "i"{named} >> {{ assumption | {{ unfold [need{tag}_def]; conjs >> {{ assumption | {{ apply permits_with; assumption }} | {TRY} }} }} }} }}
  {{ intro; apply regain{tag} "H" "i" >> assumption }} {rise}
"#
        )
        .unwrap();
        let end = format!("(Mach r z c p (veil H G h) nf vf) (done{tag} H G r h)");
        let vars = "(H:num -> bool) (G:num -> num)";
        match self.measured("r") {
            None => writeln!(self.out, "\ntheorem run{tag}: !f R W {vars}{spots} (r:num -> num) z c p (h:num -> num) nf vf.\n  {whole} ==> p + {size} < WORD ==> {need}\n  returns f R W {end}\nproof\n  intro\n{text}qed"),
            Some(own) => writeln!(
                self.out,
                r#"
theorem deep{tag}: !Z f{spots} p. {whole} ==> p + {size} < WORD ==>
  (!n R W (H:num -> bool) (r:num -> num) z c (G:num -> num) (h:num -> num) nf vf. {own} = n ==> {need} calms Z f R W {end})
proof
  {}intro1; intro1; intro1; take "whole_f"; take "room_p"
  apply wf_induct; intro_as "n"; take "smaller"; intro
{text}qed

theorem run{tag}: !f R W {vars}{spots} (r:num -> num) z c p (h:num -> num) nf vf.
  {whole} ==> p + {size} < WORD ==> {need}
  returns f R W {end}
proof
  intro; note all deep{tag} "Z" "f"{given} "p"; apply all "{own}" "R" "W" >> {{ assumption | simp }}
qed"#,
                "intro1; ".repeat(self.tables().len()),
            ),
        }
        .unwrap();
        Ok(())
    }

    pub(super) fn begins(&self, k: usize) -> usize {
        match self.sunk() && k == self.flow.order[0] {
            true => self.sinks().len(),
            false => 0,
        }
    }

    pub(super) fn rise(&mut self, m: &mut Simulation, i: usize, at: usize, n: u16) {
        let (base, frame, next) = (self.base(), self.frame(), place(at + 4));
        let rules = m.rules();
        let from = m.regs[31].clone();
        let to = match self
            .sinks()
            .into_iter()
            .find(|s| s.2 == from && s.1 == u64::from(n))
        {
            Some(step) => step.0,
            None => "(r 31)".into(),
        };
        let tag = match u64::from(n) == frame {
            true => String::new(),
            false => i.to_string(),
        };
        let end = to.trim_start_matches("(r 31)");
        let end = if end.is_empty() { "r 31" } else { end };
        self.line(format!("have rest{i} \"WADD {from} {n} = {to}\" {{ have flat \"WADD {from} {n} = {from} + {n}\" {{ apply wadd_small >> arith }}; arith }}"));
        self.line(format!(
            "have pc{at} \"WADD {} 4 = {next}\" {{ apply wadd_small >> arith }}",
            place(at)
        ));
        self.line(format!("have zone{tag} \"!x. {from} <= x ==> x < {end} ==> Z x\" {{ intro; have own \"usable Z Z Z {base} {frame}\" {{ assumption }}; unfold_at own [usable_def]; have all \"!x. {base} <= x ==> x < {base} + {frame} ==> Z x /\\ Z x /\\ Z x\" {{ assumption }}; have in \"Z x /\\ Z x /\\ Z x\" {{ apply all >> arith }}; cases in; assumption }}"));
        self.line("apply leave");
        let reads = format!("{{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }}");
        self.line(format!("apply calms_climb \"{n}\" \"{to}\" \"{next}\" {{ assumption }} {reads} {reads} {{ assumption }} {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}]; intro; apply zone{tag} >> assumption }} {{ arith }}"));
        self.line("apply calms_lift");
        m.regs[31] = to;
    }

    pub(super) fn settle_calm(&mut self, bound: u64, tag: usize) {
        let (lead, tables, opened) = (self.lead(), self.addresses(), self.unlocked());
        let given = self.accepted();
        let base = place(self.code.base);
        let n = self.code.size;
        let low = format!("(DIFF (r 31) {bound})");
        let area = format!("(byte_in {low} {bound})");
        let (r, w) = (
            format!("(off_stack R {low} (r 31))"),
            format!("(off_stack W {low} (r 31))"),
        );
        let lead = lead.replacen("Z ", &format!("{area} "), 1);
        let count = self.flow.answers;
        let names = (0..count).map(answer).collect::<Vec<_>>();
        let mut clears = String::new();
        for b in self.outer.signature.placed() {
            let (a, len) = (b.region.0, self.outer.signature.room(b.region));
            let ra = word(a);
            writeln!(clears, "  have clear{a} \"clear {area} ({ra}) ({len})\" {{ apply below_clear; assumption }}").unwrap();
        }
        let ends = self.ends().join(" /\\ ");
        let shown = names.join(" ");
        let out = names
            .iter()
            .map(|v| format!("exists \"{v}\"; "))
            .collect::<String>();
        let after = format!("(veil {area} g m)");
        let (second, open) = match count {
            1 => (String::new(), "expected_def, promises_def"),
            _ => (
                "  split { rewrite [second_def]; conjs >> assumption }\n".into(),
                "expected_def",
            ),
        };
        let paged = super::local::paged(self.outer);
        let installation = self.data.installation();
        let text = format!(
            r#"
theorem implements: !f R  W (r:num -> num) z c p (h:num -> num) nf vf.
  {installation} f p ==> p + {n} < WORD{paged} ==> {given} R W r h ==>
  calms {area} f {r} {w} (Mach r z c {base} h nf vf) (expected r h)
proof
  intro
  have allowed "{given} R W r h" {{ assumption }}
  unfold_at allowed [{opened}]
{clears}  have full "roomy {area} R W (r 31) {bound}"
  {{ unfold [roomy_def]; split {{ assumption }} {{ split {{ assumption }} {{ split {{ assumption }} {{ apply below_usable >> assumption }} }} }} }}
  have whole "roomy {area} {area} {area} (r 31) {bound}" {{ apply roomy_own "{area}" "R" "W"; assumption }}
  have less "roomy {area} {area} {area} (r 31) {}" {{ apply roomy_less "{area}" "{area}" "{area}" "r 31" "{bound}" {{ assumption }} {{ arith }} }}
  have mild "tame {area} h" {{ apply below_tame; assumption }}
  have home "houses {area} {area}" {{ apply houses_self }}
  have ready "need{tag}  {area} {area} h{tables} {r} {w} r h" {{ unfold [need{tag}_def]; conjs >> {{ assumption | {{ apply permits_off >> {{ assumption | arith }} }} | {TRY} }} }}
  have parts "meets{tag} {lead}f {base}" {{ apply placed{tag} >> assumption }}
  unfold_last [meets{tag}_def]
  have ran "calms {area} f {r} {w} (Mach r z c {base} (veil {area} h h) nf vf) (done{tag} {area} h r h)" {{ apply parts >> assumption }}
  have plain "veil {area} h h = h" {{ apply veil_self }}
  unfold_at ran [plain]
  apply calms_weaken "done{tag} {area} h r h" {{ assumption }}
  intro
  have over "done{tag} {area} h r h t" {{ assumption }}
  unfold_at over [done{tag}_def]
  have down "?u x1 x2 x3 x4. t = Mach u x1 x2 (r 30) {after} x3 x4 /\ {ends}" {{ apply landed "t" "\u. {ends}" "{after}" "r 30"; assumption }}
  cases down
  have shape "t = Mach u x1 x2 (r 30) {after} x3 x4" {{ assumption }}
  have gave "give{tag} r h {shown} m" {{ assumption }}
  unfold_at gave [give{tag}_def]
  rewrite [shape]
  unfold [{open}]; {out}exists "{after}"
  split {{ rewrite [observed_def]; conjs >> {{ assumption | arith | simp }} }}
{second}  unfold [agreed_def]; exists "m"
  split {{ intro; apply veil_out; assumption }}
  conjs >> {{ assumption | arith | simp | {{ apply live_frame; assumption }} | {TRY} }}
qed"#,
            self.depth(),
        );
        let text = self.data.filled(&text);
        writeln!(self.out, "{text}").unwrap();
        self.image_calm(bound);
    }

    fn image_calm(&mut self, bound: u64) {
        if !self.data.blocks.is_empty() {
            return;
        }
        let met = "apply implements >> { assumption | { apply install_image >> assumption } }";
        let text = exact(
            self.code.size,
            self.flow.answers,
            bound,
            "",
            met,
            false,
            self.data.length_proof(),
        );
        self.out.push_str(&text);
    }
}

pub(in crate::flow) fn exact(
    n: usize,
    answers: usize,
    bound: u64,
    steps: &str,
    met: &str,
    beside: bool,
    length: &str,
) -> String {
    let (asked, at, whole) = match beside {
        true => (
            "covered_at p 16 (admitted_here p)",
            "_at",
            "unfold_at given [admitted_here_def]; have given \"admitted R W r h\" { assumption }; ",
        ),
        false => ("covered 16 admitted", "", ""),
    };
    let (law, out) = match answers {
        1 => ("agreed", "exists \"v\"; "),
        _ => ("(\\r h answer after. T)", "exists \"v\"; "),
    };
    let (opened, closed, inputs) = match beside {
        true => ("unfold [request_def]; intro\n  ", "", "(admitted_here p)"),
        false => ("", "unfold [request_def]; ", "admitted"),
    };
    format!(
        r#"
theorem exact_image: request body
proof
  have len "extent body = {n}" {{ {length} }}
  {opened}have wanted "{asked} expected {law} {bound} body"
  {{ apply calm_covered{at}
  {{ unfold [calm_image{at}_def]; rewrite [len]; intro
{steps}    apply calms_weaken "expected r h"
    {{ {met} }}
    {{ intro; split {{ assumption }} {{ have done "expected r h t" {{ assumption }}; unfold_at done [expected_def, promises_def]; unfold [promises_def]; {out}exists "m"; split {{ assumption }} {{ assumption | simp }} }} }} }}
  {{ unfold [stacked_well_def]; intro; have given "{inputs} R W r h" {{ assumption }}; {whole}unfold_at given [admitted_def]; conjs >> assumption }}
  {{ arith }} }}
  {closed}assumption
qed
"#
    )
}
