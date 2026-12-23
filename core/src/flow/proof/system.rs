use super::{cell, place, Part, Simulation, Writer};
use crate::arm::{Insn, HIGH, SLOT};
use crate::flow::data::{literal, Data};
use crate::flow::plain;
use crate::parse::{Kernel, System, Word};
use std::fmt::Write;

impl Kernel {
    fn ring(self) -> u8 {
        match self {
            Self::Linux => 0,
            Self::Macos => 16,
        }
    }

    fn answer(self) -> &'static str {
        match self {
            Self::Linux => "linux_answer",
            Self::Macos => "macos_answer",
        }
    }

    fn number(self) -> u16 {
        match self {
            Self::Linux => 8,
            Self::Macos => 16,
        }
    }
}

pub(super) fn kernel(parts: &[Part]) -> Result<Option<Kernel>, String> {
    let mut found = parts.iter().filter_map(|p| Some(p.system.as_ref()?.kernel));
    let first = found.next();
    match found.any(|k| Some(k) != first) {
        true => Err("a program uses one kernel".into()),
        false => Ok(first),
    }
}

fn calls(parts: &[Part]) -> impl Iterator<Item = (usize, &Part, &System)> {
    let all = parts.iter().enumerate();
    all.filter_map(|(k, p)| Some((k + 1, p, p.system.as_ref()?)))
}

fn asked(tag: usize, system: &System) -> String {
    let mut all = vec![format!("r {} = {}", system.kernel.number(), system.number)];
    for (j, word) in system.words.iter().enumerate() {
        all.push(match word {
            Word::Slot(k) => format!("r {j} = a {k}"),
            Word::Num(n) => format!("r {j} = {n}"),
        });
    }
    format!(
        "define asked{tag} (a:num -> num) (r:num -> num) = {};\n",
        all.join(" /\\ ")
    )
}

fn promised(part: &Part) -> Vec<String> {
    let flow = &part.flow;
    let mut out = flow
        .ensures
        .iter()
        .map(|c| flow.announce(c, &plain))
        .collect::<Vec<_>>();
    out.push(match part.law.signature.write_set() {
        Some(mask) => format!("live {mask} h after"),
        None => "(after = h)".into(),
    });
    out
}

pub(super) fn reference(parts: &[Part]) -> String {
    let mut out = String::new();
    let (mut legal, mut reply) = (Vec::new(), Vec::new());
    for (tag, part, system) in calls(parts) {
        out.push_str(&asked(tag, system));
        let (needs, gives) = (part.law.entry(), promised(part).join(" /\\ "));
        writeln!(out, "define needs{tag} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {needs};").unwrap();
        writeln!(out, "define gives{tag} (r:num -> num) (h:num -> num) (answer:num) (answer1:num) (after:num -> num) = {gives};").unwrap();
        legal.push(format!("(?a. asked{tag} a r /\\ needs{tag} R W a h)"));
        reply.push(format!(
            "(!a. asked{tag} a r ==> needs{tag} R W a h ==> gives{tag} a h v e m)"
        ));
    }
    writeln!(out, "define legal (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};\ndefine reply (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) (v:num) (e:num) (m:num -> num) = {};", legal.join(" \\/ "), reply.join(" /\\ ")).unwrap();
    out
}

pub(super) fn request(kernel: Kernel, kind: &str) -> String {
    format!(
        "conforms_io{kind} {} legal reply {} admitted expected image",
        kernel.ring(),
        kernel.answer()
    )
}

fn traps(list: &[Insn]) -> Vec<usize> {
    let all = list.iter().enumerate();
    let all = all.filter(|(_, op)| matches!(op, Insn::Trap(_)));
    all.map(|(i, _)| 4 * i).collect()
}

pub(super) fn header(list: &[Insn], kernel: Kernel, data: &Data) -> String {
    let code = data.name();
    let bytes = crate::arm::bytes(list);
    let mut out = format!(
        "define bell = Byte 1 (Byte {} (Byte 0 (Byte 212 End)));\n",
        kernel.ring()
    );
    let mut pieces = Vec::new();
    let mut from = 0;
    for at in traps(list).into_iter().chain([bytes.len()]) {
        let name = format!("run{}", pieces.len());
        writeln!(out, "define {name} = {};", literal(&bytes[from..at])).unwrap();
        pieces.push((name, from, at - from));
        if at < bytes.len() {
            pieces.push(("bell".into(), at, 4));
        }
        from = at + 4;
    }
    let whole = |k: usize| {
        let rest = pieces[k..].iter().rev();
        rest.fold("End".to_string(), |rest, x| {
            format!("(join {} {rest})", x.0)
        })
    };
    let names = pieces.iter().filter(|p| p.0 != "bell");
    let names = names.map(|p| format!("{}_def, ", p.0)).collect::<String>();
    let rules = format!("{names}bell_def, join_def");
    writeln!(out, "compute {code} = {} [{rules}];", whole(0)).unwrap();
    let mut facts = Vec::new();
    let mut proof = format!("  have ready \"loaded {} h p\" {{ have same \"{} = {code}\" {{ simp [{code}_def, {rules}] }}; rewrite [same]; assumption }}\n", whole(0), whole(0));
    for (i, (name, from, size)) in pieces.iter().enumerate() {
        let here = place(*from);
        let (rest, next) = (whole(i + 1), place(from + size));
        writeln!(proof, "  have size{i} \"extent {name} = {size}\" {{ simp [{name}_def, extent_def] }}\n  have cut{i} \"loaded {name} h {here} /\\ loaded {rest} h ({here} + extent {name})\" {{ apply grouped_load; assumption }}\n  have move{i} \"{here} + extent {name} = {next}\" {{ rewrite [size{i}]; arith }}\n  unfold_at cut{i} [move{i}]").unwrap();
        if name == "bell" {
            let fact = format!("rings {} h {here}", kernel.ring());
            writeln!(proof, "  have ring{i} \"{fact}\" {{ have here \"loaded bell h {here}\" {{ assumption }}; unfold_at here [bell_def]; apply ring_bytes; assumption }}").unwrap();
            facts.push(fact);
        }
    }
    writeln!(out, "\ntheorem body_rings: !h p. loaded {code} h p ==> {}\nproof\n  intro\n{proof}  conjs >> assumption\nqed\n", facts.join(" /\\ ")).unwrap();
    out + &data.tail()
}

pub(super) fn bells(list: &[Insn], n: usize, kernel: Kernel, code: &str) -> String {
    let ring = kernel.ring();
    let spots = traps(list).into_iter().map(place).collect::<Vec<_>>();
    let join =
        |f: &dyn Fn(&String) -> String| spots.iter().map(f).collect::<Vec<_>>().join(" /\\ ");
    let all = join(&|at| format!("K {at}"));
    let facts = join(&|at| format!("rings {ring} h {at}"));
    let split = if spots.len() > 1 {
        "  cases rung\n"
    } else {
        ""
    };
    format!(
        "define bells (K:num -> bool) p = {all};\n
theorem install_bells: !h p. loaded {code} h p ==> bells (places {ring} h p (p + {n})) p
proof
  intro; have rung \"{facts}\" {{ apply body_rings; assumption }}
{split}  unfold [bells_def, places_def]; conjs >> {{ assumption | arith }}
qed\n"
    )
}

fn picked(tag: usize, position: usize) -> String {
    let fact = match position {
        0 => "h1".to_string(),
        k => format!("h{}", k + 3),
    };
    format!("
theorem picked{tag}: !R W r h v e m a. reply R W r h v e m ==> asked{tag} a r ==> needs{tag} R W a h ==> gives{tag} a h v e m
proof
  intro; unfold_at h1 [reply_def]; apply {fact} >> assumption
qed
")
}

impl Writer<'_> {
    pub(super) fn stub(&mut self, tag: usize, system: &System, total: usize) -> Result<(), String> {
        let segment = self.code.segments[&0].clone();
        let trap = segment
            .code
            .iter()
            .position(|op| matches!(op, Insn::Trap(_)));
        let trap = trap.ok_or("a system call without a trap")?;
        let base = segment.offset;
        let (at, n) = (base + 4 * trap, self.code.size);
        let position = self.callees.iter().filter(|p| p.system.is_some()).count();
        self.out.push_str(&picked(tag, position));
        let mut m = Simulation::new(self.flow, &segment, "h".into());
        write!(
            self.out,
            "
theorem run{tag}: !f R W (u:num -> num) z c p (h:num -> num) nf vf.
  whole f p ==> p + {n} < WORD ==> bells K p ==> need{tag} R W u h ==>
  returns f R W (Mach u z c {} h nf vf) (done{tag} u h)
proof
  intro
  have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}
  have allowed \"need{tag} R W u h\" {{ assumption }}
  unfold_at allowed [need{tag}_def]
  have own \"bells K p\" {{ assumption }}
  unfold_at own [bells_def]
  have own \"part{tag}_0 f p\" {{ apply pick{tag}_0; assumption }}
  unfold_at own [part{tag}_0_def]
  apply acts_lift
",
            place(base)
        )
        .unwrap();
        let mut moves = Vec::new();
        for (i, &op) in segment.code[..trap].iter().enumerate() {
            self.step(&mut m, i, base + 4 * i, op)?;
            let writes = m.order.iter().skip(moves.len());
            moves.extend(writes.map(|&r| (r, m.read(r))).collect::<Vec<_>>());
        }
        let turn = "right; ".repeat(position) + if position + 1 == total { "" } else { "left; " };
        let read = "{ assumption | arith | { simp >> { assumption | arith } } }";
        let known = "{ assumption | arith | { simp >> { assumption | arith } } }";
        let (tail, law) = match system.kernel {
            Kernel::Linux => ("linux_tail", "linux_answer"),
            Kernel::Macos => ("macos_tail", "macos_answer"),
        };
        let steady = match system.kernel {
            Kernel::Linux => "~(i = 0) ==> ",
            Kernel::Macos => "~(i = 0) ==> ~(i = 1) ==> ",
        };
        let shifted = moves.iter().fold("u i".to_string(), |rest, (r, x)| {
            format!("(if i = {r} then {x} else {rest})")
        });
        let mut moved = m.order.clone();
        moved.extend([0, 1]);
        moved.sort_unstable();
        moved.dedup();
        let apart = moved.iter().map(|r| format!("~(i = {r}) ==> "));
        let apart = apart.collect::<String>();
        let spots = (at + 4..n.min(base + 4 * segment.code.len())).step_by(4);
        let spots = spots
            .enumerate()
            .skip(1)
            .map(|(k, spot)| {
                let from = place(at + 4);
                format!(
                    "  have t{k} \"{from} + {} = {}\" {{ arith }}\n",
                    4 * k,
                    place(spot)
                )
            })
            .collect::<Vec<_>>();
        let names = (1..=spots.len()).map(|k| format!("t{k}"));
        let names = names.collect::<Vec<_>>().join(", ");
        let kept = self.kept();
        let mut held = String::new();
        if kept.iter().any(|&r| r >= SLOT) {
            writeln!(held, "  have wide \"!i. 64 <= i ==> i < 576 ==> x i = u i\" {{ intro; apply rest >> {{ arith | {{ simp [ghost_def] >> arith }} }} }}").unwrap();
        }
        for r in &kept {
            let (now, then) = (cell("x", *r), cell("u", *r));
            let proof = match *r {
                HIGH.. => format!("have both \"dget x {n} = dget u {n} /\\ hget x {n} = hget u {n}\" {{ apply halves_same >> {{ assumption | arith }} }}; cases both; assumption", n = r - HIGH),
                SLOT.. => format!("have both \"dget x {n} = dget u {n} /\\ hget x {n} = hget u {n}\" {{ apply halves_same >> {{ assumption | arith }} }}; cases both; assumption", n = r - SLOT),
                _ => "apply rest >> { arith | { simp [ghost_def] } }".into(),
            };
            writeln!(held, "  have k{r} \"{now} = {then}\" {{ {proof} }}").unwrap();
        }
        write!(self.out, "  apply leave
  apply acts_ring {{ assumption }}
  {{ unfold [legal_def]; {turn}exists \"u\"; split
    {{ unfold [asked{tag}_def]; conjs >> {read} }}
    {{ unfold [needs{tag}_def]; conjs >> assumption }} }}
  intro
  have asked \"asked{tag} u k\" {{ unfold [asked{tag}_def]; conjs >> {known} }}
  have fits \"needs{tag} R W u h\" {{ unfold [needs{tag}_def]; conjs >> assumption }}
  have gave \"gives{tag} u h v e m\" {{ apply picked{tag} \"R\" \"W\" \"k\" >> assumption }}
  have told \"{law} k v e w d\" {{ assumption }}
  have here \"{} + 4 = {}\" {{ arith }}
{}  rewrite [here]
  apply acts_lift
  apply follow \"\\t. settles t (handed w v e) m (w 30)\"
  {{ apply {tail} \"f\"  \"R\" \"W\" \"w\" \"y\" \"d\" \"{}\" \"m\" \"a\" \"b\" \"k\" >> {{ assumption | {{ rewrite [{names}]; assumption }} | {{ rewrite [{names}]; arith }} | arith }} }}
  intro
  have down \"?x x1 x2 x3 x4. t = Mach x x1 x2 (w 30) m x3 x4 /\\ handed w v e x\" {{ apply landed; assumption }}
  cases down
  have over \"handed w v e x\" {{ assumption }}
  unfold_at over [handed_def]
  unfold_at told [{law}_def]
  have shape \"t = Mach x x1 x2 (w 30) m x3 x4\" {{ assumption }}
  have thru \"!i. ~(i = 0) ==> ~(i = 1) ==> x i = w i\" {{ assumption }}
  have calm \"!i. {steady}~ghost i ==> w i = k i\" {{ assumption }}
  have moved \"!i. k i = {shifted}\" {{ assumption }}
  have rest \"!i. {apart}~ghost i ==> x i = u i\"
  {{ intro; have one \"x i = w i\" {{ apply thru >> assumption }}; have two \"w i = k i\" {{ apply calm >> assumption }}; rewrite [one, two]; simp [moved] }}
  have link \"w 30 = u 30\" {{ have one \"x 30 = w 30\" {{ apply thru >> arith }}; have two \"x 30 = u 30\" {{ apply rest >> {{ arith | {{ simp [ghost_def] }} }} }}; arith }}
  have spent \"x 1000 < u 1000\" {{ have one \"x 1000 = w 1000\" {{ apply thru >> arith }}; have two \"k 1000 = u 1000\" {{ simp [moved] }}; arith }}
{held}  rewrite [shape, link]; apply leave; apply acts_leave
  unfold_at gave [gives{tag}_def]
  unfold [done{tag}_def]; exists \"v\"; exists \"e\"; exists \"m\"; split
  {{ rewrite [settles_def]; conjs >> {{ assumption | arith | {{ intro; apply rest >> {{ arith | {{ intro; have some \"passing j\" {{ unfold [passing_def]; right; assumption }}; absurd }} }} }} | simp }} }}
  {{ unfold [give{tag}_def]; conjs >> assumption }}
qed
", place(at), place(at + 4), spots.concat(), place(at + 4)).unwrap();
        Ok(())
    }

    pub(super) fn enter(&mut self, first: usize, known: usize, live: usize) {
        let tag = self.private.unwrap_or_default();
        let n = self.code.size;
        let (then, (now, steps)) = (self.data.given(), self.data.walk());
        let start = place(4 * self.data.each() * self.data.blocks.len());
        let close = " { assumption | arith | simp | { simp [UPDATE_def] } }".repeat(known);
        let ends = " { simp [UPDATE_def] }".repeat(live);
        let basics = self.basics();
        writeln!(self.out, r#"
theorem run{tag}: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  whole f p ==> p + {n} < WORD ==> bells K p ==> need{tag} R W {then} h ==>
  returns f R W (Mach r z c p h nf vf) (done{tag} {then} h)
proof
  intro
  have lead "whole f p" {{ assumption }}
  unfold_at lead [whole_def]; have near "batch0 f p" {{ assumption }}; unfold_at near [batch0_def]
  have lead "stub f p" {{ assumption }}
  unfold_at lead [stub_def]
  apply acts_lift
{steps}  apply leave
  have allowed "need{tag} R W {then} h" {{ assumption }}
  unfold_at allowed [need{tag}_def]
  apply go{first} "f" "R" "W" "{then}" "h" "p" "(Mach {now} z c {start} h nf vf)" {basics}{close} {{ apply arrive{first}{ends} {{ intro; simp [UPDATE_def] >> {{ ifs >> {{ arith | simp }} }} }} }}
qed"#).unwrap();
    }

    pub(super) fn receive(&mut self, tag: usize, kernel: Kernel) {
        let n = self.code.size;
        let (ring, law) = (kernel.ring(), kernel.answer());
        let then = self.data.given();
        let passing = |ends: Vec<String>| {
            let ends = ends.join(" /\\ ").replace("16 <= j", "18 <= j");
            ends.replace("~scratch", "~passing")
        };
        let ends = passing(self.ended("u", &then));
        let tabled = self.tabled();
        let (kind, views) = match tabled {
            true => ("_data", self.data.views(self.outer, n)),
            false => ("", "  have given \"admitted R W r h\" { assumption }\n  unfold_at given [admitted_def]\n".into()),
        };
        let need = match tabled {
            true => format!("unfold [need{tag}_def, UPDATE_def]; simp; conjs >> {{ assumption | arith | simp | {{ intro; close }} }}"),
            false => format!("unfold [need{tag}_def]; conjs >> assumption"),
        };
        let back = match tabled {
            true => format!("  have back \"{then} 30 = r 30\" {{ simp [UPDATE_def] }}\n  have seat \"settles t (\\u. {ends}) m ({then} 30)\" {{ assumption }}\n  unfold_at seat [back]\n"),
            false => String::new(),
        };
        let gave = match tabled {
            true => format!("have same \"give{tag} {then} h v m = give{tag} r h v m\" {{ simp [give{tag}_def, UPDATE_def] }}; unfold_at gave [same]; have gave \"give{tag} r h v m\" {{ assumption }}; "),
            false => String::new(),
        };
        let calm = match tabled {
            true => "{ assumption | simp | { intro; have near \"!j. 18 <= j ==> ~passing j ==> u j = THEN j\" { assumption }; have far \"u i = THEN i\" { apply near >> assumption }; rewrite [far]; simp [UPDATE_def] >> { ifs >> { arith | simp } } } }".replace("THEN", &then),
            false => "{ assumption | simp }".into(),
        };
        writeln!(self.out, r#"
theorem exact_image: request body
proof
  have len "extent body = {n}" {{ simp [body_def, extent_def] }}
  unfold [request_def]; apply implements_io{kind} "{n}" {{ assumption }}
  intro
{views}  have whole "whole (within p (p + {n}) (fetch h)) p" {{ apply separate_parts; apply install_image >> assumption }}
  have ready "need{tag} R W {then} h" {{ {need} }}
  have bells "bells (places {ring} h p (p + {n})) p" {{ apply install_bells; assumption }}
  have ran "acts legal reply {law} (places {ring} h p (p + {n})) (within p (p + {n}) (fetch h)) R W (Mach r z c p h nf vf) (done{tag} {then} h)" {{ apply run{tag} >> assumption }}
  apply acts_follow "done{tag} {then} h" {{ assumption }}
  intro; apply acts_leave
  have over "done{tag} {then} h t" {{ assumption }}
  unfold_at over [done{tag}_def]
{back}  unfold [expected_def, promises_io_def]; exists "v"; exists "m"; split
  {{ unfold [observed_io_def]; apply loosen "\u. {ends}" {{ assumption }} {{ intro; conjs >> {calm} }} }}
  {{ have gave "give{tag} {then} h v m" {{ assumption }}; {gave}unfold_at gave [give{tag}_def]; unfold [agreed_def]; conjs >> assumption }}
qed"#).unwrap();
    }
}

pub(super) fn acted(text: &str, kernel: Kernel) -> String {
    let runs = format!("acts legal reply {} K f R W", kernel.answer());
    text.replace("!f R W", "!K f R W")
        .replace("\"f\" \"R\" \"W\"", "\"K\" \"f\" \"R\" \"W\"")
        .replace("returns f R W", &runs)
        .replace("16 <= j", "18 <= j")
        .replace("16 <= i", "18 <= i")
        .replace("~scratch ", "~passing ")
        .replace("scratch_def", "passing_def, scratch_def, ghost_def")
        .replace("returns  f", "returns f")
        .replace("16  <=", "16 <=")
        .replace("~scratch  ", "~scratch ")
        .replace("passing  ", "scratch ")
        .replace("scratch _def", "scratch_def")
}
