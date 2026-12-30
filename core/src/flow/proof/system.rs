use super::call::{reached, swapped, turning};
use super::{answer, cell, place, touched, Part, Simulation, Writer, TRY};
use crate::arm::{state_index, word, Insn, HIGH, SLOT};
use crate::flow::data::{literal, Data};
use crate::flow::{plain, Claim, Fact, Flow, Node, Slot, Term};
use crate::model::{Cmp, Declaration, WORDS};
use crate::parse::{Kernel, System, Word};
use std::collections::BTreeSet;
use std::fmt::Write;

impl Kernel {
    pub(super) fn ring(self) -> u8 {
        match self {
            Self::Linux => 0,
            Self::Macos => 16,
        }
    }

    pub(super) fn answer(self) -> &'static str {
        match self {
            Self::Linux => "linux_answer",
            Self::Macos => "macos_answer",
        }
    }

    fn able(self) -> &'static str {
        match self {
            Self::Linux => "linux_able",
            Self::Macos => "macos_able",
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

fn asked(tag: usize, flow: &Flow, law: &Declaration, system: &System) -> String {
    let mut all = vec![format!("r {} = {}", system.kernel.number(), system.number)];
    for (j, word) in system.words.iter().enumerate() {
        all.push(match word {
            Word::Slot(k) => format!("r {j} = a {k}"),
            Word::Num(n) => format!("r {j} = {n}"),
        });
    }
    all.extend(ghosts(flow, law).iter().map(|j| format!("r {j} = a {j}")));
    format!(
        "define asked{tag} (a:num -> num) (r:num -> num) = {};\n",
        all.join(" /\\ ")
    )
}

pub(super) struct Ended {
    pub names: String,
    pub formals: String,
    pub given: String,
    pub expected: String,
    pub meaning: String,
}

pub(super) fn ended(flow: &Flow) -> Ended {
    ended_after(flow, flow.answers.max(1))
}

pub(super) fn published(flow: &Flow) -> Ended {
    ended_after(flow, 1)
}

fn ended_after(flow: &Flow, told: usize) -> Ended {
    let words = flow.replies().split_off(told);
    let all = |f: &dyn Fn(usize) -> String| words.iter().map(|&k| f(k)).collect::<Vec<_>>();
    let names = all(&answer).join(" ");
    let formals = all(&|k| format!("({}:num) ", plain(Slot::Answer(k)))).concat();
    let given = all(&|k| format!("exists \"{}\"; ", answer(k))).concat();
    let cells = all(&|k| format!("u {} = {} /\\ ", state_index(k), answer(k))).concat();
    let expected = format!("?v {names} m. settles t (\\u. u 0 = v /\\ {cells}(!i. 19 <= i ==> ~passing i ==> u i = r i)) m (r 30) /\\ agreed r h v {names} m");
    let bound = match names.is_empty() {
        true => String::new(),
        false => format!("?{names}. "),
    };
    Ended {
        meaning: format!("({bound}agreed r h answer {names} after)"),
        names,
        formals,
        given,
        expected,
    }
}

fn also(flow: &Flow, from: &str) -> String {
    let words = flow.replies().split_off(flow.answers.max(1));
    words
        .iter()
        .map(|&k| format!("({from} {}) ", state_index(k)))
        .collect()
}

fn ghosts(flow: &Flow, law: &Declaration) -> Vec<usize> {
    let own = (0..flow.words).map(|j| WORDS + j);
    let streams = law.signature.placed().filter(|b| b.stream());
    own.chain(streams.flat_map(|b| [b.region.0, b.region.length()]))
        .map(state_index)
        .collect()
}

fn promised(flow: &Flow, law: &Declaration) -> Vec<String> {
    let mut out = flow
        .ensures
        .iter()
        .map(|c| flow.announce(c, &plain))
        .collect::<Vec<_>>();
    out.push(match law.signature.write_set() {
        Some(mask) => format!("live {mask} h after"),
        None => "(after = h)".into(),
    });
    out
}

pub(super) fn reference(parts: &[Part]) -> String {
    protocol(calls(parts).map(|(k, part, sys)| (k, &part.flow, &part.law, sys)))
}

pub(super) fn protocol<'a>(
    parts: impl Iterator<Item = (usize, &'a Flow, &'a Declaration, &'a System)>,
) -> String {
    let mut out = String::new();
    let (mut legal, mut reply) = (Vec::new(), Vec::new());
    for (tag, flow, law, system) in parts {
        out.push_str(&asked(tag, flow, law, system));
        let (needs, gives) = (law.entry(), promised(flow, law).join(" /\\ "));
        let (formals, also) = (ended(flow).formals, also(flow, "w"));
        writeln!(out, "define needs{tag} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {needs};").unwrap();
        writeln!(out, "define gives{tag} (r:num -> num) (h:num -> num) (answer:num) (answer1:num) {formals}(after:num -> num) = {gives};").unwrap();
        legal.push(format!("(?a. asked{tag} a r /\\ needs{tag} R W a h)"));
        reply.push(format!(
            "(!a. asked{tag} a r ==> needs{tag} R W a h ==> gives{tag} a h v e {also}m)"
        ));
    }
    writeln!(out, "define legal (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};\ndefine reply (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) (w:num -> num) (v:num) (e:num) (m:num -> num) = {};", legal.join(" \\/ "), reply.join(" /\\ ")).unwrap();
    out
}

fn clash(a: &System, b: &System) -> bool {
    let words = a.words.iter().zip(&b.words);
    let apart = |(x, y): (&Word, &Word)| match (x, y) {
        (Word::Num(x), Word::Num(y)) => x != y,
        _ => false,
    };
    a.number != b.number || words.into_iter().any(apart)
}

fn recorded(part: &Part, value: &str) -> Vec<(usize, String)> {
    let flow = &part.flow;
    let named = |slot: Slot| match slot {
        Slot::Answer(0) => value.to_string(),
        Slot::Answer(1) => "0".to_string(),
        Slot::Arg(j) => format!("(b {})", state_index(j)),
        slot => plain(slot),
    };
    let open = |x: Term| !flow.free[x.0].is_empty();
    let words = (0..flow.words).map(|j| {
        let word = WORDS + j;
        let mut text = format!("(b {})", state_index(word));
        for claim in flow.ensures.iter().filter(|c| c.bound.is_none()) {
            let Fact(a, op, b) = claim.goal;
            for (x, y) in [(a, b), (b, a)] {
                let own = matches!(flow.node(x), Node::Answer(k) if k == word);
                if !own || op != Cmp::Eq || open(y) {
                    continue;
                }
                let value = flow.show(y, &named);
                let guards = claim.guards.iter().map(|&g| flow.state(g, &named));
                let guards = guards.collect::<Vec<_>>().join(" /\\ ");
                text = match guards.is_empty() {
                    true => value,
                    false => format!("(if ({guards}) then {value} else {text})"),
                };
            }
        }
        (state_index(word), text)
    });
    words.collect()
}

fn values(part: &Part) -> Vec<String> {
    let flow = &part.flow;
    let named = |slot: Slot| match slot {
        Slot::Arg(j) => format!("(b {})", state_index(j)),
        slot => plain(slot),
    };
    let mut out = vec!["0".to_string()];
    for claim in &flow.ensures {
        let Fact(a, _, b) = claim.goal;
        for (x, y) in [(a, b), (b, a)] {
            let closed = matches!(flow.node(y), Node::Num(_) | Node::Arg(_));
            if closed && matches!(flow.node(x), Node::Answer(0)) {
                let text = flow.show(y, &named);
                out.extend([format!("({text} + 1)"), text]);
            }
        }
    }
    let mut seen = BTreeSet::new();
    let small = |x: &String| x.len() < 18;
    out.retain(|x| small(x) && seen.insert(x.clone()));
    out
}

fn kept(part: &Part) -> String {
    let given = &part.law.signature;
    let written = given.placed().filter(|b| given.writes(b.region));
    let arms = written.map(|b| {
        let (at, room) = (b.region.0, given.room(b.region).replace("r ", "b "));
        format!("{{ apply permitted \"W\" \"b {at}\" \"{room}\" \"q\" >> assumption }}")
    });
    let arms = arms.collect::<Vec<_>>().join(" | ");
    format!("{{ apply wiped_kept; intro_as \"q\"; take \"mine\"; {{ {{ {arms} }} | {{ cases mine >> {{ {arms} }} }} }} }}")
}

pub(super) fn answers(
    parts: &[Part],
    number: impl Fn(usize) -> usize,
    kernel: Kernel,
    first: usize,
) -> (String, String) {
    let all = calls(parts)
        .map(|(slot, part, sys)| (number(slot - 1), part, sys))
        .collect::<Vec<_>>();
    let mut out = String::new();
    let mut origins = String::new();
    let mut turns = String::new();
    for (k, (tag, part, system)) in all.iter().enumerate() {
        let mut memories = vec!["h".to_string()];
        if let Some(mask) = part.law.signature.write_set() {
            let mask = mask.replace("(r ", "(b ");
            memories.push(format!("(\\q. if {mask} q then 0 else h q)"));
        }
        let mut arms = Vec::new();
        for m in &memories {
            for v in values(part) {
                let written = recorded(part, &v);
                let mut goals = Vec::new();
                for (other, near, law) in &all {
                    let pairs = system.words.iter().zip(&law.words);
                    let pairs = pairs.filter_map(|pair| match pair {
                        (Word::Slot(x), Word::Slot(y)) => Some((x, y)),
                        _ => None,
                    });
                    let (mut same, mut names) = (String::new(), Vec::new());
                    for (x, y) in pairs {
                        write!(same, "have s{x} \"b {x} = a {y}\" {{ arith }}; ").unwrap();
                        names.push(format!("s{x}"));
                    }
                    for j in ghosts(&near.flow, &near.law) {
                        write!(same, "have s{j} \"b {j} = a {j}\" {{ arith }}; have z{j} \"r {j} = a {j}\" {{ arith }}; ").unwrap();
                        names.push(format!("s{j}"));
                    }
                    let own = near.law.signature.write_set().unwrap_or_default();
                    let own = own.replace("(r ", "(a ");
                    let wiped = format!(
                        "{{ rewrite [{}]; apply wiped_live \"{own}\" \"h\" }}",
                        names.join(", ")
                    );
                    let all = names.join(", ");
                    let told = written.iter().map(|(j, _)| format!(" | {{ intro; rewrite [w{j}, {all}]; {{ rewrite [reflexive] | assumption | {{ ifs >> {{ assumption | arith | simp }} }} }} }} | {{ rewrite [w{j}, {all}]; {{ rewrite [reflexive] | assumption | {{ ifs >> {{ assumption | arith | simp }} }} }} }}"));
                    let told = told.collect::<String>();
                    let clear = match clash(system, law) {
                        true => "have no \"F\" { arith }; absurd".to_string(),
                        false => format!("{same}have fits \"needs{other} R W a h\" {{ assumption }}; unfold_at fits [needs{other}_def]; unfold [gives{other}_def]; conjs >> {{ assumption | arith | {{ apply live_entry }} | {wiped} | CLEAR | simp | {{ intro; arith }} | {{ intro; simp }} | {{ intro; close }}{told} }}"),
                    };
                    goals.push(format!("{{ intro; have one \"asked{other} a r\" {{ assumption }}; have two \"asked{tag} b r\" {{ assumption }}; unfold_at one [asked{other}_def]; unfold_at two [asked{tag}_def]; {clear} }}"));
                }
                let last = goals.pop().unwrap_or_default();
                let goals = goals
                    .into_iter()
                    .rev()
                    .fold(last, |rest, goal| format!("{{ split {goal} {rest} }}"));
                let still = match m == "h" {
                    true => "{ intro; simp }".to_string(),
                    false => kept(part),
                };
                let goals = goals.replace("CLEAR", &format!("{{ rewrite [byte_in_def]; {{ {{ intro; ifs >> {TRY} }} | {{ ifs >> {TRY} }} }} }}"));
                let past = match written.is_empty() {
                    true => "r".to_string(),
                    false => {
                        let all = written.iter().fold("r i".to_string(), |rest, (j, text)| {
                            format!("(if i = {j} then {text} else {rest})")
                        });
                        format!("(\\i. {all})")
                    }
                };
                let learned = written.iter().map(|(j, text)| format!("have w{j} \"w {j} = {text}\" {{ have all \"!i. 40 < i ==> i < 50 ==> w i = {past} i\" {{ assumption }}; have one \"w {j} = {past} {j}\" {{ apply all >> arith }}; rewrite [one]; simp }}; "));
                let learned = learned.collect::<String>();
                arms.push(format!("{{ have able \"?w d. {law} r {v} 0 w d /\\ (!i. 40 < i ==> i < 50 ==> w i = {past} i)\" {{ apply {rule} >> {{ assumption | arith }} }}; cases able; {learned}exists \"w\"; exists \"{v}\"; exists \"d\"; exists \"{m}\"; split {{ unfold [reply_def]; {goals} }} {{ split {still} {{ assumption }} }} }}", law = kernel.answer(), rule = kernel.able()));
            }
        }
        let n = first + k;
        write!(out, "
theorem established_{n}: !(R:num -> bool) (W:num -> bool) (b:num -> num) (r:num -> num) (h:num -> num).
  asked{tag} b r ==> needs{tag} R W b h ==> 0 < r 1000 ==>
  ?(w:num -> num) v (d:bool) (m:num -> num). reply R W r h w v 0 m /\\ (!q. ~W q ==> m q = h q) /\\ {} r v 0 w d
proof
  intro; have own \"needs{tag} R W b h\" {{ assumption }}; unfold_at own [needs{tag}_def]
  {{ {} }}
qed
", kernel.answer(), arms.join(" | ")).unwrap();
        writeln!(
            origins,
            "{n}\t{}\tThat a call can be answered\t'{}' with all contracts for the same call",
            system.line, part.law.name
        )
        .unwrap();
        write!(
            turns,
            " | {{ apply established_{n} \"R\" \"W\" \"a\" >> assumption }}"
        )
        .unwrap();
    }
    let which = all
        .iter()
        .map(|(tag, ..)| format!("(?a. asked{tag} a r /\\ needs{tag} R W a h)"));
    let which = which.collect::<Vec<_>>();
    let arms = format!("{{ {} }}", turns.trim_start_matches(" |"));
    let lead = match which.len() {
        1 => "  ".to_string(),
        _ => format!(
            "  have some \"{}\" {{ assumption }}\n  cases some >> ",
            which.join(" \\/ ")
        ),
    };
    write!(
        out,
        "
theorem answered_valid: answered
proof
  unfold [answered_def, answerable_def]; intro
  have some \"legal R W r h\" {{ assumption }}
  unfold_at some [legal_def]
{lead}{arms}
qed
"
    )
    .unwrap();
    (out, origins)
}

impl Kernel {
    pub(crate) fn request(self, kind: &str) -> String {
        format!(
            "conforms_io{kind} {} legal reply {} admitted expected image",
            self.ring(),
            self.answer()
        )
    }
}

#[derive(Default)]
struct Cover {
    view: Option<&'static str>,
    given: String,
    after: String,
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

pub(super) fn rings(parts: &[Part]) -> usize {
    calls(parts).count()
}

pub(super) fn bells(list: &[Insn], n: usize, kernel: Kernel, code: &str) -> String {
    let ring = kernel.ring();
    let spots = traps(list).into_iter().map(place).collect::<Vec<_>>();
    let join =
        |f: &dyn Fn(&String) -> String| spots.iter().map(f).collect::<Vec<_>>().join(" /\\ ");
    let all = join(&|at| format!("Y {at}"));
    let facts = join(&|at| format!("rings {ring} h {at}"));
    let split = if spots.len() > 1 {
        "  cases rung\n"
    } else {
        ""
    };
    format!(
        "define bells (Y:num -> bool) p = {all};\n
theorem install_bells: !h p. loaded {code} h p ==> bells (places {ring} h p (p + {n})) p
proof
  intro; have rung \"{facts}\" {{ apply body_rings; assumption }}
{split}  unfold [bells_def, places_def]; conjs >> {{ assumption | arith }}
qed\n"
    )
}

fn picked(tag: usize, position: usize, also: &str) -> String {
    let fact = match position {
        0 => "h1".to_string(),
        k => format!("h{}", k + 3),
    };
    format!("
theorem picked{tag}: !R W r w h v e m a. reply R W r h w v e m ==> asked{tag} a r ==> needs{tag} R W a h ==> gives{tag} a h v e {also}m
proof
  intro; unfold_at h1 [reply_def]; apply {fact} >> assumption
qed
")
}

impl Writer<'_> {
    pub(super) fn stub(
        &mut self,
        tag: usize,
        source: usize,
        system: &System,
        total: usize,
    ) -> Result<(), String> {
        let log_type = self.journal_type();
        let log = self.journal();
        let recorded = self.behavior.events;
        let acting = if recorded {
            let pay = super::events::payment(self.behavior.prefixes);
            format!(
                "notes {pay} (waiting_{source} u h log) legal reply {} Y f R W log",
                system.kernel.answer()
            )
        } else {
            "returns f R W".into()
        };
        let segment = self.code.segments[&0].clone();
        let trap = segment
            .code
            .iter()
            .position(|op| matches!(op, Insn::Trap(_)));
        let trap = trap.ok_or("a system call without a trap")?;
        let base = segment.offset;
        let (at, n) = (base + 4 * trap, self.code.own);
        let position = self.callees.iter().filter(|p| p.system.is_some()).count();
        let also = also(self.flow, "w");
        self.out.push_str(&picked(source, position, &also));
        let cover = match self.tall {
            true => self.cover()?,
            false => Cover::default(),
        };
        let (view, given) = (cover.view.unwrap_or("h"), cover.given);
        let mut m = Simulation::new(self.flow, &segment, view.into());
        let (more, need, start, done) = match self.tall {
            true => (
                " (H:num -> bool) (G:num -> num)",
                "H G R W u h",
                "(veil H G h)",
                "H G u h",
            ),
            false => ("", "R W u h", "h", "u h"),
        };
        write!(
            self.out,
            "
theorem run{tag}: !f R W{more} (u:num -> num) z c p (h:num -> num) nf vf{log_type}.
  ready{tag} Y f p ==> p + {n} < WORD ==> need{tag} {need} ==>
  {acting} (Mach u z c {} {start} nf vf) (done{tag}{log} {done})
proof
  intro
  have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}
  have allowed \"need{tag} {need}\" {{ assumption }}
  unfold_at allowed [need{tag}_def]
{given}  have rung \"ready{tag} Y f p\" {{ assumption }}
  unfold_last [ready{tag}_def]
  cases rung
  have own \"part{tag}_0 f p\" {{ apply pick{tag}_0 \"Y\"; assumption }}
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
            Kernel::Macos => "~(i = 0) ==> ~(i = 1) ==> ~(i = 18) ==> ",
        };
        let tracked = if recorded {
            format!(
                r#"  have recorded "emitted{source} log u h v e m (Replied log k h v e m)"
  {{ unfold [emitted{source}_def]; exists "k"; conjs >> {{ assumption | simp }} }}
"#
            )
        } else {
            String::new()
        };
        let credited = recorded && !self.behavior.prefixes;
        let request = if credited { "(credited k)" } else { "k" };
        let stable = if credited {
            format!(
                r#"have stable "!i. {steady}~ghost i ==> w i = credited k i" {{ assumption }}; intro; have one "w i = credited k i" {{ apply stable >> assumption }}; have other "~(i = 1000)" {{ intro; have g "ghost i" {{ unfold [ghost_def]; left; assumption }}; absurd }}; rewrite [one]; simp [credited_def, UPDATE_def]"#
            )
        } else {
            "assumption".into()
        };
        let (comparison, credit) = if credited {
            (
                "<=",
                r#"have high "credited k 1000 = k 1000 + 1" { simp [credited_def, UPDATE_def] }; "#,
            )
        } else {
            ("<", "")
        };
        let shifted = moves.iter().fold("u i".to_string(), |rest, (r, x)| {
            format!("(if i = {r} then {x} else {rest})")
        });
        let mut moved = m.order.clone();
        moved.extend([0, 1, 18]);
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
        let shown = also.replace('(', "exists \"").replace(") ", "\"; ");
        for k in self
            .flow
            .replies()
            .into_iter()
            .filter(|&k| k >= WORDS)
            .map(state_index)
        {
            writeln!(
                held,
                "  have n{k} \"x {k} = w {k}\" {{ apply thru >> arith }}"
            )
            .unwrap();
        }
        let gave = format!("  unfold_at gave [gives{source}_def]\n");
        let (seen, link, back, last) = match self.tall {
            true => (
                gave + &cover.after,
                ", sealed",
                format!("  unfold [done{tag}_def]; exists \"v\"; exists \"e\"; {shown}exists \"far\"; exists \"G\"; split\n"),
                format!("{{ split {{ apply still_same; assumption }} {{ unfold [give{tag}_def]; conjs >> {{ assumption | {TRY} }} }} }}"),
            ),
            false => (
                String::new(),
                "",
                format!("{gave}  unfold [done{tag}_def]; exists \"v\"; exists \"e\"; {shown}exists \"m\"; split\n"),
                if recorded { format!("{{ split {{ unfold [give{tag}_def]; conjs >> assumption }} {{ assumption }} }}") }
                else { format!("{{ unfold [give{tag}_def]; conjs >> assumption }}") },
            ),
        };
        let pause = if recorded {
            format!("  {{ unfold [waiting_{source}_def, asked{source}_def]; conjs >> {read} }}\n")
        } else {
            String::new()
        };
        let paid = if self.behavior.prefixes {
            "  unfold_last [monitored_def]\n"
        } else {
            ""
        };
        write!(self.out, "  apply leave
  apply acts_ring {{ assumption }}
  {{ unfold [legal_def]; {turn}exists \"u\"; split
    {{ unfold [asked{source}_def]; conjs >> {read} }}
    {{ unfold [needs{source}_def]; conjs >> assumption }} }}
{pause}  intro
{paid}  have asked \"asked{source} u k\" {{ unfold [asked{source}_def]; conjs >> {known} }}
  have fits \"needs{source} R W u {view}\" {{ unfold [needs{source}_def]; conjs >> assumption }}
  have gave \"gives{source} u {view} v e {also}m\" {{ apply picked{source} \"R\" \"W\" \"k\" \"w\" >> assumption }}
{tracked}  have told \"{law} {request} v e w d\" {{ assumption }}
  have here \"{} + 4 = {}\" {{ arith }}
{}  rewrite [here]
  apply acts_lift
  apply follow \"\\t. settles t (handed w v e) m (w 30)\"
  {{ apply {tail} \"f\"  \"R\" \"W\" \"w\" \"y\" \"d\" \"{}\" \"m\" \"a\" \"b\" \"{request}\" >> {{ assumption | {{ rewrite [{names}]; assumption }} | {{ rewrite [{names}]; arith }} | arith }} }}
  intro
  have down \"?x x1 x2 x3 x4. t = Mach x x1 x2 (w 30) m x3 x4 /\\ handed w v e x\" {{ apply landed; assumption }}
  cases down
  have over \"handed w v e x\" {{ assumption }}
  unfold_at over [handed_def]
  unfold_at told [{law}_def]
  have shape \"t = Mach x x1 x2 (w 30) m x3 x4\" {{ assumption }}
  have thru \"!i. ~(i = 0) ==> ~(i = 1) ==> x i = w i\" {{ assumption }}
  have calm \"!i. {steady}~ghost i ==> w i = k i\" {{ {stable} }}
  have moved \"!i. k i = {shifted}\" {{ assumption }}
  have rest \"!i. {apart}~ghost i ==> x i = u i\"
  {{ intro; have one \"x i = w i\" {{ apply thru >> assumption }}; have two \"w i = k i\" {{ apply calm >> assumption }}; rewrite [one, two]; simp [moved] }}
  have link \"w 30 = u 30\" {{ have one \"x 30 = w 30\" {{ apply thru >> arith }}; have two \"x 30 = u 30\" {{ apply rest >> {{ arith | {{ simp [ghost_def] }} }} }}; arith }}
  have spent \"x 1000 {comparison} u 1000\" {{ {credit}have one \"x 1000 = w 1000\" {{ apply thru >> arith }}; have two \"k 1000 = u 1000\" {{ simp [moved] }}; arith }}
{held}{seen}  rewrite [shape, link{link}]; apply leave; apply acts_leave
{back}  {{ rewrite [settles_def]; conjs >> {{ assumption | arith | {{ intro; apply rest >> {{ arith | {{ intro; have some \"passing j\" {{ unfold [passing_def]; right; assumption }}; absurd }} }} }} | {{ rewrite [reflexive] }} | simp }} }}
  {last}
qed
", place(at), place(at + 4), spots.concat(), place(at + 4)).unwrap();
        Ok(())
    }

    fn cover(&mut self) -> Result<Cover, String> {
        let named = |text: String| {
            let mut out = String::new();
            for (k, piece) in text.split("r ").enumerate() {
                if k > 0 {
                    let digit = piece.starts_with(|c: char| c.is_ascii_digit());
                    let free = !out.ends_with(|c: char| c.is_ascii_alphanumeric());
                    out.push_str(if digit && free { "u " } else { "r " });
                }
                out.push_str(piece);
            }
            out
        };
        let buffers = self.law.signature.placed();
        let buffers = buffers.map(|b| (b.region.0, self.law.signature.room(b.region)));
        let buffers = buffers.collect::<Vec<_>>();
        let mask = self.law.signature.write_set();
        let mut out = Cover {
            view: Some("deck"),
            ..Cover::default()
        };
        let line = |to: &mut String, text: String| {
            to.push_str("  ");
            to.push_str(&named(text));
            to.push('\n');
        };
        let given = &mut out.given;
        line(given, "obtain \"?deck:num -> num. deck = veil H G h\" { exists \"veil H G h\"; rewrite [reflexive] }".into());
        line(
            given,
            "have view \"deck = veil H G h\" { assumption }".into(),
        );
        line(
            given,
            "have turned \"veil H G h = deck\" { rewrite [view] }".into(),
        );
        line(given, "rewrite [turned]".into());
        let mut facts = Vec::new();
        for (a, n) in &buffers {
            let ra = word(*a);
            let a = state_index(*a);
            line(given, format!("have off{a} \"!x. {ra} <= x ==> x < {ra} + {n} ==> ~H x\" {{ have kept \"clear H ({ra}) ({n})\" {{ assumption }}; unfold_at kept [clear_def]; assumption }}"));
            line(given, format!("have fixed{a} \"!x. {ra} <= x ==> x < {ra} + {n} ==> deck x = h x\" {{ intro_as \"x\"; take \"p1\"; take \"p2\"; rewrite [view]; apply veil_out; apply off{a} >> assumption }}"));
            line(given, format!("have ord{a} \"ordinary ({ra}) ({n}) deck\" {{ rewrite [view]; apply veil_ordinary \"H\" >> {{ assumption | {{ intro; assumption }} }} }}"));
            facts.push(format!("fixed{a}"));
        }
        self.flow.params += 2;
        let (old, new) = (self.flow.params - 2, self.flow.params - 1);
        let ends = (
            self.flow.term(Node::Param(old)),
            self.flow.term(Node::Param(new)),
        );
        let names = move |slot: Slot| match slot {
            Slot::Memory => "deck".into(),
            Slot::After => "m".into(),
            Slot::Answer(0) => "v".into(),
            Slot::Answer(k) if k >= WORDS => format!("(w {})", state_index(k)),
            Slot::Answer(_) => "e".into(),
            Slot::Param(p) if p == old => "h".into(),
            Slot::Param(p) if p == new => "far".into(),
            slot => plain(slot),
        };
        let spot = |claim: &Claim| {
            let bound = claim.bound.as_ref();
            bound.map_or(String::new(), |b| {
                format!(" \"{}\"", plain(Slot::Param(b.0)))
            })
        };
        let globals = self.flow.globals.iter();
        let held = globals.map(|&f| f.into()).collect::<Vec<Claim>>();
        let mut stated = held.clone();
        stated.extend(self.flow.blocks[0].stated.iter().map(|c| c.1.clone()));
        for (i, raw) in stated.iter().enumerate() {
            let real = self.flow.recall_claim(raw, ends.0, ends.1);
            let swaps = self.swaps_by(raw, &real, &held, &names, &facts)?;
            if swaps.is_empty() {
                continue;
            }
            let known = match raw.is_plain() {
                true => "assumption".to_string(),
                false => format!("apply flat{i}{} >> {TRY}", spot(raw)),
            };
            let rules = turning(raw, &real, swaps.len());
            let real = self.flow.announce(&real, &names);
            line(given, format!("have flat{i} \"{real}\" {{ {TRY} }}"));
            let raw = self.flow.announce(raw, &names);
            line(
                given,
                format!(
                    "have need{i} \"{raw}\" {{ intro; {}{rules}{known} }}",
                    swaps.join(" ")
                ),
            );
        }
        let after = &mut out.after;
        match &mask {
            Some(mask) => {
                line(after, "obtain \"?far:num -> num. far = veil H h m\" { exists \"veil H h m\"; rewrite [reflexive] }".into());
                line(
                    after,
                    "have last \"far = veil H h m\" { assumption }".into(),
                );
                line(
                    after,
                    format!("have wrote \"live {mask} deck m\" {{ assumption }}"),
                );
                line(after, "unfold_at wrote [view]".into());
                line(
                    after,
                    format!(
                        "have outside \"!x. {} ==> ~H x\" {{ intro_as \"y1\"; take \"p\"; {} }}",
                        touched(mask),
                        self.outside()
                    ),
                );
                line(after, format!("have sealed \"m = veil H G far\" {{ rewrite [last]; have s \"veil H G (veil H h m) = m\" {{ apply veil_seal \"H\" \"{mask}\" >> assumption }}; rewrite [s] }}"));
                line(after, format!("have frame \"live {mask} h far\" {{ rewrite [last]; apply live_strip \"{mask}\" \"{mask}\" \"H\" \"G\" \"h\" \"m\" {{ assumption }} {{ intro; left; assumption }} }}"));
                for (a, n) in &buffers {
                    let ra = word(*a);
                    let a = state_index(*a);
                    line(after, format!("have after{a} \"!x. {ra} <= x ==> x < {ra} + {n} ==> m x = far x\" {{ intro_as \"y1\"; take \"p1\"; take \"p2\"; have s \"veil H h m y1 = m y1\" {{ apply veil_out; apply off{a} >> assumption }}; rewrite [last, s] }}"));
                    facts.push(format!("after{a}"));
                }
            }
            None => {
                line(
                    after,
                    "obtain \"?far:num -> num. far = h\" { exists \"h\"; rewrite [reflexive] }"
                        .into(),
                );
                line(after, "have last \"far = h\" { assumption }".into());
                line(after, "have quiet \"m = deck\" { assumption }".into());
                line(
                    after,
                    "have sealed \"m = veil H G far\" { rewrite [quiet, view, last] }".into(),
                );
            }
        }
        let claims = self.flow.ensures.clone();
        for (i, claim) in claims.iter().enumerate() {
            let real = self.flow.recall_claim(claim, ends.0, ends.1);
            let swaps = self.swaps_by(claim, &real, &held, &names, &facts)?;
            if swaps.is_empty() {
                continue;
            }
            let known = match claim.is_plain() {
                true => "assumption".to_string(),
                false => {
                    let near = reached(claim, &real, swaps.len());
                    format!("apply raw{i}{} >> {near}", spot(claim))
                }
            };
            let raw = self.flow.announce(claim, &names);
            let real = self.flow.announce(&real, &names);
            let part = self.flow.state(claim.goal, &names);
            let rules = swapped(swaps.len());
            line(after, format!("have raw{i} \"{raw}\" {{ {TRY} }}"));
            line(after, format!("have real{i} \"{real}\" {{ intro; {}have part \"{part}\" {{ {known} }}; unfold_at part [{rules}]; {TRY} }}", swaps.join(" ")));
        }
        Ok(out)
    }

    fn outside(&self) -> String {
        let written = self.law.signature.placed();
        let written = written.filter(|b| self.law.signature.writes(b.region));
        let arms = written.map(|b| {
            let (a, n) = (b.region.0, self.law.signature.room(b.region));
            let ra = word(a);
            format!("{{ have at \"byte_in ({ra}) ({n}) y1\" {{ assumption }}; unfold_at at [byte_in_def]; apply off{a} >> assumption }}")
        });
        let arms = arms.collect::<Vec<_>>();
        match arms.as_slice() {
            [one] => one
                .trim_start_matches("{ ")
                .trim_end_matches(" }")
                .to_string(),
            arms => format!("cases p {}", arms.join(" ")),
        }
    }

    pub(super) fn receive(&mut self, tag: usize, kernel: Kernel) {
        let n = self.code.size;
        let (ring, law) = (kernel.ring(), kernel.answer());
        let follow = if self.behavior.events {
            format!("apply notes_follow \"done{tag} r h\" \"waiting r h\" {{ assumption }} {{ intro; assumption }}")
        } else {
            format!("apply acts_follow \"done{tag} r h\" {{ assumption }}")
        };
        let (invoke, available, action, empty, later) = if self.behavior.events {
            (
                "intro; apply implements_events",
                " { assumption }",
                format!(
                    "notes {} (waiting r h)",
                    super::events::payment(self.behavior.prefixes)
                ),
                " NoEvents",
                " later",
            )
        } else {
            ("apply implements_io", "", "acts".into(), "", "")
        };
        let passing = |ends: Vec<String>| {
            let ends = ends.join(" /\\ ").replace("16 <= j", "19 <= j");
            ends.replace("~scratch", "~passing")
        };
        let ends = passing(self.ended("u", "r"));
        let tabled = self.tabled();
        let (kind, views) = match tabled {
            true => ("_data", self.data.views(self.outer, n)),
            false => ("", "  have given \"admitted R W r h\" { assumption }\n  unfold_at given [admitted_def]\n".into()),
        };
        let need = match tabled {
            true => format!("unfold [need{tag}_def]; conjs >> {{ assumption | arith | simp | {{ intro; close }} }}"),
            false => format!("unfold [need{tag}_def]; conjs >> assumption"),
        };
        let ended = published(self.flow);
        let (names, given_names) = (ended.names, ended.given);
        let own = match tag {
            0 => format!("have equal \"give0 r h v {names} m = agreed r h v {names} m\" {{ rewrite [give0_def, agreed_def, reflexive] }}; unfold_at gave [equal]; assumption"),
            _ => format!("unfold_at gave [give{tag}_def]; unfold [agreed_def]; conjs >> assumption"),
        };
        let calm = "{ assumption | simp }";
        let tables = self.data.filled(&self.addresses());
        let ran = match self.tall {
            true => "apply run0 >> assumption".to_string(),
            false => format!("have face \"meets{tag} (places {ring} h p (p + {n})){tables} (within p (p + {n}) (fetch h)) p\" {{ apply placed{tag} >> assumption }}; unfold_last [meets{tag}_def]; apply face >> assumption"),
        };
        writeln!(self.out, r#"
theorem exact_image: request body
proof
  have len "extent body = {n}" {{ simp [body_def, extent_def] }}
  unfold [request_def]; {invoke}{kind} "{n}" {{ assumption }}{available}
  intro
{views}  have there "installed code_image (within p (p + {n}) (fetch h)) p" {{ apply install_image >> assumption }}
  have ready "need{tag}{tables} R W r h" {{ {need} }}
  have bells "bells (places {ring} h p (p + {n})) p" {{ apply install_bells; assumption }}
  have ran "{action} legal reply {law} (places {ring} h p (p + {n})) (within p (p + {n}) (fetch h)) R W{empty} (Mach r z c p h nf vf) (done{tag} r h)" {{ {ran} }}
  {follow}
  intro; apply acts_leave
  have over "done{tag} r h{later} t" {{ assumption }}
  unfold_at over [done{tag}_def]
  unfold [expected_def]; exists "v"; {given_names}exists "m"; split
  {{ apply loosen "\u. {ends}" {{ assumption }} {{ intro; conjs >> {calm} }} }}
  {{ have gave "give{tag} r h v {names} m{later}" {{ assumption }}; {own} }}
qed"#).unwrap();
    }
}

pub(super) fn acted(text: &str, kernel: Kernel, watch: Option<&str>) -> String {
    let runs = if let Some(watch) = watch {
        format!("notes {watch} legal reply {} Y f R W log", kernel.answer())
    } else {
        format!("acts legal reply {} Y f R W", kernel.answer())
    };
    let script = text
        .replace("!f R W", "!Y f R W")
        .replace("\"f\" \"R\" \"W\"", "\"Y\" \"f\" \"R\" \"W\"")
        .replace("returns f R W", &runs)
        .replace("16 <= j", "19 <= j")
        .replace("16 <= i", "19 <= i")
        .replace("~scratch ", "~passing ")
        .replace("scratch_def", "passing_def, scratch_def, ghost_def")
        .replace("returns  f", "returns f")
        .replace("16  <=", "16 <=")
        .replace("~scratch  ", "~scratch ")
        .replace("passing  ", "scratch ")
        .replace("scratch _def", "scratch_def");
    if let Some(watch) = watch {
        script
            .replace(
                "start_events",
                &format!("notes {watch} legal reply {} Y f R W", kernel.answer()),
            )
            .replace(
                "resume_events",
                &format!("notes {watch} legal reply {} Y f R W", kernel.answer()),
            )
            .replace("acts_lift", "notes_lift")
            .replace("acts_ring", "notes_ring")
            .replace("acts_follow", "notes_follow")
            .replace("acts_leave", "notes_leave")
    } else {
        script
    }
}
