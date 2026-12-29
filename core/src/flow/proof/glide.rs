use super::{place, same, Simulation, Writer, TRY};
use crate::arm::{cell, word, Insn, Lanes, Reg, FRAME, HIGH, SLOT};
use crate::contract::address;
use crate::flow::scan::{limit, Class, Glide};
use crate::flow::{plain, Claim, End, Fact, Names, Node, Slot};
use crate::model::Cmp;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

const BYTES: Reg = 24;
const PART: Reg = 25;
const ALL: Reg = 26;
const ZERO: Reg = 31;
const DUMMY: Reg = 448;
const LETTERS: [&str; 5] = ["a", "b", "c", "d", "e"];
const SPREAD: u64 = u64::MAX / 255;

#[derive(Default)]
struct Carried {
    vars: Vec<String>,
    values: Vec<String>,
    before: Vec<String>,
    after: Vec<String>,
    proofs: Vec<String>,
    given: Vec<String>,
}

struct Rule {
    name: String,
    lead: String,
    at: usize,
    premises: Vec<String>,
    proof: String,
}

fn bare(text: &str) -> &str {
    let inner = text.strip_prefix('(').and_then(|t| t.strip_suffix(')'));
    inner.unwrap_or(text)
}

fn joined(parts: &[String]) -> String {
    let (last, rest) = parts.split_last().expect("a test");
    match rest.is_empty() {
        true => last.clone(),
        false => format!("({}) /\\ {last}", joined(rest)),
    }
}

fn test((op, n): (Cmp, u8), x: &str) -> String {
    match op {
        Cmp::Ne => format!("~({x} = {n})"),
        Cmp::Ge => format!("{n} <= {x}"),
        _ => format!("{x} <= {n}"),
    }
}

fn lane(state: &str, t: Reg, value: &str) -> String {
    format!("(!j. j < 16 ==> {state} (64 + 16 * {t} + j) = {value})")
}

pub(super) fn definition(class: &Class) -> String {
    let key = class.keyed.then(|| "~(x = t)".to_string());
    let tests = class.tests.iter().map(|&t| test(t, "x"));
    let parts = key.into_iter().chain(tests).collect::<Vec<_>>();
    let vars = if class.keyed { "t x" } else { "x" };
    format!("define {} {vars} = ({});\n", class.name(), joined(&parts))
}

struct Step {
    kind: &'static str,
    to: Reg,
    from: [Reg; 2],
    values: [String; 2],
    result: String,
    script: String,
}

fn raw(kind: &str, a: &str, b: &str) -> String {
    match kind {
        "lane_same" => format!("(if {a} = {b} then 255 else 0)"),
        "lane_least" => format!("(if {a} <= {b} then {a} else {b})"),
        "lane_above" => format!("(if {b} < {a} then 255 else 0)"),
        _ => format!("(differ ({a}) {b})"),
    }
}

fn steps(class: &Class, held: &dyn Fn(u8) -> Reg) -> Vec<Step> {
    let x = "g (a + j)";
    let mut out = Vec::new();
    let mut push = |kind, to, from, values: [&str; 2], result: Option<&str>, script: &str| {
        let made = raw(kind, values[0], values[1]);
        out.push(Step {
            kind,
            to,
            from,
            values: values.map(str::to_string),
            result: result.unwrap_or(&made).to_string(),
            script: script.to_string(),
        });
    };
    let mut facts = String::new();
    let mut split = "simp >> arith".to_string();
    let mut whole = String::new();
    let key = class.keyed.then_some(None);
    let tests = key.into_iter().chain(class.tests.iter().copied().map(Some));
    for (i, one) in tests.enumerate() {
        let to = if i == 0 { ALL } else { PART };
        let (reg, text) = match one {
            Some(one) => (held(limit(one)), limit(one).to_string()),
            None => (PART, "e".to_string()),
        };
        let op = one.map_or(Cmp::Ne, |t| t.0);
        let (kind, from, values) = match op {
            Cmp::Ne => ("lane_differ", [BYTES, reg], [x, &text]),
            Cmp::Ge => ("lane_above", [BYTES, reg], [x, &text]),
            _ => ("lane_above", [reg, BYTES], [text.as_str(), x]),
        };
        push(kind, to, from, values, None, "");
        let own = raw(kind, values[0], values[1]);
        let fails = match op {
            Cmp::Ne => format!("({x} = {text})"),
            Cmp::Ge => format!("({x} <= {text})"),
            _ => format!("({text} <= {x})"),
        };
        let rule = match op {
            Cmp::Ne => "differ_zero >> { assumption | arith }",
            _ => "above_zero",
        };
        write!(
            facts,
            "have z{i} \"({own} = 0) = {fails}\" {{ apply {rule} }}; "
        )
        .unwrap();
        let good = one.map_or(format!("~({x} = e)"), |one| test(one, x));
        split = format!("cases \"{fails}\" {{ have b{i} \"({good}) = F\" {{ have u \"~({good})\" {{ intro; arith }}; simp >> arith }}; {split} }} {{ have b{i} \"({good}) = T\" {{ have u \"{good}\" {{ assumption | arith }}; simp >> arith }}; {split} }}");
        if i == 0 {
            whole = own;
        } else {
            let now = format!("(least {whole} {own})");
            push(
                "lane_least",
                ALL,
                [ALL, PART],
                [&whole, &own],
                Some(&now),
                "unfold [least_def]; close",
            );
            whole = now;
        }
    }
    let last = format!(
        "(if {} ({x}) then 0 else 255)",
        class.applied(key.map(|_| "e"))
    );
    let names = (0..class.tests.len() + usize::from(class.keyed)).map(|i| format!("z{i}"));
    let names = names.collect::<Vec<_>>().join(", ");
    let script = format!("have low \"{x} < 256\" {{ apply bytes; assumption }}; {facts}rewrite [least_zero, {names}]; unfold [{}_def]; {split}", class.name());
    push(
        "lane_same",
        ALL,
        [ALL, ZERO],
        [&whole, "0"],
        Some(&last),
        &script,
    );
    out
}

impl Writer<'_> {
    pub(super) fn gliding(&self, k: usize) -> bool {
        let inner = self.flow.blocks[k].loops.last();
        inner.is_some_and(|h| self.flow.glides.contains_key(h))
    }

    pub(super) fn primes(&self, d: Reg) -> bool {
        !self.flow.glides.is_empty() && self.flow.splats().iter().any(|s| s.0 == d)
    }

    pub(super) fn lits(&self, state: &str) -> Vec<(Reg, String)> {
        let splats = self.flow.splats().into_iter();
        let splats = splats.map(|(d, n)| (d - SLOT, n.to_string()));
        splats
            .map(|(t, n)| (t, format!("laned {state} {t} {n}")))
            .collect()
    }

    pub(super) fn lit(&self, m: &Simulation, t: Reg) -> String {
        let near = format!("{{ apply spot{t}{} >> assumption }}", m.tag());
        let split = format!("ifs >> {{ arith | {near} | {{ diffs; arith }} }}");
        format!("{{ assumption | {{ unfold [laned_def]; intro; {{ {near} | {{ {split} }} | {{ rewrite [UPDATE_def]; {{ {near} | {{ {split} }} }} }} }} }} }}")
    }

    fn calm(&self, state: &str, base: &str, low: bool) -> String {
        let link = if self.code.linked {
            "~(j = 30) ==> "
        } else {
            ""
        };
        let low = if low { "~(j = 31) ==> " } else { "" };
        format!("(!j. 16 <= j ==> ~scratch j ==> {link}{low}{state} j = {base} j)")
    }

    fn carried(&self, m: &Simulation, (d, b): (Reg, Reg), next: &str) -> Carried {
        let mut out = Carried::default();
        let rules = m.rules();
        let kept = self.kept();
        let regs = (0..FRAME).filter(|&r| m.held[r as usize] || kept.contains(&r));
        for r in regs.filter(|&r| r != d && r != b) {
            let v = format!("v{r}");
            let text = match m.held[r as usize] {
                true => m.read(r),
                false => cell("r", r),
            };
            out.before.push(format!("{} = {v}", cell("r", r)));
            out.after.push(format!("{} = {v}", cell(next, r)));
            let (rule, at) = match r {
                HIGH.. => ("near_high", r - HIGH),
                SLOT.. => ("near_low", r - SLOT),
                _ => ("near_reg", r),
            };
            out.proofs.push(format!(
                "{{ apply {rule} \"{next}\" \"r\" \"{d}\" \"{b}\" \"{at}\" \"{v}\" >> {{ assumption | arith | {{ left; arith }} | {{ right; arith }} }} }}"
            ));
            out.given.push(format!("{{ {{ rewrite [select_yes, select_no, reflexive{rules}]; {{ arith | simp | assumption }} }} | assumption | arith | simp | {{ simp [UPDATE_def{rules}] >> arith }} }}"));
            out.vars.push(v);
            out.values.push(text);
        }
        let low = self.code.frame > 0 && m.regs[31] != "(r 31)";
        out.before.push(self.calm("r", "s", low));
        out.after.push(self.calm(next, "s", low));
        let rule = match (self.code.linked, low) {
            (true, true) => "near_deep",
            (true, false) => "near_linked",
            (false, true) => "near_lowered",
            (false, false) => "near_saved",
        };
        out.proofs.push(format!("{{ apply {rule} \"{next}\" \"r\" \"{d}\" \"{b}\" >> {{ assumption | {{ left; arith }} | {{ right; arith }} }} }}"));
        out.given.push("{ assumption | { intro; { assumption | { apply saved >> assumption } | { ifs >> { arith | { apply saved >> assumption } } } | { simp [UPDATE_def]; ifs >> { arith | { apply saved >> assumption } } } | STILL } } }".replace("STILL", &m.still(&[], false)).replace("saved", &format!("saved{}", m.tag())));
        out
    }

    fn renew(&mut self, m: &mut Simulation, gone: &[Reg], lits: &[Reg]) {
        m.turn += 1;
        let low = self.code.frame > 0 && m.regs[31] != "(r 31)";
        let tag = m.tag();
        let state = format!("w{}", "'".repeat(m.turn - 1));
        self.line("intro");
        let kept = self.kept();
        for r in 0..FRAME {
            let live = m.held[r as usize] && !gone.contains(&r);
            m.entry[r as usize] = live;
            m.held[r as usize] = live;
            if live {
                let (turn, text) = (m.turn, m.read(r));
                let cell = cell(&state, r);
                self.line(format!(
                    "have g{r}x{turn} \"{cell} = {text}\" {{ assumption }}"
                ));
                continue;
            }
            m.regs[r as usize] = format!("({})", cell(&state, r));
            if kept.contains(&r) {
                let text = same(&state, "r", r);
                self.line(format!("have k{r} \"{text}\" {{ assumption }}"));
            }
        }
        let calm = self.calm(&state, "r", low);
        self.line(format!("have saved{tag} \"{calm}\" {{ assumption }}"));
        for (t, text) in self.lits(&state) {
            if lits.contains(&t) {
                self.noted((&state, &tag), t, &text);
            }
        }
        m.state = state;
        m.rooms.clear();
        m.order.clear();
        m.flags = None;
    }

    pub(super) fn noted(&mut self, (state, tag): (&str, &str), t: Reg, text: &str) {
        let start = 64 + 16 * t;
        let n = text.rsplit(' ').next().unwrap_or_default();
        self.line(format!("have lit{t}{tag} \"{text}\" {{ assumption }}\n  have spot{t}{tag} \"!j. j < 16 ==> {state} ({start} + j) = {n}\" {{ apply laned_spot \"{state}\" \"{t}\" >> {{ assumption | arith }} }}"));
    }

    fn rule(&mut self, rule: &Rule, list: &Carried) {
        let vars = list.vars.iter().map(|v| format!(" {v}"));
        let vars = vars.collect::<String>();
        writeln!(
            self.lemmas,
            "\ntheorem {}: !s{vars}{} f R W r z c p (h:num -> num) nf vf P.\n  {} ==>\n  returns f R W (Mach r z c {} h nf vf) P\nproof\n  intro\n{}qed",
            rule.name,
            rule.lead,
            rule.premises.join(" ==>\n  "),
            place(rule.at),
            rule.proof
        )
        .unwrap();
    }

    pub(super) fn prime(
        &mut self,
        k: usize,
        m: &mut Simulation,
        i: usize,
    ) -> Result<usize, String> {
        let segment = &self.code.segments[&k];
        let (Insn::Stash(d, b), Some(&high)) = (segment.code[i], segment.code.get(i + 1)) else {
            return Err("expected a lane constant".into());
        };
        let splats = self.flow.splats();
        let which = splats.iter().position(|s| s.0 == d);
        let which = which.ok_or("unexpected lane constant")?;
        let (t, n) = (d - SLOT, splats[which].1);
        let done = splats[..which].iter().map(|s| s.0 - SLOT);
        let mut done = done.collect::<Vec<_>>();
        let at = segment.offset + 4 * i;
        let (from, mid, to) = (place(at), place(at + 4), place(at + 8));
        let value = u64::from(n) * SPREAD;
        let list = self.carried(m, (DUMMY, DUMMY), "w");
        let mut premises = vec![
            format!("f {from} = {}", segment.code[i].term()),
            format!("f {mid} = {}", high.term()),
            format!("p + {} < WORD", self.code.own),
            format!("r {b} = {value}"),
        ];
        let fixed = premises.len();
        premises.extend(list.before.clone());
        let mut after = list.after.clone();
        let (old, new) = (self.lits("r"), self.lits("w"));
        let mut kept = Vec::new();
        for &u in &done {
            let find = |all: &[(Reg, String)]| all.iter().find(|l| l.0 == u).cloned();
            premises.push(find(&old).ok_or("missing lane")?.1);
            let text = find(&new).ok_or("missing lane")?.1;
            let value = splats[done.iter().position(|&x| x == u).unwrap_or(0)].1;
            kept.push((text.clone(), format!("{{ apply laned_close; apply lane_keep \"{t}\" \"{u}\" \"w\" \"r\" \"\\j. {value}\" {{ assumption }} {{ arith }} {{ apply laned_open; assumption }} }}")));
            after.push(text);
        }
        after.push(format!("laned w {t} {n}"));
        kept.push((
            format!("laned w {t} {n}"),
            "{ apply laned_close; assumption }".into(),
        ));
        premises.push(format!(
            "(!w. {} ==> returns f R W (Mach w z c {to} h nf vf) P)",
            after.join(" ==> ")
        ));
        let mut proof = String::new();
        writeln!(proof, "  have pc1 \"WADD {from} 4 = {mid}\" {{ apply wadd_small >> arith }}\n  have pc2 \"WADD {mid} 4 = {to}\" {{ apply wadd_small >> arith }}\n  apply lane_prime \"{t}\" \"{b}\" \"{n}\" \"{value}\" \"{mid}\" \"{to}\" {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }} {{ arith }} {{ arith }}\n  intro\n  have near \"near w r {DUMMY} {DUMMY}\" {{ apply near_lane \"{t}\" {{ arith }} {{ arith }} {{ assumption }} }}").unwrap();
        let own = list.after.iter().cloned().zip(list.proofs.iter().cloned());
        for (j, (text, script)) in own.chain(kept).enumerate() {
            writeln!(proof, "  have kept{j} \"{text}\" {script}").unwrap();
        }
        writeln!(proof, "  apply h{} >> assumption", premises.len()).unwrap();
        let name = format!("prime{}{k}", LETTERS[which]);
        let rule = Rule {
            name: name.clone(),
            lead: String::new(),
            at,
            premises,
            proof,
        };
        self.rule(&rule, &list);
        let mut given = format!(" {{ assumption | {{ rewrite [select_yes, select_no, reflexive{}]; {TRY} }} | simp | {{ simp [UPDATE_def] }} }}", m.rules()).repeat(fixed);
        for script in list.given.iter() {
            write!(given, " {script}").unwrap();
        }
        for &u in &done {
            write!(given, " {}", self.lit(m, u)).unwrap();
        }
        let values = list.values.iter().map(|v| format!(" \"{v}\""));
        let values = values.collect::<String>();
        self.line(format!("apply {name} \"r\"{values}{given}"));
        done.push(t);
        self.renew(m, &[], &done);
        Ok(i + 2)
    }

    pub(super) fn sift(&mut self, k: usize, m: &mut Simulation, i: usize) -> Result<usize, String> {
        let End::Branch(Fact(found, ..), ..) = self.flow.blocks[k].end else {
            return Err("unexpected lane scan".into());
        };
        let Node::Scan(memory, region, index, class, key) = self.flow.node(found) else {
            return Err("unexpected lane scan".into());
        };
        let class = self.flow.classes[class].clone();
        let splats = self.flow.splats();
        let held = |n: u8| {
            let spot = splats.iter().find(|s| s.1 == n).expect("placed");
            spot.0 - SLOT
        };
        let steps = steps(&class, &held);
        let code = self.code.segments[&k].code.clone();
        let start = self.code.segments[&k].offset + 4 * i;
        let skip = usize::from(key.is_some());
        let base = steps.len() + 1 + 2 * skip;
        let finish = base - skip;
        let count = base + 5;
        let Some(&Insn::Lanes(Lanes::Quad(_, n, r))) = code.get(i) else {
            return Err("unexpected lane load".into());
        };
        let Some(&Insn::Recall(d, _)) = code.get(i + base + 1) else {
            return Err("unexpected lane count".into());
        };
        let wide = match code.get(i + 1) {
            Some(&Insn::Stash(_, b)) if key.is_some() => b,
            _ => 0,
        };
        let at = |j: usize| place(start + 4 * j);
        let to = at(count);
        let lits = self.lits("r");
        let clean = format!("(\\i. {} (g (a + i)))", class.applied(key.map(|_| "e")));
        let mut list = self.carried(m, (d, d), "w");
        let fixed = splats.iter().map(|s| (s.0 - SLOT, s.1.to_string()));
        let fixed = fixed.collect::<Vec<_>>();
        let mut premises = (0..count)
            .map(|j| format!("f {} = {}", at(j), code[i + j].term()))
            .collect::<Vec<_>>();
        premises.extend([
            format!("p + {} < WORD", self.code.own),
            format!("r {n} + r {r} = a"),
            "a + 16 < WORD".into(),
            "(!j. j < 16 ==> R (a + j))".into(),
            "(!j. j < 16 ==> h (a + j) = g (a + j))".into(),
            "(!j. j < 16 ==> h (a + j) < 256)".into(),
        ]);
        if key.is_some() {
            premises.push(format!("r {wide} = e * {SPREAD}"));
            premises.push("e < 256".into());
        }
        premises.extend(lits.iter().map(|l| l.1.clone()));
        premises.extend(list.before.clone());
        let mut after = list.after.clone();
        after.extend(self.lits("w").into_iter().map(|l| l.1));
        after.push(format!("w {d} = run 16 {clean}"));
        premises.push(format!(
            "(!w z' c' nf' vf'. {} ==> returns f R W (Mach w z' c' {to} h nf' vf') P)",
            after.join(" ==> ")
        ));
        let mut proof = String::new();
        for j in 0..base {
            let (here, next) = (at(j), at(j + 1));
            writeln!(
                proof,
                "  have pc{j} \"WADD {here} 4 = {next}\" {{ apply wadd_small >> arith }}"
            )
            .unwrap();
        }
        let state = |j: usize| match j {
            0 => "r".to_string(),
            2 if skip == 1 => "w".to_string(),
            _ if j > 2 => format!("k{}", "'".repeat(j - 1 - skip)),
            _ => format!("k{}", "'".repeat(j - 1)),
        };
        proof.push_str(
            "  have same0 \"!y. ~(448 <= y /\\ y < 496) ==> r y = r y\" { intro; close }\n",
        );
        for (t, value) in &fixed {
            writeln!(
                proof,
                "  have l{t}x0 \"{}\" {{ apply laned_open; assumption }}",
                lane("r", *t, value)
            )
            .unwrap();
        }
        writeln!(proof, "  have bytes \"!j. j < 16 ==> g (a + j) < 256\" {{ intro; have e \"h (a + j) = g (a + j)\" {{ apply h{}; assumption }}; have l \"h (a + j) < 256\" {{ apply h{}; assumption }}; unfold_at l [e]; assumption }}", count + 5, count + 6).unwrap();
        let mut lanes = fixed.iter().cloned().collect::<BTreeMap<_, _>>();
        let carry = |proof: &mut String, lanes: &BTreeMap<Reg, String>, j: usize, to: Reg| {
            let (new, old) = (state(j), state(j - 1));
            writeln!(proof, "  have same{j} \"!y. ~(448 <= y /\\ y < 496) ==> {new} y = r y\" {{ apply lanes_kept \"{to}\" \"{new}\" \"{old}\" >> {{ assumption | arith }} }}").unwrap();
            for (t, value) in lanes.iter().filter(|l| *l.0 != to) {
                writeln!(proof, "  have l{t}x{j} \"{}\" {{ apply lane_keep \"{to}\" \"{t}\" \"{new}\" \"{old}\" \"\\j. {value}\" {{ assumption }} {{ arith }} {{ assumption }} }}", lane(&new, *t, value)).unwrap();
            }
        };
        let near = "{ assumption }";
        writeln!(
            proof,
            "  apply lane_load \"{BYTES}\" \"{n}\" \"{r}\" \"a\" \"{}\" {near} {near} {near} {near} {near}\n  intro",
            at(1)
        )
        .unwrap();
        carry(&mut proof, &lanes, 1, BYTES);
        let first = "g (a + j)".to_string();
        writeln!(proof, "  have l{BYTES}x1 \"{}\" {{ apply lane_form \"{BYTES}\" \"k\" \"\\j. h (a + j)\" \"\\j. {first}\" {{ assumption }} {{ assumption }} }}", lane("k", BYTES, &first)).unwrap();
        lanes.insert(BYTES, first);
        if key.is_some() {
            writeln!(proof, "  have wide \"k {wide} = e * {SPREAD}\" {{ have same \"k {wide} = r {wide}\" {{ apply same1; intro; arith }}; rewrite [same]; assumption }}\n  apply lane_prime \"{PART}\" \"{wide}\" \"e\" \"e * {SPREAD}\" \"{}\" \"{}\" {near} {near} {near} {near} {{ arith }} {near} {{ close }} {near}\n  intro", at(2), at(3)).unwrap();
            carry(&mut proof, &lanes, 2, PART);
            writeln!(
                proof,
                "  have l{PART}x2 \"{}\" {near}",
                lane(&state(2), PART, "e")
            )
            .unwrap();
            lanes.insert(PART, "e".into());
        }
        for (j, step) in steps.iter().enumerate() {
            let turn = j + 2 + skip;
            let ([x, y], [a, b]) = (&step.from, &step.values);
            let (kind, raw) = (step.kind, raw(step.kind, a, b));
            let limits = match kind {
                "lane_differ" => " { assumption } { intro; arith }",
                _ => "",
            };
            writeln!(proof, "  apply {kind} \"{}\" \"{x}\" \"{y}\" \"\\j. {a}\" \"\\j. {b}\" \"{}\" {near} {near} {near} {near}{limits}\n  intro", step.to, at(turn + skip)).unwrap();
            carry(&mut proof, &lanes, turn, step.to);
            let (new, t) = (state(turn), step.to);
            let script = match step.script.is_empty() {
                true => near.to_string(),
                false => format!("{{ apply lane_form \"{t}\" \"{new}\" \"\\j. {raw}\" \"\\j. {}\" {near} {{ intro; {} }} }}", step.result, step.script),
            };
            writeln!(
                proof,
                "  have l{t}x{turn} \"{}\" {script}",
                lane(&new, t, &step.result)
            )
            .unwrap();
            lanes.insert(t, step.result.clone());
        }
        let last = state(finish);
        writeln!(
            proof,
            "  have flags \"flagged {last} {ALL} {clean}\" {{ apply flags_from; assumption }}"
        )
        .unwrap();
        for j in 1..=5 {
            let spot = if j == 5 { to.clone() } else { at(base + j) };
            writeln!(
                proof,
                "  have at{j} \"{} + {} = {}\" {{ arith }}",
                bare(&at(base)),
                4 * j,
                bare(&spot)
            )
            .unwrap();
        }
        let turns = (1..5).map(|j| format!(" {{ rewrite [at{j}]; assumption }}"));
        let turns = turns.collect::<String>();
        writeln!(proof, "  apply count_nibs \"{ALL}\" \"{d}\" \"{clean}\" \"{to}\" {{ assumption }}{turns} {{ assumption }} {{ arith }} {{ arith }} {{ assumption }}\n  intro").unwrap();
        writeln!(proof, "  have same{} \"!y. ~(448 <= y /\\ y < 496) ==> u y = r y\" {{ apply lanes_kept \"{ALL}\" \"u\" \"{last}\" >> {{ assumption | arith }} }}", finish + 1).unwrap();
        for (t, value) in &fixed {
            writeln!(proof, "  have l{t}x{} \"{}\" {{ apply lane_keep \"{ALL}\" \"{t}\" \"u\" \"{last}\" \"\\j. {value}\" {{ assumption }} {{ arith }} {{ assumption }} }}", finish + 1, lane("u", *t, value)).unwrap();
        }
        let new = state(finish + 1);
        let last = "u";
        writeln!(proof, "  have moved \"!y. ~(y = {d}) ==> {new} y = {last} y\" {near}\n  have both \"!y. ~(y = {d}) ==> ~(y = {d}) ==> {new} y = {last} y\" {{ intro; apply moved; assumption }}\n  have near \"near {new} r {d} {d}\" {{ apply near_count \"{new}\" \"{last}\" {near} {near} }}").unwrap();
        let mut done = 0;
        for (text, script) in list.after.iter().zip(&list.proofs) {
            let text = text
                .replace("dget w ", &format!("dget {new} "))
                .replace("hget w ", &format!("hget {new} "));
            let text = match text.strip_prefix("w ") {
                Some(rest) => format!("{new} {rest}"),
                None => text.replace(" w j", &format!(" {new} j")),
            };
            let script = script.replace("\"w\"", &format!("\"{new}\""));
            writeln!(proof, "  have kept{done} \"{text}\" {script}").unwrap();
            done += 1;
        }
        for (t, value) in &fixed {
            writeln!(proof, "  have kept{done} \"laned {new} {t} {value}\" {{ apply laned_close; apply lane_hold \"{t}\" \"{new}\" \"{last}\" \"{d}\" \"{d}\" \"\\j. {value}\" {near} {{ arith }} {{ arith }} {near} }}").unwrap();
            done += 1;
        }
        writeln!(proof, "  apply h{} >> assumption", premises.len()).unwrap();
        let name = format!("sift{k}");
        let rule = Rule {
            name: name.clone(),
            lead: if skip == 1 { " a g e" } else { " a g" }.into(),
            at: start,
            premises,
            proof,
        };
        self.rule(&rule, &list);
        let (at, room) = (region.0, self.law.signature.room(region));
        let rat = word(at);
        let index = self.flow.show(index, &plain);
        let shown = self.flow.show(memory, &plain);
        let place = address(at, &index);
        let place = bare(&place);
        let mask = self.mask();
        let turn = format!(
            "have turn \"{place} + j = {rat} + ({index} + j)\" {{ arith }}; rewrite [turn]"
        );
        self.line(format!("have fits{i} \"{index} + 16 <= {room}\" {TRY}\n  have end{i} \"{rat} + {room} < WORD\" {{ apply span_end \"{rat}\" \"{room}\" \"h\"; assumption }}\n  have open{i} \"!j. j < 16 ==> R ({place} + j)\" {{ intro; {turn}; apply may_access \"R\" \"{rat}\" \"{room}\" >> {{ assumption | arith }} }}"));
        let now = m.memory.clone();
        let real = self.veiled(&m.deep, &now);
        let clear = match self.tall {
            true => format!("have out \"~H ({rat} + ({index} + j))\" {{ apply clear_at \"H\" \"{rat}\" \"{room}\" >> {{ assumption | arith }} }}; have lift \"{real} ({rat} + ({index} + j)) = {now} ({rat} + ({index} + j))\" {{ apply veil_out; assumption }}; rewrite [lift]; "),
            false => String::new(),
        };
        let equal = match now == shown {
            true if self.tall => format!("{{ intro; {turn}; {clear}close }}"),
            true => "{ intro; close }".to_string(),
            false => format!(
                "{{ intro; {turn}; {clear}apply live_read \"{mask}\" >> {{ assumption | {{ {} }} }} }}",
                self.law.signature.excludes(region)
            ),
        };
        self.line(format!(
            "have equal{i} \"!j. j < 16 ==> {real} ({place} + j) = {shown} ({place} + j)\" {equal}"
        ));
        let whole = match now == "h" {
            true => "assumption".to_string(),
            false => format!("{{ assumption | {{ apply live_span \"{mask}\" \"{rat}\" \"{room}\" \"h\" >> assumption }} }}"),
        };
        self.line(format!("have whole{i} \"ordinary ({rat}) ({room}) {now}\" {{ {whole} }}\n  have octets{i} \"!j. j < 16 ==> {real} ({place} + j) < 256\" {{ intro; {turn}; {clear}apply typed_at \"{rat}\" \"{room}\" >> {{ assumption | arith }} }}"));
        let rules = m.rules();
        let read = format!(" {{ {{ rewrite [select_yes, select_no, reflexive{rules}] }} | arith | simp | {{ simp [UPDATE_def{rules}] }} }}");
        let mut given = " { assumption }".repeat(count + 1) + &read;
        given.push_str(" { arith } { assumption } { assumption } { assumption }");
        let mut extra = String::new();
        if let Some(key) = key {
            let [byte, wide] = [key.byte, key.wide].map(|x| self.flow.show(x, &plain));
            self.line(format!("have small{i} \"{byte} < 256\" {TRY}\n  have spread{i} \"{byte} * {SPREAD} = {wide}\" {{ {{ have low \"MOD ({byte} * {SPREAD}) 18446744073709551616 = {byte} * {SPREAD}\" {{ apply mod_under; arith }}; rewrite [low]; arith }} | arith }}"));
            write!(given, " {{ rewrite [spread{i}];{read} }} {near}").unwrap();
            extra = format!(" \"{byte}\"");
        }
        for (t, _) in &fixed {
            write!(given, " {}", self.lit(m, *t)).unwrap();
        }
        for script in std::mem::take(&mut list.given) {
            write!(given, " {script}").unwrap();
        }
        let values = list.values.iter().map(|v| format!(" \"{v}\""));
        let values = values.collect::<String>();
        self.line(format!(
            "apply {name} \"r\"{values} \"{place}\" \"{shown}\"{extra}{given}"
        ));
        let all = fixed.iter().map(|f| f.0).collect::<Vec<_>>();
        self.renew(m, &[d], &all);
        let text = self.flow.show(found, &plain);
        self.line(format!(
            "have g{d}x{} \"{} {d} = {text}\" {{ assumption }}",
            m.turn, m.state
        ));
        m.regs[d as usize] = text;
        m.held[d as usize] = true;
        m.entry[d as usize] = true;
        Ok(i + count)
    }

    pub(super) fn typed_vars(&self, h: usize) -> String {
        let heaps = self.heaps();
        let vars = self.scope[&h].iter().map(|&p| plain(Slot::Param(p)));
        vars.map(|v| match heaps.contains(&v) {
            true => format!(" ({v}:num -> num)"),
            false => format!(" ({v}:num)"),
        })
        .collect()
    }

    fn moving(&self, glide: &Glide) -> Vec<Claim> {
        let own = self.flow.blocks[glide.header].params[glide.index];
        let known = self.known(glide.header).claims.into_iter();
        known
            .filter(|c| self.flow.claim_scope(c).contains(&own))
            .collect()
    }

    pub(super) fn reach(&self, h: usize, names: Names) -> Option<String> {
        let state = self.behavior.at.get(&h)?;
        let replaced = self.scope[&h]
            .iter()
            .map(|&p| {
                let param = Slot::Param(p);
                (plain(param), names(param))
            })
            .collect::<Vec<_>>();
        let mapping = replaced
            .iter()
            .map(|(x, y)| (x.as_str(), y.clone()))
            .collect();
        Some(crate::module::rename(&mapping, state))
    }

    fn stated(&self, h: usize, claims: &[Claim], names: Names) -> String {
        let all = claims.iter().map(|c| self.flow.announce(c, names));
        all.chain(self.reach(h, names))
            .collect::<Vec<_>>()
            .join(" /\\ ")
    }

    pub(super) fn slides(&mut self) -> Result<(), String> {
        for (_, glide) in self.flow.glides.clone() {
            self.slide(&glide)?;
        }
        Ok(())
    }

    fn slide(&mut self, glide: &Glide) -> Result<(), String> {
        let h = glide.header;
        let (zone, zoned) = self.zone();
        let own = self.flow.blocks[h].params[glide.index];
        let x = plain(Slot::Param(own));
        let moving = self.moving(glide);
        let vars = self.typed_vars(h);
        let mut facts = self.known(h);
        let texts = facts.texts(self.flow, &plain);
        let (admitted, opened) = (self.admitted(), self.opened());
        let (ghosts, frame) = (self.ghosts(), self.given());
        let name = self.flow.classes[glide.class].name();
        let key = glide.key.map(|k| self.flow.show(k.byte, &plain));
        let class = self.flow.classes[glide.class].applied(key.as_deref());
        let memory = self.flow.show(glide.memory, &plain);
        let base = glide.region.0;
        let room = self.flow.show(glide.high, &plain);
        let shifted = |by: String| {
            move |slot: Slot| match slot {
                Slot::Param(p) if p == own => format!("({} + {by})", plain(slot)),
                slot => plain(slot),
            }
        };
        let mut route = vec![glide.last];
        while let Some(&k) = route.last().filter(|&&k| k != h) {
            route.push(self.flow.blocks[k].above.ok_or("unexpected path")?);
        }
        route.reverse();
        let mut lines = Vec::new();
        for &k in &route {
            if let Some(via) = self.flow.blocks[k].via.filter(|_| k != h) {
                let text = self.flow.state(via, &plain);
                lines.push(format!("have way \"{text}\" {TRY}"));
                facts.claims.push(via.into());
            }
            lines.extend(self.opening(k, &mut facts)?);
        }
        let map = self.flow.edges(h).into_iter().find(|e| e.0 == glide.last);
        let map = map.ok_or("missing scalar step")?.1;
        let next = shifted("1".into());
        let raised = self.raised(&moving, &map, &next);
        let goal = self.stated(h, &moving, &next);
        let mut premises = vec![format!("{admitted} R W r h")];
        premises.extend(texts);
        if let Some(begin) = self.behavior.at.get(&h) {
            premises.push(begin.clone());
            let mut from = h;
            for &to in route.iter().skip(1).chain(std::iter::once(&h)) {
                let state = if to == h {
                    self.reach(h, &next)
                } else {
                    self.behavior.at.get(&to).cloned()
                };
                let state = state.ok_or("missing source state in the scan")?;
                let step = self
                    .behavior
                    .step
                    .get(&(from, to))
                    .ok_or("missing source step in the scan")?;
                lines.push(format!("have visit{to} \"{state}\" {{ {step} }}"));
                from = to;
            }
        }
        let mut own_premises = premises.clone();
        own_premises.push(format!("{x} < {room}"));
        own_premises.push(format!("{class} ({memory} {})", address(base, &x)));
        self.out.push_str(&std::mem::take(&mut self.lemmas));
        let lines = lines.iter().map(|l| format!("  {l}\n")).collect::<String>();
        writeln!(self.out, "\ntheorem slide{h}: !{zone}R W{ghosts} (r:num -> num) (h:num -> num){vars}. {} ==> ({goal})\nproof\n  intro\n  have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}\n  have allowed \"{admitted} R W r h\" {{ assumption }}\n  unfold_at allowed [{opened}]\n  have here \"{class} ({memory} {})\" {{ assumption }}\n  unfold_at here [{name}_def]\n{lines}{raised}  conjs >> {TRY}\nqed", own_premises.join(" ==> "), address(base, &x)).unwrap();
        let many = shifted("n".into());
        let every = |n: &str| {
            format!(
                "(!j. j < {n} ==> {class} ({memory} ({} + j)))",
                bare(&address(base, &x))
            )
        };
        let whole = |n: &str, names: Names| {
            let mut all = premises.clone();
            all.push(format!("{x} + {n} <= {room}"));
            all.push(every(n));
            format!(
                "!{zone}R W{ghosts} (r:num -> num) (h:num -> num){vars}. {} ==> ({})",
                all.join(" ==> "),
                self.stated(h, &moving, names)
            )
        };
        let given = |to: Option<&str>| {
            let vars = self.scope[&h].iter().map(|&p| match (to, p == own) {
                (Some(to), true) => format!(" \"{to}\""),
                _ => format!(" \"{}\"", plain(Slot::Param(p))),
            });
            format!("{zoned} \"R\" \"W\"{frame} \"r\" \"h\"") + &vars.collect::<String>()
        };
        let here = format!("({x} + n)");
        let step = |slot: Slot| match slot {
            Slot::Param(p) if p == own => format!("(({} + n) + 1)", plain(slot)),
            slot => plain(slot),
        };
        let rbase = word(base);
        let text = format!(
            "\ntheorem climb{h}: !n. {}\nproof\n  apply num_induct\n  {{ intro; rewrite [add_zero]; conjs >> assumption }}\n  {{ intro\n    have past \"{}\" {{ assumption }}\n    have all \"{}\" {{ assumption }}\n    have before \"({})\" {{ apply past{} >> {{ assumption | arith | {{ intro; apply all; arith }} }} }}{}\n    have here \"{class} ({memory} ({rbase} + {here}))\" {{ have turn \"{rbase} + {here} = {} + n\" {{ arith }}; rewrite [turn]; apply all; arith }}\n    have after \"({})\" {{ apply slide{h}{} >> {{ assumption | arith }} }}\n    have up \"{x} + SUC n = {x} + n + 1\" {{ arith }}\n    rewrite [up]; {{ assumption | {{ conjs >> assumption }} }} }}\nqed",
            whole("n", &many),
            whole("n", &many),
            every("(SUC n)"),
            self.stated(h,&moving, &many),
            given(None),
            if moving.len()+usize::from(self.behavior.at.contains_key(&h)) > 1 {
                "\n    cases before"
            } else {
                ""
            },
            bare(&address(base, &x)),
            self.stated(h,&moving, &step),
            given(Some(&here)),
        );
        self.out.push_str(&text);
        self.out.push('\n');
        Ok(())
    }

    pub(super) fn climbed(&mut self, k: usize) -> Option<String> {
        let (top, glide) = self
            .flow
            .glides
            .iter()
            .find(|(_, g)| k == g.slip || k == g.clean)?;
        let (top, glide) = (*top, glide.clone());
        let zoned = self.zone().1;
        let h = glide.header;
        let params = self.flow.blocks[h].params.clone();
        let tops = self.flow.blocks[top].params.clone();
        let swap = params.iter().copied().zip(tops.iter().copied());
        let swap = swap.collect::<HashMap<_, _>>();
        let own = params[glide.index];
        let at = plain(Slot::Param(tops[glide.index]));
        let found = self.flow.show(glide.found, &plain);
        let n = if k == glide.clean {
            "16".to_string()
        } else {
            found
        };
        let named = |p: usize| plain(Slot::Param(swap.get(&p).copied().unwrap_or(p)));
        let names = |slot: Slot| match slot {
            Slot::Param(p) if p == own => format!("({} + {n})", named(p)),
            Slot::Param(p) => named(p),
            slot => plain(slot),
        };
        let moving = self.moving(&glide);
        let goal = self.stated(h, &moving, &names);
        let parts = if moving.len() + usize::from(self.behavior.at.contains_key(&h)) > 1 {
            "\n  cases climbed"
        } else {
            ""
        };
        let vars = self.scope[&h].iter().map(|&p| format!(" \"{}\"", named(p)));
        let vars = vars.collect::<String>();
        let key = glide.key.map(|k| self.flow.show(k.byte, &plain));
        let class = self.flow.classes[glide.class].applied(key.as_deref());
        let memory = self.flow.show(glide.memory, &plain);
        let spot = address(glide.region.0, &at);
        let frame = self.given();
        Some(format!("have climbed \"({goal})\" {{ apply climb{h} \"{n}\"{zoned} \"R\" \"W\"{frame} \"r\" \"h\"{vars} >> {{ assumption | arith | {{ intro; apply run_each \"16\" \"\\i. {class} ({memory} ({} + i))\"; {{ assumption | arith }} }} }} }}{parts}", bare(&spot)))
    }
}
