use super::call::{reached, swapped, turning};
use super::{answer, cell, plain, touched, Writer, TRY};
use crate::arm::{input, state_index, word, Reg, FUEL};
use crate::flow::{Claim, Node, Slot};
use std::fmt::Write;

struct Array {
    slot: usize,
    bytes: u64,
    at: String,
}

pub(super) struct Wrapper {
    pub before: String,
    pub after: String,
    pub arrive: String,
    pub known: usize,
}

fn choose(turn: usize, count: usize) -> String {
    let last = if turn + 1 == count { "" } else { "left; " };
    "right; ".repeat(turn) + last
}

fn mask(spans: &[String]) -> Option<String> {
    match spans {
        [] => None,
        [one] => Some(format!("({one})")),
        all => {
            let all = all.iter().map(|s| format!("{s} x")).collect::<Vec<_>>();
            Some(format!("(\\x. {})", all.join(" \\/ ")))
        }
    }
}

impl Writer<'_> {
    fn arrayed(&self) -> Vec<Array> {
        let base = self.base();
        let buffers = self.law.signature.placed();
        let own = buffers.filter_map(|b| {
            let slot = b.region.0;
            let at = match self.code.spots.get(&slot)? {
                0 => base.clone(),
                n => format!("({base} + {n})"),
            };
            let bytes = b.fixed? * b.unit.stride;
            Some(Array { slot, bytes, at })
        });
        own.collect()
    }

    pub(super) fn hold(&mut self, tag: usize, ends: &str, names: &str, formals: &str) {
        let base = self.base();
        let (frame, cells) = (self.frame(), self.cells());
        let mut needs = vec![self.law.entry()];
        if !self.top {
            needs.push("r 30 < WORD".into());
        }
        needs.push("r 31 < WORD".into());
        needs.push(format!(
            "roomy {} {base} {}",
            self.guarded_room(),
            self.rest()
        ));
        if self.quiet() {
            needs.push("houses Z H".into());
            needs.push(format!("usable Z Z Z {base} {frame}"));
        }
        needs.push(format!("usable H R W {base} {cells}"));
        needs.push(format!("{base} + {frame} = r 31"));
        needs.push("tame H G".into());
        needs.extend(
            self.arrayed()
                .iter()
                .map(|a| format!("placed ({}) {}", word(a.slot), a.at)),
        );
        for b in self.law.signature.placed() {
            let len = self.law.signature.room(b.region);
            needs.push(format!("clear H ({}) ({len})", word(b.region.0)));
        }
        let mut claims = self.promised();
        if !self.behavior.finish.is_empty() {
            claims.push(self.behavior.finish.clone());
        }
        writeln!(
            self.out,
            r#"
define hold{tag} (H:num -> bool) (G:num -> num){} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};
define yield{tag} (r:num -> num) (h:num -> num) {formals}(after:num -> num) = {};
define over{tag} (H:num -> bool) (G:num -> num) (r:num -> num) (h:num -> num) s = ?{names} m (g:num -> num). settles s (\u. {ends}) (veil H g m) (r 30) /\ still H (r 31) g G /\ yield{tag} r h {names} m;"#,
            self.spots(),
            needs.join(" /\\ "),
            claims.join(" /\\ "),
        )
        .unwrap();
    }

    pub(super) fn wrap(&mut self, tag: usize) -> Result<Wrapper, String> {
        let arrays = self.arrayed();
        let count = arrays.len();
        let base = self.base();
        let (frame, cells, rest) = (self.frame(), self.cells(), self.rest());
        let first = self.flow.order[0];
        let mut out = String::new();
        let mut line = |text: String| {
            out.push_str("  ");
            out.push_str(&text);
            out.push('\n');
        };
        for text in self.raw_grounds() {
            line(text);
        }
        let spans = arrays
            .iter()
            .map(|a| format!("byte_in {} {} x", a.at, a.bytes));
        let area = spans.collect::<Vec<_>>().join(" \\/ ");
        line(format!("obtain \"?A:num -> bool. !x. A x <=> ({area})\" {{ exists \"\\x. {area}\"; intro; rewrite [reflexive] }}"));
        line(format!(
            "have what \"!x. A x <=> ({area})\" {{ assumption }}"
        ));
        let arms = arrays
            .iter()
            .map(|a| format!("{{ have one \"byte_in {} {} x\" {{ assumption }}; unfold_at one [byte_in_def]; arith }}", a.at, a.bytes))
            .collect::<Vec<_>>();
        let split = match arms.as_slice() {
            [one] => one
                .trim_start_matches("{ ")
                .trim_end_matches(" }")
                .to_string(),
            arms => format!("cases both {}", arms.join(" ")),
        };
        line(format!("have member \"!x. A x ==> {base} + {cells} <= x /\\ x < r 31\" {{ intro_as \"x\"; take \"p\"; have both \"{area}\" {{ have on \"A x\" {{ assumption }}; unfold_at on [what]; assumption }}; {split} }}"));
        line(format!("have wide \"!x. {base} <= x ==> x < {base} + {frame} ==> H x /\\ R x /\\ W x\" {{ have mine \"usable H R W {base} {frame}\" {{ assumption }}; unfold_at mine [usable_def]; assumption }}"));
        line("have below \"!x. A x ==> x < r 31\" { intro_as \"x\"; take \"p\"; have m \"BASE + CELLS <= x /\\ x < r 31\" { apply member; assumption }; cases m; assumption }".replace("BASE", &base).replace("CELLS", &cells.to_string()));
        line("have sub \"!x. A x ==> H x\" { intro_as \"x\"; take \"p\"; have m \"BASE + CELLS <= x /\\ x < r 31\" { apply member; assumption }; have each \"H x /\\ R x /\\ W x\" { apply wide >> arith }; cases each; assumption }".replace("BASE", &base).replace("CELLS", &cells.to_string()));
        for (i, a) in arrays.iter().enumerate() {
            let (at, n) = (&a.at, a.bytes);
            line(format!("have in{} \"!x. {at} <= x ==> x < {at} + {n} ==> A x\" {{ intro_as \"x\"; take \"p1\"; take \"p2\"; rewrite [what, byte_in_def]; {}split >> assumption }}", a.slot, choose(i, count)));
        }
        let made = arrays.iter().fold("r".to_string(), |r, a| {
            format!("(UPDATE {r} {} {})", a.slot, a.at)
        });
        line(format!(
            "obtain \"?q:num -> num. q = {made}\" {{ exists \"{made}\"; rewrite [reflexive] }}"
        ));
        line(format!("have made \"q = {made}\" {{ assumption }}"));
        line(
            "obtain \"?e:num -> num. e = veil A G h\" { exists \"veil A G h\"; rewrite [reflexive] }"
                .into(),
        );
        line("have view \"e = veil A G h\" { assumption }".into());
        line(
            "obtain \"?K:num -> bool. K = minus H A\" { exists \"minus H A\"; rewrite [reflexive] }"
                .into(),
        );
        line("have hide \"K = minus H A\" { assumption }".into());
        line("have turned \"veil H G h = veil K G e\" { rewrite [hide, view]; have s \"veil (minus H A) G (veil A G h) = veil H G h\" { apply veil_split; assumption }; rewrite [s] }".into());
        let put = "rewrite [made, UPDATE_def, select_yes, select_no, reflexive]";
        let mut same = (0..self.outer.signature.slots())
            .map(|j| j as Reg)
            .collect::<Vec<_>>();
        same.extend(self.kept());
        same.extend([30, 31]);
        if self.manner.fueled() {
            let words = self.flow.words as Reg;
            same.extend(FUEL..=FUEL + words);
            let streams = self.outer.signature.placed().filter(|b| b.stream());
            let streams = streams.flat_map(|b| [b.region.0, b.region.length()]);
            same.extend(streams.map(input));
        }
        same.sort_unstable();
        same.dedup();
        let mut rules = Vec::new();
        for &j in &same {
            let (now, then) = (cell("q", j), cell("r", j));
            line(format!("have e{j} \"{now} = {then}\" {{ {{ {put} }} | {{ rewrite [made]; simp [UPDATE_def] }} }}"));
            rules.push(format!("e{j}"));
        }
        for a in &arrays {
            line(format!("have e{0} \"q {0} = {1}\" {{ {{ {put} }} | {{ rewrite [made]; simp [UPDATE_def] }} }}", a.slot, a.at));
            rules.push(format!("e{}", a.slot));
        }
        let rules = rules.join(", ");
        let mut away = String::new();
        for a in &arrays {
            write!(away, "have o{0} \"~(j = {0})\" {{ arith }}; ", a.slot).unwrap();
        }
        let gone = arrays.iter().map(|a| format!("o{}, ", a.slot));
        let gone = gone.collect::<String>();
        line(format!("have calm \"!j. 16 <= j ==> q j = r j\" {{ intro_as \"j\"; take \"p\"; {away}rewrite [made, UPDATE_def, {gone}select_no] }}"));
        let buffers = self.outer.signature.placed();
        let buffers = buffers.map(|b| (b.region.0, self.outer.signature.room(b.region)));
        let buffers = buffers.collect::<Vec<_>>();
        for (a, n) in &buffers {
            let ra = word(*a);
            let a = state_index(*a);
            line(format!(
                "have clear{a} \"clear H ({ra}) ({n})\" {{ assumption }}"
            ));
            line(format!("have off{a} \"!x. {ra} <= x ==> x < {ra} + {n} ==> ~A x\" {{ intro_as \"x\"; take \"p1\"; take \"p2\"; intro; have on \"H x\" {{ apply sub; assumption }}; have far \"!x. {ra} <= x ==> x < {ra} + {n} ==> ~H x\" {{ have kept \"clear H ({ra}) ({n})\" {{ assumption }}; unfold_at kept [clear_def]; assumption }}; have no \"~H x\" {{ apply far >> assumption }}; absurd }}"));
            line(format!("have fixed{a} \"!x. {ra} <= x ==> x < {ra} + {n} ==> e x = h x\" {{ intro_as \"x\"; take \"p1\"; take \"p2\"; rewrite [view]; apply veil_out; apply off{a} >> assumption }}"));
            line(format!("have ord{a} \"ordinary ({ra}) ({n}) e\" {{ rewrite [view]; apply veil_ordinary \"H\" >> assumption }}"));
            line(format!("have far{a} \"clear K ({ra}) ({n})\" {{ rewrite [hide]; apply clear_minus; assumption }}"));
        }
        for (i, a) in arrays.iter().enumerate() {
            let (k, at, n) = (a.slot, &a.at, a.bytes);
            line(format!(
                "have seat{k} \"placed {at} {at}\" {{ rewrite [placed_def] }}"
            ));
            line(format!("have use{k} \"usable H R W {at} {n}\" {{ {{ apply usable_part \"H\" \"R\" \"W\" \"{base}\" \"{frame}\" >> {{ assumption | arith }} }} | {{ apply usable_head \"H\" \"R\" \"W\" \"{base}\" \"{frame}\" >> {{ assumption | arith }} }} }}"));
            line(format!("have ord{k} \"ordinary {at} {n} e\" {{ rewrite [view]; apply usable_ordinary \"H\" \"R\" \"W\" {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }} }}"));
            line(format!("have per{k} \"permits R {at} {n} /\\ permits W {at} {n}\" {{ apply usable_permits \"H\"; assumption }}"));
            line(format!("cases per{k}"));
            line(format!("have far{k} \"clear K {at} {n}\" {{ rewrite [hide]; apply clear_array; assumption }}"));
            for (b, m) in &buffers {
                let rb = word(*b);
                line(format!("have gap \"separate ({rb}) ({m}) {at} {n}\" {{ apply usable_separate \"H\" \"R\" \"W\" >> assumption }}"));
            }
            for b in &arrays[..i] {
                line(format!("have gap \"separate {} {} {at} {n}\" {{ unfold [separate_def]; right; right; left; arith }}", b.at, b.bytes));
            }
        }
        line(format!("have cells \"usable K R W {base} {cells}\" {{ rewrite [hide]; apply usable_minus {{ apply usable_head \"H\" \"R\" \"W\" \"{base}\" \"{frame}\" >> {{ assumption | arith }} }} {{ intro_as \"x\"; take \"p1\"; take \"p2\"; intro; have m \"{base} + {cells} <= x /\\ x < r 31\" {{ apply member; assumption }}; arith }} }}"));
        if !self.quiet() {
            line(format!("have under \"roomy K R W {base} {rest}\" {{ rewrite [hide]; apply roomy_minus {{ assumption }} {{ intro_as \"x\"; take \"p1\"; intro; have m \"{base} + {cells} <= x /\\ x < r 31\" {{ apply member; assumption }}; arith }} }}"));
        }
        if self.quiet() {
            line(format!("have beyond \"roomy K H H {base} {rest}\" {{ rewrite [hide]; apply roomy_minus {{ assumption }} {{ intro_as \"x\"; take \"p1\"; intro; have m \"{base} + {cells} <= x /\\ x < r 31\" {{ apply member; assumption }}; arith }} }}"));
            line(format!("have under \"roomy K K K {base} {rest}\" {{ apply roomy_own \"K\" \"H\" \"H\"; assumption }}"));
            line(
                "have house \"houses Z K\" { rewrite [hide]; apply houses_minus; assumption }"
                    .into(),
            );
        }
        line("have mild \"tame K G\" { rewrite [hide]; apply tame_minus; assumption }".into());
        self.flow.params += 2;
        let (old, new) = (self.flow.params - 2, self.flow.params - 1);
        let ends = (
            self.flow.term(Node::Param(old)),
            self.flow.term(Node::Param(new)),
        );
        let names = move |slot: Slot| match slot {
            Slot::Memory => "e".into(),
            Slot::After => "m".into(),
            Slot::Answer(k) => answer(k),
            Slot::Param(p) if p == old => "h".into(),
            Slot::Param(p) if p == new => "w".into(),
            slot => plain(slot),
        };
        let fixed = buffers.iter().map(|b| format!("fixed{}", state_index(b.0)));
        let mut facts = fixed.collect::<Vec<_>>();
        let given = |claim: &Claim| {
            let spot = |b: (usize, _, _)| format!(" \"{}\"", plain(Slot::Param(b.0)));
            claim.bound.map_or(String::new(), spot)
        };
        let mut held = self.known(first).claims;
        held.retain(Claim::is_plain);
        let globals = self.flow.globals.iter().map(|&f| f.into());
        let mut stated = globals.collect::<Vec<Claim>>();
        let later = self.flow.blocks[first].stated.iter();
        stated.extend(later.map(|c| c.1.clone()));
        let mut asked = held.clone();
        for (i, raw) in stated.iter().enumerate() {
            let real = self.flow.recall_claim(raw, ends.0, ends.1);
            asked.extend(Some(real.clone()).filter(Claim::is_plain));
            let swaps = self.swaps_by(raw, &real, &held, &names, &facts)?;
            if swaps.is_empty() {
                continue;
            }
            let known = match raw.is_plain() {
                true => "assumption".to_string(),
                false => format!("apply flat{i}{} >> {TRY}", given(raw)),
            };
            line(format!(
                "have flat{i} \"{}\" {{ {TRY} }}",
                self.flow.announce(&real, &names)
            ));
            line(format!(
                "have need{i} \"{}\" {{ intro; {}{}{known} }}",
                self.flow.announce(raw, &names),
                swaps.join(" "),
                turning(raw, &real, swaps.len())
            ));
        }
        let tables = self.addresses();
        line(format!("have ready \"hold{tag} K G{tables} R W q e\" {{ unfold [hold{tag}_def]; rewrite [{rules}]; conjs >> {TRY} }}"));
        line(format!(
            "have allowed \"hold{tag} K G{tables} R W q e\" {{ assumption }}"
        ));
        line(format!("unfold_at allowed [hold{tag}_def]"));
        if let (Some(was), Some(now)) = (self.manned("r"), self.manned("q")) {
            let room = word(self.law.signature.crew().map_or(0, |r| r.0));
            let next = word(self.law.signature.crew().map_or(0, |r| r.0) + 1);
            line(format!("have e15 \"q 15 = r 15\" {{ {{ {put} }} | {{ rewrite [made]; simp [UPDATE_def] }} }}"));
            line(format!("have filed \"filed q\" {{ have old \"{was}\" {{ assumption }}; unfold_at old [manned_def]; have link \"r 15 < WORD\" {{ apply filed_link; assumption }}; have back \"r 30 < WORD\" {{ apply filed_back; assumption }}; apply filed_same \"r\" {{ assumption }} {{ arith }} {{ arith }} {{ intro; apply calm >> assumption }} }}"));
            line(format!("have manned \"{now}\" {{ apply manned_same \"f\" \"act\" \"J\" \"Q\" \"{room}\" \"{next}\" \"r\" {{ assumption }} {{ assumption }} {{ arith }} {{ arith }} }}"));
        }
        line("rewrite [turned]".into());
        let follow = match self.quiet() {
            true => "calms_weaken",
            false => self.manner.follow(),
        };
        line(format!("apply {follow} \"over{tag} K G q e\""));
        let before = std::mem::take(&mut out);
        let known = self.known(first).texts(self.flow, &plain).len();
        let entries = self.entries(first).len() + self.kept().len();
        let initial = self.start_execution();
        let arrive = format!(
            "{{ apply arrive{first}{initial}{} {{ intro; have calmed \"q j = r j\" {{ apply calm; assumption }}; arith }} {{ assumption | arith }} {{ apply still_same; assumption }} }}",
            " { assumption | arith | simp }".repeat(entries)
        );
        let arrive = match self.sunk() {
            false => arrive,
            true => format!("{{ apply arrive{first}{initial}{} {{ intro; have away \"~(j = 31)\" {{ assumption }}; have calmed \"q j = r j\" {{ apply calm; assumption }}; rewrite [calmed]; simp [UPDATE_def, away] }} {{ rewrite [e31]; simp [UPDATE_def] }} {{ apply still_same; assumption }} }}", " { simp [UPDATE_def] | { simp [UPDATE_def] >> { assumption | arith } } }".repeat(entries)),
        };
        let mut line = |text: String| {
            out.push_str("  ");
            out.push_str(&text);
            out.push('\n');
        };
        let answers = self
            .flow
            .replies()
            .into_iter()
            .map(answer)
            .collect::<Vec<_>>();
        let shown = answers.join(" ");
        let ended = self.ended("u", "q").join(" /\\ ");
        line("intro_as \"t\"; take \"over\"".into());
        line(format!("unfold_at over [over{tag}_def]"));
        line(format!("have down \"?u x1 x2 x3 x4. t = Mach u x1 x2 (q 30) (veil K g m) x3 x4 /\\ {ended}\" {{ apply landed \"t\" \"\\u. {ended}\" \"(veil K g m)\" \"q 30\"; assumption }}"));
        line("cases down".into());
        line(
            "have shape \"t = Mach u x1 x2 (q 30) (veil K g m) x3 x4\" { assumption }".to_string(),
        );
        line("have after \"!j. 16 <= j ==> ~scratch j ==> u j = q j\" { assumption }".into());
        line("have back \"!j. 16 <= j ==> ~scratch j ==> u j = r j\" { intro; have a \"u j = q j\" { apply after >> assumption }; have b \"q j = r j\" { apply calm; assumption }; arith }".into());
        line(format!(
            "have gave \"yield{tag} q e {shown} m\" {{ assumption }}"
        ));
        line(format!("unfold_at gave [yield{tag}_def, {rules}]"));
        let writes = |outer: bool| {
            let law = if outer { self.outer } else { self.law };
            let buffers = law.signature.placed();
            let written = buffers.filter(|b| law.signature.writes(b.region));
            let spans = written.map(|b| {
                let slot = b.region.0;
                let rslot = word(slot);
                match arrays.iter().find(|a| a.slot == slot) {
                    Some(a) => (Some(slot), format!("byte_in {} ({})", a.at, a.bytes)),
                    None => {
                        let len = law.signature.room(b.region);
                        (None, format!("byte_in ({rslot}) ({len})"))
                    }
                }
            });
            spans.collect::<Vec<_>>()
        };
        let (inner, outer) = (writes(false), writes(true));
        let texts = |spans: &[(Option<usize>, String)]| {
            let texts = spans.iter().map(|s| s.1.clone());
            mask(&texts.collect::<Vec<_>>())
        };
        let whole = texts(&inner).unwrap_or_default();
        let part = texts(&outer);
        line(format!("have wrote \"live {whole} e m\" {{ assumption }}"));
        line("unfold_at wrote [view]".into());
        line(format!("have bytes \"!x. A x ==> m x < 256\" {{ apply live_tame \"{whole}\" \"A\" \"G\" \"h\" \"m\" {{ assumption }} {{ intro_as \"x\"; take \"p\"; have soft \"!x. H x ==> G x < 256\" {{ have plainly \"tame H G\" {{ assumption }}; unfold_at plainly [tame_def]; assumption }}; apply soft; apply sub; assumption }} }}"));
        line(
            "obtain \"?w:num -> num. w = veil A h m\" { exists \"veil A h m\"; rewrite [reflexive] }"
                .into(),
        );
        line("have last \"w = veil A h m\" { assumption }".into());
        for (a, n) in &buffers {
            let ra = word(*a);
            let a = state_index(*a);
            line(format!("have after{a} \"!x. {ra} <= x ==> x < {ra} + {n} ==> m x = w x\" {{ intro_as \"x\"; take \"p1\"; take \"p2\"; have s \"veil A h m x = m x\" {{ apply veil_out; apply off{a} >> assumption }}; rewrite [last, s] }}"));
            facts.push(format!("after{a}"));
        }
        let mut turn = 0;
        let mut arms = Vec::new();
        for (array, _) in &inner {
            arms.push(match array {
                Some(slot) => {
                    let lead = part.as_ref().map_or("", |_| "right; ");
                    format!("unfold_at p [byte_in_def]; {lead}apply in{slot} >> assumption")
                }
                None => {
                    turn += 1;
                    format!("left; {}assumption", choose(turn - 1, outer.len()))
                }
            });
        }
        let arms = match arms.as_slice() {
            [one] => one.clone(),
            arms => format!(
                "cases p {{ {} }}",
                arms.iter()
                    .enumerate()
                    .map(|(i, arm)| match inner[i].0 {
                        Some(_) => arm.replace(
                            "unfold_at p [byte_in_def]",
                            &format!(
                                "have p \"{} x\" {{ assumption }}; unfold_at p [byte_in_def]",
                                inner[i].1
                            )
                        ),
                        None => arm.clone(),
                    })
                    .collect::<Vec<_>>()
                    .join(" } { ")
            ),
        };
        let taken = format!(
            "intro_as \"x\"; take \"p\"; have p \"{}\" {{ assumption }}",
            touched(&whole)
        );
        match &part {
            Some(part) => line(format!("have frame \"live {part} h w\" {{ rewrite [last]; apply live_strip \"{part}\" \"{whole}\" \"A\" \"G\" \"h\" \"m\" {{ assumption }} {{ {taken}; have goal \"({}) \\/ A x\" {{ {arms} }}; assumption }} }}", touched(part))),
            None => line(format!("have frame \"w = h\" {{ rewrite [last]; apply live_gone \"{whole}\" \"A\" \"G\" {{ assumption }} {{ {taken}; {arms} }} }}")),
        }
        for (i, (claim, ranged)) in self.pledges().into_iter().enumerate() {
            let real = self.flow.recall_claim(&claim, ends.0, ends.1);
            let swaps = self.swaps_by(&claim, &real, &asked, &names, &facts)?;
            if swaps.is_empty() {
                continue;
            }
            let (open, spot) = match ranged {
                true => ("!j. ", " \"j\"".to_string()),
                false => ("", given(&claim)),
            };
            let known = match claim.is_plain() {
                true => "assumption".to_string(),
                false => {
                    let near = reached(&claim, &real, swaps.len());
                    format!("apply raw{i}{spot} >> {near}")
                }
            };
            let (raw, real) = (
                self.flow.announce(&claim, &names),
                self.flow.announce(&real, &names),
            );
            line(format!("have raw{i} \"{open}{raw}\" {{ {TRY} }}"));
            line(format!("have real{i} \"{open}{real}\" {{ intro; {}have part \"{}\" {{ {known} }}; unfold_at part [{}]; {TRY} }}", swaps.join(" "), self.flow.state(claim.goal, &names), swapped(swaps.len())));
        }
        line("have joined \"veil K g m = veil H (veil A m g) w\" { rewrite [hide, last]; have s \"veil H (veil A m g) (veil A h m) = veil (minus H A) g m\" { apply veil_join; assumption }; rewrite [s] }".into());
        line("have quiet \"still H (r 31) (veil A m g) G\" { have s \"still K (q 31) g G\" { assumption }; unfold_at s [hide, e31]; apply still_join >> assumption }".into());
        let leave = self.manner.leave();
        line(match self.quiet() {
            true => "rewrite [shape, joined]".into(),
            false => format!("rewrite [shape, joined]; apply {leave}"),
        });
        let mut exists = String::new();
        for v in &answers {
            write!(exists, "exists \"{v}\"; ").unwrap();
        }
        if !self.behavior.finish.is_empty() {
            let local = &self.behavior.local;
            line(format!(
                r#"have run "{local} r h {shown} w"
  {{ unfold [{local}_def]; exists "q"; exists "e"; exists "m"; exists "A"
    rewrite [{rules}]
    conjs >> {{ assumption | arith | {{ intro; rewrite [view]; apply veil_out; assumption }} | {{ intro; rewrite [last]; apply veil_out; assumption }} | {{ intro; rewrite [last]; apply veil_in; assumption }} }} }}"#
            ));
        }
        line(format!("unfold [done{tag}_def]; {exists}exists \"w\"; exists \"veil A m g\"; split {{ rewrite [settles_def]; conjs >> {{ assumption | arith | simp }} }}"));
        line(format!("split {{ assumption }} {{ unfold [give{tag}_def]; conjs >> {{ assumption | {{ apply live_frame; assumption }} | {TRY} }} }}"));
        Ok(Wrapper {
            before,
            after: out,
            arrive,
            known,
        })
    }

    fn pledges(&mut self) -> Vec<(Claim, bool)> {
        let special = self.flow.ensures.clone().into_iter();
        let special = special.map(|c| (c, false)).collect::<Vec<_>>();
        if !self.top {
            return special;
        }
        let laws = self.law.laws.iter();
        let laws = laws.filter_map(|o| Some((self.flow.adopt(self.law, o)?, o.range.is_some())));
        laws.chain(special).collect()
    }
}
