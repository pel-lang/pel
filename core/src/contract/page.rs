use super::search::LoopFacts;
use super::{Consequences, Write as _};
use crate::arm::word;
use crate::flow::signed;
use crate::model::Declaration;
use crate::narrow::Narrow;
use crate::parse::Function;

pub const STACK: u64 = 4096;
pub struct Page {
    law: Declaration,
    pair: bool,
}

pub struct Made {
    pub pair: bool,
    stack: Option<u64>,
    signed: bool,
    cleared: bool,
    whole: bool,
}

impl Made {
    pub fn of(source: &str) -> Result<Self, String> {
        let function = crate::parse::parse(source)?.bare();
        let law = crate::model::declare(&function)?;
        Ok(Self {
            pair: !function.others.is_empty(),
            stack: law.signature.stack,
            signed: law.signed(),
            cleared: law.signature.cleared,
            whole: Narrow::arguments(&law.signature, false).is_none(),
        })
    }
}

impl Declaration {
    pub(crate) fn input_obligations(&self) -> impl Iterator<Item = (String, String)> + '_ {
        self.checks.iter().enumerate().map(|(i, check)| {
            self.obligation(
                check,
                &format!("input_{i}"),
                None,
                &Consequences::default(),
                &LoopFacts::default(),
            )
        })
    }

    fn signed(&self) -> bool {
        let whole = [
            self.library.definitions.clone(),
            self.admitted(),
            self.published(&self.clauses()),
        ];
        whole.iter().any(|text| signed::ordered(text))
    }

    pub(crate) fn frame_entry(&self, room: u64) -> Result<String, String> {
        let mut law = self.clone();
        law.signature.stack = Some(room);
        law.signature.cleared = true;
        law.frame_witness().map(|script| law.own(&script))
    }

    fn own(&self, text: &str) -> String {
        let names = crate::module::declared(&self.library.definitions)
            .map(|name| (name, format!("policy_{name}")))
            .collect();
        crate::module::rename(&names, text)
    }
}

impl Page {
    pub fn of(function: &Function) -> Result<Self, String> {
        let bare = function.bare();
        let function = if function.tables.is_empty() {
            function
        } else {
            &bare
        };
        let mut law = crate::model::declare(function)?;
        if law.signature.crew().is_some() {
            return Err("a function with threads cannot be handed on by its declaration".into());
        }
        law.signature.stack = match law.signature.stack {
            None => Some(STACK),
            given => given.filter(|&n| n > 0),
        };
        law.signature.cleared = true;
        Ok(Self {
            law,
            pair: !function.others.is_empty(),
        })
    }

    fn verdict(&self) -> String {
        let (shown, wanted) = match self.pair {
            true => ("shown", "(\\r h answer after. T)"),
            false => ("(\\r h t. T)", "wanted"),
        };
        let room = self.law.signature.stack.unwrap_or(0);
        match self.law.signature.beside.all.is_empty() {
            true => format!("viable asked /\\ covered 18 asked {shown} {wanted} {room} image"),
            false => format!("viable asked /\\ (!p. covered_at p 18 (asked_here p) {shown} {wanted} {room} image)"),
        }
    }

    fn second(&self) -> &'static str {
        match self.pair {
            true => "(answer1:num) ",
            false => "",
        }
    }

    pub fn window(&self) -> Result<String, String> {
        self.render(None, None, str::to_owned)
            .map(|(policy, _)| policy)
    }

    pub fn write(&self, made: Option<&Made>) -> Result<(String, Option<String>), String> {
        let narrow = Narrow::arguments(&self.law.signature, false);
        self.render(made, narrow, |text| self.law.own(text))
    }

    fn render(
        &self,
        made: Option<&Made>,
        narrow: Option<Narrow>,
        names: impl Fn(&str) -> String,
    ) -> Result<(String, Option<String>), String> {
        let law = &self.law;
        let second = self.second();
        let mut policy = names(&law.library.definitions);
        writeln!(
            policy,
            "define asked (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {};
define wanted (r:num -> num) (h:num -> num) (answer:num) {second}(after:num -> num) = {};
define available = ?r h. asked (\\i. T) (\\i. T) r h;",
            names(&law.admitted()),
            names(&law.published(&law.clauses()))
        )
        .unwrap();
        let mut proof = String::new();
        let mut terms = vec!["available".to_string()];
        let mut known = vec!["callable_def".to_string(), "witness_request".to_string()];
        for (i, (demand, steps)) in law.input_obligations().enumerate() {
            let name = format!("input_{i}");
            policy.push_str(&demand);
            proof.push_str(&steps);
            terms.push(format!("obligation_{name}"));
            known.push(format!("fact_{name}"));
        }
        for (i, (h, g)) in law.signature.twins.iter().enumerate() {
            writeln!(
                policy,
                "define met{i} = ?r h. asked (\\i. T) (\\i. T) r h /\\ ({}) = ({});",
                word(*g),
                word(*h)
            )
            .unwrap();
            terms.push(format!("met{i}"));
            known.push(format!("witness_met{i}"));
        }
        writeln!(policy, "define callable = {};", terms.join(" /\\ ")).unwrap();
        if let Some(narrow) = &narrow {
            policy = narrow.widened(&policy, second);
        }
        if self.pair {
            policy.push_str(
                "primrec policy_second: (!r z c p h nf vf w. policy_second (Mach r z c p h nf vf) w <=> r 1 = w);
define shown (r:num -> num) (h:num -> num) t = ?v w m. observed t 18 r v m /\\ policy_second t w /\\ wanted r h v w m;\n",
            );
        }
        let callable = match narrow {
            Some(_) => "available /\\ callable",
            None => "callable",
        };
        if !law.signature.beside.all.is_empty() {
            policy.push_str(&law.signature.beside.defined("policy_", "asked"));
        }
        writeln!(
            policy,
            "define policy image = {callable} /\\ {};",
            self.verdict()
        )
        .unwrap();
        let Some(made) = made else {
            return Ok((policy, None));
        };
        if made.cleared {
            return Err("a function with 'cleared' cannot keep a contract file yet: it clears its stack where a signal handler may write. Leave out 'cleared', or give the recipient the source".into());
        }
        let room = law.signature.stack.unwrap_or(0);
        if let Some(used) = made.stack.filter(|&n| n > room) {
            return Err(format!(
                "the source uses up to {used} bytes of stack, the contract allows {room}: write 'stack {used}' there"
            ));
        }
        proof.push_str(&law.own(&law.witness("witness_request", "available", "asked", 0)?));
        for (i, &pair) in law.signature.twins.iter().enumerate() {
            let names = [&*format!("witness_met{i}"), &format!("met{i}"), "asked"];
            proof.push_str(&law.own(&law.witness_with(Some(pair), names, 0)?));
        }
        if narrow.is_some() {
            proof = Narrow::outside(&proof);
        }
        proof.push_str(&self.join(made, narrow.as_ref(), &known.join(", ")));
        Ok((policy, Some(proof)))
    }

    fn join(&self, made: &Made, narrow: Option<&Narrow>, known: &str) -> String {
        let law = &self.law;
        let page = narrow;
        let narrow = narrow.filter(|_| !made.whole);
        let whole = page.is_some() && made.whole;
        let room = law.signature.stack.unwrap_or(0);
        let ordered = if made.signed { ", up_def" } else { "" };
        let all = crate::module::declared(&law.library.definitions)
            .map(|name| format!("policy_{name}_def, {name}_def"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut out = String::new();
        let mut same = Vec::new();
        for (name, formals) in &law.library.functions {
            writeln!(out, "theorem same_{name}: !{formals}. policy_{name} {formals} = {name} {formals}\nproof intro; unfold [{all}{ordered}] >> simp qed").unwrap();
            same.push(format!("same_{name}"));
        }
        let expand = match same.is_empty() {
            true => String::new(),
            false => format!("rewrite [{}]; ", same.join(", ")),
        };
        same.insert(0, "asked_def".into());
        let mut given = same.join(", ");
        if whole {
            given.push_str(&format!(
                ", policy_bounded_def, asked_low_def, {}",
                Narrow::seats()
            ));
        }
        let lowers = match whole {
            true => format!(", wanted_low_def, {}", Narrow::seats()),
            false => String::new(),
        };
        let settle = "assumption | arith | simp | { intro; { arith | close } }";
        let used = made.stack.unwrap_or(0);
        let deeper = match used == room {
            true => "{ apply permits_level; assumption } | ".to_string(),
            false => {
                let rules = ["ordinary", "separate"].map(|rule| {
                    format!("{{ apply shallow_{rule} \"{room}\" >> {{ assumption | arith }} }} | ")
                });
                format!("{{ apply permits_beneath \"{room}\" >> {{ assumption | arith }} }} | {{ apply permits_aside \"{room}\" >> {{ assumption | arith }} }} | {}", rules.concat())
            }
        };
        let (rest, wider) = match made.stack {
            None => ("y", "intro; simp".to_string()),
            Some(_) if used == room => ("rest", "assumption".into()),
            Some(_) => (
                "rest",
                format!("apply shallow_frame \"{used}\" >> {{ assumption | arith }}"),
            ),
        };
        let trimmed = |side: char, top: &str| {
            format!("(off_stack {side} (DIFF ({top}) {room}) (DIFF ({top}) {used}))")
        };
        let (inside, outside) = (trimmed('R', "r 31"), trimmed('W', "r 31"));
        let framed = match room {
            0 => String::new(),
            _ => format!("exists \"{rest}\"; {expand}split {{ {wider} }}\n  "),
        };
        let expand = if room == 0 { expand } else { String::new() };
        let (second, title) = match self.pair {
            true => ("(z:num) ", "agreed r h x z y"),
            false => ("", "laws r h x y"),
        };
        let law_def = if self.pair { "agreed_def" } else { "laws_def" };
        let low = if narrow.is_some() { "_low" } else { "" };
        let title = match self.pair {
            true => title.to_string(),
            false => title.replace("laws", &format!("laws{low}")),
        };
        let law_def = match self.pair {
            true => law_def.to_string(),
            false => format!("laws{low}_def"),
        };
        let given = given.replace("asked_def", &format!("asked{low}_def"));
        let words = "(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num)";
        if let Some(narrow) = page.filter(|_| whole) {
            out.push('\n');
            out.push_str(&narrow.raised());
        }
        let wanted = match self.pair {
            true => "r h x z y",
            false => "r h x y",
        };
        writeln!(
            out,
            r#"
theorem page_in: !{words}. asked{low} R W r h ==> admitted{low} {inside} {outside} r h
proof intro; unfold_at h1 [{given}{ordered}]; unfold [admitted{low}_def{ordered}]; conjs >> {{ {deeper}{settle} }} qed

theorem page_room{low}: !{words}. asked{low} R W r h ==> {room} <= r 31 /\ permits W (DIFF (r 31) {room}) {room}
proof intro; unfold_at h1 [{given}{ordered}]; split {{ assumption | arith }} {{ assumption | apply permits_none }} qed

theorem page_out: !{words} (x:num) {second}(y:num -> num). asked{low} R W r h ==> {title} ==> wanted{low} {wanted}
proof
  intro; unfold_at h1 [{given}{ordered}]; unfold_at h2 [{law_def}{ordered}]; unfold [wanted{low}_def{lowers}]; {framed}{expand}conjs >> {{ {settle}{} }}
qed"#,
            law.exhibit()
        )
        .unwrap();
        let (reach, back) = match narrow {
            None => ("apply page_in; assumption".to_string(), String::new()),
            Some(narrow) => {
                out.push('\n');
                out.push_str(&narrow.lifted());
                let low = |side: char| trimmed(side, "lowered r 31");
                writeln!(
                    out,
                    r#"
theorem page_top: !(r:num -> num). lowered r 31 = r 31
proof intro; apply lowered_kept; arith qed

theorem page_wide: !{words}. asked R W r h ==> admitted {inside} {outside} r h
proof
  intro; unfold_at h1 [asked_def, policy_bounded_def, same_lowering]; unfold [admitted_def, bounded_def]
  have inner "admitted_low {} {} (lowered r) h" {{ apply page_in; assumption }}
  unfold_at inner [page_top]
  conjs >> assumption
qed

theorem page_room: !{words}. asked R W r h ==> {room} <= r 31 /\ permits W (DIFF (r 31) {room}) {room}
proof
  intro; unfold_at h1 [asked_def, policy_bounded_def, same_lowering]
  have inner "{room} <= lowered r 31 /\ permits W (DIFF (lowered r 31) {room}) {room}" {{ apply page_room_low "R" "W" "lowered r" "h"; assumption }}
  unfold_at inner [page_top]
  split >> assumption
qed"#,
                    low('R'),
                    low('W')
                )
                .unwrap();
                (
                    "apply page_wide; assumption".into(),
                    "unfold [wanted_def]; rewrite [same_lowering]; ".into(),
                )
            }
        };
        let (inner, laws) = match narrow {
            Some(_) => (", expected_low_def", ", laws_def"),
            None => ("", ""),
        };
        let keep = match narrow {
            Some(_) => "apply same_keeping \"t\" \"16\" \"18\" \"lowered r\" \"r\" \"v\" \"m\" >> { assumption | arith | { intro; apply lowered_kept; assumption } }",
            None => "apply same_keeping \"t\" \"16\" \"18\" \"r\" \"r\" \"v\" \"m\" >> { assumption | arith | { intro; simp } }",
        };
        let asked = match narrow {
            Some(_) => {
                "have inner \"asked_low R W (lowered r) h\" { unfold_at h2 [asked_def, same_lowering]; assumption }\n    "
            }
            None => "",
        };
        let lawful = match made.stack {
            None => "",
            Some(_) => "have lawful \"promises 16 laws r h t\" { unfold_at h4 [promises_def]; unfold [promises_def]; exists \"v\"; exists \"m\"; split { assumption } { rewrite [same]; assumption } }\n    clear h4; have h4 \"promises 16 laws r h t\" { assumption }\n    ",
        };
        let tail = match self.pair {
            true => format!(
                r#"{asked}unfold_at h3 [expected_def{inner}]
    have kept "observed t 18 r v m" {{ {keep} }}
    split {{ unfold [shown_def]; exists "v"; exists "also1"; exists "m"; split {{ assumption }}
      split {{ rewrite [same_second]; assumption }}
      {back}apply page_out "R" "W" >> assumption }}
    unfold [promises_def]; exists "v"; exists "m"; split >> {{ assumption | simp }}"#
            ),
            false => format!(
                r#"split {{ simp }}
    {asked}{lawful}unfold_at h4 [promises_def{laws}]; unfold [promises_def]; exists "v"; exists "m"; split {{ apply same_keeping "t" "16" "18" "r" "r" >> {{ assumption | arith | {{ intro; simp }} }} }}
    {back}apply page_out "R" "W" >> assumption"#
            ),
        };
        if self.pair {
            out.push_str("\ntheorem same_second: !t w. policy_second t w = second t w\nproof apply mach_induct; intro; simp [policy_second_def, second_def] qed\n");
        }
        let (callable, live) = match page {
            Some(_) => (
                format!("split {{ apply witness_all }}; split {{ simp [{known}] }}"),
                "witness_all",
            ),
            None => (format!("split {{ simp [{known}] }}"), "witness_request"),
        };
        let (demand, base, laws, moves) = match (made.stack, self.pair) {
            (None, _) => (
                "never_moves_sp image ==> ",
                "apply covered_still { assumption | { apply allow_tables; assumption } } { assumption } }; clear h2",
                "laws",
                " { unfold [body_def]; repeat { apply never_moves_word { compute [moves_sp_def, word_def] } }; apply never_moves_end }",
            ),
            (_, false) => ("", "unfold_at h1 [request_def]; assumption }", "agreed", ""),
            (_, true) => ("", "unfold_at h1 [request_def]; assumption }", "(\\r h answer after. T)", ""),
        };
        let beside = &law.signature.beside;
        let held = (0..beside.all.len()).map(|k| format!(", same_held{k}"));
        let held = held.collect::<String>();
        let far = !beside.all.is_empty();
        let base = match far {
            true => "unfold_at h1 [request_def]; apply h1 }".to_string(),
            false => base.to_string(),
        };
        let (at, place, inner, given) = match far {
            true => ("_at", "p ", "(admitted_here p)", "\"p\" "),
            false => ("", "", "admitted", ""),
        };
        let enter = if far { "intro; " } else { "" };
        let within = match far {
            true => format!("have whole \"asked_here p R W r h\" {{ assumption }}; clear h2; unfold_at whole [asked_here_def, policy_beside_def{held}]; have h2 \"asked R W r h\" {{ assumption }}; "),
            false => String::new(),
        };
        let reach = match far {
            true => format!("have in_here \"admitted {inside} {outside} r h\" {{ {reach} }}; unfold [admitted_here_def, beside_def]; conjs >> {{ assumption | {{ apply beside_off {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }} }} }}"),
            false => reach,
        };
        let same = match far {
            true => (0..beside.all.len()).map(|k| format!("theorem same_held{k}: policy_held{k} = held{k}\nproof simp [held{k}_def, policy_held{k}_def] qed\n")).collect::<String>(),
            false => String::new(),
        };
        writeln!(
            out,
            r#"
{same}
theorem instance: !image. guaranteed image ==> {demand}policy image
proof
  intro; unfold_at h1 [guaranteed_def]; unfold [policy_def]; {callable}
  split {{ unfold [viable_def]; note live {live}; unfold_at live [available_def]; exists "r"; exists "h"; assumption }}
  {enter}have base "covered{at} {place}16 {inner} expected {laws} {used} image" {{ {base}
  apply covered_deeper{at} {given}"16" "{inner}" "expected" "{laws}" "{used}" {{ assumption }} {{ arith }}
  {{ intro; {within}have small "{room} <= r 31 /\ permits W (DIFF (r 31) {room}) {room}" {{ apply page_room "R" "W" "r" "h"; assumption }}; cases small; split {{ assumption }}; split {{ assumption }}; {reach} }}
  {{ intro
    {within}{tail} }}
qed

theorem applies: policy body
proof apply instance {{ apply delivered }}{moves} qed"#
        )
        .unwrap();
        out
    }
}
