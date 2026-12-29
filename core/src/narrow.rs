use crate::arm::{bytes, input, Insn, Reg};
use crate::flow::{File, Unit};
use crate::model::{Signature, Width};
use crate::parse::Function;
use std::collections::HashMap;
use std::fmt::Write;

const INNER: [&str; 13] = [
    "admitted",
    "expected",
    "request",
    "possible",
    "laws",
    "guaranteed",
    "offered",
    "safe_steps",
    "definition_ok",
    "source_valid",
    "public_valid",
    "body",
    "exact_image",
];

pub(crate) struct Still {
    pub law: String,
    room: String,
}

impl Still {
    pub(crate) fn of(text: &str) -> Option<Self> {
        let rest = text.split_once("covered 16 admitted expected ")?.1;
        let (law, rest) = match rest.strip_prefix(FREELY) {
            Some(rest) => (FREELY, rest),
            None => ("agreed", rest.strip_prefix("agreed")?),
        };
        let room = rest.trim_start().split(' ').next()?;
        Some(Self {
            law: law.into(),
            room: room.into(),
        })
    }

    fn outer(&self) -> &str {
        match self.law == FREELY {
            true => FREELY,
            false => "agreed_all",
        }
    }

    pub(crate) fn reference(&self, lowered: &str) -> String {
        let (law, room) = (self.outer(), &self.room);
        let named = match law == FREELY {
            true => String::new(),
            false => format!("define agreed_all (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = agreed ({lowered}) h answer after;\n"),
        };
        format!("{named}define request image = covered 16 admitted expected {law} {room} image;\n")
    }

    pub(crate) fn told(text: &str, reference: &str) -> Option<String> {
        let open = "unfold [offered_def, guaranteed_def, request_def]; intro\n  assumption\nqed";
        let same = match Self::of(reference).is_some_and(|claim| claim.law == FREELY) {
            true => "",
            false => "theorem same_all: !r h answer after. laws r h answer after = agreed_all r h answer after\nproof intro; rewrite [laws_def, laws_low_def, agreed_all_def, agreed_def, reflexive] qed\n\n",
        };
        text.contains(open)
            .then(|| format!("{same}theorem public_valid: offered\nproof\n  {open}\n\n"))
    }

    pub(crate) fn exact(&self, size: usize, words: usize, low: [&str; 3], result: &str) -> String {
        let [low, bound, enter] = low;
        let (law, outer) = (&self.law, self.outer());
        let open = match outer == FREELY {
            true => "",
            false => "unfold [agreed_all_def]; ",
        };
        format!(
            r#"
theorem exact_image: request body
proof
  have made "body = join front body_low" {{ simp [body_def, front_def, body_low_def, join_def] }}
  unfold [request_def]; rewrite [made]
  note done exact_image_low; unfold_at done [request_low_def]
  apply covered_fronted "{size}" "{low}" "{bound}" "front_code" "front" "16" "admitted_low" "expected_low" "{law}"
  {{ simp [front_def, extent_def] }}
  {{ simp [front_code_def, size_def] }}
  {{ {KEPT} }}
  {{ intro; unfold_at h2 [aligned_def]; unfold [aligned_def]; exists "k + {words}"; arith }}
  {{ apply front_loaded }}
  {{ intro; apply lowered_link }}
  {{ intro; apply lowered_top }}
  {{ intro; apply front_steps >> assumption }}
  {{ assumption }}
  {{ intro; unfold_at h2 [admitted_def]
    have inside "{enter}" {{ assumption }}
    have parts "{enter}" {{ assumption }}
    unfold_at parts [admitted_low_def, lowered_top]
    split {{ assumption }}; split {{ assumption }}; split {{ assumption }}
    split {{ {{ assumption | {{ unfold_at h2 [bounded_def]; unfold [bounded_def]; conjs >> {{ assumption | {{ apply permits_above; assumption }} }} }} }} }} {{ assumption }} }}
  {{ intro; split {{ unfold [expected_def]; assumption }} {{ {result} >> {{ assumption | arith | {{ intro; {open}{{ assumption | simp }} }} | {{ intro; apply lowered_most >> assumption }} }} }} }}
qed"#
        )
    }
}

pub(crate) fn steps(text: &str, kind: &str) -> Result<String, String> {
    let start = format!("apply certify{kind} {{");
    let after = text.rsplit_once(&start).ok_or("missing public promise")?.1;
    let steps = after.rsplit_once("} { assumption }\nqed\n\ntheorem source_valid");
    Ok(Narrow::inner(steps.ok_or("missing public promise")?.0))
}

pub(crate) const ASKED: &str = "define guaranteed image = request image;";
const SEATS: [usize; 10] = [0, 1, 2, 3, 4, 5, 6, 7, 30, 31];
const FREELY: &str = "(\\r h answer after. T)";
const KEPT: &str =
    "simp [front_code_def, all_keep_sp_def, keeps_sp_def, akeeps_sp_def, vkeeps_sp_def, wkeeps_sp_def]";

pub struct Narrow {
    words: Vec<(Reg, u8)>,
    data: bool,
    extended: Vec<(Reg, u8, bool)>,
}

pub(crate) fn small(signature: &Signature) -> Vec<(Reg, u8)> {
    Narrow::arguments(signature, false).map_or_else(Vec::new, |n| n.words)
}

pub fn named(signature: &Signature) -> Vec<&str> {
    let all = signature.scalars.iter().filter(|s| !s.shade());
    let all = all.filter(|s| bits(s.width).is_some());
    all.map(|s| s.name.as_str()).collect()
}

fn bits(width: Width) -> Option<u8> {
    match width {
        Width::Bool | Width::Byte | Width::Enum(_) => Some(8),
        Width::Half => Some(16),
        Width::Long => Some(32),
        Width::Word | Width::Vector(_) | Width::Signed(_) => None,
    }
}

impl Narrow {
    pub fn of(function: &Function) -> Result<Option<Self>, String> {
        let found = Self::arguments(&function.signature, !function.tables.is_empty());
        if found.is_some() && function.effects {
            return Err("a public function with io takes its numbers as usize".into());
        }
        Ok(found)
    }

    pub(crate) fn arguments(signature: &Signature, data: bool) -> Option<Self> {
        let scalars = signature.scalars.iter().filter(|v| !v.shade());
        let words = scalars.filter_map(|v| bits(v.width).map(|n| (input(v.slot), n)));
        let words = words.collect::<Vec<_>>();
        let known = signature.extended.iter().filter_map(|(name, sign)| {
            let own = signature.scalars.iter().find(|v| v.name == *name)?;
            Some((input(own.slot), bits(own.width)?, *sign))
        });
        let extended = known.collect();
        (!words.is_empty()).then_some(Self {
            words,
            data,
            extended,
        })
    }

    fn lowered(&self) -> String {
        self.words.iter().fold("r".to_string(), |rest, (r, n)| {
            format!("(UPDATE {rest} {r} (MOD (r {r}) {}))", 1u64 << n)
        })
    }

    fn bounded(&self) -> String {
        let all = self.words.iter().map(|(r, _)| format!("r {r} < WORD"));
        all.collect::<Vec<_>>().join(" /\\ ")
    }

    fn calm(&self) -> String {
        let small = self.words.iter().map(|(r, n)| {
            let most = 1u64 << n;
            format!(
                r#"  have small{r} "r {r} < {most}" {{ assumption | arith }}
  have same{r} "MOD (r {r}) {most} = r {r}" {{ apply mod_small; assumption }}
  have kept{r} "UPDATE r {r} (MOD (r {r}) {most}) = r" {{ apply keep_same; assumption }}
"#
            )
        });
        let small = small.collect::<String>();
        let names = self.words.iter().map(|(r, _)| format!("kept{r}"));
        let names = names.collect::<Vec<_>>().join(", ");
        format!("{small}  have calm \"lowered r = r\" {{ rewrite [lowered_def, {names}, reflexive] }}\n")
    }

    pub(crate) fn outside(text: &str) -> String {
        let names = [
            "asked",
            "wanted",
            "available",
            "policy",
            "instance",
            "applies",
        ];
        let names = names.iter().map(|&n| (n, format!("{n}_low")));
        let names = names.collect::<HashMap<_, _>>();
        crate::module::rename(&names, &Self::inner(text))
    }

    pub(crate) fn policy(&self, text: &str, saved: u8) -> String {
        let text = self.widened(text, "");
        format!(
            "{text}define policy image = available /\\ callable /\\ complete {saved} asked wanted image;\n"
        )
    }

    pub(crate) fn widened(&self, text: &str, second: &str) -> String {
        let more = if second.is_empty() { "" } else { "answer1 " };
        let (lowered, bounded) = (self.lowered(), self.bounded() + &self.duties());
        let text = Self::outside(text);
        format!(
            "{text}
define policy_lowered (r:num -> num) = {lowered};
define policy_bounded (r:num -> num) = {bounded};
define asked (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = policy_bounded r /\\ asked_low R W (policy_lowered r) h;
define wanted (r:num -> num) (h:num -> num) (answer:num) {second}(after:num -> num) = wanted_low (policy_lowered r) h answer {more}after;
define available = ?r h. asked (\\i. T) (\\i. T) r h;
"
        )
    }

    pub(crate) fn restrict(&self, saved: u8) -> String {
        let calm = self.calm();
        let calm = calm.replace("lowered", "policy_lowered");
        let calm = calm.replace("mod_small", "import_small");
        let calm = calm.replace("keep_same", "import_same");
        format!(
            r#"
theorem import_small: !x n. x < n ==> MOD x n = x
proof intro; apply arith_mod "x" "n" "0" "x" >> arith qed

theorem import_same: !(r:num -> num) k v. v = r k ==> UPDATE r k v = r
proof
  intro; ext; simp [UPDATE_def]
  cases "x = k" {{ rewrite [h2, h1]; simp }} {{ ifs >> simp }}
qed

theorem import_calm: !(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num). import_input R W r h ==> policy_lowered r = r /\ policy_bounded r
proof
  intro; unfold_at h1 [import_input_def]
{calm}  split {{ assumption }} {{ unfold [policy_bounded_def, WORD_def]; conjs >> arith }}
qed

theorem restrict: !image. import_outer image ==> import_policy image
proof
  intro; unfold_at h1 [import_outer_def]; unfold [import_policy_def]
  split {{ assumption }}
  have whole "complete {saved} import_asked import_wanted image" {{ assumption }}
  unfold_at whole [complete_def]
  apply replace_contract "import_asked" "\r h t. T" "import_wanted"
  {{ assumption }}
  {{ have known "import_callable" {{ assumption }}; unfold_at known [import_callable_def]
    have live "available_low" {{ assumption }}; unfold_at live [available_low_def]
    unfold [viable_def]; exists "r"; exists "h"; assumption }}
  {{ intro; have both "policy_lowered r = r /\ policy_bounded r" {{ apply import_calm "R" "W" "r" "h"; assumption }}
    cases both; unfold [import_asked_def]; split {{ assumption }} {{ rewrite [h7]; assumption }} }}
  {{ intro; have both "policy_lowered r = r /\ policy_bounded r" {{ apply import_calm "R" "W" "r" "h"; assumption }}
    cases both; unfold_at h7 [import_wanted_def, h8]; assumption }}
qed
"#
        )
    }

    fn duties(&self) -> String {
        let all = self.extended.iter().map(|&(r, size, sign)| {
            let low = format!("MOD (r {r}) {}", 1u64 << 32);
            let small = format!("{low} < {}", 1u64 << size);
            match sign {
                true => {
                    let least = (1u64 << 32) - (1u64 << (size - 1));
                    format!(" /\\ ({} <= {low} ==> {least} <= {low})", 1u64 << size)
                }
                false => format!(" /\\ {small}"),
            }
        });
        all.collect()
    }

    pub(crate) fn seats() -> String {
        let all = SEATS.iter().map(|r| format!("seat{r}"));
        all.collect::<Vec<_>>().join(", ")
    }

    pub(crate) fn raised(&self) -> String {
        let seats = SEATS.iter().map(|&r| {
            let size = self.words.iter().find(|w| usize::from(w.0) == r);
            let value = size.map_or(format!("r {r}"), |w| format!("MOD (r {r}) {}", 1u64 << w.1));
            format!("theorem seat{r}: !(r:num -> num). policy_lowered r {r} = {value}\nproof intro; simp [policy_lowered_def, UPDATE_def] qed\n\n")
        });
        let seats = seats.collect::<String>();
        let calm = self.calm().replace("lowered", "policy_lowered");
        format!(
            r#"{seats}theorem mod_small: !x n. x < n ==> MOD x n = x
proof intro; apply arith_mod "x" "n" "0" "x" >> arith qed

theorem keep_same: !(r:num -> num) k v. v = r k ==> UPDATE r k v = r
proof
  intro; ext; simp [UPDATE_def]
  cases "x = k" {{ rewrite [h2, h1]; simp }} {{ ifs >> simp }}
qed

theorem asked_small: !(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num). asked_low R W r h ==> policy_lowered r = r /\ policy_bounded r
proof
  intro; unfold_at h1 [asked_low_def]
{calm}  split {{ assumption }} {{ unfold [policy_bounded_def, WORD_def]; conjs >> {{ arith | {{ intro; arith }} }} }}
qed

theorem witness_all: available
proof
  note live witness_request; unfold_at live [available_low_def]
  unfold [available_def]; exists "r"; exists "h"
  have both "policy_lowered r = r /\ policy_bounded r" {{ apply asked_small "\i. T" "\i. T" "r" "h"; assumption }}
  cases both
  unfold [asked_def]; split {{ assumption }} {{ rewrite [h2]; assumption }}
qed
"#
        )
    }

    pub(crate) fn lifted(&self) -> String {
        let calm = self.calm();
        format!(
            r#"theorem same_lowering: !(r:num -> num). policy_lowered r = lowered r
proof intro; rewrite [policy_lowered_def, lowered_def, reflexive] qed

theorem asked_small: !(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num). asked_low R W r h ==> lowered r = r /\ bounded r
proof
  intro; unfold_at h1 [asked_low_def]
{calm}  split {{ assumption }} {{ unfold [bounded_def, WORD_def]; conjs >> arith }}
qed

theorem witness_all: available
proof
  note live witness_request; unfold_at live [available_low_def]
  unfold [available_def]; exists "r"; exists "h"
  have both "lowered r = r /\ bounded r" {{ apply asked_small "\i. T" "\i. T" "r" "h"; assumption }}
  cases both
  unfold [asked_def]; unfold_at h3 [bounded_def]; rewrite [same_lowering, h2]; split
  {{ unfold [policy_bounded_def]; conjs >> assumption }} {{ assumption }}
qed

"#
        )
    }

    pub(crate) fn client(&self, text: &str, enter: &str, leave: &str, known: &str) -> String {
        let [text, enter, leave, known] = [text, enter, leave, known].map(Self::outside);
        let lifted = self.lifted();
        format!(
            r#"{text}
theorem enter_low: !(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num). asked_low R W r h ==> admitted_low R W r h
proof intro; {enter} qed

theorem leave_low: !(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) (x:num) (y:num -> num). asked_low R W r h ==> laws_low r h x y ==> wanted_low r h x y
proof intro; {leave} qed

{lifted}theorem instance: !image. guaranteed image ==> policy image
proof
  intro; unfold [policy_def]; split {{ apply witness_all }}
  split {{ simp [{known}] }}
  apply replace_contract "admitted" "expected" "laws"
  {{ unfold_at h1 [guaranteed_def]; assumption }}
  {{ unfold [viable_def]; note live witness_all; unfold_at live [available_def]; exists "r"; exists "h"; assumption }}
  {{ intro; unfold_at h2 [asked_def, policy_bounded_def, same_lowering]; unfold [admitted_def, bounded_def]
    have inner "admitted_low R W (lowered r) h" {{ apply enter_low; assumption }}
    conjs >> assumption }}
  {{ intro; unfold_at h2 [asked_def, same_lowering]; unfold_at h3 [laws_def]; unfold [wanted_def]; rewrite [same_lowering]
    apply leave_low "R" "W" >> assumption }}
qed

theorem applies: policy body
proof apply instance; apply delivered qed
"#
        )
    }

    pub fn code(&self) -> Vec<Insn> {
        let words = self.words.iter();
        words.map(|&(r, n)| Insn::Field(r, r, 0, n - 1)).collect()
    }

    fn kind(&self) -> &'static str {
        match self.data {
            true => "_data",
            false => "",
        }
    }

    pub fn inner(text: &str) -> String {
        let names = INNER.iter().map(|&n| (n, format!("{n}_low")));
        crate::module::rename(&names.collect::<HashMap<_, _>>(), text)
    }

    pub fn reference(&self, text: &str) -> String {
        let (low, bound) = (self.lowered(), self.bounded());
        let mut out = Self::inner(text);
        let asked = match Still::of(text) {
            Some(still) => still.reference("lowered r"),
            None => format!(
                "define request image = conforms{} admitted expected image;\n",
                self.kind()
            ),
        };
        write!(
            out,
            "
define lowered (r:num -> num) = {low};
define bounded (r:num -> num) = {bound};
define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = bounded r /\\ admitted_low R W (lowered r) h;
define expected (r:num -> num) (h:num -> num) t = expected_low (lowered r) h t;
{asked}"
        )
        .unwrap();
        out
    }

    pub fn demands(&self, text: &str) -> String {
        let given = match text.contains(ASKED) {
            true => "request image".to_string(),
            false => format!("certified{} 16 admitted expected laws image", self.kind()),
        };
        let mut out = Self::inner(text);
        writeln!(
            out,
            "
define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = laws_low (lowered r) h answer after;
define possible = ?r h. admitted (\\i. T) (\\i. T) r h;
define guaranteed image = {given};
define offered = !image. request image ==> guaranteed image;
define safe_steps = possible /\\ safe_steps_low;
define definition_ok = safe_steps /\\ offered;",
        )
        .unwrap();
        out
    }

    pub fn source(&self, text: &str, reference: &str) -> Result<String, String> {
        let kind = self.kind();
        let (pointwise, public) = match Still::told(text, reference) {
            Some(public) => ("\n".to_string(), public),
            None => {
                let steps = steps(text, kind)?;
                let pointwise = format!(
                    r#"
theorem pointwise: !R W r h t. admitted_low R W r h ==> entails (expected_low r h t) (promises 16 laws_low r h t)
proof
  {steps}
qed

"#
                );
                let public = format!(
                    r#"theorem public_valid: offered
proof
  unfold [offered_def, guaranteed_def, request_def]; intro
  apply certify{kind}
  {{ intro; unfold_at h2 [admitted_def]
    have inner "entails (expected_low (lowered r) h t) (promises 16 laws_low (lowered r) h t)" {{ apply pointwise "R" "W"; assumption }}
    unfold_at inner [entails_def]; unfold [entails_def, expected_def]; intro
    have got "promises 16 laws_low (lowered r) h t" {{ apply h4; assumption }}
    apply forward_result "laws_low" "lowered r" "r" "16" "16"
      >> {{ assumption | arith | {{ intro; apply lowered_kept; arith }} | {{ intro; unfold [laws_def]; assumption }} }} }}
  {{ assumption }}
qed

"#
                );
                (pointwise, public)
            }
        };
        let calm = self.calm();
        let mut out = Self::inner(text);
        writeln!(
            out,
            r#"{pointwise}theorem mod_small: !x n. x < n ==> MOD x n = x
proof intro; apply arith_mod "x" "n" "0" "x" >> arith qed

theorem keep_same: !(r:num -> num) k v. v = r k ==> UPDATE r k v = r
proof
  intro; ext; simp [UPDATE_def]
  cases "x = k" {{ rewrite [h2, h1]; simp }} {{ ifs >> simp }}
qed

theorem lowered_kept: !r i. 8 <= i ==> lowered r i = r i
proof intro; simp [lowered_def, UPDATE_def]; repeat {{ ifs >> {{ arith | simp }} }} qed

theorem inhabited_all: possible
proof
  note facts source_valid_low; unfold_at facts [definition_ok_low_def, safe_steps_low_def]
  have live "possible_low" {{ assumption }}
  unfold_at live [possible_low_def]
  have some "admitted_low (\i. T) (\i. T) r h" {{ assumption }}
  have opened "admitted_low (\i. T) (\i. T) r h" {{ assumption }}
  unfold_at opened [admitted_low_def]
{calm}  unfold [possible_def]; exists "r"; exists "h"
  unfold [admitted_def, bounded_def]; rewrite [calm]; conjs >> {{ assumption | {{ unfold [WORD_def]; arith }} }}
qed

{public}theorem source_valid: definition_ok
proof
  note facts source_valid_low; unfold_at facts [definition_ok_low_def]
  unfold [definition_ok_def, safe_steps_def]; conjs >> {{ assumption | apply inhabited_all | apply public_valid }}
qed"#
        )
        .unwrap();
        Ok(out)
    }

    pub fn candidate(&self, text: &str) -> String {
        let (kind, n) = (self.kind(), 4 * self.words.len());
        let literal = |all: &[u8]| {
            let open = all
                .iter()
                .map(|b| format!("Byte {b} ("))
                .collect::<String>();
            open + "End" + &")".repeat(all.len())
        };
        let code = self.code();
        let front = literal(&bytes(&code));
        let list = code.iter().rev();
        let list = list.fold("Nil".to_string(), |rest, op| {
            format!("Cons ({}) ({rest})", op.term())
        });
        let mut now = "r".to_string();
        let (mut facts, mut steps) = (Vec::new(), String::new());
        for (i, (op, &(r, size))) in code.iter().zip(&self.words).enumerate() {
            let place = |k: usize| match k {
                0 => "p".to_string(),
                k => format!("(p + {})", 4 * k),
            };
            facts.push(format!("f {} = {}", place(i), op.term()));
            now = format!("(UPDATE {now} {r} (MOD (r {r}) {}))", 1u64 << size);
            writeln!(steps, "  have pc{i} \"WADD {} 4 = {}\" {{ apply wadd_small >> arith }}\n  have cut{i} \"MOD (abfm 1 2 0 {} (MOD (r {r}) WORD) (MOD (r {r}) WORD)) WORD = MOD (r {r}) {}\" {{ apply low_bits{size}; assumption }}\n  apply enter \"{}\" {{ assumption }}\n  rewrite [go_def, ago_def, aget_def, aput_def, alim_def, pc{i}]; simp [UPDATE_def, cut{i}]", place(i), place(i + 1), size - 1, 1u64 << size, op.term()).unwrap();
        }
        let facts = facts.join(" /\\ ");
        let mut sizes = self.words.iter().map(|w| w.1).collect::<Vec<_>>();
        sizes.sort_unstable();
        sizes.dedup();
        let lemmas = sizes.iter().map(|size| {
            format!("\ntheorem low_bits{size}: !x. x < WORD ==> !y. MOD (abfm 1 2 0 {} y (MOD x WORD)) WORD = MOD x {}\nproof\n  intro\n  have small \"MOD x WORD = x\" {{ apply within_word; assumption }}\n  rewrite [small]; simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, abits_def, pow2_num, pow2_def]\n  unfold_at h1 [WORD_def]; unfold [WORD_def]\n  arith\nqed\n", size - 1, 1u64 << size)
        });
        let lemmas = lemmas.collect::<String>();
        let words = self.words.len();
        let exact = match Still::of(text) {
            Some(still) => {
                let low = [
                    "\\r h. lowered r",
                    "\\R r h. bounded r",
                    "admitted_low R W (lowered r) h",
                ];
                let law = &still.law;
                let result =
                    format!("apply forward_result \"{law}\" \"lowered r\" \"r\" \"16\" \"16\"");
                let facts = r#"
theorem lowered_link: !(r:num -> num). lowered r 30 = r 30
proof intro; simp [lowered_def, UPDATE_def] qed

theorem lowered_top: !(r:num -> num). lowered r 31 = r 31
proof intro; simp [lowered_def, UPDATE_def] qed

theorem lowered_most: !(r:num -> num) j. 16 <= j ==> lowered r j = r j
proof intro; simp [lowered_def, UPDATE_def]; repeat { ifs >> { arith | simp } } qed
"#;
                facts.to_string() + &still.exact(n, words, low, &result)
            }
            None => format!(
                r#"
theorem exact_image: request body
proof
  have made "body = join front body_low" {{ simp [body_def, front_def, body_low_def, join_def] }}
  unfold [request_def]; rewrite [made]
  note done exact_image_low; unfold_at done [request_low_def]
  apply fronted{kind} "{n}" "lowered" "bounded" "front_code" "front" "admitted_low" "expected_low"
  {{ simp [front_def, extent_def] }}
  {{ simp [front_code_def, size_def] }}
  {{ intro; unfold_at h2 [aligned_def]; unfold [aligned_def]; exists "k + {words}"; arith }}
  {{ apply front_loaded }}
  {{ intro; simp [lowered_def, UPDATE_def] }}
  {{ apply front_steps }}
  {{ assumption }}
  {{ intro; unfold_at h2 [admitted_def]; split >> assumption }}
  {{ intro; unfold [expected_def]; assumption }}
qed"#
            ),
        };
        let mut out = Self::inner(text);
        writeln!(
            out,
            r#"
define front = {front};
define front_code = {list};
compute body = join front body_low [front_def, body_low_def, join_def];
{lemmas}
theorem front_loaded: !mem p.
  aligned p /\ loaded front mem p ==> installed front_code (fetch mem) p
proof
  unfold [front_def, front_code_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem front_steps: !f R W r z c p h nf vf P. installed front_code f p ==> p + {n} < WORD ==> bounded r ==>
  returns f R W (Mach (lowered r) z c (p + {n}) h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  unfold_at h1 [front_code_def, installed_def, add_assoc]
  unfold_at h3 [bounded_def]
  have code "{facts}" {{ conjs >> {{ assumption | simp }} }}
  have last "returns f R W (Mach {now} z c (p + {n}) h nf vf) P" {{ have same "lowered r = {now}" {{ rewrite [lowered_def, reflexive] }}; unfold_at h4 [same]; assumption }}
  unfold_at last [UPDATE_def]
{steps}  assumption
qed
{exact}"#,
        )
        .unwrap();
        out
    }

    fn unreduced(&self, text: &str) -> String {
        let mut out = Self::inner(text);
        write!(
            out,
            r#"
compute body = body_low [body_low_def];

theorem lowered_seated: !(r:num -> num). bounded r ==> seated r (lowered r)
proof
  intro; unfold_at h1 [bounded_def]; unfold [seated_def, lowered_def]
  conjs >> {{ assumption | {{ simp [UPDATE_def] }} | {{ intro; conjs; simp [UPDATE_def]; repeat {{ ifs >> {{ simp | {{ absurd }} }} }} }} }}
qed

theorem exact_image: request body
proof
  have len "extent body_low = {{}}" {{ simp [body_low_def, extent_def] }}
  have made "body = body_low" {{ rewrite [body_def, body_low_def, reflexive] }}
  unfold [request_def]; rewrite [made]; unfold [conforms_def]; rewrite [len]; intro
  apply from_returns
  {{ assumption }}
  {{ have both "bounded r /\ admitted_low R W (lowered r) h" {{ have all "admitted R W r h" {{ assumption }}; unfold_at all [admitted_def]; conjs >> assumption }}
    cases both
    have seats "seated r (lowered r)" {{ apply lowered_seated; assumption }}
    have same "expected r h = expected_low (lowered r) h" {{ ext; unfold [expected_def]; rewrite [reflexive] }}
    rewrite [same]
    apply implements >> {{ assumption | {{ apply install_image >> assumption }} }} }}
qed"#
        )
        .unwrap();
        out
    }

    pub(crate) fn rename(files: &mut [File]) {
        for file in files {
            file.text = Self::inner(&file.text);
            for name in file.proves.iter_mut().chain(&mut file.uses) {
                *name = Self::inner(name);
            }
        }
    }

    pub fn unit(&self, unit: Unit) -> Result<Unit, String> {
        let raw = crate::flow::adopt::raw();
        let code = if raw { Vec::new() } else { self.code() };
        let mut image = bytes(&code);
        image.extend(&unit.image);
        let listing = code.iter().map(|i| i.term() + "\n").collect::<String>();
        let mut out = Unit {
            image,
            listing: listing + &unit.listing,
            ..unit
        };
        if !out.reference.is_empty() {
            out.source = self.source(&out.source, &out.reference)?;
            out.reference = self.reference(&out.reference);
            out.demands = self.demands(&out.demands);
        }
        if !out.candidate.is_empty() {
            out.candidate = match raw {
                true => self.unreduced(&out.candidate).replace(
                    "extent body_low = {}",
                    &format!("extent body_low = {}", out.image.len()),
                ),
                false => self.candidate(&out.candidate),
            };
            Self::rename(&mut out.files);
        }
        Ok(out)
    }
}
