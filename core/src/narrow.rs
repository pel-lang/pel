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

pub struct Narrow {
    words: Vec<(Reg, u8)>,
    data: bool,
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
        (!words.is_empty()).then_some(Self { words, data })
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

    fn outside(text: &str) -> String {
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
        let (lowered, bounded) = (self.lowered(), self.bounded());
        let text = Self::outside(text);
        format!(
            "{text}
define policy_lowered (r:num -> num) = {lowered};
define policy_bounded (r:num -> num) = {bounded};
define asked (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = policy_bounded r /\\ asked_low R W (policy_lowered r) h;
define wanted (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = wanted_low (policy_lowered r) h answer after;
define available = ?r h. asked (\\i. T) (\\i. T) r h;
define policy image = available /\\ callable /\\ complete {saved} asked wanted image;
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

    pub(crate) fn client(&self, text: &str, enter: &str, leave: &str, known: &str) -> String {
        let [text, enter, leave, known] = [text, enter, leave, known].map(Self::outside);
        let calm = self.calm();
        format!(
            r#"{text}
theorem enter_low: !(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num). asked_low R W r h ==> admitted_low R W r h
proof intro; {enter} qed

theorem leave_low: !(R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) (x:num) (y:num -> num). asked_low R W r h ==> laws_low r h x y ==> wanted_low r h x y
proof intro; {leave} qed

theorem same_lowering: !(r:num -> num). policy_lowered r = lowered r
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

theorem instance: !image. guaranteed image ==> policy image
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
        writeln!(
            out,
            "
define lowered (r:num -> num) = {low};
define bounded (r:num -> num) = {bound};
define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = bounded r /\\ admitted_low R W (lowered r) h;
define expected (r:num -> num) (h:num -> num) t = expected_low (lowered r) h t;
define request image = conforms{} admitted expected image;",
            self.kind()
        )
        .unwrap();
        out
    }

    pub fn demands(&self, text: &str) -> String {
        let mut out = Self::inner(text);
        writeln!(
            out,
            "
define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = laws_low (lowered r) h answer after;
define possible = ?r h. admitted (\\i. T) (\\i. T) r h;
define guaranteed image = certified{} 16 admitted expected laws image;
define offered = !image. request image ==> guaranteed image;
define safe_steps = possible /\\ safe_steps_low;
define definition_ok = safe_steps /\\ offered;",
            self.kind()
        )
        .unwrap();
        out
    }

    pub fn source(&self, text: &str) -> Result<String, String> {
        let kind = self.kind();
        let start = format!("apply certify{kind} {{");
        let after = text.rsplit_once(&start).ok_or("missing public promise")?.1;
        let steps = after.rsplit_once("} { assumption }\nqed\n\ntheorem source_valid");
        let steps = Self::inner(steps.ok_or("missing public promise")?.0);
        let calm = self.calm();
        let mut out = Self::inner(text);
        writeln!(
            out,
            r#"
theorem pointwise: !R W r h t. admitted_low R W r h ==> entails (expected_low r h t) (promises 16 laws_low r h t)
proof
  {steps}
qed

theorem mod_small: !x n. x < n ==> MOD x n = x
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

theorem public_valid: offered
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

theorem source_valid: definition_ok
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
  repeat {{ apply load_word {{ compute [decode_def, reg_def, sext_def, word_def] }} }}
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
qed"#,
            words = self.words.len()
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
        let code = self.code();
        let mut image = bytes(&code);
        image.extend(&unit.image);
        let listing = code.iter().map(|i| i.term() + "\n").collect::<String>();
        let mut out = Unit {
            image,
            listing: listing + &unit.listing,
            ..unit
        };
        if !out.reference.is_empty() {
            out.reference = self.reference(&out.reference);
            out.demands = self.demands(&out.demands);
            out.source = self.source(&out.source)?;
        }
        if !out.candidate.is_empty() {
            out.candidate = self.candidate(&out.candidate);
            Self::rename(&mut out.files);
        }
        Ok(out)
    }
}
