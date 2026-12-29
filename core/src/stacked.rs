use crate::arm::{bytes, input, Insn, Reg, FRAME, SLOT};
use crate::flow::data::literal;
use crate::flow::{Unit, SPILL};
use crate::model::{DIRECT, REGISTERS};
use crate::narrow::{steps, Narrow, Still, ASKED};
use crate::parse::{Function, Kernel};
use std::fmt::Write;

const FREE: Reg = DIRECT as Reg;
pub(crate) const POSSIBLE: &str = "outer_possible";
pub(crate) const ADMITTED: &str = "outer_admitted";
const FRONT: &str = include_str!("stacked/front.thy");
const EVENTS: &str = include_str!("stacked/events.thy");
const RESULT: &str = include_str!("stacked/result.thy");
const OPEN: &str = r#"  have open "readable_image R (p + n) rest"
  { unfold [readable_image_def, permits_def]; intro; unfold_at READABLE [readable_image_def, permits_def, grouped_size, h1]
    have spot "R (p + (n + i))" { apply READABLE; arith }
    have same "p + n + i = p + (n + i)" { arith }
    rewrite [same]; assumption }
"#;

pub struct Stacked {
    count: usize,
    data: bool,
    protected: String,
}

struct Load {
    own: Reg,
    at: usize,
}

impl Stacked {
    pub fn of(function: &Function) -> Option<Self> {
        let count = function.bare().signature.stacked();
        let data = !function.tables.is_empty();
        (count > 0).then_some(Self {
            count,
            data,
            protected: String::new(),
        })
    }

    pub(crate) fn protected(mut self, function: &Function) -> Self {
        let sig = &function.signature;
        let names = [("r", "(lowered r h)".to_string())].into_iter().collect();
        let size = self.size();
        for b in sig
            .real()
            .filter(|b| b.access == crate::model::Access::Write)
        {
            let at = crate::arm::word(b.region.0);
            let bytes = sig.room(b.region);
            let gap = format!("separate ({at}) ({bytes})");
            let gap = crate::module::rename(&names, &gap);
            write!(self.protected, " /\\ {gap} (r 31) {size}").unwrap();
        }
        self
    }

    fn loads(&self) -> impl Iterator<Item = Load> {
        (0..self.count).map(|k| Load {
            own: input(REGISTERS + k),
            at: 8 * k,
        })
    }

    pub fn code(&self) -> Vec<Insn> {
        let mut out = Vec::new();
        for (k, load) in self.loads().enumerate() {
            let from = FRAME + k as Reg;
            if load.own < SLOT {
                out.push(Insn::Recall(load.own, from));
            } else {
                out.extend([Insn::Recall(FREE, from), Insn::Stash(load.own, FREE)]);
            }
        }
        out
    }

    fn size(&self) -> usize {
        8 * self.count
    }

    fn lowered(&self) -> String {
        self.loads()
            .fold("r".to_string(), |rest, load| load.after(&rest))
    }

    fn reads(&self) -> String {
        let n = self.size();
        format!("MOD (r 31) 16 = 0 /\\ ordinary (r 31) {n} h /\\ permits R (r 31) {n}")
    }

    fn kind(&self) -> &'static str {
        match self.data {
            true => "_data",
            false => "",
        }
    }

    pub(crate) fn reference(&self, text: &str, kernel: Option<Kernel>) -> String {
        let mut out = Narrow::inner(text);
        let asked = match (kernel, Still::of(text)) {
            (Some(kernel), _) => {
                format!("define request image = {};\n", kernel.request(self.kind()))
            }
            (None, Some(still)) => still.reference("lowered r h"),
            (None, None) => format!(
                "define request image = conforms{} admitted expected image;\n",
                self.kind()
            ),
        };
        write!(
            out,
            "
define lowered (r:num -> num) (h:num -> num) = {};
define bounded (R:num -> bool) (r:num -> num) (h:num -> num) = {};
define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = bounded R r h /\\ admitted_low R W (lowered r h) h;
define expected (r:num -> num) (h:num -> num) t = expected_low (lowered r h) h t;
{asked}",
            self.lowered(),
            self.reads() + &self.protected
        )
        .unwrap();
        out
    }

    pub(crate) fn demands(&self, text: &str) -> String {
        let given = match text.contains(ASKED) {
            true => "request image".to_string(),
            false => format!("certified{} 16 admitted expected laws image", self.kind()),
        };
        let mut out = Narrow::inner(text);
        writeln!(
            out,
            "
define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = laws_low (lowered r h) h answer after;
define possible = ?r h. admitted (\\i. T) (\\i. T) r h;
define guaranteed image = {given};
define offered = !image. request image ==> guaranteed image;
define safe_steps = possible /\\ safe_steps_low;
define definition_ok = safe_steps /\\ offered;"
        )
        .unwrap();
        out
    }

    fn source(&self, text: &str, reference: &str, events: bool) -> Result<String, String> {
        let kind = self.kind();
        let out = Narrow::inner(text);
        let out = out
            .replace(POSSIBLE, "possible")
            .replace(ADMITTED, "admitted");
        let calm = self.calm();
        let (shared, pointwise, public) = match (events, Still::told(text, reference)) {
            (true, _) => (
                String::new(),
                String::new(),
                "theorem public_valid: offered\nproof unfold [offered_def, guaranteed_def]; intro; assumption qed\n\n".to_string(),
            ),
            (_, Some(public)) => (String::new(), String::new(), public),
            (_, None) => {
                let steps = steps(text, kind)?;
                let pointwise = format!(
                    r#"theorem pointwise: !R W r h t. admitted_low R W r h ==> entails (expected_low r h t) (promises 16 laws_low r h t)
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
    have inner "entails (expected_low (lowered r h) h t) (promises 16 laws_low (lowered r h) h t)" {{ apply pointwise "R" "W"; assumption }}
    unfold_at inner [entails_def]; unfold [entails_def, expected_def]; intro
    have got "promises 16 laws_low (lowered r h) h t" {{ apply h4; assumption }}
    apply words_result "laws_low" "lowered r h" "r"
      >> {{ assumption | {{ intro; apply lowered_kept >> assumption }} | {{ intro; unfold [laws_def]; assumption }} }} }}
  {{ assumption }}
qed

"#
                );
                (RESULT.to_string(), pointwise, public)
            }
        };
        Ok(format!(
            r#"{out}
{shared}
{pointwise}{calm}
{public}theorem source_valid: definition_ok
proof
  note facts source_valid_low; unfold_at facts [definition_ok_low_def]
  unfold [definition_ok_def, safe_steps_def]; conjs >> {{ assumption | apply seated | apply public_valid }}
qed"#
        ))
    }

    fn calm(&self) -> String {
        format!(
            r#"theorem lowered_kept: !r h i. 16 <= i ==> ~scratch i ==> lowered r h i = r i
proof intro; simp [lowered_def, {SPILL}]; repeat {{ ifs >> {{ arith | simp }} }} qed
"#
        )
    }

    fn candidate(&self, text: &str, events: bool) -> String {
        let code = self.code();
        let (kind, n) = (self.kind(), 4 * code.len());
        let front = literal(&bytes(&code));
        let list = code.iter().rev();
        let list = list.fold("Nil".to_string(), |rest, op| {
            format!("Cons ({}) ({rest})", op.term())
        });
        let mut facts = Vec::new();
        let (mut now, mut steps) = ("r".to_string(), String::new());
        for load in self.loads() {
            let i = facts.len();
            let (here, next) = (place(i), place(i + 1));
            let far = load.own >= SLOT;
            let own = if far { FREE } else { load.own };
            let ldr = format!("Ldrx {own} {}", load.at);
            facts.push(format!("f {here} = {ldr}"));
            let spot = format!("r 31 + {}", load.at);
            writeln!(
                steps,
                r#"  have pc{i} "WADD {here} 4 = {next}" {{ apply wadd_small >> arith }}
  have top{i} "{now} 31 = r 31" {{ simp [{SPILL}] }}
  have edge{i} "{spot} + 8 < WORD" {{ arith }}
  have open{i} "!j. j < 8 ==> R ({spot} + j)" {{ intro; have got "R (r 31 + ({} + j))" {{ apply reads; arith }}; have same "{spot} + j = r 31 + ({} + j)" {{ arith }}; rewrite [same]; assumption }}
  have sure{i} "MOD (r 31) 16 = 0 /\ {spot} + 8 < WORD /\ (!j. j < 8 ==> R ({spot} + j))" {{ conjs >> assumption }}
  have all{i} "(MOD (r 31) 16 = 0 /\ {spot} + 8 < WORD /\ (!j. j < 8 ==> R ({spot} + j))) = T" {{ apply words_true; assumption }}
  apply enter "{ldr}" {{ assumption }}
  rewrite [go_def, top{i}, all{i}, select_yes, pc{i}]"#,
                load.at, load.at
            )
            .unwrap();
            now = load.after(&now);
            if far {
                let (here, next) = (place(i + 1), place(i + 2));
                let stash = Insn::Stash(load.own, FREE).term();
                facts.push(format!("f {here} = {stash}"));
                writeln!(
                    steps,
                    r#"  have pc{i}x "WADD {here} 4 = {next}" {{ apply wadd_small >> arith }}
  apply enter "{stash}" {{ assumption }}
  rewrite [go_def, vgo_def, put_apply, select_yes, select_no, reflexive, pc{i}x]"#
                )
                .unwrap();
            }
        }
        let facts = facts.join(" /\\ ");
        let words = code.len();
        let (rule, prefix, outside, readable) = match events {
            true => (EVENTS, "conforms_io", "h15", "h16"),
            false => (FRONT, "conforms", "h14", "h15"),
        };
        let (open, last) = if self.data {
            (OPEN, readable)
        } else {
            ("", outside)
        };
        let rule = rule
            .replace("CONFORMS", &format!("{prefix}{kind}"))
            .replace("OPEN", open)
            .replace("READABLE", outside)
            .replace("LAST", last);
        let still = Still::of(text);
        let exact = match &still {
            Some(still) => {
                let low = ["lowered", "bounded", "admitted_low R W (lowered r h) h"];
                let result = format!("apply words_result \"{}\" \"lowered r h\" \"r\"", still.law);
                let facts = format!(
                    r#"{RESULT}
theorem lowered_link: !(r:num -> num) h. lowered r h 30 = r 30
proof intro; simp [lowered_def, {SPILL}] qed

theorem lowered_top: !(r:num -> num) h. lowered r h 31 = r 31
proof intro; simp [lowered_def, {SPILL}] qed

theorem lowered_most: !(r:num -> num) h j. 16 <= j ==> ~scratch j ==> lowered r h j = r j
proof intro; simp [lowered_def, {SPILL}]; repeat {{ ifs >> {{ arith | simp }} }} qed
"#
                );
                facts + &still.exact(n, words, low, &result)
            }
            None => format!(
                r#"theorem exact_image: request body
proof
  have made "body = join front body_low" {{ simp [body_def, front_def, body_low_def, join_def] }}
  unfold [request_def]; rewrite [made]
  note done exact_image_low; unfold_at done [request_low_def]
  apply fronted_words "{n}" "lowered" "bounded" "front_code" "front" "admitted_low" "expected_low"
  {{ simp [front_def, extent_def] }}
  {{ simp [front_code_def, size_def] }}
  {{ intro; unfold_at h2 [aligned_def]; unfold [aligned_def]; exists "k + {words}"; arith }}
  {{ apply front_loaded }}
  {{ intro; simp [lowered_def, {SPILL}] }}
  {{ apply front_steps }}
  {{ assumption }}
  {{ intro; unfold_at h2 [admitted_def]; split >> assumption }}
  {{ intro; unfold [expected_def]; assumption }}
qed"#
            ),
        };
        let rule = match still {
            Some(_) => rule
                .split("theorem fronted_words")
                .next()
                .unwrap_or_default()
                .to_string(),
            None => rule,
        };
        let text = Narrow::inner(text);
        format!(
            r#"{text}
define front = {front};
define front_code = {list};
compute body = join front body_low [front_def, body_low_def, join_def];

{rule}
theorem front_loaded: !mem p.
  aligned p /\ loaded front mem p ==> installed front_code (fetch mem) p
proof
  unfold [front_def, front_code_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem front_steps: !f R W r z c p h nf vf P. installed front_code f p ==> p + {n} < WORD ==> bounded R r h ==>
  returns f R W (Mach (lowered r h) z c (p + {n}) h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  unfold_at h1 [front_code_def, installed_def, add_assoc]
  unfold_at h3 [bounded_def, ordinary_def, permits_def]
  have code "{facts}" {{ conjs >> {{ assumption | simp }} }}
  have reads "!i. i < {size} ==> R (r 31 + i)" {{ assumption }}
  have last "returns f R W (Mach {now} z c (p + {n}) h nf vf) P" {{ have same "lowered r h = {now}" {{ rewrite [lowered_def, reflexive] }}; unfold_at h4 [same]; assumption }}
{steps}  assumption
qed

{exact}"#,
            size = self.size()
        )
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
            out.source = self.source(&out.source, &out.reference, out.kernel.is_some())?;
            out.reference = self.reference(&out.reference, out.kernel);
            out.demands = self.demands(&out.demands);
        }
        if !out.candidate.is_empty() {
            out.candidate = self.candidate(&out.candidate, out.kernel.is_some());
            Narrow::rename(&mut out.files);
        }
        Ok(out)
    }
}

impl Load {
    fn after(&self, now: &str) -> String {
        let value = format!("(load 8 h (r 31 + {}))", self.at);
        match self.own {
            own if own < SLOT => format!("(UPDATE {now} {own} {value})"),
            own => format!(
                "(setv (UPDATE {now} {FREE} {value}) {} (dput {value}))",
                own - SLOT
            ),
        }
    }
}

fn place(at: usize) -> String {
    match at {
        0 => "p".into(),
        at => format!("(p + {})", 4 * at),
    }
}
