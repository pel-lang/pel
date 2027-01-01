use super::{mark, place, plain, word, Choice, End, Known, Node, Place, Simulation, Term};
use super::{Writer, TRY};
use crate::arm::scalar::{At, Scalar, Second};
use crate::arm::{Insn, Reg, FRAME, HALVES};
use crate::flow::Logic;
use crate::model::Cmp;
use std::fmt::Write as _;

mod sure;
pub(super) mod vector;

const JUMP: &str = "{ apply wadd_small >> arith }";
const POWER: &str = "{ simp [pow2_num] }";
const OPEN: &str = "this form of an instruction has no proof here";

pub(super) const ADDS: &str = r#"theorem step_carry_sum: !t n m a x y w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddR 1 0 1 t d n m a) ==> aget 1 r n = x ==> aget 1 r m = y ==> ashift 1 t y a = w ==>
  ~(d = 31) ==> MOD (asum 1 0 x w F) (alim 1) = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach (UPDATE r d v) (v = 0) (18446744073709551616 <= x + w) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have carry "(alim 1 <= asum 1 0 x w F) = (18446744073709551616 <= x + w)" { simp [asum_def, alim_def, WORD_def] }
  have one "(1 = 0) = F" { simp }
  have turn "(0 = 1) = F" { simp }
  have far "(d = 31) = F" { simp }
  apply enter "Ext (AddR 1 0 1 t d n m a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, aput_def, far, h2, h3, h4, turn, carry, h6, h7]
  apply h8
qed
theorem step_carry_small: !n x w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddI 1 0 1 d n w) ==> agetsp 1 r n = x ==>
  ~(d = 31) ==> MOD (asum 1 0 x w F) (alim 1) = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach (UPDATE r d v) (v = 0) (18446744073709551616 <= x + w) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have carry "(alim 1 <= asum 1 0 x w F) = (18446744073709551616 <= x + w)" { simp [asum_def, alim_def, WORD_def] }
  have one "(1 = 0) = F" { simp }
  have turn "(0 = 1) = F" { simp }
  have far "(d = 31) = F" { simp }
  apply enter "Ext (AddI 1 0 1 d n w)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, aput_def, far, h2, turn, carry, h4, h5]
  apply h6
qed
"#;

struct Form {
    old: bool,
    all: Vec<String>,
}

impl Form {
    fn new(op: Insn) -> Self {
        let text = op.term().replace("Ext (", "").replace(')', "");
        let all = text.split_whitespace().skip(1);
        Self {
            old: !op.term().starts_with("Ext"),
            all: all.map(str::to_string).collect(),
        }
    }

    fn ending(&self) -> &str {
        self.all.last().map_or("", String::as_str)
    }

    fn pick(&self, at: &[usize]) -> String {
        let part = |i: usize| self.all.get(i).map_or("", String::as_str);
        at.iter()
            .fold(String::new(), |out, &i| out + " \"" + part(i) + "\"")
    }
}

fn quoted(all: &[&str]) -> String {
    all.iter()
        .fold(String::new(), |out, x| out + " \"" + x + "\"")
}

fn several(i: usize, j: usize) -> String {
    match j {
        0 => i.to_string(),
        _ => format!("{i}x{j}"),
    }
}

fn limit(wide: bool) -> u128 {
    if wide {
        1 << 64
    } else {
        1 << 32
    }
}

enum BranchRule {
    Flags(&'static str),
    Register(&'static str),
    Empty,
}

struct Tested {
    off: i64,
    rule: BranchRule,
    given: String,
    reads: String,
    cond: String,
    direct: bool,
}

fn unsigned() -> String {
    let logic =
        "{ assumption | arith | { split >> arith } | { intro; arith } | { diffs; arith } | simp }";
    format!("{{ {{ rewrite [unsigned_flags]; {logic} }} | {{ simp [aholds_def, or_both, xor_both]; {logic} }} }}")
}

impl Tested {
    fn apply(&self, takes: bool, to: &str, go: &str) -> String {
        let choose = if takes { "take_yes" } else { "take_no" };
        let jump = self.off.cast_unsigned();
        let (given, read) = (&self.given, &self.reads);
        let (call, truth) = match self.rule {
            BranchRule::Empty => {
                let call = format!("empty_test{given} \"{to}\" \"{jump}\" {{ assumption }} {read}");
                (call, "{ assumption }".to_string())
            }
            BranchRule::Flags(rule) => {
                let value = if takes { "T" } else { "F" };
                let fallback = unsigned();
                let read = if read.is_empty() { &fallback } else { read };
                let call = format!(
                    "{rule}{given} \"{value}\" \"{jump}\" \"{to}\" {{ assumption }} {read}"
                );
                (call, "{ simp }".to_string())
            }
            BranchRule::Register(rule) => {
                let zero = if takes == self.direct { "T" } else { "F" };
                let truth = format!(
                    "{{ have zero \"({}) = {zero}\" {{ simp }}; rewrite [zero]; simp }}",
                    self.cond
                );
                let call = format!("{rule}{given} \"{jump}\" \"{to}\" {{ assumption }} {read}");
                (call, truth)
            }
        };
        format!("apply {call} {{ apply {choose} {truth} {go} }}")
    }
}

fn turned(low: bool, x: &str) -> String {
    match low {
        true => format!("(MOD ({x} + 2147483648) 4294967296)"),
        false => format!("(MOD ({x} + 9223372036854775808) 18446744073709551616)"),
    }
}

const SIGNED: std::ops::Range<u8> = 10..14;

pub(super) fn reads_signed_flags(code: &[Insn]) -> bool {
    for op in code {
        match op.scalar() {
            Some(Scalar::Choice(.., test) | Scalar::Test(test, _)) if SIGNED.contains(&test) => {
                return true;
            }
            Some(Scalar::Also(_, _, _, test, _)) => return SIGNED.contains(&test),
            Some(
                Scalar::Sum(_, _, true, ..) | Scalar::Logic(_, 3, ..) | Scalar::Ret | Scalar::Break,
            ) => return false,
            _ => {}
        }
    }
    false
}

fn condition(test: u8, low: bool, a: &str, b: &str) -> Result<(String, bool), String> {
    if SIGNED.contains(&test) {
        let (a, b) = (turned(low, a), turned(low, b));
        let sign = if test < 12 { "<=" } else { "<" };
        return Ok((format!("{b} {sign} {a}"), test.is_multiple_of(2)));
    }
    Ok(match test {
        0 | 1 => (format!("{a} = {b}"), test == 0),
        2 | 3 => (format!("{b} <= {a}"), test == 2),
        8 | 9 => (format!("{b} < {a}"), test == 8),
        _ => return Err("a signed test has no proof here".into()),
    })
}

pub(super) fn equal(name: &str, out: &str, want: &str) -> String {
    let turns =
        ["band_comm", "bor_comm", "bxor_comm", "arith_mult_comm"].map(|x| format!("apply {x}"));
    let none = if out.starts_with("(BOR 0 ") {
        format!("{{ apply or_nothing; {TRY} }} | ")
    } else if out.starts_with("(BOR") && out.ends_with(" 0)") {
        format!("{{ apply or_last; have top \"alim 1 = 18446744073709551616\" {{ simp [alim_def, WORD_def] }}; rewrite [top]; {TRY} }} | ")
    } else {
        String::new()
    };
    let ring = if crate::flow::adopt::aligned() {
        "{ apply chunk_reflect; arith } | { apply chunk_decrease >> arith } | "
    } else {
        ""
    };
    format!(
        "have {name} \"{out} = {want}\" {{ {none}{ring}{} | {{ only; arith }} | {TRY} }}",
        turns.join(" | ")
    )
}

fn settled(raw: &str, out: &str, rule: &str, want: &str) -> String {
    let (left, right) = (out.trim_matches(['(', ')']), want.trim_matches(['(', ')']));
    let raw = format!("have raw \"{raw} = {out}\" {{ {rule} }}");
    match left == right {
        true => format!("{{ {raw}; assumption }}"),
        false => format!(
            "{{ {raw}; {}; {{ {{ rewrite [raw, same] }} | {{ rewrite [raw]; {{ assumption | {{ only; arith }} }} }} }} }}",
            equal("same", out, want)
        ),
    }
}

fn by_itself(kind: u8, x: &str, w: &str, want: &str) -> bool {
    let whole = want == x || want == w;
    match kind {
        1 => x != "0" && w == "0" && whole,
        _ => !want.starts_with("(BXOR") || whole,
    }
}

impl Writer<'_> {
    pub(super) fn leftover(&self, claim: &crate::flow::Claim) -> Option<String> {
        let crate::flow::Fact(x, crate::model::Cmp::Le, most) = claim.goal else {
            return None;
        };
        let whole = claim.is_plain() && self.flow.number(most) == Some(u64::MAX);
        let mut left = vec![x];
        let mut region = None;
        while let Some(y) = left.pop().filter(|_| whole) {
            match self.flow.node(y) {
                Node::Arg(slot) => {
                    let mut placed = self.law.signature.placed();
                    region = region.or(placed.find(|b| b.region.0 == slot));
                }
                Node::Add(a, b) | Node::Sub(a, b) => left.extend([a, b]),
                _ => {}
            }
        }
        let own = region?.region;
        let (base, room) = (word(own.0), self.law.signature.room(own));
        Some(format!("have fits \"ordinary ({base}) ({room}) h\" {{ assumption }}; unfold_at fits [ordinary_def]; {{ arith | {{ simp >> arith }} }}"))
    }

    pub(super) fn small(&self, wide: bool, x: &str) -> String {
        match wide {
            true => format!("{{ apply low_word; {} }}", self.near_end(x)),
            false => format!("{{ apply low_half; {TRY} }}"),
        }
    }

    fn looked(&self, m: &Simulation) -> String {
        let rules = m.rules();
        format!("{{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }} | simp }}")
    }

    pub(super) fn fetched(&self, m: &Simulation, wide: bool, n: Reg, x: &str) -> String {
        if n == 31 {
            return "{ apply take_none }".into();
        }
        let (a, sf) = (m.read(n), u8::from(wide));
        let cut = match (wide, a == x) {
            _ if x.contains("alim") => "simp".into(),
            (true, true) => format!("apply keep_word; {}", self.near_end(&a)),
            (true, false) => format!("rewrite [cut_word]; {}", self.near_end(x)),
            (false, true) => format!("apply keep_low; {TRY}"),
            _ => format!("{{ apply cut_low | {{ rewrite [cut_low]; {TRY} }} }}"),
        };
        let read = self.looked(m);
        format!(
            "{{ apply take_reg \"{sf}\" \"{n}\" \"{a}\" \"{x}\" {read} {{ simp }} {{ {cut} }} }}"
        )
    }

    fn based(&self, m: &Simulation, wide: bool, n: Reg, x: &str) -> String {
        let (a, sf) = (m.read(n), u8::from(wide));
        let cut = match (wide, a == x) {
            (true, true) => format!("apply keep_word; {}", self.near_end(&a)),
            (true, false) => format!("rewrite [cut_word]; {}", self.near_end(x)),
            (false, true) => format!("apply keep_low; {TRY}"),
            _ => format!("{{ apply cut_low | {{ rewrite [cut_low]; {TRY} }} }}"),
        };
        let read = self.looked(m);
        format!("{{ apply take_sp \"{sf}\" \"{n}\" \"{a}\" \"{x}\" {read} {{ {cut} }} }}")
    }

    fn swung(&self, wide: bool, (kind, by): (u8, u8), y: &str, w: Term) -> Result<String, String> {
        let (sf, size) = (u8::from(wide), 1u128 << by);
        let want = self.flow.show(w, &plain);
        let raw = format!("ashift {sf} {kind} {y} {by}");
        let cut = matches!(self.flow.node(w), Node::Mod(..) | Node::Wrap(_));
        let product = format!("({y} * {size})");
        Ok(match kind {
            0 if by == 0 => format!("{{ apply shift_none; {} }}", self.small(wide, y)),
            0 if cut => {
                let rule = if wide { "shift_word" } else { "shift_low" };
                let out = format!("(MOD {product} {})", limit(wide));
                settled(&raw, &out, &format!("apply {rule} {POWER}"), &want)
            }
            0 => {
                let small = self.small(wide, &product);
                let rule = format!("apply shift_fits {POWER} {small}");
                settled(&raw, &product, &rule, &want)
            }
            1 => {
                let rule = format!("apply shift_down {POWER}");
                settled(&raw, &format!("(DIV {y} {size})"), &rule, &want)
            }
            2 if matches!(self.flow.node(w), Node::Bits(Logic::Slide, ..)) => {
                "{ apply shift_slid }".into()
            }
            2 => {
                let rule = format!("rewrite [shift_slid]; apply slid_plain {POWER} {{ simp [alim_def, WORD_def]; {TRY} }}");
                settled(&raw, &format!("(DIV {y} {size})"), &rule, &want)
            }
            _ => return Err(OPEN.into()),
        })
    }

    fn widened(
        &self,
        wide: bool,
        (kind, by): (u8, u8),
        raw: &str,
        want: &str,
    ) -> Result<String, String> {
        let size = 1u64 << by;
        let small = self.small(wide, want);
        Ok(match kind {
            3 => format!("{{ apply wide_whole \"{}\" \"{raw}\" \"{by}\" \"{size}\" \"{want}\" {TRY} {POWER} {TRY} {small} }}", u8::from(wide)),
            0..=2 => {
                let part = 1u64 << (8 << kind);
                let low = format!("(MOD {raw} {part})");
                let inner = [low, raw.to_string()];
                let inner = inner.map(|u| format!("{{ apply wide_part \"{}\" \"{kind}\" \"{raw}\" \"{part}\" \"{u}\" \"{by}\" \"{size}\" \"{want}\" {{ arith }} {POWER} {TRY} {POWER} {TRY} {small} }}", u8::from(wide)));
                format!("{{ {} }}", inner.join(" | "))
            }
            6 => format!("{{ apply wide_signed \"{}\" \"{raw}\" \"{by}\" \"{size}\" \"{want}\" {POWER} {{ {TRY} | {{ simp [asx_def, pow2_num, pow2_def]; {{ {TRY} | ifs >> {TRY} }} }} }} {small} }}", u8::from(wide)),
            _ => return Err(OPEN.into()),
        })
    }

    fn summed(&self, wide: bool, minus: bool, x: &str, w: &str, value: Term, turn: &str) -> String {
        let (sf, want) = (u8::from(wide), self.flow.show(value, &plain));
        let raw = format!(
            "MOD (asum {sf} {} {x} {w} {turn}) (alim {sf})",
            u8::from(minus)
        );
        let sum = format!("({x} + {w})");
        let half = 1u64 << 32;
        let whole = match minus {
            false => {
                let rule = format!("apply sum_fits; {}", self.small(wide, &sum));
                settled(&raw, &sum, &rule, &want)
            }
            true => {
                let rule = format!("apply minus_fits {TRY} {}", self.small(wide, x));
                settled(&raw, &format!("(DIFF {x} {w})"), &rule, &want)
            }
        };
        let (rule, out) = match (minus, wide) {
            (false, true) => ("sum_word", format!("(MOD {sum} {})", limit(true))),
            (false, false) => ("sum_low", format!("(MOD {sum} {half})")),
            (true, true) => ("minus_word", format!("(WSUB {x} {w})")),
            (true, false) => (
                "minus_low",
                format!("(MOD (DIFF ({x} + {half}) {w}) {half})"),
            ),
        };
        let more = if minus {
            format!(" >> {}", self.near_end(&sum))
        } else {
            String::new()
        };
        let cut = settled(&raw, &out, &format!("apply {rule}{more}"), &want);
        let flat = matches!(self.flow.node(value), Node::Mod(..) | Node::Wrap(_))
            || matches!(self.flow.node(value), Node::Bits(Logic::Minus, ..));
        match flat {
            true => format!("{{ {cut} | {whole} }}"),
            false => format!("{{ {whole} | {cut} }}"),
        }
    }

    fn logical(&self, wide: bool, kind: u8, x: &str, w: &str, want: &str) -> String {
        let sf = u8::from(wide);
        let raw = format!("MOD (alog {kind} {x} {w}) (alim {sf})");
        let (one, two) = (self.small(wide, x), self.small(wide, w));
        match kind {
            1 | 2 if by_itself(kind, x, w, want) => {
                let (name, rule) = match kind {
                    1 => ("BOR", "or_same"),
                    _ => ("BXOR", "xor_same"),
                };
                let whole = self.small(true, want);
                let ways = [
                    "back_first",
                    "back_last",
                    "turn_first",
                    "turn_last",
                    "mix_first",
                    "mix_last",
                    "or_last",
                ];
                let ways = ways.map(|way| format!("{{ apply {way}; {whole} }}"));
                format!("{{ have raw \"{raw} = ({name} {x} {w})\" {{ apply {rule} {one} {two} }}; have same \"({name} {x} {w}) = {want}\" {{ {} }}; rewrite [raw, same] }}", ways.join(" | "))
            }
            1 if x == "0" => settled(&raw, w, &format!("apply or_none; {two}"), want),
            1 => settled(
                &raw,
                &format!("(BOR {x} {w})"),
                &format!("apply or_same {one} {two}"),
                want,
            ),
            2 => settled(
                &raw,
                &format!("(BXOR {x} {w})"),
                &format!("apply xor_same {one} {two}"),
                want,
            ),
            _ => {
                let out = format!("(BAND {x} {w})");
                let rule = format!("apply and_same {{ simp }} {{ simp }} {one}");
                let low = self.masked(x, w, &out, want);
                format!("{{ have raw \"{raw} = {out}\" {{ {rule} }}; rewrite [raw]; {low} }}")
            }
        }
    }

    fn masked(&self, x: &str, w: &str, out: &str, want: &str) -> String {
        if crate::flow::adopt::aligned() && out != want {
            if let Ok(mask) = w.parse::<u64>() {
                let k = mask.wrapping_neg();
                if k.is_power_of_two() && k > 1 {
                    let bits = k.trailing_zeros();
                    let top = 64 - bits;
                    let bound = 1u64 << top;
                    let q = bound - 1;
                    return format!("apply chunk_clear \"{x}\" \"{bits}\" \"{top}\" \"{k}\" \"{bound}\" \"{q}\" \"{mask}\" >> {{ arith | simp [pow2_num] }}");
                }
            }
        }
        let size = w.parse::<u64>().ok().and_then(|w| w.checked_add(1));
        match size.filter(|size| size.is_power_of_two()) {
            _ if out == want => "rewrite [reflexive]".into(),
            Some(size) => {
                let bits = size.trailing_zeros();
                format!("{{ have low \"{out} = MOD {x} {size}\" {{ apply mask_low \"{x}\" \"{bits}\" >> simp [pow2_num] }}; have same \"MOD {x} {size} = {want}\" {TRY}; rewrite [low, same] }}")
            }
            None => TRY.into(),
        }
    }

    fn beside(
        &mut self,
        at: usize,
        page: bool,
        off: &str,
        value: &str,
        last: Option<Term>,
    ) -> Result<String, String> {
        let signature = &self.law.signature;
        let (base, by) = match last.map(|x| self.flow.node(x)).ok_or(OPEN)? {
            Node::Arg(slot) => (slot, 0),
            Node::Add(a, n) | Node::Sub(a, n) => match self.flow.node(a) {
                Node::Arg(slot) => (slot, self.flow.number(n).ok_or(OPEN)?),
                _ => return Err(OPEN.into()),
            },
            _ => return Err(OPEN.into()),
        };
        let own = signature
            .placed()
            .find(|b| b.region.0 == base)
            .ok_or(OPEN)?;
        let to = signature.beside.of(&own.name).ok_or(OPEN)?;
        let (table, len) = (word(base), signature.room(own.region));
        let (lead, tag) = (self.lead(), self.private.unwrap_or(0));
        self.line(format!("have linked \"ready{tag} {lead}f p\" {{ assumption }}\n  unfold_at linked [ready{tag}_def]"));
        let spot = format!("(p + {at})");
        let here = place(at);
        let (plain, zero) = match at {
            0 => ("; unfold_at there [add_zero]", " [add_zero]"),
            _ => ("", ""),
        };
        Ok(match page {
            false => format!("have room \"{table} + {len} < WORD\" {{ apply span_end \"{table}\" \"{len}\" \"h\"; assumption }}; have there \"WADD {spot} {off} = {table} + {by}\" {{ apply beside_near \"p\" \"{at}\" \"{off}\" \"{to}\" \"{by}\" \"{table}\" >> {{ assumption | arith | simp [WORD_def] }} }}{plain}; rewrite [there]; simp"),
            true => {
                let k = signature.beside.page.ok_or(OPEN)?;
                let b = (k + at as u64) % 4096;
                self.line(format!("have paged{at} \"WADD (DIFF {spot} (MOD {spot} 4096)) {off} = DIFF {table} {by} /\\ {by} <= {table}\" {{ apply beside_page \"p\" \"{at}\" \"{off}\" \"{k}\" \"{b}\" \"{by}\" \"{to}\" \"{table}\" >> {{ assumption | arith | simp [WORD_def] }} }}\n  {}", match zero {
                    "" => format!("cases paged{at}"),
                    rule => format!("unfold_at paged{at}{rule}"),
                }));
                format!("have there \"WADD (DIFF {here} (MOD {here} 4096)) {off} = DIFF {table} {by}\" {{ assumption }}; rewrite [there]; have goal \"DIFF {table} {by} = {value}\" {{ simp }}; assumption")
            }
        })
    }

    fn apply(&mut self, rule: &str, given: &str, next: &str, all: &[String]) {
        let all = all.join(" ");
        self.line(format!(
            "apply {rule}{given} \"{next}\" {{ assumption }} {all} {JUMP}"
        ));
    }

    pub(super) fn general(
        &mut self,
        k: usize,
        m: &mut Simulation,
        i: usize,
        at: usize,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let op = segment.code[i];
        let step = op.scalar().ok_or(OPEN)?;
        let plan = segment
            .plan
            .get(&i)
            .cloned()
            .or_else(|| {
                let &x = m.made.get(&i)?;
                self.flow.arithmetic_steps.get(&x)?.product(x)
            })
            .unwrap_or_default();
        let text = plan.iter().map(|&x| self.flow.show(x, &plain));
        let text = text.collect::<Vec<_>>();
        let (form, next) = (Form::new(op), place(at + 4));
        let far = "{ simp }".to_string();
        let value = text.last().cloned().unwrap_or_default();
        let last = plan.last().copied();
        let own = |d: Reg| format!("{d}");
        match step {
            Scalar::Jump(4) => {
                self.line("apply enter \"Branch 4\" { assumption }");
                self.advance(at, at + 4, "", m);
                return Ok(());
            }
            Scalar::Const(d, literal) => {
                let own_factor = m
                    .made
                    .get(&i)
                    .is_some_and(|x| self.flow.arithmetic_steps.contains_key(x));
                let value = if own_factor {
                    literal.to_string()
                } else {
                    value
                };
                let given = form.pick(&[0, 1, 3, 4]) + &quoted(&[&own(d), &value]);
                let made = "{ simp [anot_def, alim_def, WORD_def, pow2_num] }".to_string();
                self.apply("step_const", &given, &next, &[far, made]);
                m.write(d, value);
            }
            Scalar::Place(page, d, _) => {
                let made = self.beside(at, page, form.ending(), &value, last)?;
                let rule = match (page, !form.old) {
                    (true, _) => "step_page",
                    (_, true) => "step_near",
                    _ => "step_adr",
                };
                let given = quoted(&[&own(d), form.ending(), &value]);
                let made = format!("{{ {made} }}");
                let all = match rule {
                    "step_adr" => vec![made],
                    _ => vec![far, made],
                };
                self.apply(rule, &given, &next, &all);
                m.write(d, value);
            }
            Scalar::Insert(wide, d, ..) => {
                let x = m.read(d);
                let given = form.pick(&[0, 3, 4]) + &quoted(&[&x, &own(d), &value]);
                let read = self.fetched(m, wide, d, &x);
                let made =
                    "{ simp [ains_def, afield_def, alim_def, WORD_def, pow2_num, pow2_def] }";
                self.apply("step_insert", &given, &next, &[far, read, made.into()]);
                m.write(d, value);
            }
            Scalar::Sum(true, false, false, d, n, Second::Const(i))
                if op.term().starts_with("Addi") =>
            {
                let (x, i) = (text[0].clone(), i.to_string());
                let read = self.looked(m);
                let ends = self.near_end(&x);
                let made = format!("{{ have sum \"{x} + {i} = {value}\" {{ diffs; arith }}; have flat \"WADD {x} {i} = {x} + {i}\" {{ apply wadd_small; rewrite [sum]; {{ {ends} | {{ diffs; {ends} }} }} }}; rewrite [flat, sum] }}");
                let given = quoted(&[&own(d), &own(n), &i, &x, &value]);
                self.apply("step_plus", &given, &next, &[read, made]);
                m.write(d, value);
            }
            Scalar::Sum(wide, minus, set, d, n, second) => {
                let (x, w, last) = (&text[0], &text[1], last.ok_or(OPEN)?);
                if crate::flow::adopt::branches_on_carry(
                    step,
                    segment.code.get(i + 1).and_then(|s| s.scalar()),
                ) {
                    let (rule, given, mut reads) = match second {
                        Second::Const(_) => (
                            "step_carry_small",
                            quoted(&[&own(n), x, w]),
                            vec![self.based(m, true, n, x)],
                        ),
                        Second::Reg(r, kind, by) => {
                            let y = &text[2];
                            let given = form.pick(&[3, 5, 6, 7]) + &quoted(&[x, y, w]);
                            let reads = vec![
                                self.fetched(m, true, n, x),
                                self.fetched(m, true, r, y),
                                self.swung(true, (kind, by), y, plan[1])?,
                            ];
                            ("step_carry_sum", given, reads)
                        }
                        _ => return Err(OPEN.into()),
                    };
                    let given = given + &quoted(&[&own(d), &value]);
                    reads.extend([far, self.summed(true, false, x, w, last, "F")]);
                    self.apply(rule, &given, &next, &reads);
                    self.line("intro");
                    m.write(d, value);
                    m.flags = Some((format!("({x} + {w})"), limit(true).to_string()));
                    m.low = false;
                    return Ok(());
                }
                if set && !minus {
                    let Second::Const(_) = second else {
                        return Err(OPEN.into());
                    };
                    let sum = self.summed(wide, false, x, w, last, "F");
                    let given = form.pick(&[0, 4]) + &quoted(&[x, w, &value]);
                    let read = self.based(m, wide, n, x);
                    if d == 31 {
                        self.apply("step_plus_small", &given, &next, &[read, sum]);
                    } else {
                        let given = given + &quoted(&[&own(d)]);
                        self.apply("step_plus_small_put", &given, &next, &[read, sum, far]);
                        m.write(d, value.clone());
                    }
                    self.line("intro");
                    m.flags = Some((value, "0".into()));
                    m.low = !wide;
                    return Ok(());
                }
                let turn = if minus { "T" } else { "F" };
                let mut sum = self.summed(wide, minus, x, w, last, turn);
                let ends = [self.small(wide, x), self.small(wide, w)];
                let (rule, mut given, mut all) = match second {
                    Second::Const(_) => {
                        let given = form.pick(&[0, 1, 4]) + &quoted(&[w, x]);
                        ("small", given, vec![self.based(m, wide, n, x)])
                    }
                    Second::Reg(r, kind, by) => {
                        let y = &text[2];
                        let turned = self.swung(wide, (kind, by), y, plan[1])?;
                        let given = form.pick(&[0, 1, 3, 5, 6, 7]) + &quoted(&[x, y]);
                        let mut all =
                            vec![self.fetched(m, wide, n, x), self.fetched(m, wide, r, y)];
                        if set {
                            all.push(turned);
                        } else {
                            let sf = u8::from(wide);
                            sum = format!("{{ have by \"ashift {sf} {kind} {y} {by} = {w}\" {turned}; rewrite [by]; {sum} }}");
                        }
                        ("sum", given, all)
                    }
                    Second::Wide(r, kind, by) => {
                        let raw = if r == 31 { "0".into() } else { m.read(r) };
                        let given = form.pick(&[0, 1, 4, 5, 6, 7]) + &quoted(&[x, &raw, w]);
                        let all = vec![
                            self.based(m, wide, n, x),
                            self.fetched(m, true, r, &raw),
                            self.widened(wide, (kind, by), &raw, w)?,
                        ];
                        ("wide", given, all)
                    }
                };
                if !set {
                    given += &quoted(&[turn, &own(d), &value]);
                    all.insert(0, far.clone());
                    all.extend([far, sum]);
                    let name = match rule {
                        "sum" => "code_sum".to_string(),
                        _ => format!("step_{rule}"),
                    };
                    self.apply(&name, &given, &next, &all);
                    m.write(d, value);
                } else {
                    let tail = match rule {
                        "small" => "_small",
                        "wide" => "_wide",
                        _ => "",
                    };
                    given = match second {
                        Second::Const(_) => form.pick(&[0, 4]) + &quoted(&[x, w]),
                        Second::Reg(..) => form.pick(&[0, 3, 5, 6, 7]) + &quoted(&[x, &text[2], w]),
                        Second::Wide(r, ..) => {
                            let raw = if r == 31 { "0".into() } else { m.read(r) };
                            form.pick(&[0, 4, 5, 6, 7]) + &quoted(&[x, &raw, w])
                        }
                    };
                    all.extend(ends);
                    if d == 31 {
                        self.apply(&format!("step_compare{tail}"), &given, &next, &all);
                    } else {
                        given += &quoted(&[&own(d), &value]);
                        all.extend([far, sum]);
                        self.apply(&format!("step_minus{tail}"), &given, &next, &all);
                    }
                    self.line("intro");
                    m.flags = Some((x.clone(), w.clone()));
                    m.low = !wide;
                    if d != 31 {
                        m.write(d, value);
                    }
                }
            }
            Scalar::Logic(wide, kind, not, d, n, second) => {
                let (x, w) = (&text[0], &text[1]);
                let sf = u8::from(wide);
                let read = self.fetched(m, wide, n, x);
                if let Some((_, proof)) = self
                    .flow
                    .sized(plan[0])
                    .filter(|_| kind % 3 == 0 && self.flow.of_bytes(plan[0]))
                {
                    self.line(proof);
                }
                let rule = ["", "or_fits", "xor_fits"].get(usize::from(kind));
                if let Some(rule) = rule.filter(|r| !wide && !r.is_empty() && !not) {
                    let mixed = matches!(last.map(|x| self.flow.node(x)), Some(Node::Bits(..)));
                    let mixed = mixed && value.starts_with('(');
                    let small = "{ { assumption | { arith } | { simp >> arith } } }";
                    if mixed {
                        self.line(format!("have small{i} \"{value} < 4294967296\" {{ {{ apply {rule} \"32\" {{ simp [pow2_num] }} {small} {small} }} | {TRY} }}"));
                    }
                }
                let (mut reads, given, shape, tail) = match second {
                    Second::Reg(r, turn, by) => {
                        let y = &text[2];
                        let turned = self.swung(wide, (turn, by), y, plan[1])?;
                        let given = form.pick(&[3, 5, 6, 7]) + &quoted(&[x, y]);
                        let raw = format!("ashift {sf} {turn} {y} {by}");
                        (
                            vec![read, self.fetched(m, wide, r, y)],
                            given,
                            (raw, turned),
                            "",
                        )
                    }
                    _ => {
                        let given = form.pick(&[3, 4, 5, 6]);
                        let shape = "{ simp [amask_def, arep_def, arot_def, aesize_def, alim_def, WORD_def, pow2_num, pow2_def] }";
                        (vec![read], given, (String::new(), shape.into()), "_small")
                    }
                };
                if kind == 3 {
                    if not {
                        return Err(OPEN.into());
                    }
                    let out = format!("(BAND {x} {w})");
                    let band = format!("{{ {} }}", self.masked(x, w, &out, &value));
                    let given = match second {
                        Second::Reg(..) => format!(" \"{sf}\"{given}"),
                        _ => format!(" \"{sf}\"{given}{}", quoted(&[x])),
                    };
                    let mut given = given + &quoted(&[w, &value]);
                    reads.extend([shape.1, band]);
                    if d == 31 {
                        self.apply(&format!("code_bits{tail}"), &given, &next, &reads);
                    } else {
                        given += &quoted(&[&own(d)]);
                        let rule = if wide { "keep_word" } else { "keep_low" };
                        reads.extend([far, format!("{{ apply {rule}; {TRY} }}")]);
                        self.apply(&format!("code_bits{tail}_put"), &given, &next, &reads);
                    }
                    self.line("intro");
                    m.flags = Some((value.clone(), "0".into()));
                    if d != 31 {
                        m.write(d, value);
                    }
                } else if let Second::Const(_) = second {
                    let given = form.pick(&[0, 1]) + &given + &quoted(&[w, x, &own(d), &value]);
                    let all = [
                        far.clone(),
                        far,
                        shape.1,
                        reads.remove(0),
                        self.logical(wide, kind, x, w, &value),
                    ];
                    self.apply("step_mask", &given, &next, &all);
                    m.write(d, value);
                } else {
                    let given = form.pick(&[0, 1]) + &given + &quoted(&[&own(d), &value]);
                    let most = (limit(wide) - 1).to_string();
                    let mut turned = format!("(DIFF {most} {w})");
                    let (rule, by, flip) = match not {
                        false => ("code_mix", w, String::new()),
                        true => {
                            let small = self.small(wide, w);
                            let rule =
                                format!("apply not_same {{ simp [alim_def, WORD_def] }} {small}");
                            let flip = match w.parse::<u64>() {
                                Ok(own) => {
                                    let made = format!("have made \"anot {sf} {w} = (DIFF {most} {w})\" {{ {rule} }}");
                                    turned = ((if wide { u64::MAX } else { u64::from(u32::MAX) }) - own).to_string();
                                    format!("have flip \"anot {sf} {w} = {turned}\" {{ {made}; rewrite [made]; arith }}; rewrite [flip]; ")
                                }
                                Err(_) => format!("have flip \"anot {sf} {w} = {turned}\" {{ {rule} }}; rewrite [flip]; "),
                            };
                            ("step_unmix", &turned, flip)
                        }
                    };
                    let result = self.logical(wide, kind, x, by, &value);
                    let made = format!(
                        "{{ have by \"{} = {w}\" {}; rewrite [by]; {flip}{result} }}",
                        shape.0, shape.1
                    );
                    let mut all = vec![far.clone(), far];
                    all.append(&mut reads);
                    all.push(made);
                    self.apply(rule, &given, &next, &all);
                    m.write(d, value);
                }
            }
            Scalar::Field(wide, kind, d, n, r, s) => {
                let x = &text[0];
                let y = match kind {
                    1 => text[1].clone(),
                    _ => format!("(MOD {} (alim {}))", m.read(d), u8::from(wide)),
                };
                let given = form.pick(&[0, 1, 3, 4, 5]) + &quoted(&[x, &y, &own(d), &value]);
                let slid = matches!(
                    last.map(|x| self.flow.node(x)),
                    Some(Node::Bits(Logic::Slide, ..))
                );
                let (out, rule) = self.part(wide, (kind, slid), (r, s), x, &y)?;
                let raw = format!(
                    "MOD (abfm {} {kind} {r} {s} {y} {x}) (alim {0})",
                    u8::from(wide)
                );
                let all = [
                    far,
                    self.fetched(m, wide, n, x),
                    self.fetched(m, wide, d, &y),
                    settled(&raw, &out, &rule, &value),
                ];
                self.apply("code_part", &given, &next, &all);
                m.write(d, value);
            }
            Scalar::One(wide, kind, d, n) => {
                let x = &text[0];
                let sf = u8::from(wide);
                let rule = match (wide, kind) {
                    (false, 2) => "turned_four",
                    (true, 3) => "turned_eight",
                    (false, 1) => "turned_pairs",
                    _ => return Err(OPEN.into()),
                };
                let load = plan[0];
                let whole = match self.flow.node(load) {
                    Node::Load(_, _, _, size) if size != crate::model::Size::Byte => {
                        let axiom = self.flow.word_row(load).ok_or(OPEN)?;
                        let text = self.flow.state(axiom.fact, &plain);
                        format!("{{ have whole \"{text}\" {{ {} }}; arith }}", axiom.proof)
                    }
                    _ => {
                        let ways = ["split_two", "split_four", "split_eight"];
                        let ways = ways.map(|way| format!("{{ note parts {way} \"{x}\"; arith }}"));
                        format!("{{ {TRY} | {} }}", ways.join(" | "))
                    }
                };
                let count = if wide { 8 } else { 4 };
                let bytes = text[1..=count]
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>();
                let small = format!("{{ {TRY} }}");
                let small = vec![small; bytes.len()].join(" ");
                let made = format!(
                    "{{ apply {rule} \"{x}\"{} \"{value}\" {small} {whole} {{ arith }} }}",
                    quoted(&bytes)
                );
                let given =
                    format!(" \"{sf}\" \"{kind}\" \"{n}\"") + &quoted(&[x, &own(d), &value]);
                let all = [far, self.fetched(m, wide, n, x), made];
                self.apply("step_one", &given, &next, &all);
                m.write(d, value);
            }
            Scalar::Two(wide, kind, d, n, r) => {
                let (x, y) = (&text[0], &text[1]);
                let given = form.pick(&[0, 1, 3, 4]) + &quoted(&[x, y, &own(d), &value]);
                let sf = u8::from(wide);
                let raw = format!("MOD (atwo {sf} {kind} {x} {y}) (alim {sf})");
                let small = self.small(wide, x);
                let half = format!("{{ simp [alim_def, WORD_def]; {TRY} }}");
                let bits = if wide { 64 } else { 32 };
                let ways = [y.clone(), format!("(MOD {y} {bits})")];
                let ways = ways.map(|by| match (kind, wide) {
                    (2, _) => settled(
                        &raw,
                        &format!("(DIV {x} {y})"),
                        &format!("apply two_div {TRY} {small}"),
                        &value,
                    ),
                    (8, _) => settled(
                        &raw,
                        &format!("(MOD ({x} * (pow2 {by})) {})", limit(wide)),
                        &format!(
                            "apply {} {TRY}",
                            if wide {
                                "two_left_word"
                            } else {
                                "two_left_low"
                            }
                        ),
                        &value,
                    ),
                    (10, _) => settled(
                        &raw,
                        &format!("(DIV {x} (pow2 {by}))"),
                        &format!("apply two_slid {{ simp [abits_def]; {TRY} }} {half}"),
                        &value,
                    ),
                    _ => settled(
                        &raw,
                        &format!("(DIV {x} (pow2 {by}))"),
                        &format!("apply two_right {{ simp [abits_def]; {TRY} }} {small}"),
                        &value,
                    ),
                });
                let mut made = format!("{{ {} }}", ways.join(" | "));
                if let Some(by) = y.parse::<u32>().ok().filter(|by| *by < bits && kind != 2) {
                    let power = 1u64 << by;
                    let (out, first, rule) = match kind {
                        8 => (
                            format!("(MOD ({x} * {power}) {})", limit(wide)),
                            format!("MOD ({x} * (pow2 {by})) {}", limit(wide)),
                            format!(
                                "apply {} {TRY}",
                                if wide {
                                    "two_left_word"
                                } else {
                                    "two_left_low"
                                }
                            ),
                        ),
                        _ => (
                            format!("(DIV {x} {power})"),
                            format!("DIV {x} (pow2 {by})"),
                            format!(
                                "apply {} {{ simp [abits_def]; {TRY} }} {}",
                                if kind == 10 { "two_slid" } else { "two_right" },
                                if kind == 10 { &half } else { &small }
                            ),
                        ),
                    };
                    let power = format!("have power \"pow2 {by} = {power}\" {{ simp [pow2_num] }}; have made \"{raw} = {first}\" {{ {rule} }}; rewrite [made, power]");
                    made = settled(&raw, &out, &power, &value);
                }
                let all = [
                    far,
                    self.fetched(m, wide, n, x),
                    self.fetched(m, wide, r, y),
                    made,
                ];
                self.apply("step_two", &given, &next, &all);
                m.write(d, value);
            }
            Scalar::Product(wide, kind, minus, d, n, r, a) => {
                if text.len() < 3 {
                    return Err(OPEN.into());
                }
                let half = kind == 5;
                let raw = |r: Reg| if r == 31 { "0".into() } else { m.read(r) };
                let (x, y) = match half {
                    true => (raw(n), raw(r)),
                    false => (text[0].clone(), text[1].clone()),
                };
                let w = &text[2];
                if let [_, _, _, by, _] = text.as_slice() {
                    self.line(format!("have positive{i} \"0 < {by}\" {TRY}"));
                    self.line(format!(
                        "have bound{i} \"DIV {w} {by} <= {w}\" {{ apply div_le; assumption }}"
                    ));
                    self.line(format!("note parts{i} div_mod \"{w}\" \"{by}\""));
                    self.line(format!(
                        "note flip{i} arith_mult_comm \"{by}\" \"DIV {w} {by}\""
                    ));
                }
                let given = form.pick(&[0, 1, 2, 4, 5, 6]) + &quoted(&[&x, &y, w, &own(d), &value]);
                let sf = u8::from(wide);
                let raw = format!(
                    "MOD (adp3 {sf} {kind} {} {w} {x} {y}) (alim {sf})",
                    u8::from(minus)
                );
                let product = format!("({} * {})", text[0], text[1]);
                let sum = format!("({w} + {product})");
                let less = format!("(DIFF {w} {product})");
                let ways = match (kind, minus) {
                    (0, false) => {
                        let fits = format!("apply three_fits; {}", self.small(wide, &sum));
                        let (rule, size) = match wide {
                            true => ("three_word", limit(true)),
                            false => ("three_low", limit(false)),
                        };
                        vec![
                            settled(&raw, &sum, &fits, &value),
                            settled(
                                &raw,
                                &format!("(MOD {sum} {size})"),
                                &format!("apply {rule}"),
                                &value,
                            ),
                        ]
                    }
                    (0, true) => {
                        let rule = format!("apply three_minus {TRY} {}", self.small(wide, w));
                        vec![settled(&raw, &less, &rule, &value)]
                    }
                    (5, false) => {
                        let rule = format!("apply half_any {TRY} {TRY} {TRY}");
                        vec![settled(&raw, &sum, &rule, &value)]
                    }
                    (5, true) => {
                        let rule = format!("apply half_minus {TRY} {TRY} {TRY} {TRY}");
                        vec![settled(&raw, &less, &rule, &value)]
                    }
                    (6, false) if a == 31 => {
                        let half = 1u64 << 32;
                        let out = format!("(DIV (DIV {product} {half}) {half})");
                        let rule = format!("apply high_same {TRY} {TRY}");
                        vec![settled(&raw, &out, &rule, &value)]
                    }
                    _ => return Err(OPEN.into()),
                };
                let all = [
                    far,
                    self.fetched(m, wide, n, &x),
                    self.fetched(m, wide, r, &y),
                    self.fetched(m, wide, a, w),
                    format!("{{ {} }}", ways.join(" | ")),
                ];
                self.apply("code_three", &given, &next, &all);
                m.write(d, value);
            }
            Scalar::Also(wide, n, second, test, rest) => {
                let holds = last.and_then(|x| self.flow.number(x)) == Some(1);
                let (a, b) = m.flags.clone().ok_or("missing compare")?;
                let (cond, yes) = condition(test, m.low, &a, &b)?;
                let sign = if holds == yes { "" } else { "~" };
                self.line(format!(
                    "have guard{i} \"{sign}({cond})\" {{ assumption | arith | {{ diffs; arith }} | {{ simp >> arith }} }}"
                ));
                let read = self.holding(m, test, holds)?;
                let (x, w, a, b) = (&text[0], &text[1], &text[2], &text[3]);
                let own = form.pick(&[0, 2, 3, 4, 5, 6]);
                if holds {
                    let second = match second {
                        Second::Reg(r, ..) => {
                            format!("{{ simp >> {} }}", self.fetched(m, wide, r, w))
                        }
                        _ => "{ simp }".into(),
                    };
                    let ends = [self.small(wide, x), self.small(wide, w)];
                    let mut all = vec![read, self.fetched(m, wide, n, x), second];
                    all.extend(ends);
                    self.apply("step_also", &(own + &quoted(&[x, w])), &next, &all);
                } else {
                    let more = match rest >> 1 & 1 {
                        1 => format!("{b} <= {a}"),
                        _ => "F".into(),
                    };
                    let given = own + &quoted(&[&format!("{a} = {b}"), &more]);
                    let all = [read, "{ simp }".into(), "{ simp }".into()];
                    self.apply("step_also_not", &given, &next, &all);
                }
                self.line("intro");
                m.flags = Some((a.clone(), b.clone()));
                m.low = !wide;
            }
            Scalar::Memory(size, kind, t, 31, At::Near(0, by)) => {
                let d = match size {
                    3 => FRAME + (by / 8) as Reg,
                    _ => HALVES + (by / 4) as Reg,
                };
                if kind == 0 {
                    let raw = if t == 31 { "0".into() } else { m.read(t) };
                    self.stored(m, i, at, (d, t), (&raw, &value));
                    return Ok(());
                }
                self.seated(m, at, (t, d, kind), (&text[0], &value));
            }
            Scalar::Memory(size, kind, t, n, spot) => {
                self.touch(m, i, &next, (&plan, &form), (size, kind, &[t], n, spot))?;
            }
            Scalar::Pair(op, load, pair, n, spot) => {
                let size = if op == 2 { 3 } else { 2 };
                let kind = if load { 1 + u8::from(op == 1) } else { 0 };
                self.touch(m, i, &next, (&plan, &form), (size, kind, &pair, n, spot))?;
            }
            Scalar::Quads(size, load, regs, n, spot) => {
                let text = op.term();
                return self.quads(m, (i, at), &plan, &text, (size, load, regs), (n, spot));
            }
            Scalar::StoreLane(lane, t, n, by) => {
                return self.store_lane(m, (i, at), &plan, lane, [t, n, by]);
            }
            Scalar::Group(group, n, spot) => {
                return self.group(m, (i, at), &plan, &op.term(), group, (n, spot));
            }
            Scalar::Single(one) => {
                return self.single(m, at, last.ok_or(OPEN)?, &op.term(), one);
            }
            Scalar::Low(lanes) => return self.below(m, (i, at), &plan, &op.term(), lanes),
            Scalar::Choice(.., d, _, test) => {
                let way = plan.get(3).and_then(|&x| self.flow.number(x)).ok_or(OPEN)?;
                let holds = way % 2 == 1;
                let (a, b) = m.flags.clone().ok_or("missing compare")?;
                let (cond, yes) = condition(test, m.low, &a, &b)?;
                let parts = [&text[0], &text[1], &text[2]].map(String::as_str);
                let sign = if holds == yes { "" } else { "~" };
                if way < 2 {
                    self.line(format!(
                        "have guard{i} \"{sign}({cond})\" {{ assumption | arith | {{ diffs; arith }} | {{ simp >> arith }} }}"
                    ));
                    if self.named_choice(m, op, at, &cond, holds == yes, &value) {
                        m.write(d, value);
                        return Ok(());
                    }
                }
                let (given, mut all) = self.decided(m, op, parts, holds)?;
                if way >= 2 {
                    let (_, mut others) = self.decided(m, op, parts, !holds)?;
                    let (one, two) = (all.pop().ok_or(OPEN)?, others.pop().ok_or(OPEN)?);
                    let (from, to) = match holds {
                        true => (parts[2], parts[0]),
                        false => (parts[0], parts[2]),
                    };
                    let two =
                        format!("{{ have same \"{to} = {from}\" {TRY}; rewrite [same]; {two} }}");
                    let (first, second) = if holds == yes { (one, two) } else { (two, one) };
                    all.push(format!("{{ cases \"{cond}\" {first} {second} }}"));
                }
                self.apply("step_pick", &given, &next, &all);
                m.write(d, value);
            }
            _ => return Err(OPEN.into()),
        }
        if !step.written().is_empty() && !self.spills() {
            self.line("rewrite [UPDATE_def]");
        }
        if let Some(x) = last.filter(|x| matches!(self.flow.node(*x), Node::Bits(..))) {
            for axiom in self.flow.axioms(x, true) {
                if axiom.guards.is_empty() {
                    let text = self.flow.state(axiom.fact, &plain);
                    let proof = self.flow.topped(x, axiom.proof);
                    self.line(format!("have typed \"{text}\" {{ {proof} }}"));
                }
            }
        }
        Ok(())
    }

    fn part(
        &mut self,
        wide: bool,
        (kind, slid): (u8, bool),
        (r, s): (u8, u8),
        x: &str,
        y: &str,
    ) -> Result<(String, String), String> {
        let bits = if wide { 64 } else { 32 };
        let (sf, all) = (u8::from(wide), limit(wide));
        let size = |k: u8| 1u128 << k;
        let shape = |x: &str, y: &str| match (kind, r <= s) {
            (0 | 2, true) if s + 1 == bits && !slid => format!("(DIV {x} {})", size(r)),
            (0, true) if slid => format!("(aasr 1 {x} {r})"),
            (2, true) if r == 0 => format!("(MOD {x} {})", size(s + 1)),
            (2, true) => format!("(MOD (DIV {x} {}) {})", size(r), size(s + 1 - r)),
            (2, false) if s + 1 == r => format!("(MOD ({x} * {}) {all})", size(bits - r)),
            (2, false) => format!("(MOD ({x} * {}) {all})", size(bits - r))
                .replace(x, &format!("(MOD {x} {})", size(s + 1))),
            (0, true) if r == 0 => format!("(asx {} (MOD {x} {}))", s + 1, size(s + 1)),
            (0, true) => format!(
                "(asx {} (MOD (DIV {x} {}) {}))",
                s + 1 - r,
                size(r),
                size(s + 1 - r)
            ),
            (1, _) => {
                let (from, to, k) = match r <= s {
                    true => (r, 0, s + 1 - r),
                    false => (0, bits - r, s + 1),
                };
                let field = |x: &str, at: u8| match at {
                    0 => format!("MOD {x} {}", size(k)),
                    _ => format!("MOD (DIV {x} {}) {}", size(at), size(k)),
                };
                let times = match to {
                    0 => String::new(),
                    _ => format!(" * {}", size(to)),
                };
                format!(
                    "(DIFF {y} ({}{times}) + {}{times})",
                    field(y, to),
                    field(x, from)
                )
            }
            _ => String::new(),
        };
        let out = shape(x, y);
        if out.is_empty() || kind == 0 && !slid && s + 1 < bits && !wide {
            return Err(OPEN.into());
        }
        let name = format!("part{sf}{kind}_{r}_{s}{}", if slid { "_slid" } else { "" });
        let least = kind == 0 && s + 1 == bits && !slid;
        let small = if least { all / 2 } else { all };
        if self.parts.insert((sf, kind, r, s, slid)) {
            let value = shape("x", "y");
            let need = if kind == 1 {
                format!(" ==> y < {all}")
            } else {
                String::new()
            };
            let close = match kind {
                0 if slid => {
                    let (power, size) = (size(r), size(64 - r));
                    format!("have whole \"MOD (DIV x {power}) {size} = DIV x {power}\" {{ apply arith_mod \"DIV x {power}\" \"{size}\" \"0\" \"DIV x {power}\" >> arith }}; simp [aasr_def, aneg_def, alim_def, WORD_def, pow2_num, whole]; cases \"9223372036854775808 <= x\" {{ have one \"DIV x 9223372036854775808 = 1\" {{ arith }}; simp [one]; diffs; arith }} {{ have none \"DIV x 9223372036854775808 = 0\" {{ arith }}; simp [none]; diffs; arith }}")
                }
                0 if !least => {
                    let half = size(s - r);
                    let part = format!("MOD (DIV x {}) {}", size(r), size(s + 1 - r));
                    format!("have whole \"DIV x 1 = x\" {{ arith }}; {{ arith | cases \"{part} < {half}\" >> {{ simp [asx_def, WORD_def, pow2_num, pow2_def, whole]; {{ arith | ifs >> arith }} }} }}")
                }
                2 if r > s => {
                    let power = size(bits - r);
                    let low = format!("(MOD x {} * {power})", size(s + 1));
                    format!("have whole \"DIV x 1 = x\" {{ arith }}; rewrite [whole]; {{ arith | {{ have parts \"{value} = {low}\" {{ {{ arith | apply arith_mod \"x * {power}\" \"{all}\" \"DIV x {}\" \"{low}\" >> arith }} }}; rewrite [parts]; {{ arith | apply arith_mod \"{low}\" \"{all}\" \"0\" \"{low}\" >> arith }} }} }}", size(s + 1))
                }
                0 => {
                    let half = size(s);
                    format!("have none \"DIV x {half} = 0\" {{ arith }}; have cut \"MOD {value} {} = {value}\" {{ arith }}; simp [none, cut]; {{ arith | apply arith_mod \"{value} * 1\" \"{all}\" \"0\" \"{value}\" >> arith }}", size(bits - r))
                }
                _ => format!("{{ arith | {{ have whole \"DIV x 1 = x\" {{ arith }}; rewrite [whole]; arith }} | {{ diffs; arith }} | {{ have less \"{value} <= x\" {{ arith }}; apply arith_mod \"{value}\" \"{all}\" \"0\" \"{value}\" >> arith }} }}"),
            };
            mark(&mut self.lemmas, Place::Common);
            writeln!(self.lemmas, "\ntheorem {name}: !x y. x < {small}{need} ==> MOD (abfm {sf} {kind} {r} {s} y x) (alim {sf}) = {value}\nproof\n  intro\n  simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, ains_def, abits_def, alim_def, WORD_def, pow2_num, pow2_def]\n  {close}\nqed").unwrap();
            mark(&mut self.lemmas, Place::Back);
        }
        Ok((out, format!("apply {name} >> {TRY}")))
    }

    fn word_at(&self, load: Term) -> Option<String> {
        let Node::Load(memory, region, index, size) = self.flow.node(load) else {
            return None;
        };
        let place = self.flow.place(region, index, &plain);
        let memory = self.flow.heap(memory, region, &plain);
        Some(match size.bytes() {
            1 => format!("{memory} {place}"),
            n => format!("load {n} {memory} {place}"),
        })
    }

    fn older(&self, from: Term, to: Term) -> Option<String> {
        let first = self.word_at(from)?;
        let Node::Load(memory, region, index, _) = self.flow.node(from) else {
            return None;
        };
        let Node::Store(_, other, place, value, size) = self.flow.node(memory) else {
            return None;
        };
        if (region, index) == (other, place) {
            let rule = match size.bytes() {
                1 => "put_here".to_string(),
                _ => format!("packed_roundtrip; {{ rewrite [read_limits]; {TRY} }}"),
            };
            return Some(format!(
                "\"{first} = {}\" {{ apply {rule} }}",
                self.flow.show(value, &plain)
            ));
        }
        let small = format!("{{ {{ left; {TRY} }} | {{ right; {TRY} }} }}");
        let small = match region == other {
            true => small,
            false => {
                let both = [region, other].map(|r| [word(r.0), self.law.signature.room(r)]);
                let both = both
                    .concat()
                    .iter()
                    .map(|x| format!(" \"{x}\""))
                    .collect::<String>();
                format!("{{ apply parts_apart{both} {{ assumption | {{ apply separate_reverse; assumption }} }} {TRY} {TRY} {TRY} {TRY} {{ simp }} {{ simp }} }}")
            }
        };
        let rule = match self.flow.node(from) {
            Node::Load(_, _, _, size) if size.bytes() == 1 => "put_away",
            _ => "packed_disjoint",
        };
        let to = self.word_at(to)?;
        Some(format!("\"{first} = {to}\" {{ apply {rule}; {small} }}"))
    }

    fn touch(
        &mut self,
        m: &mut Simulation,
        i: usize,
        next: &str,
        (plan, form): (&[Term], &Form),
        (size, kind, regs, n, spot): (u8, u8, &[Reg], Reg, At),
    ) -> Result<(), String> {
        let first = *plan.first().ok_or(OPEN)?;
        let (memory, region, index, part) = match self.flow.node(first) {
            Node::Load(memory, region, index, part) => (memory, region, index, part),
            Node::Store(memory, region, index, _, part) => (memory, region, index, part),
            _ => return Err(OPEN.into()),
        };
        if kind != 0 && regs.contains(&31) {
            return Err(OPEN.into());
        }
        let halves = (1 << size) / part.bytes() as usize;
        if plan.len() < halves * regs.len() {
            return Err(OPEN.into());
        }
        let (nodes, plan) = plan.split_at(halves * regs.len() - 1);
        let nodes = [nodes, &plan[..1]].concat();
        let show = |x: Term| self.flow.show(x, &plain);
        let (width, load) = (1u64 << size, kind != 0);
        let whole = width * regs.len() as u64;
        let (base, len) = (word(region.0), self.law.signature.room(region));
        let (k, a) = (show(index), self.flow.place(region, index, &plain));
        let permit = if load { "R" } else { "W" };
        let held = m.memory.clone();
        let seen = self.flow.heap(memory, region, &plain);
        let fixed = !self.law.signature.writes(region);
        let (mask, outside) = (self.mask(), self.law.signature.excludes(region));
        let mut lines = vec![
            format!("have fits{i} \"{k} + {whole} <= {len}\" {TRY}"),
            format!("have end{i} \"{base} + {len} < WORD\" {{ apply span_end \"{base}\" \"{len}\" \"h\"; assumption }}"),
            format!("have allow{i} \"permits {permit} (({base}) + {k}) {whole}\" {{ apply access_window \"{permit}\" \"{base}\" \"{len}\" >> {{ assumption | arith }} }}"),
        ];
        let mut spots = Vec::new();
        for &x in &nodes {
            let (Node::Load(_, _, index, _) | Node::Store(_, _, index, ..)) = self.flow.node(x)
            else {
                return Err(OPEN.into());
            };
            spots.push((show(index), self.flow.place(region, index, &plain)));
        }
        if load {
            let (part, most) = (part.bytes(), part.limit());
            if held != "h" && !fixed {
                lines.push(format!("have ordinary{i} \"ordinary ({base}) ({len}) {held}\" {{ apply live_span \"{mask}\" \"{base}\" \"{len}\" \"h\" >> assumption }}"));
            }
            for (j, (k, a)) in spots.iter().enumerate() {
                let i = several(i, j);
                lines.push(match part {
                    1 => format!("have bound{i} \"{seen} (({base}) + {k}) < 256\" {{ apply typed_at \"{base}\" \"{len}\" >> {{ assumption | arith }} }}"),
                    _ => format!("have bound{i} \"load {part} {seen} (({base}) + {k}) < {most}\" {{ apply read_bound \"{base}\" \"{len}\" >> {{ assumption | arith | {{ rewrite [read_limits]; simp }} }} }}"),
                });
                if k == "0" {
                    lines.push(format!("unfold_at bound{i} [add_zero]"));
                }
                if held != seen {
                    lines.push(match part {
                        1 => format!("have same{i} \"{held} {a} = {seen} {a}\" {{ apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }} }}"),
                        _ => format!("have same{i} \"load {part} {held} {a} = load {part} {seen} {a}\" {{ apply live_packed_read \"{part}\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }} }}", super::touched(&mask)),
                    });
                }
            }
        }
        let mut past = Vec::new();
        for (j, &x) in nodes.iter().enumerate().filter(|_| load) {
            let (own, mut from) = (several(i, j), x);
            let mut names = Vec::new();
            for (n, to) in self.flow.older(x).into_iter().enumerate() {
                let line = self.older(from, to).ok_or(OPEN)?;
                lines.push(format!("have older{own}y{n} {line}"));
                names.push(format!("older{own}y{n}"));
                from = to;
            }
            if from != x {
                let last = self.word_at(from).or(Some(self.flow.show(from, &plain)));
                let (first, last) = (self.word_at(x), last);
                let (first, last) = (first.ok_or(OPEN)?, last.ok_or(OPEN)?);
                lines.push(format!(
                    "have past{own} \"{first} = {last}\" {{ rewrite [{}] }}",
                    names.join(", ")
                ));
                let most = part.limit();
                lines.push(format!("have bound{own} \"{last} < {most}\" {{ have least \"{first} < {most}\" {{ assumption }}; unfold_at least [past{own}]; assumption }}"));
            }
            past.push(from != x);
        }
        if k == "0" {
            lines.push(format!("unfold_at allow{i} [add_zero]"));
        }
        for line in lines {
            self.line(line);
        }
        let from = m.read(n);
        let steps = |b: &str, off: &str, to: &str| {
            match off.parse::<u64>() {
            Ok(off) if off >> 63 == 1 && !to.starts_with("(MOD") => format!("{{ unfold [WADD_def]; apply arith_mod \"{b} + {off}\" \"WORD\" \"1\" \"{to}\" >> {{ unfold [WORD_def]; {TRY} }} }}"),
            _ if to.starts_with("(MOD") => format!("{{ unfold [WADD_def, WORD_def]; {TRY} }}"),
            _ => format!("{{ apply wadd_small >> {{ {TRY} | {{ unfold [WORD_def]; {TRY} }} }} }}"),
        }
        };
        let moved = match spot {
            At::Near(1 | 2, _) => Some(self.flow.show(plan[1], &plain)),
            _ => None,
        };
        let mut veils = Vec::new();
        let double = match (size, kind) {
            (3, _) => 2,
            (_, 2) => 1,
            _ => 0,
        };
        let pair = regs.len() == 2;
        let head = match pair {
            true => format!("\"{double}\""),
            false => format!("\"{size}\""),
        };
        let kd = if load {
            format!(" \"{kind}\"")
        } else {
            String::new()
        };
        let mut all = vec![self.looked(m), "{ simp }".into(), POWER.to_string()];
        let t = regs[0];
        let (way, middle) = match spot {
            At::Near(way, off) if pair => {
                let off = off.to_string();
                let given = format!(" \"{width}\" \"{t}\" \"{}\" \"{n}\"", regs[1]);
                all[2] = "{ simp }".into();
                match moved.clone() {
                    None => {
                        all.push(steps(&from, &off, &a));
                        ("near", given + &quoted(&[&off, &from, &a]))
                    }
                    Some(g) => {
                        let address = match crate::flow::adopt::batched() {
                            true => "{ simp >> arith }",
                            false => "{ simp }",
                        };
                        all.extend(["{ simp }".into(), steps(&from, &off, &g), address.into()]);
                        let given = given + &quoted(&[&way.to_string(), &off, &from, &a, &g]);
                        ("moved", given)
                    }
                }
            }
            At::Near(way, off) => {
                let off = off.to_string();
                let given = format!("{kd} \"{width}\" \"{t}\" \"{n}\" \"{off}\"");
                match way {
                    0 | 1 => {
                        all.push(steps(&from, &off, &a));
                        let rule = if way == 0 { "near" } else { "before" };
                        (rule, given + &quoted(&[&from, &a]))
                    }
                    _ => {
                        let g = moved.clone().ok_or(OPEN)?;
                        all.push(steps(&a, &off, &g));
                        ("after", given + &quoted(&[&a, &g]))
                    }
                }
            }
            At::Far(r, ..) if form.old => {
                let raw = m.read(r);
                all.push(self.looked(m));
                all.extend((0..=usize::from(load)).map(|_| "{ simp }".to_string()));
                all.push(TRY.into());
                let given = format!("{kd} \"{width}\" \"{t}\" \"{n}\" \"{r}\"");
                let rule = if size == 0 { "single" } else { "eight" };
                (rule, given + &quoted(&[&raw, &from, &a]))
            }
            At::Far(r, wide, up) => {
                let by = up * size;
                let raw = if r == 31 { "0".into() } else { m.read(r) };
                let y = self.flow.show(plan[1], &plain);
                let turned = self.widened(true, (wide, by), &raw, &y)?;
                all.push(self.fetched(m, true, r, &raw));
                all.push(format!(
                    "{{ have by \"{up} * {size} = {by}\" {{ arith }}; rewrite [by]; {turned} }}"
                ));
                all.push(steps(&from, "", &a));
                let given = format!("{kd} \"{width}\" \"{t}\" \"{n}\"");
                (
                    "far",
                    given + &form.pick(&[4, 5, 6]) + &quoted(&[&raw, &y, &from, &a]),
                )
            }
        };
        let room = format!(
            "{{ {{ arith | {{ unfold [WORD_def]; unfold_at end{i} [WORD_def]; arith }} }} }}"
        );
        let tall = self.tall;
        let veil = |memory: &str| match tall {
            true => format!("(veil H {} {memory})", m.deep),
            false => memory.to_string(),
        };
        let mut clear = Vec::new();
        for (j, (k, a)) in spots.iter().step_by(halves).enumerate() {
            let i = several(i, j);
            let rule = match k.as_str() {
                "0" => "clear_head",
                _ => "clear_part",
            };
            clear.push(format!("have far \"clear H ({base}) ({len})\" {{ assumption }}; have out \"clear H {a} {width}\" {{ apply {rule} \"H\" \"{base}\" \"{len}\" >> {{ assumption | arith }} }}"));
            if self.tall && load {
                veils.push(format!("have unveil{i} \"load {width} {} {a} = load {width} {held} {a}\" {{ {}; apply veil_load; assumption }}", veil(&held), clear[j]));
            }
        }
        for line in veils {
            self.line(line);
        }
        let permitted = match pair {
            true => format!(
                "{{ have all \"2 * {width} = {whole}\" {{ arith }}; rewrite [all]; assumption }}"
            ),
            false => "{ assumption }".to_string(),
        };
        all.extend([room, permitted]);
        let spot = |j: usize| spots[j * halves].1.as_str();
        let next_to = |j: usize| {
            spots.len() > halves && j > 0 && format!("({} + {width})", spot(0)) == spot(1)
        };
        let away = |j: usize| match j {
            0 => String::new(),
            _ if next_to(j) => String::new(),
            _ => format!(
                "have at \"{} + {width} = {}\" {TRY}; rewrite [at]; ",
                spot(0),
                spot(1)
            ),
        };
        let mut values = Vec::new();
        let show = |x: Term| self.flow.show(x, &plain);
        let after = show(nodes[nodes.len() - 1]);
        if load {
            let made = &plan[plan.len() - regs.len()..];
            for (j, &x) in made.iter().enumerate() {
                let value = show(x);
                let own = &spots[j * halves..][..halves];
                let word = match size {
                    0 => format!("({seen} {})", own[0].1),
                    _ => format!("(load {width} {seen} {})", own[0].1),
                };
                let mut rules = Vec::new();
                let mut open = away(j);
                if regs.len() > 1 {
                    open = format!("have kind \"(if {double} = 1 then 2 else 1) = {kind}\" {{ simp }}; rewrite [kind]; {open}");
                }
                if self.tall {
                    rules.push(format!("unveil{}", several(i, j)));
                }
                if size == 0 {
                    rules.push("load_byte".to_string());
                }
                if halves > 1 {
                    let (a, b) = (&own[0].1, &own[1].1);
                    open.push_str(&format!(
                        "have next \"{a} + {} = {b}\" {TRY}; ",
                        part.bytes()
                    ));
                    rules.extend(["load_wide".to_string(), "next".to_string()]);
                }
                if held != seen {
                    let same = (0..halves).map(|k| format!("same{}", several(i, j * halves + k)));
                    rules.extend(same);
                }
                let mine = (0..halves).filter(|k| past[j * halves + k]);
                rules.extend(mine.map(|k| format!("past{}", several(i, j * halves + k))));
                if !rules.is_empty() {
                    open.push_str(&format!("rewrite [{}]; ", rules.join(", ")));
                }
                let close = match kind {
                    1 if halves > 1 => "simp [aldv_def] >> arith".to_string(),
                    1 => "apply take_plain; simp".to_string(),
                    2 if value != word => format!("have low \"MOD {word} {0} = {word}\" {{ apply arith_mod \"{word}\" \"{0}\" \"0\" \"{word}\" >> {{ assumption | arith }} }}; rewrite [low]; simp [aldv_def]", 1u128 << (8 * width)),
                    _ => format!("simp [aldv_def, asx_def, WORD_def, pow2_num, pow2_def]; {{ {TRY} | ifs >> {TRY} }}"),
                };
                all.push("{ simp }".to_string());
                let small = match kind {
                    2 if value != word => format!("{{ {TRY} | {{ simp [asx_def, WORD_def, pow2_num, pow2_def]; ifs >> {TRY} }} }}"),
                    _ => format!("{{ {TRY} | {{ unfold [WORD_def]; {TRY} }} }}"),
                };
                values.push((value, format!("{{ {open}{close} }}"), small));
            }
            if regs.len() == 1 {
                all.push("{ simp }".to_string());
            }
            all.extend(values.iter().flat_map(|v| [v.1.clone(), v.2.clone()]));
        } else {
            let mut before = held;
            let mut kept = Vec::new();
            for (j, &t) in regs.iter().enumerate() {
                let own = &nodes[j * halves..][..halves];
                let raw = if t == 31 { "0".into() } else { m.read(t) };
                all.push(match way {
                    "eight" | "single" => self.looked(m),
                    _ => self.fetched(m, true, t, &raw),
                });
                let next = show(own[halves - 1]);
                let mut parts = Vec::new();
                for &x in own {
                    let Node::Store(_, _, _, value, _) = self.flow.node(x) else {
                        return Err(OPEN.into());
                    };
                    parts.push(show(value));
                }
                let proof = match size {
                    3 if matches!(halves, 4 | 8) => super::batches::transfer(
                        self.flow,
                        &self.law.signature,
                        own,
                        &spots[j * halves..][..halves],
                        &raw,
                    )
                    .ok_or(OPEN)?,
                    _ if halves > 1 => {
                        let (a, b) = (&spots[j * halves].1, &spots[j * halves + 1].1);
                        let given = quoted(&[&before, a, &raw, &parts[0], &parts[1], b, &next]);
                        format!(
                            "{{ apply store_halves{given} >> {{ {TRY} | rewrite [reflexive] }} }}"
                        )
                    }
                    0 => format!("{{ apply store_one; {TRY} }}"),
                    3 => TRY.to_string(),
                    _ if raw == parts[0] => "{ rewrite [reflexive] }".into(),
                    _ => format!("{{ apply store_low_{width}; {TRY} }}"),
                };
                kept.push((raw, proof, before, next.clone()));
                before = next;
            }
            if kept.len() == 2 || self.tall {
                for (j, (raw, proof, before, next)) in kept.iter().enumerate() {
                    let a = spot(j);
                    self.line(format!(
                        "have kept{i}x{j} \"store {width} {before} {a} {raw} = {next}\" {proof}"
                    ));
                    if self.tall {
                        let (own, near, then) = (veil(before), &clear[j], veil(next));
                        let moved = veil(&format!("(store {width} {before} {a} {raw})"));
                        self.line(format!("have hid{i}x{j} \"store {width} {own} {a} {raw} = {then}\" {{ {near}; have moved \"store {width} {own} {a} {raw} = {moved}\" {{ apply veil_store; assumption }}; rewrite [moved, kept{i}x{j}] }}"));
                    }
                }
                let name = if self.tall { "hid" } else { "kept" };
                all.push(match (kept.len(), next_to(1)) {
                    (1, _) => format!("{{ rewrite [{name}{i}x0] }}"),
                    (_, true) => format!("{{ rewrite [{name}{i}x0, {name}{i}x1] }}"),
                    _ => format!(
                        "{{ have at \"{} + {width} = {}\" {TRY}; rewrite [{name}{i}x0, at, {name}{i}x1] }}",
                        spot(0),
                        spot(1)
                    ),
                });
            } else {
                all.push(kept[0].1.clone());
            }
            let blocks = self.flow.blocks.iter();
            let mut told = blocks.flat_map(|b| &b.items);
            let last = nodes[nodes.len() - 1];
            if !told.any(|item| matches!(item, super::Item::Write(x) if *x == last)) {
                for &x in &nodes {
                    for line in self.wrote(x)? {
                        self.line(line);
                    }
                }
            }
            values.extend(kept.into_iter().map(|v| (v.0, v.1, String::new())));
        }
        let mut given = String::new();
        for value in &values {
            given += &quoted(&[&value.0]);
        }
        if !load {
            given += &quoted(&[&veil(&after)]);
        }
        let rule = if load { "load" } else { "store" };
        let rule = match regs.len() {
            1 => format!("step_{rule}_{way}"),
            _ => format!("step_pair_{rule}_{way}"),
        };
        self.apply(&rule, &format!(" {head}{middle}{given}"), next, &all);
        if let Some(moved) = moved {
            m.write(n, moved);
        }
        match load {
            true => {
                for (&t, value) in regs.iter().zip(values) {
                    m.write(t, value.0);
                }
            }
            false => m.memory = after,
        }
        Ok(())
    }

    fn named_choice(
        &mut self,
        m: &Simulation,
        op: Insn,
        at: usize,
        cond: &str,
        positive: bool,
        value: &str,
    ) -> bool {
        let (yes, no) = match op {
            Insn::Select(_, 31, 31, 1, true) => (1, 0),
            Insn::Select(_, 31, 31, 2, true) => (0, 1),
            _ => return false,
        };
        let rule = if positive { "take_yes" } else { "take_no" };
        self.line(format!("have bit{at} \"(if ({cond}) then {yes} else {no}) = {value}\" {{ apply {rule} >> {{ assumption | arith }} }}\n  apply enter \"{}\" {{ assumption }}", op.term()));
        self.advance(at, at + 4, &format!(", bit{at}"), m);
        true
    }

    fn decided(
        &self,
        m: &Simulation,
        op: Insn,
        [x, y, z]: [&str; 3],
        holds: bool,
    ) -> Result<(String, Vec<String>), String> {
        let Some(Scalar::Choice(wide, not, more, d, [n, r], test)) = op.scalar() else {
            return Err(OPEN.into());
        };
        let (form, sf) = (Form::new(op), u8::from(wide));
        let value = if holds { x } else { z };
        let close = match (holds, not, more) {
            (true, ..) => {
                let rule = if wide { "keep_word" } else { "keep_low" };
                format!("{{ apply {rule}; {TRY} }}")
            }
            (_, false, false) => {
                format!("{{ apply second_same; {} }}", self.small(wide, y))
            }
            (_, false, true) => {
                let sum = format!("({y} + 1)");
                let rule = format!("apply second_next; {}", self.small(wide, &sum));
                settled(
                    &format!("MOD (acs {sf} 0 1 {y}) (alim {sf})"),
                    &sum,
                    &rule,
                    z,
                )
            }
            (_, true, false) => {
                let out = format!("(DIFF {} {y})", limit(wide) - 1);
                let rule = format!(
                    "apply second_not {{ simp [alim_def, WORD_def] }} {}",
                    self.small(wide, y)
                );
                settled(
                    &format!("MOD (acs {sf} 1 0 {y}) (alim {sf})"),
                    &out,
                    &rule,
                    z,
                )
            }
            (_, true, true) => {
                let out = if wide {
                    format!("(WSUB 0 {y})")
                } else {
                    format!("(MOD (DIFF 4294967296 {y}) 4294967296)")
                };
                settled(
                    &format!("MOD (acs {sf} 1 1 {y}) (alim {sf})"),
                    &out,
                    "simp [acs_def, alim_def, WSUB_def]",
                    z,
                )
            }
        };
        let rule = if holds { "pick_first" } else { "pick_second" };
        let read = self.holding(m, test, holds)?;
        let given = form.pick(&[0, 1, 2, 4, 5])
            + &quoted(&[x, y])
            + &form.pick(&[6])
            + &quoted(&[&d.to_string(), value]);
        let all = vec![
            "{ simp }".to_string(),
            self.fetched(m, wide, n, x),
            self.fetched(m, wide, r, y),
            format!("{{ apply {rule} {read} {close} }}"),
        ];
        Ok((given, all))
    }

    pub(super) fn halved(&mut self, k: usize, m: &Simulation) -> Result<(), String> {
        let End::Branch(fact, yes, no) = self.flow.blocks[k].end else {
            return Err("unexpected end of a block".into());
        };
        let (fact, yes, no) = match fact.1 {
            Cmp::Ne => (fact.invert(), no, yes),
            _ => (fact, yes, no),
        };
        let text = self.flow.state(fact, &plain);
        let other = self.flow.state(fact.invert(), &plain);
        self.line(format!("cases \"{text}\"\n  {{"));
        self.arrive(k, m, yes)?;
        self.line(format!(
            "}}\n  {{ have side \"{other}\" {{ assumption | arith | {{ diffs; arith }} }}"
        ));
        self.arrive(k, m, no)?;
        self.line("}");
        Ok(())
    }

    pub(super) fn favored(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
        choice: Choice,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let (op, at) = (segment.code[i], segment.offset + 4 * i);
        let Some(Scalar::Choice(.., d, _, test)) = op.scalar() else {
            return Err(OPEN.into());
        };
        let plan = segment.plan.get(&i).cloned().ok_or(OPEN)?;
        let turned = self.flow.number(plan[3]) == Some(1);
        let End::Branch(fact, ..) = self.flow.blocks[k].end else {
            return Err("missing test of a choice".into());
        };
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let (cond, yes) = condition(test, m.low, &a, &b)?;
        let show = |x: Term| self.flow.show(x, &plain);
        let [x, y, z] = [show(plan[0]), show(plan[1]), show(plan[2])];
        self.line(format!("cases \"{cond}\""));
        for positive in [true, false] {
            let holds = positive == yes;
            let first = holds != turned;
            let fact = if first { fact } else { fact.invert() };
            let sign = if positive { "" } else { "~" };
            let text = self.flow.state(fact, &plain);
            let value = if holds { x.clone() } else { z.clone() };
            let guard = format!("{{ have guard{i} \"{sign}({cond})\" {{ assumption }}\n  have side{i} \"{text}\" {{ assumption | arith | {{ diffs; arith }} }}");
            self.line(guard);
            if !self.named_choice(m, op, at, &cond, positive, &value) {
                let (given, all) = self.decided(m, op, [&x, &y, &z], holds)?;
                self.apply("step_pick", &given, &place(at + 4), &all);
                if !self.spills() {
                    self.line("rewrite [UPDATE_def]");
                }
            }
            let mut side = m.clone();
            side.write(d, value);
            let arm = choice.arms[usize::from(!first)];
            self.leave_chain(k, &side, i + 1, arm, choice.to)?;
            self.line("}");
        }
        Ok(())
    }

    fn holding(&self, m: &Simulation, test: u8, holds: bool) -> Result<String, String> {
        if !SIGNED.contains(&test) {
            return Ok(unsigned());
        }
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let own = if holds { "signed_true" } else { "signed_false" };
        let given = quoted(&[if m.low { "0" } else { "1" }, &a, &b]);
        let ranked = self.ranked(m, &a, &b);
        Ok(format!("{{ apply {own}{given} {ranked} {{ simp [signed_test_def, turned_low, turned_word]; {{ assumption | arith }} }} }}"))
    }

    fn ranked(&self, m: &Simulation, a: &str, b: &str) -> String {
        let [a, b] = [a, b].map(|x| self.small(!m.low, x));
        let order = format!("{{ assumption | {{ apply compare_order {a} {b} }} }}");
        format!("{{ simp }} {{ simp }} {order} {a} {b}")
    }

    fn asked(&self, m: &Simulation, step: Scalar, plan: &[Term]) -> Result<Tested, String> {
        let show = |x: Term| self.flow.show(x, &plain);
        let (off, rule, given, reads, cond, direct) = match step {
            Scalar::Zero(true, false, t, off) => {
                let x = m.read(t);
                let given = format!(" \"{t}\" \"{x}\"");
                (
                    off,
                    BranchRule::Empty,
                    given,
                    self.looked(m),
                    format!("{x} = 0"),
                    true,
                )
            }
            Scalar::Zero(wide, not, t, off) => {
                let x = show(plan[0]);
                let given = format!(" \"{}\" \"{}\" \"{t}\"", u8::from(wide), u8::from(not));
                let read = self.fetched(m, wide, t, &x);
                let cond = format!("{x} = 0");
                let given = given + &quoted(&[&x]);
                (
                    off,
                    BranchRule::Register("step_zero"),
                    given,
                    read,
                    cond,
                    !not,
                )
            }
            Scalar::Bit(set, t, bit, off) => {
                let (raw, x) = (m.read(t), show(plan[0]));
                let given = format!(" \"{}\" \"{t}\" \"{bit}\"", u8::from(set));
                let given = given + &quoted(&[&raw, &x]);
                let read = format!(
                    "{} {{ simp [afield_def, pow2_num, pow2_def]; {TRY} }}",
                    self.fetched(m, true, t, &raw)
                );
                let cond = format!("{x} = 0");
                (
                    off,
                    BranchRule::Register("step_bit"),
                    given,
                    read,
                    cond,
                    !set,
                )
            }
            Scalar::Test(cond, off) => {
                let (a, b) = m.flags.clone().ok_or("missing compare")?;
                let (text, direct) = condition(cond, m.low, &a, &b)?;
                let mut given = format!(" \"{cond}\"");
                let (mut rule, mut reads) = ("step_cond", String::new());
                if SIGNED.contains(&cond) {
                    rule = "step_cond_signed";
                    given += &quoted(&[if m.low { "0" } else { "1" }, &a, &b]);
                    reads = format!(
                        "{} {{ simp [signed_test_def, turned_low, turned_word]; {} }}",
                        self.ranked(m, &a, &b),
                        "{ assumption | arith | simp }"
                    );
                }
                (off, BranchRule::Flags(rule), given, reads, text, direct)
            }
            _ => return Err(OPEN.into()),
        };
        Ok(Tested {
            off,
            rule,
            given,
            reads,
            cond,
            direct,
        })
    }

    pub(super) fn skipped(&mut self, k: usize, m: &Simulation, i: usize) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let (op, at) = (segment.code[i], segment.offset + 4 * i);
        if !matches!(op, Insn::Plain(_)) {
            return self.skipped_plainly(m, op, i, (at, None));
        }
        let step = op.scalar().ok_or(OPEN)?;
        let plan = segment.plan.get(&i).cloned().unwrap_or_default();
        let told = self.asked(m, step, &plan)?;
        let sign = if told.direct { "~" } else { "" };
        let apply = told.apply(false, &place(at + 4), JUMP);
        self.line(format!(
            "have guard{i} \"{sign}({})\" {{ assumption | arith | {{ diffs; arith }} }}\n  {apply}",
            told.cond
        ));
        Ok(())
    }

    fn skipped_plainly(
        &mut self,
        m: &Simulation,
        op: Insn,
        i: usize,
        (at, far): (usize, Option<usize>),
    ) -> Result<(), String> {
        let (jump, taken, zero) = match op {
            Insn::Bhs(d) | Insn::Beq(d) => (u64::from(d), true, None),
            Insn::Blo(d) | Insn::Bne(d) => (d.into(), false, None),
            Insn::RepeatHs(d) => (0u64.wrapping_sub(d.into()), true, None),
            Insn::RepeatNe(d) | Insn::Repeat(d) => (0u64.wrapping_sub(d.into()), false, None),
            Insn::Empty(n, d) => (d.into(), true, Some((n, "empty_test", ""))),
            Insn::Filled(n, d) => (d.into(), false, Some((n, "filled_test", " { simp }"))),
            _ => return Err(OPEN.into()),
        };
        let (a, b) = match zero {
            Some((n, ..)) => (m.read(n), "0".into()),
            None => m.flags.clone().ok_or("missing compare")?,
        };
        let cond = match op {
            Insn::Bhs(_) | Insn::Blo(_) | Insn::RepeatHs(_) | Insn::Repeat(_) => {
                format!("{b} <= {a}")
            }
            _ => format!("{a} = {b}"),
        };
        let holds = taken == far.is_some();
        let sign = if holds { "" } else { "~" };
        let choose = if holds { "take_yes" } else { "take_no" };
        let (here, near) = (place(at), place(far.unwrap_or(at + 4)));
        self.line(format!(
            "have guard{i} \"{sign}({cond})\" {{ assumption | arith | {{ diffs; arith }} }}"
        ));
        let choice = format!("{{ apply {choose} {{ assumption }} {JUMP} }}");
        if let Some((n, rule, own)) = zero {
            let small = if own.is_empty() { "" } else { TRY };
            let read = self.looked(m);
            self.line(format!("apply {rule} \"{n}\" \"{a}\" \"{near}\" \"{jump}\" {{ assumption }}{own} {read} {small} {choice}"));
            return Ok(());
        }
        let plain = a == b || a.parse::<u64>().is_ok() && b.parse::<u64>().is_ok();
        if far.is_none() && (plain || a == b && cond.contains(" = ")) {
            self.line(format!("apply enter \"{}\" {{ assumption }}\n  have pc{at} \"WADD {here} 4 = {near}\" {JUMP}\n  rewrite [go_def, ago_def, aholds_def, select_yes, select_no, reflexive, pc{at}]", op.term()));
            return Ok(());
        }
        let (yes, no) = if taken { (jump, 4) } else { (4, jump) };
        let extra = match op {
            Insn::Beq(_) => ", ago_def, aholds_def, select_yes, reflexive",
            _ => "",
        };
        self.line(format!("apply enter \"{}\" {{ assumption }}\n  have pc{at} \"(if {cond} then WADD {here} {yes} else WADD {here} {no}) = {near}\" {choice}\n  rewrite [go_def{extra}, pc{at}]", op.term()));
        Ok(())
    }

    pub(super) fn strays(&self, m: &Simulation, op: Insn) -> bool {
        if self.code.flat.is_empty() {
            return false;
        }
        let base = match op {
            Insn::Store(_, _, _, crate::model::Size::Double) if crate::flow::adopt::batched() => {
                return true
            }
            Insn::Load(_, n, ..)
            | Insn::Store(_, n, ..)
            | Insn::Take(_, n, ..)
            | Insn::Give(_, n, ..)
            | Insn::Fetch(_, n, ..)
            | Insn::Place(_, n, ..) => n,
            Insn::LoadTwo(_, _, n, _) | Insn::StoreTwo(_, _, n, _) if !m.spots.contains_key(&n) => {
                n
            }
            _ => return false,
        };
        self.region(&m.read(base)).is_err()
    }

    pub(super) fn decides(&self, k: usize, op: Insn) -> bool {
        let tests = |s| matches!(s, Scalar::Zero(..) | Scalar::Bit(..) | Scalar::Test(..));
        !self.code.flat.is_empty()
            && matches!(self.flow.blocks[k].end, End::Jump(..))
            && op.scalar().is_some_and(tests)
    }

    pub(super) fn decided_on(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
        to: usize,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let (op, at) = (segment.code[i], segment.offset + 4 * i);
        let step = op.scalar().ok_or(OPEN)?;
        let plan = segment.plan.get(&i).cloned().unwrap_or_default();
        let told = self.asked(m, step, &plan)?;
        let (cond, direct) = (&told.cond, told.direct);
        let far = (at as i64 + told.off) as usize;
        let jump = told.off.cast_unsigned();
        let (here, there) = (place(at), place(far));
        let go = match told.off < 0 {
            true => "{ assumption }",
            false => JUMP,
        };
        if told.off < 0 {
            self.line(format!("have raw \"WADD {here} {jump} = p + {far}\" {{ apply pc_back >> arith }}\n  have back \"WADD {here} {jump} = {there}\" {{ arith }}"));
        }
        let sign = if direct { "" } else { "~" };
        self.line(format!(
            "have guard{i} \"{sign}({cond})\" {{ assumption | arith | {{ diffs; arith }} }}"
        ));
        if matches!(op, Insn::Plain(_)) {
            self.line(told.apply(true, &there, go));
            return self.arrive(k, m, to);
        }
        let choose = if direct { "take_yes" } else { "take_no" };
        let choice = format!("{{ apply {choose} {{ assumption }} {go} }}");
        let zero = match op {
            Insn::Empty(n, _) => Some((n, "empty_test", "")),
            Insn::Filled(n, _) => Some((n, "filled_test", " { simp }")),
            _ => None,
        };
        if let Some((n, rule, own)) = zero {
            let small = if own.is_empty() { "" } else { TRY };
            let read = self.looked(m);
            self.line(format!("apply {rule} \"{n}\" \"{}\" \"{there}\" \"{jump}\" {{ assumption }}{own} {read} {small} {choice}", m.read(n)));
            return self.arrive(k, m, to);
        }
        let (yes, no) = if direct { (jump, 4) } else { (4, jump) };
        let (a, b) = m.flags.clone().ok_or("missing compare")?;
        let plain = a == b || a.parse::<u64>().is_ok() && b.parse::<u64>().is_ok();
        let place = match plain {
            true => format!("WADD {here} {jump}"),
            false => format!("(if {cond} then WADD {here} {yes} else WADD {here} {no})"),
        };
        let choice = if plain { go } else { &choice };
        self.line(format!("apply enter \"{}\" {{ assumption }}\n  have pc{at} \"{place} = {there}\" {choice}\n  rewrite [go_def, ago_def, aholds_def, select_yes, select_no, reflexive, pc{at}]", op.term()));
        self.arrive(k, m, to)
    }

    pub(super) fn forked(
        &mut self,
        k: usize,
        m: &Simulation,
        i: usize,
        facts: &Known,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let (op, at) = (segment.code[i], segment.offset + 4 * i);
        let step = op.scalar().ok_or(OPEN)?;
        let plan = segment.plan.get(&i).cloned().unwrap_or_default();
        let jumped = segment.jumped.ok_or("missing jump")?;
        let End::Branch(fact, yes, no) = self.flow.blocks[k].end else {
            return Err("unexpected branch".into());
        };
        let swapped = jumped == no;
        let other = if swapped { yes } else { no };
        let told = self.asked(m, step, &plan)?;
        let (off, cond, direct) = (told.off, &told.cond, told.direct);
        let far = (at as i64 + off) as usize;
        let jump = off.cast_unsigned();
        if off < 0 {
            let (here, there) = (place(at), place(far));
            self.line(format!("have raw \"WADD {here} {jump} = p + {far}\" {{ apply pc_back >> arith }}\n  have back \"WADD {here} {jump} = {there}\" {{ arith }}"));
        }
        self.line(format!("cases \"{cond}\""));
        for positive in [true, false] {
            let takes = positive == direct;
            let sign = if positive { "" } else { "~" };
            let to = place(if takes { far } else { at + 4 });
            let go = match takes && off < 0 {
                true => "{ assumption }",
                false => JUMP,
            };
            let apply = told.apply(takes, &to, go);
            self.line(format!(
                "{{ have guard{i} \"{sign}({cond})\" {{ assumption }}\n  {apply}"
            ));
            let fact = if takes != swapped {
                fact
            } else {
                fact.invert()
            };
            let text = self.flow.state(fact, &plain);
            self.line(format!(
                "have side{i} \"{text}\" {{ assumption | arith | {{ diffs; arith }} }}"
            ));
            let mut side = m.clone();
            match takes {
                true => self.arrive(k, &side, jumped)?,
                false => self.run(k, &mut side, i + 1, other, facts)?,
            }
            self.line("}");
        }
        Ok(())
    }
}
