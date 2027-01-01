use super::{library, local};
use crate::arm::scalar::{scalar, Scalar};
use crate::arm::table::meaning;
use crate::arm::{Reg, Single, Trio, Vector, SLOT};
use crate::contract::comparison;
use crate::flow::{build, Unit};
use crate::model::{Cmp, Size};
use crate::parse::Function;
use std::fmt::Write;

const RULES: &[&str] = &[
    super::ADDRESSES,
    super::vector::RULES,
    super::foreign::vector::RULES,
    include_str!("../../../proof/packing.thy"),
    super::reduction::PACKED,
    super::reduction::marks::RULES,
    super::reduction::RULES,
    include_str!("../../../proof/countshift.thy"),
    include_str!("../../../proof/pack_fixed.thy"),
    include_str!("../../../proof/pack_tail.thy"),
    include_str!("../../../proof/pack_reserve.thy"),
    include_str!("../../../proof/selectors.thy"),
    include_str!("../../../proof/unpack.thy"),
    include_str!("../../../proof/unpack_words.thy"),
    include_str!("../../../proof/pack_stores.thy"),
    include_str!("../../../proof/drop_masks.thy"),
    super::FOREIGN,
    include_str!("../../../proof/pack_advance.thy"),
    include_str!("../../../proof/pack_probe.thy"),
    include_str!("../../../proof/pack_pairs.thy"),
    include_str!("../../../proof/pack_setup.thy"),
    include_str!("../../../proof/pack_shift.thy"),
    include_str!("../../../proof/pack_unzip.thy"),
    include_str!("../../../proof/pack_writes.thy"),
    include_str!("../../../proof/selector_lanes.thy"),
    include_str!("../../../proof/pack_budget.thy"),
    include_str!("../../../proof/pack_gate.thy"),
    include_str!("../../../proof/pack_dense.thy"),
    include_str!("../../../proof/pack_masks.thy"),
    include_str!("../../../proof/selector_run.thy"),
    include_str!("../../../proof/pack_mixed.thy"),
    include_str!("../../../proof/pack_scan.thy"),
    include_str!("../../../proof/pack_route.thy"),
    include_str!("../../../proof/pack_edit.thy"),
    include_str!("../../../proof/pack_classify.thy"),
    include_str!("../../../proof/pack_cycle.thy"),
];

struct Layout {
    code: Vec<String>,
    keep: Cmp,
    key: u8,
    budget: usize,
    edit: Option<u8>,
    emit: usize,
    store: usize,
    dense: usize,
}

fn condition(c: Cmp) -> &'static str {
    match c {
        Cmp::Eq => "eq",
        Cmp::Ne => "ne",
        Cmp::Lt => "lo",
        Cmp::Le => "ls",
        Cmp::Gt => "hi",
        Cmp::Ge => "hs",
    }
}

fn mask(c: Cmp) -> (&'static str, &'static str) {
    match c {
        Cmp::Eq | Cmp::Ne => ("Vector (Vceq d n m)", "lane_equal 0 a b 0"),
        Cmp::Lt => ("Wide (Wthree 1 7 0 d n m)", "lane_least 0 a b 0"),
        Cmp::Le => ("Vector (Vhi d n m)", "lane_above 0 a b 0"),
        Cmp::Gt => ("Wide (Wthree 1 7 0 d m n)", "lane_least 0 b a 0"),
        Cmp::Ge => ("Vector (Vhi d m n)", "lane_above 0 b a 0"),
    }
}

fn backward(delta: usize) -> u64 {
    (delta as u64).wrapping_neg()
}

fn predicate(key: u32, compare: u32, next: u32) -> Option<(Cmp, u8)> {
    const INPUT: Reg = SLOT;
    const MASK: Reg = SLOT + 1;
    const KEY: Reg = SLOT + 27;
    let Scalar::Single(Single::Fixed(Size::Byte, true, KEY, value)) = scalar(key)? else {
        return None;
    };
    let Vector::Three(op, Size::Byte, MASK, a, b) = Vector::read(compare)? else {
        return None;
    };
    let keep = match (op, a, b, scalar(next)?) {
        (Trio::Equal, INPUT, KEY, Scalar::Lanes(Vector::AddAcross(Size::Byte, MASK, MASK))) => {
            Cmp::Eq
        }
        (op, a, b, Scalar::Single(Single::Not(true, MASK, MASK))) => match (op, a, b) {
            (Trio::Equal, INPUT, KEY) => Cmp::Ne,
            (Trio::Above, INPUT, KEY) => Cmp::Le,
            (Trio::Above, KEY, INPUT) => Cmp::Ge,
            (Trio::Least, INPUT, KEY) => Cmp::Lt,
            (Trio::Least, KEY, INPUT) => Cmp::Gt,
            _ => return None,
        },
        _ => return None,
    };
    Some((keep, u8::try_from(value).ok()?))
}

impl Layout {
    fn read(bytes: &[u8]) -> Option<Self> {
        let (words, []) = bytes.as_chunks::<4>() else {
            return None;
        };
        let word = |i: usize| words.get(i).copied().map(u32::from_le_bytes);
        let (keep, key) = predicate(word(5)?, word(9)?, word(10)?)?;
        let budget = if keep == Cmp::Eq { 48 } else { 52 };
        let direct = key == 0 && matches!(keep, Cmp::Eq | Cmp::Ne);
        let gate = if direct { 4 } else { 8 };
        let setup = budget + 164;
        let (edit, pad) = match scalar(word(setup / 4)?) {
            Some(Scalar::Single(Single::Fixed(Size::Byte, true, reg, value)))
                if reg == SLOT + 20 =>
            {
                let first = (setup + 4 + 68) / 4;
                for lane in 0..4 {
                    let Vector::Three(Trio::Add, Size::Byte, d, n, m) =
                        Vector::read(word(first + lane)?)?
                    else {
                        return None;
                    };
                    if d != SLOT + lane as Reg || n != d || m != reg {
                        return None;
                    }
                }
                (Some(u8::try_from(value).ok()?), 20)
            }
            _ => (None, 0),
        };
        let emit = budget + 424 + pad + gate;
        let store = emit + if edit.is_some() { 4 } else { 0 };
        let dense = store + 16;
        if bytes.len() != dense + if edit.is_some() { 16 } else { 24 } {
            return None;
        }
        let code = words
            .iter()
            .map(|word| Some(meaning(u32::from_le_bytes(*word))?.text()))
            .collect::<Option<_>>()?;
        Some(Self {
            code,
            keep,
            key,
            budget,
            edit,
            emit,
            store,
            dense,
        })
    }

    fn probe(&self) -> String {
        if self.keep == Cmp::Eq {
            return "apply pack_read_equal >> { assumption | arith | simp [add_assoc] }".into();
        }
        let drop = self.keep.invert();
        let flag = if drop == Cmp::Eq {
            "ceq"
        } else {
            condition(drop)
        };
        let relation = comparison(drop, "x", "k");
        let insn = &self.code[9];
        format!(
            r#"apply pack_read_inverse "{insn}" "\x k. {relation}" >>
      {{ assumption | apply pack_probe_{flag} | arith | {{ intro; split >> {{ intro; arith }} }} | simp [add_assoc] }}"#
        )
    }

    fn masks(&self) -> String {
        let (start, code) = if self.keep == Cmp::Eq {
            (
                "apply pack_classify_equal".to_string(),
                "pack_masks_equal_code",
            )
        } else {
            let flag = condition(self.keep);
            let (ins, cmp) = mask(self.keep);
            (
                format!(
                    r#"apply pack_classify_plain "\d n m. {ins}" "\a b. {cmp}" {{ apply pack_detect_{flag} }}"#
                ),
                "pack_masks_code",
            )
        };
        format!("{start}\n      unfold [{code}_def, mask_layout_def]; conjs >> {{ assumption | simp [add_assoc] }}")
    }

    fn gate(&self) -> String {
        let key = self.key;
        let flag = condition(self.keep);
        let pc = self.emit - 4;
        let back = backward(pc - self.budget - 412 - self.padding());
        let step = if key == 0 && matches!(self.keep, Cmp::Eq | Cmp::Ne) {
            let rule = if self.keep == Cmp::Eq {
                "pack_gate_eq_zero"
            } else {
                "pack_gate_zero"
            };
            format!(r#"apply {rule} "{back}""#)
        } else {
            format!(r#"apply pack_gate_{flag} "{key}" "{back}" "s + {pc}""#)
        };
        format!(
            r#"{step} >> {{ assumption | arith |
      {{ apply pc_back {{ rewrite [WORD_def]; arith }} {{ arith }} }} |
      {{ rewrite [add_assoc]; apply pc_back {{ rewrite [WORD_def]; arith }} {{ arith }} }} |
      {{ apply wadd_small >> arith }} | simp [add_assoc] }}"#
        )
    }

    fn padding(&self) -> usize {
        if self.edit.is_some() {
            20
        } else {
            0
        }
    }

    fn operation(&self) -> String {
        match self.edit {
            Some(k) => format!(r"(\x. MOD (x + {k}) 256)"),
            None => "pack_plain".to_owned(),
        }
    }

    fn arguments(&self) -> [String; 4] {
        let (input, start, body) = match self.edit {
            Some(k) => (format!(r"(\v. v = vall (lane_spread 0 {k} 0 0))"), 4, 16),
            None => (r"(\v. T)".to_owned(), 0, 0),
        };
        [self.operation(), input, start.to_string(), body.to_string()]
    }

    fn stages(&self) -> [String; 4] {
        let end = self.budget + self.padding() + 404;
        let resume = backward(self.dense + if self.edit.is_some() { 12 } else { 20 } - end);
        let done = r"conjs >> { assumption | { rewrite [add_assoc]; apply pc_back { rewrite [WORD_def]; arith } { arith } } | simp [add_assoc] }";
        match self.edit {
            None => {
                let bypass = backward(self.dense + 8 - end);
                [
                    format!(
                        r#"left; split {{ simp }}; split {{ arith }}
        unfold [pack_copy_code_def]; exists "{bypass}"; exists "{resume}"; {done}"#
                    ),
                    "simp; apply pack_edit_none".into(),
                    "apply pack_edit_byte_plain".into(),
                    "simp; apply pack_seed_none".into(),
                ]
            }
            Some(k) => [
                format!(
                    r#"right; split {{ apply pack_edit_limited; intro; arith }}
        unfold [pack_write_code_def]; exists "{resume}"; {done}"#
                ),
                format!(
                    r#"apply pack_edit_plus "{k}" {{ unfold [pack_edit_add_code_def]; conjs >> simp [add_assoc] }} {{ arith }} {{ arith }}"#
                ),
                format!(
                    r#"apply pack_edit_byte_add "{k}" {{ arith }} {{ assumption }} {{ apply setup_pc >> arith }}"#
                ),
                format!(
                    r#"apply pack_seed_splat "{k}" {{ simp [add_assoc] }} {{ arith }} {{ arith }}"#
                ),
            ],
        }
    }

    fn layout(&self, out: &mut String, test: &str) {
        let Self {
            ref code,
            budget,
            key,
            dense,
            store,
            ..
        } = *self;
        let len = code.len() * 4;
        let emit = self.emit;
        let pad = self.padding();
        let tail = budget + 412 + pad - 16;
        let retry = backward(budget + 24 - 28);
        let all = dense - (budget + 240 + pad);
        let done = store + 8 - (budget + 416 + pad);
        let repeat = backward(store + 4 - (budget + 412 + pad));
        let [op, param, init, span] = self.arguments();
        let again = backward(244 + if self.edit.is_some() { 16 } else { 0 });
        let [full, vector, scalar, seed] = self.stages();
        let probe = self.probe();
        let masks = self.masks();
        let gate = self.gate();
        writeln!(out, r#"theorem pack_bound: !f s.
  installed code_image f s ==> s + {len} < WORD ==>
  pack_layout {op} {param} {init} {span} (s + {emit}) f s (s + {budget}) (s + {dense}) (s + {store}) {key} {test}
proof
  intro; unfold_at h1 [code_image_def, installed_def, add_assoc]
  unfold [pack_layout_def]; exists "{tail}"; exists "{retry}"
  conjs
  {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }}
  {{ apply wadd_small >> arith }}
  {{ assumption }}
  {{ {probe} }}
  {{ unfold [pack_budget_code_def]; conjs >> {{ assumption | simp [add_assoc] }} }}
  {{ rewrite [add_assoc]; apply pc_back {{ rewrite [WORD_def]; arith }} {{ arith }} }}
  {{ simp [add_assoc] }}
  {{ unfold [pack_table_code_def]; conjs >> {{ assumption | simp [add_assoc] }} }}
  {{ unfold [pack_cycle_code_def, pack_block_code_def]; conjs
    {{ simp [add_assoc] }} {{ simp [add_assoc] }}
    {{ {masks} }}
    {{ unfold [pack_route_code_def]; exists "{all}"; conjs
      {{ simp [add_assoc] }} {{ simp [add_assoc] }} {{ simp [add_assoc] }} {{ apply wadd_small >> arith }}
      {{ unfold [pack_mixed_code_def, pack_shift_code_def, pack_unzip_code_def, pack_writes_code_def]
        conjs >> {{ assumption | simp [add_assoc] }} }}
      {{ unfold [pack_full_code_def]; {full} }} }}
    {{ {vector} }}
    {{ simp [add_assoc] }}
    {{ unfold [pack_retry_def]; exists "{again}"; split {{ simp [add_assoc] }}
      rewrite [add_assoc]; apply pc_back {{ rewrite [WORD_def]; arith }} {{ arith }} }}
    {{ intro; {{ arith | {{ unfold [pack_plain_def]; arith }} }} }} }}
  {{ unfold [pack_last_code_def]; exists "{done}"; exists "{repeat}"
    conjs >> {{ assumption | {{ rewrite [add_assoc]; apply pc_back {{ rewrite [WORD_def]; arith }} {{ arith }} }} |
      {{ apply wadd_small >> arith }} | simp [add_assoc] }} }}
  {{ unfold [pack_gate_rule_def]; intro; {gate} }}
  {{ {scalar} }}
  {{ {seed} }}
qed
"#).unwrap();
    }

    fn prove(&self, bytes: &[u8], name: &str) -> String {
        let Self {
            budget,
            store,
            dense,
            keep,
            key,
            ..
        } = *self;
        let len = bytes.len();
        let emit = self.emit;
        let [op, param, init, span] = self.arguments();
        let value = key.to_string();
        let test = format!(r"\a b. {}", comparison(keep, "a", "b"));
        let predicate = comparison(keep, "h (r 0 + i)", &value);
        let byte = comparison(keep, "h (base + i)", &value);
        let case = comparison(keep, "h (base + j)", &value);
        let case = case.trim_start_matches('~');
        let mut out = String::new();
        local::standalone(&mut out, bytes, &self.code);
        self.layout(&mut out, &format!("({test})"));
        writeln!(out, r#"theorem stable_rank: !h base n.
  ordinary base n h ==>
  pack_rank (\i. {name} i h base n) (\i. {byte}) n
proof
  intro; unfold [pack_rank_def]; split
  {{ rewrite [{name}_unfold] }}
  {{ intro; have bound "h (base + j) < 256" {{ apply pack_byte_bound "h" "base" "n" "j" >> assumption }}
    rewrite [{name}_unfold] >> {{ {{ cases "{case}" >> simp }} | {{ ifs >> {{ simp | arith }} }} }} }}
qed

theorem stable_result: !r h k m.
  r 1 < 9223372036854775808 ==>
  pack_output {op} r h (\i. {predicate}) (\i. {name} i h (r 0) (r 1)) k m ==>
  ordinary (r 0) (r 1) h ==> agreed r h k m
proof
  intro; unfold_at h2 [pack_output_def]; unfold [agreed_def]
  conjs >> {{ assumption | arith | {{ intro; assumption }} | {{ intro
    have bound "h (r 0 + v0) < 256" {{ apply pack_byte_bound "h" "r 0" "r 1" "v0" >> assumption }}
    have get "m (r 0 + {name} v0 h (r 0) (r 1)) = {op} (h (r 0 + v0))" {{ apply h5 >> {{ assumption | arith }} }}
    rewrite [get] >> {{ arith | {{ unfold [pack_plain_def]; arith }} }} }} }}
qed

theorem implements: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
  installed code_image f p ==> p + {len} < WORD ==> admitted R W r h ==>
  returns f R W (Mach r z c p h nf vf) (expected r h)
proof
  intro; unfold_at h3 [admitted_def]
  have rank "pack_rank (\i. {name} i h (r 0) (r 1)) (\i. {predicate}) (r 1)" {{ apply stable_rank; assumption }}
  apply pack_final "{op}" "{param}" "{init}" "{span}" "p + {emit}" "f" "p" "p + {budget}" "p + {dense}" "p + {store}" "{key}" "{test}" "\i. {predicate}" "\i. {name} i h (r 0) (r 1)"
    {{ apply pack_bound >> assumption }} {{ arith }} {{ arith }} {{ arith }} {{ arith }} {{ arith }}
    {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ simp }}
  have post "expected r h = promises 16 agreed r h" {{ apply ext_eq; intro; rewrite [expected_def] }}
  rewrite [post]; apply pack_certificate {{ assumption }}
  intro; apply stable_result >> assumption
qed

theorem exact_image: request body
proof
  have len "extent body = {len}" {{ simp [body_def, extent_def] }}
  unfold [request_def, conforms_def]; rewrite [len]; intro
  apply from_returns {{ assumption }}
  {{ apply implements >> {{ assumption | {{ apply install_image >> assumption }} }} }}
qed
"#).unwrap();
        out
    }
}

pub fn compaction(bytes: &[u8], source: &str, function: &Function) -> Option<Box<Unit>> {
    let layout = Layout::read(bytes)?;
    let flow = build::contract(function, false).ok()?;
    let [count] = &flow.specs[..] else {
        return None;
    };
    if count.descent != Some(3) {
        return None;
    }
    let crate::Route::Graph(mut unit) = crate::route(source, crate::Goal::Outline).ok()? else {
        return None;
    };
    let body = layout.prove(bytes, &count.name);
    let mut proof = library::imports(RULES, [body.as_str()]);
    proof.push_str(&flow.recursion(0, ""));
    proof.push_str(&body);
    unit.candidate = proof;
    unit.image = bytes.to_vec();
    Some(unit)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_probe_determines_the_retained_bytes() {
        let invert = 0x6e205821;
        let sum = 0x4e31b821;
        let equal = 0x6e3b8c01;
        for (literal, cmp, next, test, key) in [
            (0x4f00e41b, equal, invert, Cmp::Ne, 0),
            (0x4f06e53b, equal, sum, Cmp::Eq, 201),
            (0x4f02e41b, 0x6e3b3c01, invert, Cmp::Lt, 64),
            (0x4f04e7fb, 0x6e3b3401, invert, Cmp::Le, 159),
            (0x4f01e79b, 0x6e203f61, invert, Cmp::Gt, 60),
            (0x4f05e41b, 0x6e203761, invert, Cmp::Ge, 160),
        ] {
            assert_eq!(predicate(literal, cmp, next), Some((test, key)));
            assert_eq!(predicate(literal ^ 1, cmp, next), None);
            assert_eq!(predicate(literal, cmp ^ 1, next), None);
            assert_eq!(predicate(literal, cmp, next ^ 1), None);
        }
    }
}
