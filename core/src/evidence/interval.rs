use super::{pc, Insn, Proof, Reg, State};
use crate::arm::interval::{arithmetic, Predicate, Schedule};
use std::collections::BTreeSet;

pub(super) struct Arm {
    first: bool,
    pub(super) skipped: BTreeSet<usize>,
}

impl Arm {
    fn live(code: &[Insn], plan: &Schedule, first: bool) -> Option<Self> {
        let mut live = BTreeSet::from([plan.values[usize::from(!first)]]);
        let mut skipped = BTreeSet::new();
        for i in (plan.start..code.len() - 2).rev() {
            let (d, reads) = arithmetic(code[i])?;
            if live.remove(&d) {
                live.extend(reads.into_iter().flatten());
            } else {
                skipped.insert(i);
            }
        }
        Some(Self { first, skipped })
    }
}

impl Proof<'_> {
    pub(super) fn interval(&mut self, plan: Schedule) -> Result<(), String> {
        let mut s = State::initial();
        let (x, lo, size) = match plan.predicate {
            Predicate::Range { key, low, count } => (s.get(key), low, count),
            Predicate::Order(left, right) => {
                let (a, b) = (s.get(left), s.get(right));
                self.line(format!(
                    "apply enter \"{}\" {{ assumption }}",
                    self.asm[0].term()
                ));
                self.advance(0, 1, "");
                self.line(format!("cases \"{b} <= {a}\"\n  {{"));
                s.flags = Some((a, b));
                self.value_path(&plan, s.clone(), false)?;
                self.line("}\n  {");
                self.value_path(&plan, s, true)?;
                self.line("}");
                return Ok(());
            }
        };
        let high = lo + size;
        let Insn::Cmpi(n, _) = self.asm[plan.start - 1] else {
            return Err("missing range comparison".into());
        };
        if lo != 0 {
            self.line(format!(
                "apply enter \"{}\" {{ assumption }}",
                self.asm[0].term()
            ));
            self.advance(0, 1, "");
            s.regs[n as usize] = format!("(WSUB {x} {lo})");
        }
        let a = s.get(n);
        let q = pc(plan.start);
        self.line(format!(r#"have bounded "{x} < WORD" {{ assumption | arith }}
  have small "{a} < WORD" {{ assumption | apply difference_below }}
  apply compare_small "{size}" "{n}" "{a}" "{q}" {{ assumption }} {{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def] >> {{ assumption | arith }} }} | simp }} {{ assumption }} {{ arith }} {{ apply wadd_small >> arith }}
  intro"#));
        s.flags = Some((a.clone(), size.to_string()));
        let outside = format!("({size} <= {a})");
        let args = format!("\"{x}\" \"{lo}\" \"{high}\" \"{size}\"");
        let taken = match lo {
            0 => "arith".to_string(),
            _ => format!("apply outside_taken {args} >> {{ assumption | arith | {{ left; arith }} | {{ right; arith }} }}"),
        };
        let pass = match lo {
            0 => "arith".to_string(),
            _ => format!("apply outside_passed {args} >> {{ assumption | arith }}"),
        };
        if lo != 0 {
            self.line(format!(
                "cases \"{x} < {lo}\"\n  {{ have outside \"{outside}\" {{ {taken} }}"
            ));
            self.value_path(&plan, s.clone(), false)?;
            self.line("}\n  {");
        }
        self.line(format!(
            "cases \"{x} < {high}\"\n  {{ have inside \"~{outside}\" {{ {pass} }}"
        ));
        let mut inside = s.clone();
        if lo != 0 {
            let offset = format!("(DIFF {x} {lo})");
            self.line(format!(
                r#"have reduced "{a} = {offset}" {{ apply checked_sub; arith }}
  have distance "{x} = {lo} + {offset}" {{ apply diff_spec; arith }}
  have passed "~({size} <= {offset})" {{ arith }}
  rewrite [reduced]"#
            ));
            inside.regs[n as usize] = offset.clone();
            inside.flags = Some((offset, size.to_string()));
        }
        self.value_path(&plan, inside, true)?;
        self.line(format!("}}\n  {{ have outside \"{outside}\" {{ {taken} }}"));
        self.value_path(&plan, s, false)?;
        self.line("}");
        if lo != 0 {
            self.line("}");
        }
        Ok(())
    }

    fn value_path(&mut self, plan: &Schedule, s: State, first: bool) -> Result<(), String> {
        let arm = Arm::live(self.asm, plan, first).ok_or("unexpected scalar operation")?;
        self.arm = Some(arm);
        let found = self.path(plan.start, s);
        self.arm = None;
        found
    }

    pub(super) fn shifted(&mut self, i: usize, s: &mut State, [d, n, m]: [Reg; 3], k: u8) {
        let (a, b) = (s.get(n), s.get(m));
        let factor = 1u64 << k;
        let value = format!("({a} + ({b} * {factor}))");
        let read = "{ simp [UPDATE_def] | assumption | { rewrite [select_yes, select_no, reflexive, UPDATE_def] >> { assumption | arith } } }";
        let next = pc(i + 1);
        self.line(format!(r#"apply step_along "{d}" "{n}" "{m}" "{k}" "{factor}" "{a}" "{b}" "{value}" "{next}" {{ assumption }} {{ apply wadd_small >> arith }} {{ arith }} {{ arith }} {{ arith }} {{ simp [pow2_num] }} {read} {read} {{ arith }} {{ arith | {{ diffs; arith }} | close }}"#));
        s.regs[d as usize] = value;
    }

    pub(super) fn pick(&mut self, i: usize, s: &mut State, n: Reg, m: Reg) -> Result<(), String> {
        let first = self.arm.as_ref().ok_or("missing conditional value")?.first;
        let (a, b) = s.flags.as_ref().ok_or("missing range predicate")?;
        let zero = format!("({a} = {b})");
        let carry = format!("({b} <= {a})");
        let (source, sign, part) = if first {
            (n, "", "first")
        } else {
            (m, "~", "second")
        };
        let (suffix, inner, value) = if source == 31 {
            ("_zero", "0".to_owned(), "0".to_owned())
        } else {
            let value = s.get(source);
            self.line(format!("have result{i} \"MOD {value} WORD = {value}\" {{ apply within_word; {{ assumption | arith | {{ diffs; arith }} | close }} }}"));
            ("", format!("(MOD (us {source}) WORD)"), value)
        };
        let op = format!("Csel 1 0 0 0 {n} {m} 3");
        self.line(format!(r#"have holds{i} "!nf vf. {sign}(aholds 3 {zero} {carry} nf vf)" {{ intro1; intro1; simp [aholds_def] }}
  have pick{i} "!rs ws (us:num -> num) at hs nf vf. ago ({op}) rs ws us {zero} {carry} at hs nf vf = Mach (UPDATE us 0 {inner}) {zero} {carry} (WADD at 4) hs nf vf" {{ intro; apply chosen_{part}{suffix} >> {{ apply holds{i} | arith }} }}
  apply enter "Ext ({op})" {{ assumption }}"#));
        let result = if source == 31 {
            String::new()
        } else {
            format!(", result{i}")
        };
        self.advance(i, i + 1, &format!(", pick{i}{result}"));
        s.regs[0] = value;
        Ok(())
    }
}
