use std::fmt::Write as _;

use super::super::End;
use super::{place, plain, Simulation, Table, Writer, TRY};
use crate::arm::Insn;

impl Writer<'_> {
    pub(super) fn scatter(
        &mut self,
        k: usize,
        m: &mut Simulation,
        i: usize,
        jump: u32,
        table: &Table,
    ) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        let at = segment.offset + 4 * i;
        let (Some(&Insn::Base(d, off)), Some(&Insn::Hop(_, _, r, shift)), Some(&Insn::Leap(_))) = (
            segment.code.get(i + 1),
            segment.code.get(i + 2),
            segment.code.get(i + 3),
        ) else {
            return Err("missing jump to a room".into());
        };
        let count = table.choices.len();
        let (x, _) = m.flags.clone().ok_or("missing compare")?;
        let value = self.flow.show(table.value, &plain);
        let cond = format!("{count} <= {x}");
        let here = place(at);
        let enter = |guard: &str, choose: &str, to: usize| {
            format!("{{ have guard{i} \"{guard}\" {{ assumption }}\n  have pc{at} \"(if {cond} then WADD {here} {jump} else WADD {here} 4) = {}\" {{ apply {choose} {{ assumption }} {{ apply wadd_small >> arith }} }}\n  rewrite [go_def, pc{at}]", place(to))
        };
        self.line(format!(
            "apply enter \"Bhs {jump}\" {{ assumption }}\n  cases \"{cond}\""
        ));
        self.line(enter(&cond, "take_yes", at + jump as usize));
        self.line(format!(
            "have side{i} \"{count} <= {value}\" {{ assumption | arith }}"
        ));
        self.arrive(table.other.0, m, table.other.1)?;
        self.line("}");
        self.line(enter(&format!("~({cond})"), "take_no", at + 4));
        let base = place(table.base);
        let width = 1usize << shift;
        let far = format!("({base} + {value} * {width})");
        let rules = m.rules();
        let near = "apply wadd_small >> arith";
        self.line(format!("have high{i} \"{value} < {count}\" {{ arith }}\n  have low{i} \"0 <= {value}\" {{ arith [arith_zero_le] }}\n  have width{i} \"pow2 {shift} = {width}\" {{ simp [pow2_num] }}\n  apply choose_room \"{d}\" \"{r}\" \"{shift}\" \"{off}\" \"{base}\" \"{value}\" \"{far}\" \"{}\" \"{}\" {{ assumption }} {{ assumption }} {{ assumption }} {{ {near} }} {{ {near} }} {{ {near} }} {{ arith }} {{ arith }} {{ arith }} {{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }} | simp }} {TRY} {{ rewrite [width{i}] }} {{ arith }}", place(at + 8), place(at + 12)));
        self.halve(m, (i, d, &value, &far), table, (0, count))?;
        self.line("}");
        Ok(())
    }

    fn halve(
        &mut self,
        m: &Simulation,
        names: (usize, crate::arm::Reg, &str, &str),
        table: &Table,
        (low, high): (usize, usize),
    ) -> Result<(), String> {
        let (i, d, value, far) = names;
        if high - low > 1 {
            let half = (low + high) / 2;
            self.line(format!("cases \"{value} < {half}\"\n  {{"));
            self.halve(m, names, table, (low, half))?;
            self.line(format!(
                "}}\n  {{ have low{i} \"{half} <= {value}\" {{ arith }}"
            ));
            self.halve(m, names, table, (half, high))?;
            self.line("}");
            return Ok(());
        }
        let (from, to) = table.choices[low];
        let at = table.base + (low << table.shift);
        let mut m = m.clone();
        m.write(d, place(at));
        self.line(format!("have side{i} \"{value} = {low}\" {{ arith }}\n  have room{i} \"{far} = {}\" {{ rewrite [side{i}]; arith }}\n  rewrite [room{i}]", place(at)));
        if self.code.segments[&to].offset != at {
            self.bounce(at, &m)?;
        }
        self.arrive(from, &m, to)
    }

    fn bounce(&mut self, at: usize, m: &Simulation) -> Result<(), String> {
        let mut segments = self.code.segments.iter();
        let holds = |s: &super::Segment| s.offset <= at && at < s.offset + 4 * s.code.len();
        let (&j, segment) = segments
            .find(|(_, s)| holds(s))
            .ok_or("missing word of a room")?;
        let op = segment.code[(at - segment.offset) / 4];
        let mut text = String::new();
        let trap = self.trap();
        match self.flow.blocks[j].end {
            End::Call(..) => write!(text, "note linked pick{j}{trap} \"f\" \"p\"\n  cases linked\n  have mine \"part{j} f p dist\" {{ assumption }}"),
            _ => write!(text, "have mine \"part{j} f p\" {{ apply pick{j}{trap}; assumption }}"),
        }
        .map_err(|e| e.to_string())?;
        self.line(format!("{text}\n  unfold_at mine [part{j}_def]"));
        match op {
            Insn::Jump(d) => {
                self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
                self.advance(at, at + d as usize, "", m);
            }
            Insn::Back(d) => self.rewind(at, d),
            _ => return Err("unexpected word at a room".into()),
        }
        Ok(())
    }
}
