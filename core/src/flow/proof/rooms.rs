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
        self.line(format!("have high{i} \"{value} < {count}\" {{ arith }}\n  have low{i} \"0 <= {value}\" {{ arith [arith_zero_le] }}"));
        if table.packed {
            self.packed(k, m, i + 1)?;
            self.halve(m, (i, &value, None), table, (0, count))?;
            self.line("}");
            return Ok(());
        }
        let (Some(&Insn::Base(d, off)), Some(&Insn::Hop(_, _, r, shift)), Some(&Insn::Leap(_))) = (
            segment.code.get(i + 1),
            segment.code.get(i + 2),
            segment.code.get(i + 3),
        ) else {
            return Err("missing jump to a room".into());
        };
        let base = place(table.base);
        let width = 1usize << shift;
        let far = format!("({base} + {value} * {width})");
        let rules = m.rules();
        let near = "apply wadd_small >> arith";
        self.line(format!("have width{i} \"pow2 {shift} = {width}\" {{ simp [pow2_num] }}\n  apply choose_room \"{d}\" \"{r}\" \"{shift}\" \"{off}\" \"{base}\" \"{value}\" \"{far}\" \"{}\" \"{}\" {{ assumption }} {{ assumption }} {{ assumption }} {{ {near} }} {{ {near} }} {{ {near} }} {{ arith }} {{ arith }} {{ arith }} {{ assumption | {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}] >> {{ assumption | arith }} }} | simp }} {TRY} {{ rewrite [width{i}] }} {{ arith }}", place(at + 8), place(at + 12)));
        self.halve(m, (i, &value, Some((d, &far))), table, (0, count))?;
        self.line("}");
        Ok(())
    }

    fn halve(
        &mut self,
        m: &Simulation,
        names: (usize, &str, Option<(crate::arm::Reg, &str)>),
        table: &Table,
        (low, high): (usize, usize),
    ) -> Result<(), String> {
        let (i, value, room) = names;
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
        self.line(format!("have side{i} \"{value} = {low}\" {{ arith }}"));
        let Some((d, far)) = room else {
            let block = &self.flow.blocks[to];
            let super::End::Return(_, results) = &block.end else {
                return Err("missing packed return".into());
            };
            let expected = self.flow.show(results[0], &plain);
            let output = m.read(0);
            if output != expected {
                self.line(format!("have answer{i} \"{output} = {expected}\" {{ simp [side{i}, atwo_def, ashift_def, arot_def, abits_def, pow2_num, WORD_def] }}\n  rewrite [answer{i}]"));
            }
            return self.arrive(from, m, to);
        };
        let at = table.base + (low << table.shift);
        let mut m = m.clone();
        m.write(d, place(at));
        self.line(format!(
            "have room{i} \"{far} = {}\" {{ rewrite [side{i}]; arith }}\n  rewrite [room{i}]",
            place(at)
        ));
        if self.code.segments[&to].offset != at {
            self.bounce(at, &m)?;
        }
        self.arrive(from, &m, to)
    }

    fn packed(&mut self, k: usize, m: &mut Simulation, start: usize) -> Result<(), String> {
        let segment = &self.code.segments[&k];
        for (i, &op) in segment.code.iter().enumerate().skip(start) {
            let at = segment.offset + 4 * i;
            let (d, value, rules) = match op {
                Insn::Cmpi(n, c) => {
                    self.compare_small(m, at, n, c);
                    continue;
                }
                Insn::Select(d, a, b, 2, false) => {
                    let (key, cut) = m.flags.as_ref().ok_or("missing packed comparison")?;
                    let selected = format!(
                        "(if {cut} <= {key} then MOD {} WORD else MOD {} WORD)",
                        m.read(a),
                        m.read(b)
                    );
                    (d, format!("(MOD {selected} WORD)"), ", aholds_def, acs_def")
                }
                Insn::Plain(_) => {
                    use crate::arm::scalar::Scalar;
                    let Some(Scalar::Two(true, 11, d, a, b)) = op.scalar() else {
                        return Err("missing packed rotate".into());
                    };
                    (
                        d,
                        format!(
                            "(MOD (atwo 1 11 (MOD {} WORD) (MOD {} WORD)) WORD)",
                            m.read(a),
                            m.read(b)
                        ),
                        "",
                    )
                }
                _ => {
                    self.step(m, i, at, op)?;
                    continue;
                }
            };
            self.line(format!("apply enter \"{}\" {{ assumption }}", op.term()));
            self.advance(
                at,
                at + 4,
                &format!(", ago_def, aput_def, aget_def, alim_def{rules}"),
                m,
            );
            m.write(d, value);
        }
        Ok(())
    }

    fn bounce(&mut self, at: usize, m: &Simulation) -> Result<(), String> {
        let mut segments = self.code.segments.iter();
        let holds = |s: &super::Segment| s.offset <= at && at < s.offset + 4 * s.code.len();
        let (&j, segment) = segments
            .find(|(_, s)| holds(s))
            .ok_or("missing word of a room")?;
        let op = segment.code[(at - segment.offset) / 4];
        let text = self.picked(j);
        self.line(format!("{text}\n  unfold_at mine [part{j}_def]"));
        if self.quiet() {
            self.settled(0, &place(at), &op.term());
        }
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
