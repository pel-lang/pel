use super::{plain, Claim, Fact, Known, Node, Slot, Writer};
use crate::evidence::pattern::Read;
use crate::flow::prefix::Pattern;
use crate::parse::literal;
use std::fmt::Write;

impl Writer<'_> {
    pub(super) fn pattern(
        &mut self,
        number: usize,
        line: usize,
        facts: &Known,
        goal: &str,
        pattern: Pattern<Claim>,
    ) -> bool {
        let Pattern { hit, bytes, parts } = pattern;
        let words = literal::words(&bytes);
        let first = &parts[0];
        let tests: Vec<Fact> = if hit {
            parts.iter().map(|part| part.goal).collect()
        } else {
            let before = first.guards.len() - words.len();
            let tests = first.guards[before..].iter().copied();
            tests.chain([first.goal.invert()]).collect()
        };
        let Node::Load(memory, region, index, _) = self.flow.node(tests[1].0) else {
            return false;
        };
        if self.flow.node(memory) != Node::Memory || region.length() >= crate::model::REGISTERS {
            return false;
        }
        let local = |s| match s {
            Slot::Param(p) if first.bound.is_some_and(|b| b.0 == p) => "j".to_string(),
            _ => plain(s),
        };
        let start = self.flow.show(index, &local);
        let size = bytes.len();
        let len = plain(Slot::Arg(region.length()));
        let fits = self.flow.state(tests[0], &local);
        let reads = tests[1..]
            .iter()
            .map(|&fact| self.flow.state(fact, &local))
            .collect::<Vec<_>>();
        let mut text = format!("have matched{number} \"{goal}\" {{\n");
        for (i, part) in parts.iter().enumerate() {
            let statement = self.flow.announce(part, &plain);
            let (_, mut proof) =
                self.check(line, "Postcondition".into(), facts, &statement, Some(part));
            if let Some((p, _, _)) = part.bound {
                proof = proof.replace(&format!(" \"{}\"", plain(Slot::Param(p))), " \"0\"");
            }
            writeln!(text, "  have packed{i} \"{statement}\" {{ {proof} }}").unwrap();
        }
        text.push_str("  intro\n");
        if hit {
            writeln!(
                text,
                "  have within \"{fits}\" {{ apply packed0 >> {{ assumption | arith }} }}"
            )
            .unwrap();
            for (i, read) in reads.iter().enumerate() {
                writeln!(
                    text,
                    "  have seen{i} \"{read}\" {{ apply packed{} >> {{ assumption | arith }} }}",
                    i + 1
                )
                .unwrap();
            }
        } else {
            writeln!(text, "  cases \"{fits}\"\n  {{").unwrap();
        }
        writeln!(text, "  have length_ok \"{size} <= {len}\" {{ arith }}").unwrap();
        writeln!(
            text,
            "  have start_ok \"{start} <= DIFF {len} {size}\" {{ diffs; arith }}"
        )
        .unwrap();
        let mut rules = "length_ok, start_ok, select_yes".to_owned();
        for (i, (offset, value, size)) in words.into_iter().enumerate() {
            if size.bytes() == 1 {
                continue;
            }
            let Node::Load(_, _, at, _) = self.flow.node(tests[i + 1].0) else {
                return false;
            };
            let read = Read {
                base: region.0,
                len: region.length(),
                offset: self.flow.show(at, &local),
                width: size.bytes(),
                origin: self
                    .flow
                    .number(index)
                    .is_none()
                    .then(|| (start.clone(), offset)),
            };
            read.literal(i, value, &mut rules, |s| writeln!(text, "  {s}").unwrap());
        }
        if hit {
            writeln!(text, "  simp [{rules}]").unwrap();
        } else {
            let wide = reads.iter().rev().fold("1".to_string(), |tail, test| {
                format!("(if {test} then {tail} else 0)")
            });
            let last = reads.last().unwrap();
            writeln!(
                text,
                "    rewrite [{rules}]
    apply flag_clear {{ repeat {{ apply conditional_flag }}; arith }}
    {{ intro; have present \"{wide} = 1\" {{ assumption }}; unfold_at present [flag_set]
      have missed \"~{last}\" {{ apply packed0 >> {{ assumption | arith }} }}; absurd }}
  }}
  {{ cases \"{size} <= {len}\"
    {{ have beyond \"~({start} <= DIFF {len} {size})\" {{ diffs; arith }}; simp [beyond] }}
    {{ simp }}
  }}"
            )
            .unwrap();
        }
        text.push('}');
        self.line(text);
        true
    }
}
