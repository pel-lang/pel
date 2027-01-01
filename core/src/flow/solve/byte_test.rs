use super::{choice, plain, Cmp, Fact, Logic, Node, Path, Size, Solver, State, Term};

fn split(word: &str, values: &[u64]) -> String {
    if values.len() <= 1 {
        return "arith".into();
    }
    let (low, high) = values.split_at(values.len() / 2);
    format!(
        r#"cases "{word} < {}" {{ {} }} {{ {} }}"#,
        high[0],
        split(word, low),
        split(word, high)
    )
}

fn members(mask: u64, value: u64) -> Option<Vec<u64>> {
    if !(2..=3).contains(&mask.count_zeros()) || !mask > 255 || value > 255 || value & mask != value
    {
        return None;
    }
    Some((0..256).filter(|b| b & mask == value).collect())
}

impl Solver<'_> {
    pub(super) fn byte_test(&mut self, s: &mut State, x: Term) -> Option<(String, Vec<Path>)> {
        let Node::Bits(Logic::And, a, m) = self.flow.node(x) else {
            return None;
        };
        let mask = self.flow.number(m)?;
        if !matches!(self.flow.node(a), Node::Load(.., Size::Byte)) || self.value(s, a).is_some() {
            return None;
        }
        let (cmp, value) = s.facts.iter().find_map(|&Fact(lhs, op, rhs)| {
            if !matches!(op, Cmp::Eq | Cmp::Ne) {
                return None;
            }
            let target = if lhs == x {
                rhs
            } else if rhs == x {
                lhs
            } else {
                return None;
            };
            Some((op, self.flow.number(target)?))
        })?;
        let values = members(mask, value)?;
        let word = self.flow.show(a, &plain);
        if cmp == Cmp::Ne {
            for n in values {
                let f = Fact(a, Cmp::Ne, self.flow.constant(n));
                if !s.facts.contains(&f) {
                    let step = format!(
                        r#"intro; have here "{word} = {n}" {{ assumption }}; have val "BAND {word} {mask} = {value}" {{ rewrite [here]; simp [BAND_def, bitw_num, and_bit_def] }}; arith"#
                    );
                    self.learn(s, f, &step);
                }
            }
            return None;
        }
        let paths = values
            .iter()
            .map(|&n| Path {
                facts: vec![Fact(a, Cmp::Eq, self.flow.constant(n))],
                ..Path::default()
            })
            .collect::<Vec<_>>();
        let name = self.fresh("match");
        let text = choice(self.flow, &paths, &plain);
        let mut steps = vec![];
        self.flow.fields(a, mask, true, &mut steps);
        steps.push(split(&word, &values));
        self.line(&format!(
            r#"have {name} "{text}" {{ {} }}"#,
            steps.join("; ")
        ));
        Some((name, paths))
    }
}

#[test]
fn inverse_masks_only_enumerate_possible_bytes() {
    for cleared in 0u64..=255 {
        let accepted = (2..=3).contains(&cleared.count_ones());
        let mut seen = [false; 256];
        for target in 0u64..=255 {
            let Some(values) = members(!cleared, target) else {
                assert!(!accepted || target & cleared != 0);
                continue;
            };
            assert!(accepted && values.len() == 1 << cleared.count_ones());
            for value in values {
                assert_eq!(value & !cleared, target);
                assert!(!std::mem::replace(&mut seen[value as usize], true));
            }
        }
        assert!(seen.iter().all(|&present| present == accepted));
    }
    assert!(members(!(256 | 4), 1).is_none());
    assert!(members(!3, 256).is_none());
}
