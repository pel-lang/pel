use super::super::{bytes::Rule, spec::FORMAL};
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
    fn byte_comparison(&self, s: &State, x: Term) -> Option<(Cmp, u64)> {
        s.facts.iter().find_map(|&Fact(lhs, op, rhs)| {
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
        })
    }

    pub(super) fn project_bytes(&mut self, s: &mut State, x: Term, atoms: &[Term]) -> bool {
        let Node::Bits(Logic::And | Logic::Or | Logic::Xor, a, b) = self.flow.node(x) else {
            return false;
        };
        let Node::Load(m, r, i, size @ (Size::Half | Size::Word | Size::Double)) =
            self.flow.node(a)
        else {
            return false;
        };
        if r.0 >= FORMAL || self.flow.number(b).is_none() {
            return false;
        }
        let Some((op, wanted)) = self.byte_comparison(s, x) else {
            return false;
        };
        let overlaps = |&y: &Term| {
            let Node::Load(memory, region, at, Size::Byte) = self.flow.node(y) else {
                return false;
            };
            (memory, region) == (m, r)
                && self
                    .flow
                    .gain(i, at)
                    .is_some_and(|d| (0..i128::from(size.bytes())).contains(&d))
        };
        if !atoms.iter().any(overlaps) {
            return false;
        }
        let width = self.flow.constant(size.bytes());
        let end = self.flow.term(Node::Add(i, width));
        let room = self.flow.extent(r);
        if !self.exact(s, i) || !self.flow.entails(&s.facts, Fact(end, Cmp::Le, room)) {
            return false;
        }
        let Some(tree) = self.flow.tree(x, &mut None) else {
            return false;
        };
        let mut parts = Vec::new();
        let mut lanes = Vec::new();
        for j in 0..8 {
            let Some(lane) = self.lane(&tree, (m, r, i), j) else {
                return false;
            };
            let n = wanted >> (8 * j) & 255;
            lanes.push((lane, n));
            if self.value(s, lane) == Some(n) {
                continue;
            }
            if j >= tree.width() || op == Cmp::Ne && !parts.is_empty() {
                return false;
            }
            parts.push((j, Fact(lane, Cmp::Eq, self.flow.constant(n))));
        }
        if op == Cmp::Ne {
            let [(_, f)] = parts.as_slice() else {
                return false;
            };
            if s.facts.contains(&f.invert()) || self.value(s, f.0).is_some() {
                return false;
            }
            let Some(proof) = self.assemble(&tree, (m, r, i), &lanes, wanted) else {
                return false;
            };
            let n = self.flow.constant(wanted);
            let goal = self.state(Fact(x, Cmp::Eq, n));
            self.learn(
                s,
                f.invert(),
                &format!("intro; have whole \"{goal}\" {{ {proof} }}; arith"),
            );
            return true;
        }
        if parts.is_empty() {
            return false;
        }
        let Some(typed) = self.loaded_bytes(m, r, i, tree.width()) else {
            return false;
        };
        let heap = self.flow.heap(m, r, &plain);
        let start = self.flow.place(r, i, &plain);
        let value = tree.at("j", &|j| format!("({heap} ({start} + {j}))"));
        let here = self.fresh("digits");
        let name = tree.comparison(wanted, Rule::Parts);
        self.line(&format!("have {here} \"!j. j < 8 ==> {value} = octave {wanted} j\" {{ {typed}intro; apply {name} \"{heap}\" \"{start}\" >> {{ assumption | arith }} }}"));
        for (j, f) in parts {
            let step = self.flow.constant(j as u64);
            let index = self.flow.term(Node::Add(i, step));
            let place = self.flow.place(r, index, &plain);
            let turn = format!("have turn \"{start} + {j} = {place}\" {{ arith }}");
            let mask = tree.low_mask(j);
            let extra = if mask.is_some() { ", narrow" } else { "" };
            let mask = mask.unwrap_or_default();
            let proof = format!("{turn}; {mask}note digit {here} \"{j}\"; simp_at digit [turn, octave_def, octave_place_def{extra}]; {{ assumption | arith }}");
            self.learn(s, f, &proof);
        }
        true
    }

    pub(super) fn byte_test(&mut self, s: &mut State, x: Term) -> Option<(String, Vec<Path>)> {
        let Node::Bits(Logic::And, a, m) = self.flow.node(x) else {
            return None;
        };
        let mask = self.flow.number(m)?;
        if !matches!(self.flow.node(a), Node::Load(.., Size::Byte)) || self.value(s, a).is_some() {
            return None;
        }
        let (cmp, value) = self.byte_comparison(s, x)?;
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
