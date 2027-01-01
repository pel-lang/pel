use super::*;

struct Mask {
    input: Term,
    low: u8,
    high: u8,
    predicate: String,
    proof: String,
}

impl Mask {
    fn read(flow: &Flow, term: Term) -> Option<Self> {
        let Node::Lane(op, Size::Byte, [a, b, _]) = flow.node(term) else {
            return None;
        };
        let load = |x| matches!(flow.node(x), Node::Load(.., Size::Quad));
        let same = "{ rewrite [reflexive] }";
        let splat = "{ apply block_splat >> arith }";
        let (input, low, high, predicate, proof) = match op {
            Act::Equal if load(a) => {
                let n = spread(flow, b)?;
                (
                    a,
                    n,
                    n,
                    format!("b = {n}"),
                    format!("intro; apply block_equal {{ assumption }} {same} {splat}"),
                )
            }
            Act::Least if load(a) => {
                let n = spread(flow, b)?;
                (
                    a,
                    n,
                    255,
                    format!("{n} <= b"),
                    format!("intro; apply block_least {{ assumption }} {same} {splat}"),
                )
            }
            Act::Least if load(b) => {
                let n = spread(flow, a)?;
                (
                    b,
                    0,
                    n,
                    format!("b <= {n}"),
                    format!("intro; apply block_least {{ assumption }} {splat} {same}"),
                )
            }
            Act::Least => {
                let Node::Lane(Act::Sub, Size::Byte, [x, offset, _]) = flow.node(b) else {
                    return None;
                };
                if !load(x) {
                    return None;
                }
                let low = spread(flow, offset)?;
                let k = spread(flow, a)?;
                (
                    x,
                    low,
                    low.checked_add(k)?,
                    format!(r"{low} <= b /\ b <= {low} + {k}"),
                    format!(r#"apply score_range "x" "{low}" "{k}"; arith"#),
                )
            }
            _ => return None,
        };
        Some(Self {
            input,
            low,
            high,
            predicate,
            proof,
        })
    }

    fn region<'a>(&self, costs: &'a mut Scale) -> &'a mut [u8] {
        &mut costs.0[usize::from(self.low)..=usize::from(self.high)]
    }
}

impl Translation {
    pub(super) fn select(flow: &Flow, value: Term, fuel: usize) -> Option<Self> {
        let fuel = fuel.checked_sub(1)?;
        let Node::Lane(op, Size::Byte, [v, w, _]) = flow.node(value) else {
            return None;
        };
        match op {
            Act::Look => Self::table(flow, value),
            Act::And => Self::band(flow, v, w),
            Act::Or if matches!(flow.node(w), Node::Lane(Act::Look, ..)) => {
                Self::table(flow, value)
            }
            Act::Or => Self::merge(flow, v, w, fuel),
            Act::Sub => Self::unit(flow, v, w, fuel),
            _ => None,
        }
    }

    fn band(flow: &Flow, v: Term, w: Term) -> Option<Self> {
        let test = Mask::read(flow, v)?;
        let source = test.input;
        let mut costs = Scale([0; 256]);
        test.region(&mut costs).fill(spread(flow, w)?);
        let mask = abstracted(flow, source, v);
        let rule = test.proof;
        let pred = test.predicate;
        let cases = costs.cases("b");
        let proof = format!(
            r#"apply score_band "{mask}" "x" "\b. {pred}"
  {{ {rule} }} {{ arith }} {{ intro; {cases} }}"#
        );
        Some(Self {
            source,
            costs,
            proof,
        })
    }

    fn unit(flow: &Flow, v: Term, w: Term, fuel: usize) -> Option<Self> {
        let test = Mask::read(flow, w)?;
        let Self {
            source,
            mut costs,
            proof,
        } = if spread(flow, v) == Some(0) {
            Self {
                source: test.input,
                costs: Scale([0; 256]),
                proof: "apply score_zero".into(),
            }
        } else {
            Self::select(flow, v, fuel)?
        };
        if test.input != source {
            return None;
        }
        let before = costs.function();
        for weight in test.region(&mut costs) {
            *weight = weight.checked_add(1)?;
        }
        let scale = costs.function();
        let a = abstracted(flow, source, v);
        let mask = abstracted(flow, source, w);
        let cases = costs.cases("b");
        let pred = test.predicate;
        let rule = test.proof;
        let proof = format!(
            r#"apply score_unit "{a}" "{mask}" "x" "{before}" "\b. {pred}" "{scale}"
  {{ {proof} }}
  {{ {rule} }}
  {{ intro; {cases} }}"#
        );
        Some(Self {
            source,
            costs,
            proof,
        })
    }

    fn merge(flow: &Flow, v: Term, w: Term, fuel: usize) -> Option<Self> {
        let lhs = Self::select(flow, v, fuel)?;
        let Node::Lane(Act::And, Size::Byte, [mask, scale, _]) = flow.node(w) else {
            return None;
        };
        let rhs = Self::band(flow, mask, scale)?;
        let source = lhs.source;
        if source != rhs.source {
            return None;
        }
        let mut costs = lhs.costs;
        for (a, b) in costs.0.iter_mut().zip(rhs.costs.0) {
            if *a != 0 && b != 0 {
                return None;
            }
            *a |= b;
        }
        let a = abstracted(flow, source, v);
        let b = abstracted(flow, source, w);
        let f = lhs.costs.function();
        let g = rhs.costs.function();
        let cases = costs.cases("b");
        let proof = format!(
            r#"apply score_merge "{a}" "{b}" "x" "{f}" "{g}"
  {{ {} }}
  {{ {} }}
  {{ intro; {cases} }}"#,
            lhs.proof, rhs.proof
        );
        Some(Self {
            source,
            costs,
            proof,
        })
    }
}
