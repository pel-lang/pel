use crate::contract::{branch_proof, IMPOSSIBLE};
use crate::model::{Access, Cmp, Model, Outcome, Width};
use crate::parse::{relation, Condition, Expr, Guard, Relation};
use std::collections::BTreeSet;
use std::fmt::Write;

pub struct Rule {
    rows: Vec<String>,
}

type Clauses<'a> = Vec<Vec<(&'a Condition, bool)>>;

fn alternatives(g: &Guard, positive: bool) -> Result<Clauses<'_>, String> {
    let (a, b, combine) = match g {
        Guard::Test(_, t) => return Ok(vec![vec![(t, positive)]]),
        Guard::Not(g) => return alternatives(g, !positive),
        Guard::And(a, b) => (a, b, positive),
        Guard::Or(a, b) => (a, b, !positive),
    };
    let x = alternatives(a, positive)?;
    let y = alternatives(b, positive)?;
    if (if combine {
        x.len() * y.len()
    } else {
        x.len() + y.len()
    }) > 16
    {
        return Err("relation exceeds the alternative budget".into());
    }
    if combine {
        Ok(x.iter()
            .flat_map(|a| y.iter().map(move |b| a.iter().chain(b).copied().collect()))
            .collect())
    } else {
        Ok(x.into_iter().chain(y).collect())
    }
}

impl Relation {
    fn expr(&self, x: &Expr, reads: &mut BTreeSet<String>) -> Result<String, String> {
        Ok(match x {
            Expr::Name(n) if n == &self.begin => "i".into(),
            Expr::Name(n) if n == &self.end => "k".into(),
            Expr::Length(n) if n == &self.slice => "(r 1)".into(),
            Expr::At(n, index, crate::model::Size::Byte) if n == &self.slice => {
                let idx = self.expr(index, reads)?;
                reads.insert(idx.clone());
                format!("(h (r 0 + {idx}))")
            }
            Expr::Plus(a, b) => format!("({} + {})", self.expr(a, reads)?, self.expr(b, reads)?),
            Expr::Num(n) => n.to_string(),
            _ => {
                return Err(
                    "expected a relation parameter, slice access, length, constant or sum".into(),
                )
            }
        })
    }

    fn row(&self, terms: Vec<(&Condition, bool)>) -> Result<String, String> {
        let mut reads = BTreeSet::new();
        let mut tests = Vec::new();
        for (Condition(a, op, b), positive) in terms {
            let x = self.expr(a, &mut reads)?;
            let y = self.expr(b, &mut reads)?;
            tests.push(match if positive { *op } else { op.invert() } {
                Cmp::Eq => format!("({x} = {y})"),
                Cmp::Ne => format!("~({x} = {y})"),
                Cmp::Le => format!("({x} <= {y})"),
                Cmp::Lt => format!("({x} < {y})"),
                Cmp::Ge => format!("({y} <= {x})"),
                Cmp::Gt => format!("({y} < {x})"),
            });
        }
        let mut bounds = vec!["i < k".to_owned(), "k <= r 1".to_owned()];
        for idx in reads {
            if idx != "i" {
                bounds.push(format!("i <= {idx}"));
                bounds.push(format!("{idx} < k"));
            }
        }
        bounds.extend(tests);
        Ok(format!("({})", bounds.join(" /\\ ")))
    }
}

struct Writer {
    proof: String,
    advance: String,
    stop: String,
}

impl Rule {
    pub fn parse(src: &str) -> Result<Self, String> {
        let rel = relation(src)?;
        let mut rows = Vec::new();
        for row in alternatives(&rel.guard, true)? {
            rows.push(rel.row(row)?);
        }
        if rows.iter().map(String::len).sum::<usize>() > 131072 {
            return Err("relation exceeds the expression budget".into());
        }
        Ok(Self { rows })
    }

    pub fn policy(&self) -> String {
        format!("define segment (r:num -> num) (h:num -> num) (i:num) (k:num) =\n  {};\ndefine policy image = prefix_policy segment image;\n",self.rows.join(" \\/\n  "))
    }

    pub fn proof(&self, m: &Model) -> Result<String, String> {
        let Outcome::Traverse { step, finish, .. } = &m.effect else {
            return Err("expected a traversal for a prefix proof".into());
        };
        if m.signature.buffers.len() != 1
            || m.signature.buffers[0].access != Access::Read
            || !m.signature.scalars.is_empty()
            || m.result != Width::Word
            || !m.requires.is_empty()
        {
            return Err(
                "a prefix policy accepts every immutable byte slice and returns a position".into(),
            );
        }
        let mut choices = Vec::new();
        let mut exclude = "intro; arith".to_string();
        for j in 0..self.rows.len() {
            let left = if j + 1 == self.rows.len() {
                ""
            } else {
                "left; "
            };
            choices.push(format!(
                "{{ {}{left}conjs >> {{ arith | {{ apply affirmative; assumption }} }} }}",
                "right; ".repeat(j)
            ));
            if j > 0 {
                exclude = format!("apply exclude_alternatives {{ intro; arith }} {{ {exclude} }}");
            }
        }
        let mut writer=Writer{
            proof:r#"theorem covers: !r h i a m k b n. entails (stride r h i a m k b n) (segment r h i k)
proof
  intro; unfold [stride_def]; apply on_guard; intro
  have rest "r 1 = i + DIFF (r 1) i" { apply diff_spec; arith }
"#.into(),
            advance:format!("  unfold [entails_def, segment_def]; intro\n  {{ {} }}\n",choices.join(" | ")),
            stop:format!("  apply prefix_halt \"segment\" \"r\" \"h\" \"t\" \"i\" {{ assumption }} {{ arith }} {{ arith }}\n  intro1; unfold [segment_def]; {exclude}\n")
        };
        branch_proof(&mut writer.proof, step, &writer.advance, IMPOSSIBLE)?;
        writer.proof.push_str(
            r#"qed

theorem prefix_at: !r h i a m. tracked (initial r h) (stride r h) (limits r h) i a m ==>
  partitioned (segment r h) i
proof
  intro1; intro1; apply partition_rule
  { intro; unfold_at h1 [initial_def,origin_def]; assumption }
  { intro; apply covers }
qed

theorem boundaries: !r h t. entails (expected r h t) (promises 16 (prefix_law segment) r h t)
proof
  intro; unfold [expected_def]; apply on_range
"#,
        );
        for (body, name) in [(step, "early"), (finish, "final_state")] {
            writeln!(
                writer.proof,
                r#"  {{ intro; unfold [{name}_def]
    have path "partitioned (segment r h) i" {{ apply prefix_at "r" "h" "i" "a" "m"; assumption }}"#
            )
            .unwrap();
            if name == "early" {
                writer.proof.push_str(
                    "    have rest \"r 1 = i + DIFF (r 1) i\" { apply diff_spec; arith }\n",
                );
            } else {
                writer.proof.push_str(r#"    have limit "limits r h i a m" { apply at_visit "initial r h" "stride r h" "limits r h" "i" "a" "m"; assumption }
    unfold_at limit [limits_def,origin_def]
"#);
            }
            branch_proof(&mut writer.proof, body, IMPOSSIBLE, &writer.stop)?;
            writer.proof.push_str("  }\n");
        }
        writer.proof.push_str(
            r#"qed

theorem applies: policy body
proof
  unfold [policy_def, prefix_policy_def]
  apply project_call "admitted" "expected" "laws"
  { note checked delivered; unfold_at checked [guaranteed_def]; assumption }
  { intro; unfold_at h1 [readable_slice_def]; unfold [admitted_def]
    conjs >> { assumption | { apply length_bound "r 0" "r 1" "h"; assumption } } }
  { intro; apply boundaries }
qed
"#,
        );
        Ok(writer.proof)
    }
}
