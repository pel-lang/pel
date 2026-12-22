use crate::model::*;
use crate::parse::{Claim, Condition, Expr};
use std::fmt::Write;

struct Law<'a> {
    params: &'a [String],
    first: usize,
    bound: Option<&'a str>,
}

impl Law<'_> {
    fn expr(&self, e: &Expr, mem: &str) -> Result<String, String> {
        let sub = |x: &Expr| self.expr(x, mem);
        Ok(match e {
            Expr::Name(x) if x == "result" => "answer".into(),
            Expr::Name(x) if self.bound == Some(x.as_str()) => "j".into(),
            Expr::Name(x) => {
                let k = self
                    .params
                    .iter()
                    .position(|n| n == x)
                    .ok_or("unknown public parameter")?;
                format!("(r {})", self.first + k)
            }
            Expr::Length(_) => "(r 1)".into(),
            Expr::Num(n) | Expr::Variant(_, n) => n.to_string(),
            Expr::At(_, i) => {
                let idx = sub(i)?;
                if idx == "0" {
                    format!("({mem} (r 0))")
                } else {
                    format!("({mem} (r 0 + {idx}))")
                }
            }
            Expr::Old(x) => self.expr(x, "h")?,
            Expr::Plus(a, b) => format!("({} + {})", sub(a)?, sub(b)?),
            Expr::Minus(a, b) => format!("(DIFF {} {})", sub(a)?, sub(b)?),
        })
    }
    fn test(&self, t: &Condition) -> Result<String, String> {
        let a = self.expr(&t.0, "after")?;
        let b = self.expr(&t.2, "after")?;
        Ok(match t.1 {
            Cmp::Eq => format!("({a} = {b})"),
            Cmp::Ne => format!("~({a} = {b})"),
            Cmp::Lt => format!("({a} < {b})"),
            Cmp::Le => format!("({a} <= {b})"),
            Cmp::Gt => format!("({b} < {a})"),
            Cmp::Ge => format!("({b} <= {a})"),
        })
    }
    fn clause(&self, c: &Claim) -> Result<String, String> {
        Ok(match c {
            Claim::Check(t) => self.test(t)?,
            Claim::When(p, t) => format!("({} ==> {})", self.test(p)?, self.test(t)?),
            Claim::All(n, a, b, t) => {
                let inner = Law {
                    bound: Some(n),
                    params: self.params,
                    first: self.first,
                };
                format!(
                    "(!j. {} <= j ==> j < {} ==> {})",
                    self.expr(a, "after")?,
                    self.expr(b, "after")?,
                    inner.test(t)?
                )
            }
        })
    }
}

struct Derivation<'a> {
    model: &'a Model,
    proof: String,
    claims: std::vec::IntoIter<usize>,
}

impl Derivation<'_> {
    fn exit(&mut self) -> Result<(), String> {
        self.proof
            .push_str("  apply on_return; apply satisfy_laws\n");
        let n = self.model.post.len() + usize::from(self.model.limit(self.model.result).is_some());
        if n == 0 {
            self.proof.push_str("  simp\n");
        }
        for k in 0..n {
            let id = self.claims.next().ok_or("missing public obligation")?;
            let c = &self.model.checks[id];
            let cursor = if c.phase == Phase::Entry {
                ""
            } else {
                " \"i\" \"a\""
            };
            let index = if c.range.is_some() { " \"j\"" } else { "" };
            let intro = if matches!(self.model.post.get(k), None | Some(Claim::Check(_))) {
                ""
            } else {
                "intro; "
            };
            writeln!(self.proof,"  {{ {intro}apply checked_{id} \"r\" \"h\"{cursor}{index} >> {{ assumption | arith | {{ apply affirmative; assumption }} | simp }} }}").unwrap();
        }
        Ok(())
    }
    fn derive(&mut self, effect: &Outcome) -> Result<(), String> {
        match effect {
            Outcome::Traverse { step, finish, .. } => {
                self.proof.push_str("  apply on_range\n");
                for (body, name) in [(step, "early"), (finish, "final_state")] {
                    writeln!(self.proof,r#"  {{ intro
    have bounds "limits r h i a" {{ apply at_visit "initial r h" "stride r h" "limits r h" "i" "a"; assumption }}
    unfold_at bounds [limits_def, origin_def]
    unfold [{name}_def]"#).unwrap();
                    self.derive(body)?;
                    self.proof.push_str("  }\n");
                }
            }
            Outcome::Next(_) => self.proof.push_str("  apply on_continue\n"),
            Outcome::Return(..) => self.exit()?,
            Outcome::Case(_, a, b) => {
                self.proof.push_str("  apply on_branch\n  { intro\n");
                self.derive(a)?;
                self.proof.push_str("  }\n  { intro\n");
                self.derive(b)?;
                self.proof.push_str("  }\n");
            }
        }
        Ok(())
    }
}

impl Model {
    pub(super) fn public_laws(&self, claims: Vec<usize>) -> Result<(String, String), String> {
        let form = Law {
            params: &self.parameters,
            first: self.first_arg(),
            bound: None,
        };
        let mut terms = self
            .post
            .iter()
            .map(|claim| form.clause(claim))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(limit) = self.limit(self.result) {
            terms.push(format!("(answer < {limit})"));
        }
        if terms.is_empty() {
            terms.push("T".into());
        }
        let definitions = format!(
            r#"define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {};
define guaranteed image = certified admitted expected laws image;
define offered = !image. request image ==> guaranteed image;
"#,
            terms.join(" /\\ ")
        );
        let mut d = Derivation {
            model: self,
            claims: claims.into_iter(),
            proof: format!(
                r#"theorem satisfy_laws: !r h answer after. {} ==> laws r h answer after
proof intro; rewrite [laws_def]; conjs >> {{ assumption | simp }} qed

"#,
                terms.join(" ==> ")
            ) + r#"theorem public_valid: offered
proof
  unfold [offered_def, guaranteed_def, request_def]; intro
  apply certify
  { intro; unfold_at h2 [admitted_def]; unfold [expected_def]
"#,
        };
        d.derive(&self.effect)?;
        if d.claims.next().is_some() {
            return Err("unexpected public obligation".into());
        }
        d.proof.push_str("  }\n  { assumption }\nqed\n\n");
        Ok((definitions, d.proof))
    }
}
