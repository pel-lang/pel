use super::*;

#[derive(Copy, Clone, Eq, PartialEq, Hash)]
pub(super) struct Interval<'a> {
    range: Quantifier,
    guards: &'a [Test],
    goal: Test,
}

impl Model {
    pub(super) fn interval<'a>(&self, c: &'a Obligation) -> Option<Interval<'a>> {
        let range = c.range?;
        if c.why != Reason::Postcondition
            || c.phase == Phase::Entry
            || !matches!(&self.effect, Outcome::Traverse {header,..} if header.unit_step)
        {
            return None;
        }
        let guards = &c.assumptions[c.assumptions.len() - range.guards..];
        let mut deps = BTreeSet::new();
        for t in guards.iter().chain([&c.goal]) {
            self.dependencies(t.0, &mut deps, true);
            self.dependencies(t.2, &mut deps, true);
        }
        for bound in [range.lo, range.hi] {
            if self.value(bound) != Value::Index {
                self.dependencies(bound, &mut deps, true);
            }
        }
        if deps
            .iter()
            .any(|&x| matches!(self.value(x), Value::Index | Value::Carried(..)))
        {
            return None;
        }
        Some(Interval {
            range,
            guards,
            goal: c.goal,
        })
    }
    pub(super) fn establish(
        &self,
        rule: Interval<'_>,
        k: usize,
        demands: &mut String,
        proof: &mut String,
    ) -> Result<(), String> {
        let Outcome::Traverse { header, .. } = &self.effect else {
            return Err("range law requires a traversal".into());
        };
        let frontier = |x| match self.value(x) {
            Value::Index => "i".to_string(),
            Value::Argument(n) if n == header.length => "i".to_string(),
            _ => self.formula(x),
        };
        let lo = frontier(rule.range.lo);
        let hi = frontier(rule.range.hi);
        let claim = Terms::loop_entry(self).predicate(rule.goal);
        let mut point = format!("{lo} <= j ==> j < {hi} ==> ");
        for &g in rule.guards {
            write!(point, "{} ==> ", self.predicate(g)).unwrap();
        }
        point.push_str(&claim);
        self.history(&k.to_string(), &point, &claim, demands, proof)
    }
    pub(super) fn history(
        &self,
        k: &str,
        point: &str,
        claim: &str,
        demands: &mut String,
        proof: &mut String,
    ) -> Result<(), String> {
        let Outcome::Traverse { header, step, .. } = &self.effect else {
            return Err("history requires a traversal".into());
        };
        let mut buffers = self
            .signature
            .buffers
            .iter()
            .filter(|b| b.access == Access::Write);
        let mut extension = String::new();
        let mut untouched = String::new();
        let mut first = String::new();
        let mut other = String::new();
        if let (Some(b), None) = (buffers.next(), buffers.next()) {
            let base = b.region.0;
            let offset = self
                .stores
                .iter()
                .filter(|w| w.region == b.region)
                .filter_map(|w| self.cursor_offset(w.index))
                .max()
                .unwrap_or(0);
            let equal_at = |at: &str| {
                let index = if offset == 0 {
                    at.to_string()
                } else {
                    format!("({at} + {offset})")
                };
                format!("m (r {base} + {index}) = h (r {base} + {index})")
            };
            let equal = equal_at("j");
            let here = equal_at("i");
            extension = format!(r"(i <= j ==> {equal}) /\ ");
            writeln!(
                untouched,
                r#"theorem fresh_{k}: !r h i m j.
  property_{k} r h i m j ==> i <= j ==> {equal}
proof intro; unfold_at h1 [property_{k}_def]; apply h1; assumption qed
"#
            )
            .unwrap();
            first = format!(
                r#"have entry "{here}" {{ apply fresh_{k} "r" "h" "i" "m" "i" >> {{ assumption | arith }} }}
    split {{ intro; arith }} "#
            );
            other = format!(
                r#"split
    {{ intro; have before "{equal}" {{ apply fresh_{k} "r" "h" "i" "m" "j" >> {{ assumption | arith }} }}
      {{ assumption | {{ simp [UPDATE_def] >> {{ ifs >> {{ assumption | arith | simp }} }} }} }} }}
    "#
            );
        }
        writeln!(demands,
            "define property_{k} (r:num -> num) (h:num -> num) i (m:num -> num) (j:num) = {extension}({point});"
        ).unwrap();
        writeln!(proof, r#"{untouched}theorem extract_{k}: !r h i m j.
  property_{k} r h i m j ==> {point}
proof
  intro1; intro1; intro1; intro1; intro1; intro1; unfold_at h1 [property_{k}_def]; assumption
qed

theorem interval_{k}: !r h i a m j.
  tracked (initial r h) (stride r h) (limits r h) i a m ==> property_{k} r h i m j
proof
  intro1; intro1
  apply interval_invariant "initial r h" "stride r h" "limits r h" "property_{k} r h"
  {{ intro; unfold_at h1 [initial_def, origin_def]; unfold [property_{k}_def]; conjs >> {{ intro; {{ arith | simp }} }} }}
  {{ intro; unfold [stride_def]; apply on_guard; intro"#).unwrap();
        let carry = "  apply on_guard; intro\n".repeat(header.initial.len() - 1);
        let advance = format!(
            r#"{carry}  apply advance_interval
  {{ intro; unfold [property_{k}_def]; {first}intro
    {{ assumption | arith | absurd | {{ apply affirmative; assumption }} | {{ apply flag_clear {{ repeat {{ apply conditional_flag }}; arith }} {{ assumption }} }} | {{ simp [UPDATE_def] >> {{ ifs >> {{ arith | simp }} }} }} }} }}
  {{ intro; unfold [property_{k}_def]; {other}intro
    have previous "{claim}" {{ apply extract_{k} "r" "h" "i" "m" "j" >> {{ assumption | arith }} }}
    {{ assumption | absurd | {{ simp [UPDATE_def] >> {{ ifs >> {{ assumption | arith | simp }} }} }} }} }}
"#
        );
        branch_proof(proof, step, &advance, IMPOSSIBLE)?;
        writeln!(proof,r#"  }}
qed

theorem established_{k}: !r h i a m j.
  tracked (initial r h) (stride r h) (limits r h) i a m ==>
    {point}
proof
  intro; apply extract_{k} "r" "h" "i" "m" "j" >> {{ assumption | {{ apply interval_{k} "r" "h" "i" "a" "m" "j"; assumption }} }}
qed
"#).unwrap();
        Ok(())
    }
}
