use super::{bindings, build, plain, End, Execution, Source};
use crate::contract::Abi;
use crate::flow::Unit;
use crate::model::{Id, Model, Outcome, Version};
use crate::{arm, evidence, module};
use std::fmt::Write;

const GAP: &str = "the ordinary image needs a separate proof against the selected execution";

struct Path<'a> {
    model: &'a Model,
    body: &'a build::Body,
    rules: &'a Execution,
    text: String,
}

impl Path<'_> {
    fn reach(&mut self, k: usize, to: usize, operands: &[Id]) -> Result<(), String> {
        let claim = self.rules.at.get(&to).ok_or(GAP)?;
        let step = self.rules.step.get(&(k, to)).ok_or(GAP)?;
        write!(self.text, "  have edge{k}_{to} \"{claim}\" {{ ").unwrap();
        self.model
            .path_basis(operands, Version::Entry, &mut self.text);
        writeln!(self.text, "{step} }}").unwrap();
        Ok(())
    }

    fn finish(&mut self, k: usize, value: Id, version: Version) -> Result<(), String> {
        let flow = &self.body.graph;
        let block = &flow.blocks[k];
        let End::Return(_, words) = &block.end else {
            return Err(GAP.into());
        };
        let last = flow.blocks.len();
        let step = self.rules.step.get(&(k, last)).ok_or(GAP)?;
        let result = flow.show(*words.first().ok_or(GAP)?, &plain);
        let memory = flow.show(block.left.ok_or(GAP)?, &plain);
        let rewrite = self.model.path_basis(&[value], version, &mut self.text);
        let term = self.model.formula(value);
        if result != term {
            writeln!(self.text, "  have equal \"{term} = {result}\" {{ repeat {{ ifs }}; {{ arith | simp [{rewrite}, put_def] | close }} }}\n  rewrite [equal]").unwrap();
        }
        let frame = if self.model.signature.has_writes() {
            format!(" | {{ {} }}", self.model.frame_proof(version)?)
        } else {
            String::new()
        };
        self.text
            .push_str("  apply on_return; unfold [agreed_def]; split\n");
        writeln!(self.text, "  {{ conjs >> {{ assumption | arith | simp [{rewrite}] | {{ diffs; arith }} | {{ intro; {{ assumption | arith | simp [{rewrite}] | {{ diffs; arith }} | close }} }}{frame} | close }} }}").unwrap();
        if self.model.memory(version) == memory {
            writeln!(self.text, "  {{ {step} }}").unwrap();
        } else {
            for (i, guard) in self
                .body
                .evaluation
                .get(&k)
                .into_iter()
                .flatten()
                .enumerate()
            {
                let claim = flow.announce(guard, &plain);
                writeln!(self.text, "  have evaluation{i} \"{claim}\" {{ assumption | arith | {{ diffs; arith }} | {{ simp [put_def, {rewrite}]; repeat {{ ifs }}; arith }} }}").unwrap();
            }
            writeln!(self.text, "  have after \"follow r h {last} {result} {memory}\" {{ {step} }}\n  unfold_at after [put_def]; assumption").unwrap();
        }
        Ok(())
    }

    fn follow(&mut self, k: usize, outcome: &Outcome, remaining: usize) -> Result<(), String> {
        if remaining == 0 || self.text.len() > 1 << 20 {
            return Err("branch proof exceeds the expansion budget".into());
        }
        let flow = &self.body.graph;
        match (&flow.blocks[k].end, outcome) {
            (End::Jump(to, _), _) => {
                self.reach(k, *to, &[])?;
                self.follow(*to, outcome, remaining - 1)?;
            }
            (End::Branch(test, yes, no), Outcome::Case(guard, a, b)) => {
                let inverse = flow.state(test.invert(), &plain);
                let (yes, no) = if self.model.predicate(*guard) == inverse {
                    (*no, *yes)
                } else {
                    (*yes, *no)
                };
                self.text.push_str("  apply on_branch\n");
                for (to, branch) in [(yes, a), (no, b)] {
                    self.text.push_str("  { intro\n");
                    self.reach(k, to, &[guard.0, guard.2])?;
                    self.follow(to, branch, remaining - 1)?;
                    self.text.push_str("  }\n");
                }
            }
            (End::Return(..), Outcome::Return(value, version)) => {
                self.finish(k, *value, *version)?
            }
            _ => return Err(GAP.into()),
        }
        Ok(())
    }
}

pub(crate) fn prove_tree(src: &str, model: &Model, unit: &mut Unit) -> Result<(), String> {
    let code = arm::compile(model)?;
    let image = arm::bytes(&code);
    if unit.image == image {
        return Ok(());
    }
    unit.image = image;
    unit.listing = code.iter().map(|op| op.term() + "\n").collect();
    unit.touched = code.iter().flat_map(|op| op.written()).collect();
    unit.facts.clear();
    unit.files.clear();
    if !unit.whole() || unit.candidate.is_empty() {
        unit.candidate.clear();
        return Ok(());
    }
    let source = Source::new(&crate::flow::prefix::source(src)?)?;
    let (body, rules) = source.single()?;
    let flow = &body.graph;
    if model.signature.stack.is_some()
        || flow.answers != 1
        || bindings(flow).values().any(|ids| !ids.is_empty())
        || flow.order.iter().any(|&k| flow.repeats(k))
    {
        return Err(GAP.into());
    }
    let first = *flow.order.first().ok_or(GAP)?;
    let init = rules.at.get(&first).ok_or(GAP)?;
    let text = format!(
        r#"
theorem path_law: !R W r h t. admitted R W r h ==> entails (path_result r h t) (expected r h t)
proof
  intro; unfold_at h1 [admitted_def]; unfold [path_result_def, expected_def]
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
  have init "{init}" {{ apply follow_rule1 }}
"#
    );
    let mut path = Path {
        body,
        model,
        rules: &rules,
        text,
    };
    path.follow(first, &model.effect, flow.blocks.len())?;
    let instructions = arm::inspect(&unit.image)?;
    let proof = evidence::evidence(&instructions, &model.signature)?;
    let alias = [
        ("expected", "path_result".into()),
        ("request", "path_request".into()),
        ("exact_image", "path_image".into()),
    ]
    .into();
    let result = model.meaning(Abi::Leaf.preserved());
    let request = "define request image = conforms admitted expected image;\n";
    unit.candidate = module::rename(&alias, &(result + request + &proof));
    unit.candidate.push_str(&path.text);
    unit.candidate.push_str(
        r#"qed

theorem exact_image: request body
proof
  note given path_image; unfold_at given [path_request_def, conforms_def]
  unfold [request_def, conforms_def]; intro
  obtain "?t. reaches (within p (p + extent body) (fetch h)) R W (Mach r z c p h nf vf) t /\ runs R W (Mach r z c p h nf vf) t /\ path_result r h t"
  { apply h1 >> assumption }
  exists "t"; split { assumption }; split { assumption }
  have claim "entails (path_result r h t) (expected r h t)" { apply path_law "R" "W"; assumption }
  unfold_at claim [entails_def]; apply h11; assumption
qed
"#,
    );
    Ok(())
}
