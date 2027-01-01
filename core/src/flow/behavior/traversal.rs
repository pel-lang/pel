use super::{bindings, plain, End, Flow, Slot, Source};
use crate::evidence::pattern::Read;
use crate::flow::{Fact, Node};
use crate::model::{Cmp, Model, Outcome, Value};
use crate::{evidence, module, Goal, Route};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const SHAPE: &str = "the selected relation needs one traversal over a read-only slice";

struct Edge {
    to: usize,
    claim: String,
    guarded: bool,
}

struct Traversal<'a> {
    flow: &'a Flow,
    header: usize,
    scopes: BTreeMap<usize, Vec<usize>>,
    slots: Vec<Option<usize>>,
    defaults: Vec<String>,
    edges: BTreeMap<usize, Vec<Edge>>,
    words: Vec<String>,
}

fn names(xs: &[usize]) -> Vec<String> {
    xs.iter().map(|&p| plain(Slot::Param(p))).collect()
}

impl<'a> Traversal<'a> {
    fn new(body: &'a super::build::Body, model: &Model) -> Result<Self, String> {
        let Outcome::Traverse { header, .. } = &model.effect else {
            return Err(SHAPE.into());
        };
        let flow = &body.graph;
        let loops: Vec<_> = flow
            .order
            .iter()
            .copied()
            .filter(|&k| flow.repeats(k))
            .collect();
        let &[head] = loops.as_slice() else {
            return Err(SHAPE.into());
        };
        let scopes = bindings(flow);
        let heap = flow.heaps();
        if flow.answers != 1 || scopes.values().flatten().any(|x| heap.contains(x)) {
            return Err(SHAPE.into());
        }
        let mut slots = vec![None; header.initial.len()];
        for (id, value) in model.values.iter().enumerate() {
            let slot = match value {
                Value::Index => 0,
                Value::Carried(i, _) => i + 1,
                _ => continue,
            };
            let name = model.titles.get(&id).ok_or(SHAPE)?;
            *slots.get_mut(slot).ok_or(SHAPE)? = scopes[&head]
                .iter()
                .position(|p| flow.titles.values.get(p) == Some(name));
        }
        if slots.first().copied().flatten().is_none() {
            return Err(SHAPE.into());
        }
        let width = scopes.values().map(Vec::len).max().unwrap_or(0);
        let mut view = Self {
            flow,
            header: head,
            slots,
            defaults: header.initial.iter().map(|&x| model.formula(x)).collect(),
            scopes,
            edges: BTreeMap::new(),
            words: (0..width).map(|j| format!("x{j}")).collect(),
        };
        for &k in &flow.order {
            let block = &flow.blocks[k];
            let checks = body.evaluation.get(&k).into_iter().flatten();
            let mut seen = BTreeSet::new();
            let guards = checks
                .chain(block.needs.iter().map(|(condition, _)| condition))
                .map(|c| flow.announce(c, &plain))
                .filter(|s| seen.insert(s.clone()))
                .collect::<Vec<_>>();
            let mut outgoing = Vec::new();
            let mut edge = |to, guard: Option<Fact>, target| {
                let mut terms = guards.clone();
                terms.extend(guard.map(|f| flow.state(f, &plain)));
                let guarded = !terms.is_empty();
                terms.push(target);
                outgoing.push(Edge {
                    to,
                    claim: terms.join(" ==> "),
                    guarded,
                });
            };
            match &block.end {
                End::Return(_, values) if values.len() == 1 => {
                    let answer = flow.show(values[0], &plain);
                    let memory = flow.show(block.left.ok_or(SHAPE)?, &plain);
                    edge(
                        flow.blocks.len(),
                        None,
                        format!("realized r h {answer} {memory}"),
                    );
                }
                End::Jump(to, _) => edge(*to, None, view.target(k, *to)?),
                End::Branch(test, yes, no) if yes != no => {
                    edge(*yes, Some(*test), view.target(k, *yes)?);
                    edge(*no, Some(test.invert()), view.target(k, *no)?);
                }
                _ => return Err(SHAPE.into()),
            }
            view.edges.insert(k, outgoing);
        }
        Ok(view)
    }

    fn head_state(&self, values: &[String]) -> (String, String) {
        let mut args = self
            .slots
            .iter()
            .enumerate()
            .map(|(i, slot)| slot.map_or(&self.defaults[i], |p| &values[p]));
        let cursor = args.next().unwrap().clone();
        let mut locals = String::from(r"(\j:num. ");
        for (i, term) in args.enumerate() {
            if i + 2 < self.slots.len() {
                write!(locals, "if j = {i} then {term} else ").unwrap();
            } else {
                locals.push_str(term);
            }
        }
        if self.slots.len() == 1 {
            locals.push('0');
        }
        locals.push(')');
        (cursor, locals)
    }

    fn target(&self, from: usize, to: usize) -> Result<String, String> {
        let (_, actual) = self
            .flow
            .edges(to)
            .into_iter()
            .find(|(k, _)| *k == from)
            .ok_or(SHAPE)?;
        let terms = self.scopes[&to]
            .iter()
            .map(|p| {
                actual
                    .get(p)
                    .map_or_else(|| plain(Slot::Param(*p)), |&x| self.flow.show(x, &plain))
            })
            .collect::<Vec<_>>();
        if to == self.header {
            let (i, a) = self.head_state(&terms);
            Ok(format!(
                "tracked (initial r h) (stride r h) (limits r h) {i} {a} h"
            ))
        } else {
            Ok(format!("need{to} r h {}", terms.join(" ")))
        }
    }

    fn literals(&self, k: usize, proof: &mut String, rewrites: &mut String) {
        let End::Branch(Fact(left, Cmp::Eq | Cmp::Ne, right), ..) = self.flow.blocks[k].end else {
            return;
        };
        for (x, y) in [(left, right), (right, left)] {
            let (Node::Load(mem, region, index, size), Some(value)) =
                (self.flow.node(x), self.flow.number(y))
            else {
                continue;
            };
            if size.bytes() <= 1 || size.bytes() > 8 || self.flow.node(mem) != Node::Memory {
                continue;
            }
            let read = Read {
                base: region.0,
                len: region.length(),
                offset: self.flow.show(index, &plain),
                width: size.bytes(),
                origin: None,
            };
            read.literal(k, value, rewrites, |text| {
                writeln!(proof, "  {text}").unwrap()
            });
        }
    }

    fn path(
        &self,
        k: usize,
        start: bool,
        depth: usize,
        rewrites: &str,
        proof: &mut String,
    ) -> Result<(), String> {
        if depth > self.edges.len() || proof.len() > 8 << 20 {
            return Err("the traversal has too many paths to expand".into());
        }
        let split = self.edges[&k].len() > 1;
        writeln!(proof, "  unfold [need{k}_def]").unwrap();
        if split {
            proof.push_str("  split\n");
        }
        for edge in &self.edges[&k] {
            if split {
                proof.push_str("  {\n");
            }
            if edge.guarded {
                proof.push_str("  intro\n");
            }
            let mut rules = rewrites.to_owned();
            self.literals(k, proof, &mut rules);
            if edge.to == self.header && start {
                proof.push_str("  apply first_visit { unfold [initial_def, origin_def]; conjs >> simp } { unfold [limits_def, origin_def]; conjs >> { arith | simp } }\n");
            } else if edge.to == self.header || edge.to == self.flow.blocks.len() {
                let (i, a) = self.head_state(&names(&self.scopes[&self.header]));
                let solve = "repeat { ifs }; conjs >> { assumption | arith | simp | { diffs; arith } | close }";
                let literals = if rules.is_empty() {
                    String::new()
                } else {
                    format!(
                        "repeat {{ rewrite [{}] }}; ",
                        rules.trim_start_matches(", ")
                    )
                };
                let steps = format!("{literals}repeat {{ rewrite [offset] }}; {solve}");
                if edge.to == self.header {
                    writeln!(
                        proof,
                        r#"  apply next_visit "{i}" "{a}" "h" {{ assumption }}
    {{ unfold [stride_def, window_fits]; {steps} }}
    {{ unfold [limits_def, origin_def]; {solve} }}"#
                    )
                    .unwrap();
                } else {
                    writeln!(
                        proof,
                        r#"  unfold [realized_def]; intro; unfold [expected_def, loop_result_def]
  exists "{i}"; exists "{a}"; exists "h"; split {{ assumption }}
    {{ unfold [early_def, final_state_def, window_fits]; {steps} }}"#
                    )
                    .unwrap();
                }
            } else {
                self.path(edge.to, start, depth + 1, &rules, proof)?;
            }
            if split {
                proof.push_str("  }\n");
            }
        }
        Ok(())
    }

    fn proof(&self, proof: &mut String) -> Result<(), String> {
        let flow = self.flow;
        let first = *flow.order.first().ok_or(SHAPE)?;
        let last = flow.blocks.len();
        let head = self.header;
        let words = self.words.join(" ");
        let final_args = std::iter::once("v")
            .chain(self.words.iter().skip(1).map(|_| "0"))
            .collect::<Vec<_>>()
            .join(" ");
        let need = |k| format!("need{k} r h {}", names(&self.scopes[&k]).join(" "));
        let at = |k| {
            format!(
                "need{k} r h {}",
                self.words[..self.scopes[&k].len()].join(" ")
            )
        };
        proof.push_str(include_str!("../../../proof/traversal.thy"));
        for &k in flow.order.iter().rev() {
            let params = names(&self.scopes[&k])
                .iter()
                .map(|s| format!(" ({s}:num)"))
                .collect::<String>();
            let clauses = self.edges[&k]
                .iter()
                .map(|e| format!("({})", e.claim))
                .collect::<Vec<_>>();
            writeln!(
                proof,
                "define need{k} (r:num -> num) (h:num -> num){params} = {};",
                clauses.join(" /\\ ")
            )
            .unwrap();
        }
        writeln!(proof, "define reached (r:num -> num) (h:num -> num) (pc:num) {words} (m:num -> num) = ordinary (r 0) (r 1) h ==>").unwrap();
        for &k in &flow.order {
            writeln!(proof, "  if pc = {k} then {} else", at(k)).unwrap();
        }
        proof.push_str("  realized r h x0 m;\n");
        for k in flow.order.iter().copied().chain([last]) {
            let goal = if k == last {
                "realized r h x0 m".to_owned()
            } else {
                at(k)
            };
            writeln!(proof, "theorem point{k}: !r h {words} m. reached r h {k} {words} m <=> (ordinary (r 0) (r 1) h ==> {goal})\nproof intro; simp [reached_def] qed").unwrap();
        }
        writeln!(
            proof,
            "theorem beginning: !r h. ordinary (r 0) (r 1) h ==> need{first} r h\nproof\n  intro"
        )
        .unwrap();
        self.path(first, true, 0, "", proof)?;
        let values = names(&self.scopes[&head]);
        let (i, a) = self.head_state(&values);
        writeln!(proof, r#"qed

theorem advancing: !r h {}. ordinary (r 0) (r 1) h ==> tracked (initial r h) (stride r h) (limits r h) {i} {a} h ==> {}
proof
  intro
  have bound "limits r h {i} {a} h" {{ apply at_visit "initial r h" "stride r h" "limits r h" >> assumption }}
  unfold_at bound [limits_def, origin_def]
  have rest "r 1 = {i} + DIFF (r 1) {i}" {{ apply diff_spec; assumption }}
  have offset "!v x y. h (r 0 + ((v + x) + y)) = h (r 0 + (v + (x + y)))" {{ intro; rewrite [add_assoc] }}"#,values.join(" "),need(head)).unwrap();
        self.path(head, false, 0, "", proof)?;
        writeln!(
            proof,
            r#"qed

theorem history: !r h pos {words} m. follow r h pos {words} m ==> reached r h pos {words} m
proof
  apply follow_induct
  {{ intro; unfold [point{first}]; apply beginning }}"#
        )
        .unwrap();
        for &k in &flow.order {
            for edge in &self.edges[&k] {
                writeln!(
                    proof,
                    r#"  {{ intro; unfold_at h1 [point{k}]; unfold [point{}]; intro
    have from "{}" {{ apply h1; assumption }}"#,
                    edge.to,
                    need(k)
                )
                .unwrap();
                if edge.to == head {
                    proof.push_str("    apply advancing { assumption }\n");
                }
                writeln!(
                    proof,
                    r#"    have edge "{}" {{ unfold_at from [need{k}_def]; assumption }}
    apply edge >> assumption }}"#,
                    edge.claim
                )
                .unwrap();
            }
        }
        writeln!(proof, r#"qed

theorem exact_image: request body
proof
  note prior path_exact_image; unfold_at prior [path_request_def, conforms_def]
  unfold [request_def, conforms_def]; intro
  have allowed "admitted R W r h" {{ assumption }}
  unfold_at allowed [admitted_def]
  have ok "path_admitted R W r h" {{ unfold [path_admitted_def]; conjs >> assumption }}
  obtain "?u. reaches (within p (p + extent body) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ path_expected r h u"
  {{ apply h1 >> assumption }}
  exists "u"; split {{ assumption }}; split {{ assumption }}
  have final "path_expected r h u" {{ assumption }}
  unfold_at final [path_expected_def, promises_def, path_agreed_def]
  have known "reached r h {last} {final_args} m" {{ apply history; assumption }}
  have ready "ordinary (r 0) (r 1) h ==> realized r h v m" {{ unfold_at known [point{last}]; assumption }}
  have seen "realized r h v m" {{ apply ready; assumption }}
  have got "!t. observed t 16 r v m ==> expected r h t" {{ unfold_at seen [realized_def]; assumption }}
  apply got; assumption
qed"#).unwrap();
        Ok(())
    }
}

pub fn traversal(source: &str) -> Result<Route, String> {
    let chosen = crate::route(source, Goal::Outline)?;
    let Route::Graph(ordinary) = chosen else {
        return Ok(chosen);
    };
    let Route::Graph(mut unit) = crate::route(source, Goal::Execution)? else {
        return Err(SHAPE.into());
    };
    if !unit.candidate.is_empty() {
        let model = crate::reference(source)?;
        let graph = Source::new(&crate::flow::prefix::source(source)?)?;
        let (body, _) = graph.single()?;
        let names = ["admitted", "agreed", "expected", "request", "exact_image"]
            .into_iter()
            .map(|x| (x, format!("path_{x}")))
            .collect();
        let mut text = module::rename(&names, &(unit.reference + &unit.candidate));
        let mut lift = String::new();
        Traversal::new(body, &model)?.proof(&mut lift)?;
        text.push_str(&lift);
        unit.candidate = evidence::for_graph(model.contract()?, &text);
    }
    unit.reference = ordinary.reference;
    unit.demands = ordinary.demands;
    unit.source = ordinary.source;
    Ok(Route::Graph(unit))
}

pub fn local_client(source: &str, model: &Model, proof: String) -> Result<String, String> {
    if matches!(crate::route(source, Goal::Outline)?, Route::Tree(_)) {
        return Ok(proof);
    }
    let contract = model.contract()?;
    let names = module::declared(&contract.reference)
        .chain(module::declared(&contract.demands))
        .chain(["delivered"])
        .map(|x| (x, format!("tree_{x}")))
        .collect();
    let header = include_str!("../../../proof/traversal_client.thy");
    Ok(format!("{header}{}", module::rename(&names, &proof)))
}
