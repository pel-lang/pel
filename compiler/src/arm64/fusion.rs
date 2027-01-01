use super::byte_plan::Plan;
use super::machine::{Body, Expr, Inst};
use crate::ir::{Graph, Module};
use crate::object::{Kind, Object};
use crate::range::{pipeline, retain};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Eq, PartialEq)]
pub struct Composition {
    pub caller: String,
    pub symbol: String,
    pub first: String,
    pub second: String,
}

pub(super) struct Worker {
    pub plan: Plan,
    first: String,
    second: String,
}

#[derive(Default)]
pub(super) struct Fusion {
    pub workers: BTreeMap<String, Worker>,
    pub calls: Vec<Composition>,
    tried: BTreeMap<(usize, usize), Option<String>>,
}

fn compose(a: &Graph, b: &Graph) -> Option<Plan> {
    let relation = retain::transducer(a)?;
    let update = retain::mapping(b)?;
    Plan::synthesize(&pipeline::composed(&relation, &update)?)
}

fn name(a: &Graph, b: &Graph) -> String {
    let label =
        |g: &Graph| crate::object::local_label(g.symbol()).unwrap_or_else(|| g.symbol().to_owned());
    let (a, b) = (label(a), label(b));
    format!("pel_compose_{}_{a}_{b}", a.len())
}

impl Fusion {
    fn worker(&mut self, module: &Module, pair: pipeline::Pair) -> Option<&str> {
        let key = (pair.select, pair.update);
        self.tried
            .entry(key)
            .or_insert_with(|| {
                let a = &module.graphs[pair.select];
                let b = &module.graphs[pair.update];
                let plan = compose(a, b)?;
                let symbol = name(a, b);
                if module.graphs.iter().any(|g| {
                    g.symbol() == symbol
                        || g.interface.as_ref().is_some_and(|t| t.name == symbol)
                        || crate::object::local_label(g.symbol()).as_deref()
                            == Some(symbol.as_str())
                }) {
                    return None;
                }
                self.workers.insert(
                    symbol.clone(),
                    Worker {
                        plan,
                        first: a.symbol().to_owned(),
                        second: b.symbol().to_owned(),
                    },
                );
                Some(symbol)
            })
            .as_deref()
    }

    pub(super) fn emitted(&mut self, image: &Object, start: usize) {
        if self.workers.is_empty() {
            return;
        }
        for branch in &image.relocations[start..] {
            if branch.kind != Kind::Branch26 {
                continue;
            }
            if let Some(worker) = self.workers.get(&branch.name) {
                self.calls.push(Composition {
                    caller: image.functions.last().unwrap().name.clone(),
                    symbol: branch.name.clone(),
                    first: worker.first.clone(),
                    second: worker.second.clone(),
                });
            }
        }
    }

    pub(super) fn rewrite(
        &mut self,
        module: &Module,
        g: &Graph,
        body: &mut Body,
        keep: &[String],
        expanded: &mut BTreeSet<String>,
    ) {
        let pairs = pipeline::pairs(g);
        if pairs.is_empty() {
            return;
        }
        let mut calls = BTreeMap::new();
        for (label, block) in body.blocks.iter().enumerate() {
            for (at, op) in block.ops.iter().enumerate() {
                if let Inst::Call(_, _, _, _, Some(site)) = op {
                    if calls.insert(*site, (label, at)).is_some() {
                        return;
                    }
                }
            }
        }
        for pair in pairs {
            let a = module.graphs[pair.select].symbol();
            let b = module.graphs[pair.update].symbol();
            if keep.iter().any(|v| v == a || v == b) {
                continue;
            }
            let (Some(&(i, j)), Some(&(u, v))) = (calls.get(&pair.first), calls.get(&pair.second))
            else {
                continue;
            };
            let Inst::Call(target, input, out, 2, _) = &body.blocks[u].ops[v] else {
                continue;
            };
            if target != b {
                continue;
            }
            let ([_, n], [Some(d)]) = (input.as_slice(), out.as_slice()) else {
                continue;
            };
            let length = Inst::Set(*d, Expr::Copy(*n));
            let Inst::Call(target, input, out, 2, site) = &mut body.blocks[i].ops[j] else {
                continue;
            };
            if target != a || input.len() != 2 || !matches!(out.as_slice(), [Some(_)]) {
                continue;
            }
            let Some(worker) = self.worker(module, pair) else {
                continue;
            };
            *target = worker.to_owned();
            *site = None;
            body.blocks[u].ops[v] = length;
            expanded.insert(a.to_owned());
            expanded.insert(b.to_owned());
        }
    }
}
