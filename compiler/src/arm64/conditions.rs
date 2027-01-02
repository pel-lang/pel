use super::{Module, Options};
use crate::ir::Op;
use crate::range::inputs::reusable;
use std::collections::BTreeMap;

pub(super) fn entries(
    module: &Module,
    live: &[bool],
    options: &Options<'_>,
) -> BTreeMap<String, String> {
    let mut entries = BTreeMap::new();
    if options.assume_inputs || options.entry != Some("main") {
        return entries;
    }
    for name in options.keep_calls {
        let Some(target) = module.find(name) else {
            continue;
        };
        let callee = &module.graphs[target];
        if !live[target]
            || callee.input_checks.is_empty()
            || callee.contract.selected.is_some()
            || (!callee.sig.public && callee.retained_entry().is_none())
        {
            continue;
        }
        let worker = callee.body_symbol();
        if module
            .graphs
            .iter()
            .any(|g| g.symbol() == worker || g.interface.as_ref().is_some_and(|i| i.name == worker))
        {
            continue;
        }
        if all_checked(module, live, target) {
            entries.insert(name.clone(), worker);
        }
    }
    entries
}

fn all_checked(module: &Module, live: &[bool], target: usize) -> bool {
    let callee = &module.graphs[target];
    let mut used = false;
    for (caller, &included) in module.graphs.iter().zip(live) {
        if !included {
            continue;
        }
        for (label, block) in caller.blocks.iter().enumerate() {
            for (index, step) in block.steps.iter().enumerate() {
                if matches!(step.op, Op::Call(id, _) if id == target) {
                    used = true;
                    let inherited = reusable(module, caller, (label, index), target);
                    if inherited.len() != callee.input_checks.len() {
                        return false;
                    }
                }
            }
        }
    }
    used
}
