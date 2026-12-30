use super::{mapped, plain, End, Env, Flow, Link, Node, Slot, CHECK};
use crate::flow::{solve::touched, spec::Actual, Item};
use crate::model::Region;
use std::fmt::Write;

impl Link<'_> {
    fn outside(&self, region: Region) -> Option<String> {
        let sig = self.family.signature;
        if !sig.placed().any(|b| b.region == region)
            || sig.writes(region)
            || sig
                .twins
                .iter()
                .any(|&(a, b)| a == region.0 || b == region.0)
        {
            return None;
        }
        Some(sig.excludes(region))
    }

    pub(super) fn preserved_reads(
        &self,
        caller: usize,
        target: &Flow,
        trail: impl Iterator<Item = usize>,
        memory: &str,
        facts: &mut String,
        named: &dyn Fn(Slot) -> String,
    ) -> Vec<String> {
        let mut rules = Vec::new();
        let block = &self.source.blocks[caller];
        let End::Call(_, ref input, _) = block.end else {
            return rules;
        };
        if !block
            .left
            .is_some_and(|x| matches!(self.source.node(x), Node::Param(_)))
        {
            return rules;
        }
        let Some(mask) = self.family.signature.write_set() else {
            return rules;
        };
        for i in trail {
            for item in &target.blocks[i].items {
                let Item::Typed(word, _) = item else {
                    continue;
                };
                let Node::Load(base, region, offset, width) = target.node(*word) else {
                    continue;
                };
                if target.node(base) != Node::Memory {
                    continue;
                }
                let Some(&arg) = input.get(region.0) else {
                    continue;
                };
                let Node::Arg(origin) = self.source.node(arg) else {
                    continue;
                };
                let Some(outside) = self.outside(Region(origin)) else {
                    continue;
                };
                let name = format!("unchanged{caller}_{}", word.0);
                if rules.contains(&name) {
                    continue;
                }
                let spot = target.place(region, offset, named);
                let width = width.bytes();
                if width == 1 {
                    write!(facts, "have {name} \"{memory} {spot} = h {spot}\" {{ apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }} }}; ").unwrap();
                } else {
                    let touched = touched(&mask);
                    write!(facts, "have {name} \"load {width} {memory} {spot} = load {width} h {spot}\" {{ apply live_packed_read \"{width}\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({touched})\" {{ {outside} }}; absurd }} }}; ").unwrap();
                }
                rules.push(name);
            }
        }
        rules
    }

    pub(super) fn restore_inputs(&self, k: usize, env: &Env, facts: &mut String) {
        let block = &self.source.blocks[k];
        let Some(mask) = self.family.signature.write_set() else {
            return;
        };
        for (j, (given, claim)) in block.needs.iter().enumerate() {
            if given == claim || !given.is_plain() || !claim.is_plain() {
                continue;
            }
            let (raw, entry) = (given.goal.0, claim.goal.0);
            let Node::Spec(id, list) = self.source.node(raw) else {
                continue;
            };
            let Node::Spec(other, prior) = self.source.node(entry) else {
                continue;
            };
            let spec = &self.source.specs[id];
            if id != other || spec.carry.whole.is_none() {
                continue;
            }
            let [Actual::Slice(memory, region, offset, len)] = self.source.lists[list].as_slice()
            else {
                continue;
            };
            if !matches!(self.source.node(*memory), Node::Param(_))
                || self.source.node(*offset) != Node::Num(0)
                || self.source.node(*len) != Node::Arg(region.length())
            {
                continue;
            }
            let [Actual::Slice(initial, original, start, count)] =
                self.source.lists[prior].as_slice()
            else {
                continue;
            };
            if self.source.node(*initial) != Node::Memory
                || (original, start, count) != (region, offset, len)
            {
                continue;
            }
            let Some(outside) = self.outside(*region) else {
                continue;
            };
            let a = mapped(env, &self.source.show(raw, &plain));
            let b = mapped(env, &self.source.show(entry, &plain));
            let guard = mapped(env, &self.source.announce(given, &plain));
            let name = &spec.name;
            write!(facts, "have same{k}_{j} \"{a} = {b}\" {{ apply {name}_whole >> {{ intro; apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }} }} }}; have carried{k}_{j} \"{guard}\" {{ rewrite [same{k}_{j}]; {CHECK} }}; ").unwrap();
        }
    }
}
