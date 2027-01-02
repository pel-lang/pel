use crate::ir::*;
use crate::storage::{Frame, Memory};
use crate::tree::{Mode, Type};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Abi {
    #[default]
    Fields,
    Indirect,
    Mixed,
}

impl Abi {
    fn groups(self, memory: &Memory, ty: Type) -> Option<(usize, Mode)> {
        let Type::Record(id, mode) = ty else {
            return None;
        };
        match self {
            Self::Fields => None,
            Self::Mixed if mode != Mode::Unique && memory.frames[id].bytes <= 16 => None,
            _ => Some((id, mode)),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Argument {
    Field(usize),
    Record(usize, usize, Mode),
}

pub(crate) struct Parameters {
    pub inputs: Vec<Argument>,
    pub locations: Vec<Option<(usize, usize)>>,
    pub output: Option<usize>,
    mutates: bool,
}

impl Parameters {
    pub fn new(sig: &Signature, memory: &Memory, abi: Abi) -> Self {
        let mut inputs = Vec::new();
        let mut locations = Vec::new();
        for layout in sig.parameters.iter().flat_map(|layout| layout.arguments()) {
            let first = locations.len();
            if let Some((row, mode)) = abi.groups(memory, layout.ty) {
                inputs.push(Argument::Record(first, row, mode));
                for &(_, _, offset) in &memory.frames[row].fields {
                    locations.push(Some((first, offset)));
                }
            } else {
                for _ in &layout.leaves {
                    inputs.push(Argument::Field(locations.len()));
                    locations.push(None);
                }
            }
        }
        let output = sig
            .output
            .as_ref()
            .and_then(|layout| abi.groups(memory, layout.ty).map(|p| p.0));
        Self {
            inputs,
            locations,
            output,
            mutates: sig.by_address.iter().any(|&v| v)
                || sig
                    .inputs
                    .iter()
                    .any(|t| matches!(t, Type::View(_, true) | Type::Edit(_))),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Pass {
    Field(usize),
    Address(Slot),
    Snapshot {
        first: usize,
        row: usize,
        offset: usize,
    },
}

#[derive(PartialEq, Eq)]
enum Base {
    Formal(usize),
    Value(Slot),
    Element(Value),
}

pub(crate) struct Plan {
    pub active: bool,
    pub bytes: usize,
    pub calls: BTreeMap<(usize, usize), Vec<Pass>>,
    pub storage: BTreeMap<Slot, usize>,
    pub fields: BTreeMap<Slot, (Slot, usize)>,
}

impl Plan {
    pub fn new(
        module: &Module,
        idx: usize,
        parameters: &[Parameters],
        abi: Abi,
    ) -> Result<Self, String> {
        let graph = &module.graphs[idx];
        let memory = &module.memory;
        let mut plan = Self {
            active: abi != Abi::Fields,
            bytes: 0,
            calls: BTreeMap::new(),
            storage: BTreeMap::new(),
            fields: BTreeMap::new(),
        };
        if plan.active {
            for (slot, place) in graph.places.iter().enumerate() {
                if let Some((parent, index)) = place.home {
                    let Type::Record(id, _) = graph.places[parent].ty else {
                        return Err("invalid record storage".into());
                    };
                    let frame = &memory.frames[id];
                    plan.storage.insert(parent, frame.bytes);
                    plan.fields.insert(slot, (parent, frame.fields[index].2));
                }
            }
        }
        for (b, block) in graph.blocks.iter().enumerate() {
            let mut loads = BTreeMap::new();
            for (i, step) in block.steps.iter().enumerate() {
                match &step.op {
                    Op::Load(p) => {
                        loads.insert(step.value.unwrap(), *p);
                    }
                    Op::Call(to, args) => {
                        let scope = Boundary {
                            graph,
                            plan: &plan,
                            params: &parameters[idx],
                            loads: &loads,
                        };
                        let (words, bytes) = scope.call(&parameters[*to], args, memory)?;
                        plan.calls.insert((b, i), words);
                        plan.bytes = plan.bytes.max(bytes);
                        loads.clear();
                    }
                    Op::Constant(..)
                    | Op::Len(..)
                    | Op::Read(..)
                    | Op::Part(..)
                    | Op::LeView(_)
                    | Op::Locate(..)
                    | Op::Fits(..)
                    | Op::Not(..)
                    | Op::Zeros(..)
                    | Op::Binary(..)
                    | Op::Project(..) => {}
                    _ => loads.clear(),
                }
            }
        }
        Ok(plan)
    }
}

struct Boundary<'a> {
    graph: &'a Graph,
    plan: &'a Plan,
    params: &'a Parameters,
    loads: &'a BTreeMap<Value, Slot>,
}

impl Boundary<'_> {
    fn location(&self, p: Slot) -> Option<(Base, usize)> {
        if let Some(&Some((first, offset))) = self.params.locations.get(p) {
            return Some((Base::Formal(first), offset));
        }
        if let Some(&(root, offset)) = self.plan.fields.get(&p) {
            return Some((Base::Value(root), offset));
        }
        self.graph.places[p]
            .address
            .map(|(cell, offset)| (Base::Element(cell), offset))
    }

    fn direct(&self, frame: &Frame, mode: Mode, values: &[Actual]) -> Option<Slot> {
        let place = |arg| match arg {
            Actual::Edit(p) | Actual::Out(p) => Some(p),
            Actual::Value(v) if mode == Mode::Unique => self.graph.regs[v].from,
            Actual::Value(v) => self.loads.get(&v).copied(),
            Actual::Transfer(_) => None,
        };
        let first = place(*values.first()?)?;
        let (base, origin) = self.location(first)?;
        for ((_, _, step), &arg) in frame.fields.iter().zip(values) {
            let (source, offset) = self.location(place(arg)?)?;
            if source != base || offset != origin + step {
                return None;
            }
        }
        Some(first)
    }

    fn call(
        &self,
        callee: &Parameters,
        args: &[Actual],
        memory: &Memory,
    ) -> Result<(Vec<Pass>, usize), String> {
        let mut parts = Vec::new();
        let mut bytes = 0;
        for &input in &callee.inputs {
            match input {
                Argument::Field(i) => parts.push(Pass::Field(i)),
                Argument::Record(first, row, mode) => {
                    let frame = &memory.frames[row];
                    let fields = &args[first..first + frame.fields.len()];
                    if mode == Mode::Unique || mode == Mode::Shared && !callee.mutates {
                        if let Some(p) = self.direct(frame, mode, fields) {
                            parts.push(Pass::Address(p));
                            continue;
                        }
                        if mode == Mode::Unique {
                            return Err(format!(
                                "cannot represent exclusive argument in '{}'",
                                self.graph.symbol()
                            ));
                        }
                    }
                    parts.push(Pass::Snapshot {
                        first,
                        row,
                        offset: bytes,
                    });
                    bytes += frame.bytes.next_multiple_of(8);
                }
            }
        }

        let results = callee.locations.len();
        if let Some(row) = callee.output {
            let data = &args[results..];
            let frame = &memory.frames[row];
            if data.len() != frame.fields.len() {
                return Err("result layout mismatch".into());
            }
            let p = self
                .direct(frame, Mode::Unique, data)
                .ok_or("missing contiguous result storage")?;
            parts.push(Pass::Address(p));
        } else {
            parts.extend((results..args.len()).map(Pass::Field));
        }
        Ok((parts, bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_inputs_and_results_use_the_selected_layout() {
        let module = crate::build(include_str!("../../tests/boundary.pel")).unwrap();
        for abi in [Abi::Fields, Abi::Indirect, Abi::Mixed] {
            let params = |name: &str| {
                let g = module.graphs.iter().find(|g| g.symbol() == name).unwrap();
                Parameters::new(&g.sig, &module.memory, abi)
            };
            for name in ["pel_local.again", "pel_local.present", "pel_local.inspect"] {
                let input = params(name);
                if abi == Abi::Fields {
                    assert_eq!(input.inputs.len(), input.locations.len());
                    assert!(input.inputs.len() > 1);
                } else {
                    assert!(matches!(input.inputs.as_slice(), [Argument::Record(..)]));
                }
            }
            assert_eq!(
                params("pel_local.empty").output.is_some(),
                abi != Abi::Fields
            );
            assert_eq!(
                params("pel_local.tiny").output.is_some(),
                abi == Abi::Indirect
            );
        }
    }

    #[test]
    fn direct_read_avoids_a_copy_only_if_the_source_is_stable() {
        let module = crate::build(
            "
            struct Triple {a:usize,b:usize,c:usize}
            fn value(t:&Triple)->usize{return t.a;}
            fn maybe(t:&Triple,x:&mut Triple)->usize{x.a=21;return t.a;}
            fn literal(n:usize)->Triple{return Triple{b:1,a:n,c:0};}
            pub fn get(n:usize)->usize{let item=literal(n);return value(item);}
            pub fn get2(n:usize)->usize{let mut item=literal(n);return maybe(item,item);}
        ",
        )
        .unwrap();
        for abi in [Abi::Mixed, Abi::Indirect] {
            let params = module
                .graphs
                .iter()
                .map(|g| Parameters::new(&g.sig, &module.memory, abi))
                .collect::<Vec<_>>();
            let plan =
                |name: &str| Plan::new(&module, module.find(name).unwrap(), &params, abi).unwrap();
            let stable = plan("get");
            assert_eq!(stable.bytes, 0);
            assert!(stable
                .calls
                .values()
                .any(|v| matches!(v.as_slice(), [Pass::Address(_)])));
            let changed = plan("get2");
            assert_eq!(changed.bytes, 24);
            assert!(changed.calls.values().any(|v| matches!(
                v.as_slice(),
                [
                    Pass::Snapshot {
                        first: 0,
                        offset: 0,
                        ..
                    },
                    Pass::Address(_)
                ]
            )));
        }
    }
}
