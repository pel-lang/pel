mod allocate;
mod cache;
mod choose;
mod encode;
mod heap;
mod inline;
mod lower;
mod machine;
mod platform;
mod process;
mod promote;
mod runtime;
mod simplify;
mod ssa;
mod thread;

pub use crate::calling::Abi;
use crate::{
    calling::Parameters,
    ir::{Graph, Module},
    object::{Object, Symbol},
    range::Selection,
    tree::ResultType,
};
pub use cache::{Cache, Emitted};
use machine::{Body, Cc, Exit, Expr, Num, Test};
pub use platform::Platform;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub struct Options<'a> {
    pub entry: Option<&'a str>,
    pub linux: bool,
    pub assume_inputs: bool,
    pub hooks: bool,
    pub ranges: bool,
    pub abi: Abi,
}

struct Support<'a> {
    linux: bool,
    heap: heap::Heap<'a>,
    io: BTreeSet<&'static str>,
    disposals: BTreeSet<String>,
    bytes: BTreeMap<&'a [u8], usize>,
}

fn entry(target: &Graph, host: bool) -> Body {
    let mut b = Body::new(if host { "pel_entry" } else { "main" }, true);
    let status = b.invoke(target.symbol(), vec![]);
    let value = if host {
        status
    } else {
        b.value(Expr::Flag(Test(Cc::Ne, status, Num(0)), 1))
    };
    b.end(Exit::Return(vec![value]));
    b
}

pub fn emit(module: &Module, options: &Options<'_>) -> Result<Vec<u8>, String> {
    compile(module, options)?.encode(options.linux)
}

pub fn compile(module: &Module, options: &Options<'_>) -> Result<Object, String> {
    Encoding::new(module, options)?.group(module, options, 0..module.graphs.len(), generate)
}

pub(crate) fn pick(
    proposals: Vec<(crate::tree::Stmt, String)>,
    mut lower: impl FnMut(crate::tree::Stmt) -> Result<Graph, String>,
) -> Result<Graph, String> {
    let mut unit = Module {
        graphs: Vec::new(),
        memory: crate::storage::Memory::new(&[])?,
    };
    let options = Options {
        ranges: true,
        ..Options::default()
    };
    let mut best = None;
    let mut alternatives = Vec::new();
    let mut seen = BTreeSet::new();
    for (proposal, text) in proposals {
        let g = lower(proposal)?;
        if g.calls().next().is_some() {
            return Err("a generated choice must be self-contained".into());
        }
        unit.graphs.push(g);
        let native = compile(&unit, &options)?;
        let candidate = unit.graphs.pop().unwrap();
        let bytes = native.text.len();
        if seen.insert(native.text) {
            alternatives.push((bytes, text));
            if best.as_ref().is_none_or(|(n, _)| bytes < *n) {
                best = Some((bytes, candidate));
            }
        }
    }
    let (_, mut selected) = best.ok_or("no implementation satisfies the supported bounds")?;
    alternatives.sort_by_key(|(bytes, _)| *bytes);
    selected.alternatives = alternatives;
    Ok(selected)
}

fn generate(image: &mut Object, mut body: Body, optimize: bool) -> Result<(), String> {
    if optimize {
        ssa::run(&mut body);
    }
    encode::function(image, body)
}

pub(crate) struct Encoding {
    pub selection: Selection,
    params: Vec<Parameters>,
    called: BTreeSet<usize>,
    entry: Option<usize>,
    live: Vec<bool>,
}

impl Encoding {
    pub fn new(module: &Module, options: &Options<'_>) -> Result<Self, String> {
        let entry = if let Some(name) = options.entry {
            let id = module
                .entry(name)
                .ok_or_else(|| format!("unknown entry '{name}'"))?;
            let g = &module.graphs[id];
            if !g.sig.inputs.is_empty() || g.sig.result != ResultType::Status {
                return Err("program entry must have no parameters and return error".into());
            }
            Some(id)
        } else {
            None
        };
        let called = module.graphs.iter().flat_map(Graph::calls).collect();
        let params = module
            .graphs
            .iter()
            .map(|g| Parameters::new(&g.sig, &module.memory, options.abi))
            .collect();
        Ok(Self {
            entry,
            live: module.reachable(entry),
            params,
            called,
            selection: Selection::new(module, options.ranges),
        })
    }

    pub fn render(
        &self,
        module: &Module,
        options: &Options<'_>,
        range: std::ops::Range<usize>,
    ) -> Result<Vec<u8>, String> {
        let shared = if range.len() == module.graphs.len() {
            0
        } else {
            self.live[range.clone()].iter().filter(|&&b| b).count()
        };
        self.group(module, options, range, generate)?
            .encode_group(options.linux, shared)
    }

    fn group(
        &self,
        module: &Module,
        options: &Options<'_>,
        range: std::ops::Range<usize>,
        mut emit: impl FnMut(&mut Object, Body, bool) -> Result<(), String>,
    ) -> Result<Object, String> {
        let mut image = Object::default();
        let mut support = Support {
            linux: options.linux,
            heap: heap::Heap::new(&module.memory, options.hooks),
            io: BTreeSet::new(),
            disposals: BTreeSet::new(),
            bytes: BTreeMap::new(),
        };
        let selected = range.clone().filter(|&i| self.live[i]);
        for i in selected.clone() {
            let g = &module.graphs[i];
            for s in g.blocks.iter().flat_map(|block| &block.steps) {
                if let crate::ir::Op::Bytes(data) = &s.op {
                    let bytes = data.as_slice();
                    support.bytes.entry(bytes).or_insert_with(|| {
                        let id = image.constants.len();
                        image.constants.push(Symbol {
                            name: format!("pel.bytes.{id}"),
                            offset: image.data.len(),
                            size: bytes.len(),
                            public: false,
                        });
                        image.data.extend(bytes);
                        if bytes.is_empty() {
                            image.data.push(0);
                        }
                        id
                    });
                }
            }
        }
        let ids = selected.clone().collect::<Vec<_>>();
        let mut bodies = Vec::with_capacity(range.len());
        for i in selected {
            let g = &module.graphs[i];
            let assume = options.assume_inputs
                && g.sig.public
                && !self.called.contains(&i)
                && options.entry != Some(g.symbol());
            let mut body = lower::function(
                module,
                i,
                &self.params,
                &self.selection.bodies[i],
                &mut support,
                options.abi,
                assume,
            )?;
            promote::run(&mut body);
            bodies.push(body);
        }
        let shared = range.len() != module.graphs.len();
        let root = self.entry.map(|id| module.graphs[id].symbol());
        let specialize = |caller: usize, at, callee: usize| {
            let id = ids[callee];
            let Some(contextual) = self.selection.specialized(module, ids[caller], at, id) else {
                return Ok(None);
            };
            let mut body = lower::function(
                module,
                id,
                &self.params,
                &contextual,
                &mut support,
                options.abi,
                false,
            )?;
            promote::run(&mut body);
            Ok(Some(body))
        };
        for body in inline::run(bodies, shared, root, specialize)? {
            emit(&mut image, body, true)?;
        }
        for name in support.io {
            emit(&mut image, runtime::io(name, options), false)?;
        }
        for target in support.disposals {
            emit(&mut image, runtime::dispose(&target), false)?;
        }
        for f in support.heap.finish() {
            emit(&mut image, f, false)?;
        }
        if let Some(id) = self.entry.filter(|id| range.contains(id)) {
            emit(
                &mut image,
                entry(
                    &module.graphs[id],
                    module
                        .graphs
                        .iter()
                        .enumerate()
                        .any(|(i, g)| self.live[i] && g.adapter().is_some()),
                ),
                false,
            )?;
        }
        Ok(image)
    }
}

#[cfg(test)]
mod tests {
    use super::machine::*;
    use crate::object::Object;

    #[test]
    fn untouched_inputs_and_folded_checks_need_no_stack() {
        let mut b = Body::new("item", true);
        let ptr = b.argument();
        b.argument();
        let index = b.argument();
        let fail = b.block();
        let ok = b.block();
        let z = b.math(Alu::Sub, index, index);
        b.end(Exit::If(Test(Cc::Eq, z, Num(0)), ok, fail));
        b.at = ok;
        let addr = b.index(ptr, index, 1);
        let x = b.load(addr, 0, 2);
        b.end(Exit::Return(vec![x]));
        let mut obj = Object::default();
        super::encode::function(&mut obj, b).unwrap();
        assert_eq!(
            obj.text,
            [0x78626800u32, 0xd65f03c0].map(u32::to_le_bytes).concat()
        );
    }
}
