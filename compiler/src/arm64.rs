mod allocate;
mod bounds;
mod byte_plan;
mod cache;
mod columns;
mod conditions;
mod encode;
mod forward;
mod fusion;
mod heap;
mod inline;
mod literals;
mod lower;
mod machine;
mod parallel;
mod partition;
mod platform;
mod process;
mod promote;
mod region;
mod runtime;
mod select;
mod simplify;
mod slices;
mod ssa;
mod synthesis;
mod thread;
mod trials;

pub use crate::calling::Abi;
use crate::{
    calling::Parameters,
    ir::{Graph, Module},
    object::{Object, Symbol},
    range::Selection,
    tree::ResultType,
};
pub use cache::{Cache, Emitted};
pub use fusion::Composition;
use machine::{Body, Cc, Exit, Expr, Num, Test};
pub use platform::Platform;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub struct Options<'a> {
    pub entry: Option<&'a str>,
    pub keep_calls: &'a [String],
    pub linux: bool,
    pub assume_inputs: bool,
    pub hooks: bool,
    pub ranges: bool,
    pub abi: Abi,
}

struct Support<'a> {
    keep_calls: &'a [String],
    expanded: BTreeSet<String>,
    entries: BTreeMap<String, String>,
    linux: bool,
    heap: heap::Heap<'a>,
    io: BTreeSet<&'static str>,
    disposals: BTreeSet<String>,
    bytes: BTreeMap<(usize, &'a [u8]), usize>,
}

fn literal(bytes: &crate::tree::Bytes) -> (usize, &[u8]) {
    (bytes.offset() % 8, bytes.as_slice())
}

fn entry(target: &Graph, host: bool) -> Body {
    let mut b = Body::new(if host { "pel_entry" } else { "main" }, true);
    let status = if target.sig.result == ResultType::Void {
        b.call(target.symbol(), vec![], &[]);
        Num(0)
    } else {
        b.invoke(target.symbol(), vec![])
    };
    let value = if host {
        status
    } else {
        b.value(Expr::Flag(Test(Cc::Ne, status, Num(0)), 1))
    };
    b.end(Exit::Return(vec![value]));
    b
}

fn attempt<T>(
    enabled: bool,
    mut build: impl FnMut(bool) -> Result<T, String>,
) -> Result<T, String> {
    if enabled {
        if let Ok(result) = build(true) {
            return Ok(result);
        }
    }
    build(false)
}

pub fn emit(module: &Module, options: &Options<'_>) -> Result<Vec<u8>, String> {
    Encoding::new(module, options)?.render(module, options, 0..module.graphs.len())
}

struct Assembly {
    image: Object,
    inlined: BTreeSet<String>,
    entries: BTreeMap<String, String>,
    compositions: Vec<Composition>,
}

impl Assembly {
    fn encode(self, linux: bool, reused: usize) -> Result<Emitted, String> {
        let mut direct = BTreeMap::new();
        for target in &self.image.relocations {
            if target.kind == crate::object::Kind::Branch26 {
                *direct.entry(target.name.clone()).or_default() += 1;
            }
        }
        Ok(Emitted {
            object: self.image.encode(linux)?,
            direct,
            total: self.image.functions.len(),
            reused,
            inlined: self.inlined,
            entries: self.entries,
            compositions: self.compositions,
        })
    }
}

pub fn program(
    module: &Module,
    options: &Options<'_>,
    without_search: bool,
) -> Result<Emitted, String> {
    let plan = Encoding::new(module, options)?;
    attempt(options.ranges && !without_search, |search| {
        let range = 0..module.graphs.len();
        plan.group(module, options, range, search, None, generate)?
            .encode(options.linux, 0)
    })
}

pub fn compile(module: &Module, options: &Options<'_>) -> Result<Object, String> {
    Encoding::new(module, options)?.finish(module, options, 0..module.graphs.len(), Ok)
}

pub fn compile_without_search(module: &Module, options: &Options<'_>) -> Result<Object, String> {
    let range = 0..module.graphs.len();
    Ok(Encoding::new(module, options)?
        .group(module, options, range, false, None, generate)?
        .image)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pipeline {
    Native,
    Ordinary,
    Search,
    Retain(byte_plan::Plan),
}

fn generate(image: &mut Object, mut body: Body, pipeline: Pipeline) -> Result<(), String> {
    if let Pipeline::Retain(plan) = pipeline {
        return encode::retain(image, body, plan);
    }
    if pipeline == Pipeline::Search {
        return encode::search(image, body);
    }
    if pipeline == Pipeline::Ordinary {
        ssa::run(&mut body, false);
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
            if !g.sig.inputs.is_empty()
                || !matches!(g.sig.result, ResultType::Void | ResultType::Status)
            {
                return Err(
                    "program entry must have no parameters and return error or have no result"
                        .into(),
                );
            }
            Some(id)
        } else {
            None
        };
        for name in options.keep_calls {
            if options.entry != Some("main")
                || name == "main"
                || !module.graphs.iter().any(|g| {
                    g.symbol() == name
                        && g.interface.is_none()
                        && (g.sig.public || g.local_label().is_some())
                })
            {
                return Err(format!(
                    "--keep-call needs a public function or module.name in this program, got '{name}'"
                ));
            }
        }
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
        self.finish(module, options, range, |image| {
            image.encode_group(options.linux, shared)
        })
    }

    fn finish<T>(
        &self,
        module: &Module,
        options: &Options<'_>,
        range: std::ops::Range<usize>,
        mut output: impl FnMut(Object) -> Result<T, String>,
    ) -> Result<T, String> {
        attempt(options.ranges, |search| {
            output(
                self.group(module, options, range.clone(), search, None, generate)?
                    .image,
            )
        })
    }

    fn group(
        &self,
        module: &Module,
        options: &Options<'_>,
        range: std::ops::Range<usize>,
        search: bool,
        history: Option<&mut trials::History>,
        mut emit: impl FnMut(&mut Object, Body, Pipeline) -> Result<(), String>,
    ) -> Result<Assembly, String> {
        let mut image = Object::default();
        let mut support = Support {
            keep_calls: options.keep_calls,
            expanded: BTreeSet::new(),
            entries: if search && range.len() == module.graphs.len() {
                conditions::entries(module, &self.live, options)
            } else {
                BTreeMap::new()
            },
            linux: options.linux,
            heap: heap::Heap::new(&module.memory, options.hooks),
            io: BTreeSet::new(),
            disposals: BTreeSet::new(),
            bytes: BTreeMap::new(),
        };
        if search && options.entry == Some("main") && range.len() == module.graphs.len() {
            support.heap.columns = columns::Columns::choose(module, &self.live);
        }
        let selected = range.clone().filter(|&i| self.live[i]);
        for i in selected.clone() {
            let g = &module.graphs[i];
            for s in g.blocks.iter().flat_map(|block| &block.steps) {
                if let crate::ir::Op::Bytes(data) = &s.op {
                    let (offset, bytes) = literal(data);
                    support.bytes.entry((offset, bytes)).or_insert_with(|| {
                        let here = image.data.len();
                        let pad = (offset + 8 - here % 8) % 8;
                        image.data.resize(here + pad, 0);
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
        let mut ids = selected.clone().collect::<Vec<_>>();
        let assumes_inputs = |i: usize| {
            let g = &module.graphs[i];
            options.assume_inputs
                && g.sig.public
                && !self.called.contains(&i)
                && options.entry != Some(g.symbol())
        };
        let mut coverage = BTreeMap::new();
        if search && range.len() == module.graphs.len() {
            for i in selected.clone().filter(|&i| !assumes_inputs(i)) {
                coverage.insert(
                    i,
                    crate::contracts::covered(&module.graphs[i], &module.graphs),
                );
            }
        }
        let choices = self.selection.checked(module, &coverage);
        let mut filters = BTreeMap::new();
        let mut fusion = fusion::Fusion::default();
        let mut literals = literals::Literals::default();
        let mut inlined = BTreeSet::new();
        let mut retained = BTreeSet::new();
        let mut starts = vec![];
        let mut bodies = Vec::with_capacity(range.len());
        for i in selected {
            let g = &module.graphs[i];
            let io = g.parallel_io();
            if let Some([left, right]) = g.workers.filter(|_| io || options.abi != Abi::Fields) {
                let first = parallel::worker(&module.graphs[left], &self.params[left]);
                let second = parallel::worker(&module.graphs[right], &self.params[right]);
                retained.extend([g.symbol(), first.name, second.name]);
                bodies.push(parallel::join(g.symbol(), first, second, io));
                starts.push(parallel::start(g.symbol(), first));
                continue;
            }
            let assume = assumes_inputs(i);
            if search && !assume {
                let plan = crate::range::retain::leaf(g)
                    .map(|(cc, key)| byte_plan::Plan::filter(cc, key))
                    .or_else(|| byte_plan::Plan::synthesize(&crate::range::retain::transducer(g)?));
                if let Some(plan) = plan {
                    filters.insert(g.symbol(), Pipeline::Retain(plan));
                }
            }
            let proven = coverage
                .get(&i)
                .map(|f| f.removable(None))
                .unwrap_or_default();
            let (mut body, start) = lower::function(
                module,
                i,
                &self.params,
                choices.body(i),
                &mut support,
                lower::Mode {
                    abi: options.abi,
                    assume,
                    search,
                    inherited: BTreeSet::new(),
                    proven,
                },
            )?;
            if let Some(entry) = start.filter(|_| search && !assume) {
                synthesis::improve(g, &mut body, entry);
            }
            if search && range.len() == module.graphs.len() && !options.assume_inputs {
                if let Some(dispatch) = literals.dispatch(module, g, options.keep_calls) {
                    dispatch.emit(&mut body, &mut image, &mut inlined);
                }
                fusion.rewrite(
                    module,
                    g,
                    &mut body,
                    options.keep_calls,
                    &mut support.expanded,
                );
            }
            promote::run(&mut body);
            bodies.push(body);
        }
        let shared = range.len() != module.graphs.len();
        let root = self.entry.map(|id| module.graphs[id].symbol());
        let project = search && !shared && options.entry == Some("main");
        let keep = |name: &str| {
            retained.contains(name)
                || filters.contains_key(name)
                || options.keep_calls.iter().any(|v| v == name)
        };
        if project && !options.assume_inputs {
            forward::run(module, &mut ids, &mut bodies, keep, &mut inlined);
        }
        let specialize = |caller: usize, at, callee: usize| {
            let id = ids[callee];
            if forward::source_target(&module.graphs[ids[caller]], at) != Some(id) {
                return Ok(None);
            }
            if search && !shared && !options.assume_inputs {
                if let Some(body) = literals.specialize(module, &module.graphs[ids[caller]], at, id)
                {
                    return Ok(Some(body));
                }
            }
            let contextual = choices.specialized(module, ids[caller], at, id);
            let inherited = if search && !assumes_inputs(ids[caller]) {
                crate::range::inputs::reusable(module, &module.graphs[ids[caller]], at, id)
            } else {
                BTreeSet::new()
            };
            let proven = coverage
                .get(&ids[caller])
                .map(|f| f.removable(Some((at.0, at.1, id))))
                .unwrap_or_default();
            if contextual.is_none() && inherited.is_empty() && proven.is_empty() {
                return Ok(None);
            }
            let (mut body, _) = lower::function(
                module,
                id,
                &self.params,
                contextual.as_ref().unwrap_or(choices.body(id)),
                &mut support,
                lower::Mode {
                    abi: options.abi,
                    assume: false,
                    search,
                    inherited,
                    proven,
                },
            )?;
            promote::run(&mut body);
            Ok(Some(body))
        };
        let pipeline = if search {
            Pipeline::Search
        } else {
            Pipeline::Ordinary
        };
        let mut trials = trials::Trials::new(&image, history.filter(|_| project));
        let shapes = if project && !options.assume_inputs {
            slices::collect(module, &self.params, options.hooks, |i| choices.body(i))
        } else {
            BTreeMap::new()
        };
        for mut body in inline::run(
            bodies,
            shared,
            root,
            project.then_some((&mut image, &mut trials)),
            keep,
            &mut inlined,
            specialize,
        )? {
            let strategy = filters.get(body.name.as_str()).copied().unwrap_or(pipeline);
            if let (Pipeline::Search, Some(shape)) = (strategy, shapes.get(body.name.as_str())) {
                if !options.keep_calls.contains(&body.name) {
                    shape.apply(&mut image, &mut body, &mut trials);
                }
            }
            let start = image.relocations.len();
            emit(&mut image, body, strategy)?;
            fusion.emitted(&image, start);
        }
        for body in starts {
            emit(&mut image, body, Pipeline::Native)?;
        }
        for (name, worker) in fusion.workers {
            emit(
                &mut image,
                Body::new(&name, false),
                Pipeline::Retain(worker.plan),
            )?;
        }
        for (name, worker) in support.entries.clone() {
            let id = module.find(&name).unwrap();
            let (mut body, _) = lower::function(
                module,
                id,
                &self.params,
                choices.body(id),
                &mut support,
                lower::Mode {
                    abi: options.abi,
                    assume: false,
                    search,
                    inherited: module.graphs[id].input_checks.keys().copied().collect(),
                    proven: coverage
                        .get(&id)
                        .map(|f| f.removable(None))
                        .unwrap_or_default(),
                },
            )?;
            body.name = worker;
            promote::run(&mut body);
            emit(&mut image, body, pipeline)?;
        }
        for name in support.io {
            emit(&mut image, runtime::io(name, options), Pipeline::Native)?;
        }
        for target in support.disposals {
            emit(&mut image, runtime::dispose(&target), Pipeline::Native)?;
        }
        for f in support.heap.finish(search) {
            emit(&mut image, f, Pipeline::Native)?;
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
                Pipeline::Native,
            )?;
        }
        inlined.extend(support.expanded);
        for name in options.keep_calls {
            let target = support.entries.get(name).unwrap_or(name);
            if inlined.contains(name)
                || !image
                    .relocations
                    .iter()
                    .any(|r| r.kind == crate::object::Kind::Branch26 && r.name == *target)
            {
                return Err(format!(
                    "--keep-call needs a direct branch to '{name}' in this program"
                ));
            }
        }
        Ok(Assembly {
            image,
            inlined,
            entries: support.entries,
            compositions: fusion.calls,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::machine::*;
    use crate::object::Object;

    #[test]
    fn failed_object_output_retries_the_ordinary_group() {
        let module = crate::build(
            "pub fn reached(x:usize,y:usize)->usize requires x<=y {return x+(y-x);}
             pub fn other(x:usize)->usize {return x;}",
        )
        .unwrap();
        let options = super::Options {
            ranges: true,
            ..Default::default()
        };
        let plain = super::compile_without_search(&module, &options).unwrap();
        let mut sizes = Vec::new();
        let result = super::Encoding::new(&module, &options)
            .unwrap()
            .finish(&module, &options, 0..module.graphs.len(), |mut image| {
                sizes.push(image.text.len());
                if sizes.len() == 1 {
                    image.functions[0].size = 0;
                }
                image.encode(options.linux)
            })
            .unwrap();
        assert_eq!(sizes.len(), 2);
        assert!(sizes[0] < sizes[1]);
        assert_eq!(result, plain.encode(options.linux).unwrap());
    }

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
