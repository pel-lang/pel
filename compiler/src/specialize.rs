mod model;
mod parallel;
mod recipe;
mod solve;
mod syntax;
mod types;
mod variants;
use crate::tree::*;
use model::{Model, Use};
pub(crate) use recipe::Book;
use recipe::{Binding, Render};
use std::collections::{BTreeMap, BTreeSet};
use types::{Shell, Symbol, Ty};
type Result<T> = std::result::Result<T, String>;
pub(crate) struct Concrete {
    pub records: Vec<Record>,
    pub functions: Vec<Function>,
    pub branded_values: bool,
    pub workers: BTreeMap<usize, [usize; 2]>,
    pub specializations: BTreeMap<usize, Vec<Type>>,
}
pub(crate) fn reserved(name: &str) -> bool {
    name.starts_with("pel_")
        || matches!(
            name,
            "old"
                | "move"
                | "take"
                | "allocate"
                | "local_array"
                | "needs_drop"
                | "le_view"
                | "resize"
                | "parallel"
                | "read"
                | "write"
                | "drop"
                | "free"
                | "memset"
                | "pthread_create"
                | "pthread_join"
                | "malloc"
                | "calloc"
                | "memcpy"
                | "memmove"
                | "memcmp"
                | "bzero"
                | "bcmp"
                | "realloc"
                | "abort"
                | "__error"
                | "__errno_location"
        )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Item {
    Record(usize),
    Function(usize),
}
type Parameter = (Item, usize);
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Instance(Item, Vec<Type>, Vec<usize>);

fn part(argument: Type) -> Option<Unit> {
    match argument {
        Type::Number(u)
        | Type::ScalarRef(u, _)
        | Type::Buffer(u)
        | Type::View(u, _)
        | Type::Edit(u) => Some(u),
        Type::Bool => Some(Unit::BOOL),
        Type::Record(id, _) => Some(Unit::row(id)),
        _ => None,
    }
}

#[derive(Default)]
struct Relations(BTreeMap<Parameter, BTreeSet<(Parameter, bool)>>);

impl Relations {
    fn connect(&mut self, from: Parameter, to: Parameter, wraps: bool) -> bool {
        if !self.0.entry(from).or_default().insert((to, wraps)) {
            return true;
        }
        let mut pending = vec![(to, wraps)];
        let mut visited = BTreeSet::new();
        while let Some((p, larger)) = pending.pop() {
            if p == from && larger {
                return false;
            }
            if visited.insert((p, larger)) {
                if let Some(steps) = self.0.get(&p) {
                    for &(q, extra) in steps {
                        pending.push((q, larger || extra));
                    }
                }
            }
        }
        true
    }

    fn record(&mut self, to: Item, args: &[Ty]) -> bool {
        for (i, argument) in args.iter().enumerate() {
            let mut pending = vec![(argument, false)];
            while let Some((ty, inner)) = pending.pop() {
                match ty {
                    Ty::Record(_, parts) => pending.extend(parts.iter().map(|t| (t, true))),
                    Ty::Layer(_, part) => pending.push((part, true)),
                    Ty::Param(p) if !self.connect(*p, (to, i), inner) => return false,
                    _ => {}
                }
            }
        }
        true
    }
}

struct Row {
    name: String,
    origin: Representation,
    brands: BTreeSet<usize>,
}

struct Family<'a> {
    source: &'a Program,
    model: &'a Model,
    issued: BTreeMap<Instance, usize>,
    rows: Vec<Row>,
    names: Vec<String>,
    captured: Vec<BTreeSet<usize>>,
    edges: Relations,
    jobs: Vec<Instance>,
    lifts: Vec<(usize, usize)>,
    pairs: parallel::Pairs,
}

impl Family<'_> {
    fn request(
        &mut self,
        caller: &Instance,
        item: Item,
        parameters: &[Ty],
        operations: Vec<usize>,
    ) -> Result<usize> {
        let (name, arity) = match item {
            Item::Function(id) => {
                let f = &self.model.declarations.functions[id];
                (&f.name, f.arity)
            }
            Item::Record(id) => {
                let r = &self.model.declarations.records[id];
                (&r.name, r.arity)
            }
        };
        if parameters.len() != arity {
            return Err(format!(
                "'{name}' expects {arity} type arguments, got {}",
                parameters.len()
            ));
        }
        if !self.edges.record(item, parameters) {
            return Err(format!(
                "type arguments grow on a recursive path through '{name}'"
            ));
        }
        let arguments = parameters
            .iter()
            .enumerate()
            .map(|(i, ty)| {
                let ty = self.materialize(caller, ty, false)?;
                if let (Item::Record(id), true) = (item, ty.requires_place()) {
                    match self.source.callback_inputs.get(&id) {
                        Some(&inputs) if i < inputs => {}
                        Some(_) => return Err("a function value cannot return a borrowed record, scalar reference or buffer reference".into()),
                        None => return Err("record generic arguments require values or slices".into()),
                    }
                }
                Ok(ty)
            })
            .collect::<Result<Vec<_>>>()?;
        let key = Instance(item, arguments, operations);
        if let Some(&i) = self.issued.get(&key) {
            return Ok(i);
        }
        let mut symbol = name.clone();
        let mut brands = BTreeSet::new();
        for &ty in &key.1 {
            symbol.push('.');
            match ty {
                Type::Buffer(_) => symbol.push_str("buf."),
                Type::Edit(_) => symbol.push_str("edit."),
                Type::Record(_, Mode::Shared) | Type::ScalarRef(_, Mode::Shared) => {
                    symbol.push_str("ref.")
                }
                Type::Record(_, Mode::Unique) | Type::ScalarRef(_, Mode::Unique) => {
                    symbol.push_str("unique.")
                }
                Type::View(_, true) => symbol.push_str("mut."),
                Type::View(_, false) => symbol.push_str("view."),
                _ => {}
            }
            if let Some(unit) = part(ty) {
                for _ in 0..unit.layers {
                    symbol.push_str("buf.");
                }
                if let Some(r) = unit.base_record() {
                    symbol.push_str(&self.rows[r].name);
                    brands.extend(&self.rows[r].brands);
                } else {
                    symbol.push_str(&Unit::leaf(unit.atom).scalar_symbol());
                }
            }
            if symbol.len() > 65535 {
                return Err("specialized symbol is too large".into());
            }
        }
        for &operation in &key.2 {
            symbol.push_str(".fn.");
            symbol.push_str(&self.names[operation]);
            brands.extend(&self.captured[operation]);
            if symbol.len() > 65535 {
                return Err("specialized symbol is too large".into());
            }
        }
        let index = match item {
            Item::Record(id) => {
                let origin = self.source.records[id].representation;
                if let Representation::Brand { owner: Some(owner) } = origin {
                    brands.insert(owner);
                }
                let id = self.rows.len();
                self.rows.push(Row {
                    name: symbol,
                    origin,
                    brands,
                });
                id
            }
            Item::Function(id) => {
                if brands.contains(&id) {
                    return Err(format!("cannot pass a local brand back into '{name}'"));
                }
                let id = self.names.len();
                self.names.push(symbol);
                self.captured.push(brands);
                id
            }
        };
        self.issued.insert(key.clone(), index);
        self.jobs.push(key);
        Ok(index)
    }

    fn materialize(&mut self, caller: &Instance, term: &Ty, runtime: bool) -> Result<Type> {
        let ty = match term {
            Ty::Number(unit) => Type::Number(*unit),
            Ty::Bool => Type::Bool,
            Ty::Param((owner, i)) if *owner == caller.0 => caller.1[*i],
            Ty::Param(..) | Ty::Hole(_) => return Err("unresolved or out-of-scope type".into()),
            Ty::Record(id, args) => Type::Record(
                self.request(caller, Item::Record(*id), args, vec![])?,
                Mode::Owned,
            ),
            Ty::Layer(shell, part) => {
                let element = self.materialize(caller, part, runtime)?;
                match shell {
                    Shell::Buffer => Type::Buffer(element.element()?),
                    Shell::View(m) => Type::View(element.element()?, *m),
                    Shell::Edit => Type::Edit(element.element()?),
                    Shell::Borrow(m) => match element {
                        Type::Record(row, Mode::Owned) => Type::Record(row, *m),
                        Type::Number(u) => Type::ScalarRef(u, *m),
                        Type::Bool => Type::ScalarRef(Unit::BOOL, *m),
                        Type::Buffer(u) if *m == Mode::Unique => Type::Edit(u),
                        Type::Buffer(u) if *m == Mode::Shared => Type::View(u, false),
                        _ => return Err(
                            "a borrowed type parameter must select a record, a buffer or a scalar"
                                .into(),
                        ),
                    },
                }
            }
        };
        if runtime {
            if let Some(id) = part(ty).and_then(Unit::base_record) {
                if matches!(self.rows[id].origin, Representation::Brand { .. }) {
                    return Err("a brand has no runtime representation".into());
                }
            }
        }
        Ok(ty)
    }

    fn select(
        &mut self,
        caller: &Instance,
        selection: &types::Selection,
        operations: Vec<usize>,
    ) -> Result<usize> {
        match selection.symbol {
            Symbol::Slot { owner, index } if caller.0 == Item::Function(owner) => {
                Ok(caller.2[index])
            }
            Symbol::Slot { .. } => Err("out-of-scope operation".into()),
            Symbol::Function(id) => self.request(
                caller,
                Item::Function(id),
                &selection.parameters,
                operations,
            ),
        }
    }

    fn binding(&mut self, caller: &Instance, usage: &Use) -> Result<Binding> {
        match usage {
            Use::Annotation(t) => self.materialize(caller, t, true).map(Binding::Annotation),
            Use::Builtin(_, ty) => Ok(Binding::Builtin(
                ty.as_ref()
                    .map(|t| self.materialize(caller, t, true))
                    .transpose()?,
            )),
            Use::Call(call, _) => {
                let operations = call
                    .operations
                    .iter()
                    .map(|op| self.select(caller, op, vec![]))
                    .collect::<Result<_>>()?;
                let target = self.select(caller, &call.callee, operations)?;
                Ok(Binding::Symbol(self.names[target].clone()))
            }
        }
    }

    fn emit(
        &mut self,
        job: &Instance,
        out: &mut Concrete,
        archive: Option<&mut [Vec<Render>]>,
    ) -> Result<()> {
        match job.0 {
            Item::Record(id) => {
                let mut r = self.source.records[id].clone();
                if !job.1.is_empty() {
                    let args = job
                        .1
                        .iter()
                        .map(|ty| ty.spelling(&out.records))
                        .collect::<Vec<_>>();
                    r.spelling = Some(format!("{}[{}]", r.name, args.join(", ")));
                }
                r.name = self.rows[out.records.len()].name.clone();
                r.arity = 0;
                let fields = &self.model.declarations.records[id].fields;
                for ((_, ty), (_, term)) in r.fields.iter_mut().zip(fields) {
                    *ty = self.materialize(job, term, true)?;
                }
                out.records.push(r);
            }
            Item::Function(id) => {
                let mut f = self.source.functions[id].clone();
                let plan = self.model.bodies[id]
                    .as_ref()
                    .ok_or("missing declaration body")?;
                let steps = plan
                    .0
                    .iter()
                    .map(|site| {
                        self.binding(job, &site.usage)
                            .map_err(|e| format!("line {}: {e}", site.line))
                    })
                    .collect::<Result<_>>()?;
                let target = out.functions.len();
                if let Some(&declaration) = self.source.lift_targets.get(&id) {
                    let parameters = (0..job.1.len())
                        .map(|i| Ty::Param((job.0, i)))
                        .collect::<Vec<_>>();
                    let callee =
                        self.request(job, Item::Function(declaration), &parameters, vec![])?;
                    out.branded_values |= !self.captured[callee].is_empty();
                    self.lifts.push((target, callee));
                }
                if !job.1.is_empty() && job.2.is_empty() && job.1.iter().all(|ty| ty.scalar()) {
                    out.specializations.insert(target, job.1.clone());
                }
                let render = Render {
                    target,
                    name: self.names[target].clone(),
                    steps,
                };
                render.apply(&mut f, &mut self.pairs)?;
                if let Some(archive) = archive {
                    archive[id].push(render);
                }
                out.functions.push(f);
            }
        }
        Ok(())
    }
    fn check_operations(&self, out: &Concrete) -> Result<()> {
        for (instance, &id) in &self.issued {
            if instance.2.is_empty() {
                continue;
            }
            let f = &out.functions[id];
            for (op, &target) in f.operations.iter().zip(&instance.2) {
                let actual = &out.functions[target];
                let errors = |reason: &str| {
                    format!(
                        "line {}: operation '{}' of '{}' has incompatible {reason} in '{}'",
                        f.line, op.name, f.name, actual.name
                    )
                };
                if !op.inputs.iter().eq(actual.inputs.iter().map(|(_, t)| t)) {
                    return Err(errors("input types"));
                }
                if op.scoped != actual.cleanup.is_some() {
                    return Err(errors("scoped lifetime"));
                }
                if op.result != actual.result {
                    return Err(errors("result type"));
                }
                if actual.effects > op.effects {
                    return Err(errors("effects"));
                }
            }
        }
        Ok(())
    }
}

pub(crate) fn resolve(source: &Program) -> Result<Concrete> {
    let model = Model::new(source)?;
    instantiate(source, &model, None)
}

pub(crate) fn tracked(source: &Program) -> Result<(Concrete, Book)> {
    let model = Model::new(source)?;
    let mut instances = source
        .functions
        .iter()
        .map(|_| Vec::new())
        .collect::<Vec<_>>();
    let concrete = instantiate(source, &model, Some(&mut instances))?;
    Ok((concrete, Book::new(source, model, instances)))
}

fn instantiate(
    source: &Program,
    model: &Model,
    mut archive: Option<&mut [Vec<Render>]>,
) -> Result<Concrete> {
    let mut family = Family {
        source,
        model,
        issued: BTreeMap::new(),
        rows: Vec::new(),
        names: Vec::new(),
        captured: Vec::new(),
        edges: Relations::default(),
        jobs: Vec::new(),
        lifts: Vec::new(),
        pairs: parallel::Pairs::default(),
    };
    let mut add = |item| {
        family
            .request(&Instance(item, vec![], vec![]), item, &[], Vec::new())
            .map(|_| ())
    };
    for (id, r) in source.records.iter().enumerate() {
        if r.arity == 0 {
            add(Item::Record(id))?;
        }
    }
    for (id, f) in source.functions.iter().enumerate() {
        if !f.generic() {
            add(Item::Function(id))?;
        }
    }
    let mut output = Concrete {
        records: vec![],
        functions: vec![],
        branded_values: false,
        workers: BTreeMap::new(),
        specializations: BTreeMap::new(),
    };
    let mut next = 0;
    while let Some(job) = family.jobs.get(next).cloned() {
        family.emit(&job, &mut output, archive.as_deref_mut())?;
        next += 1;
    }
    family.check_operations(&output)?;
    for (id, template) in family
        .jobs
        .iter()
        .filter_map(|Instance(item, _, _)| match item {
            Item::Record(index) => Some(&model.declarations.records[*index]),
            Item::Function(_) => None,
        })
        .enumerate()
    {
        if template.cases.len() > 1 {
            variants::share(id, &mut output.records, template)?;
        }
    }
    crate::parse::callable::dispatch(&mut output.functions, &family.lifts)?;
    family.pairs.emit(&mut output)?;
    Ok(output)
}
