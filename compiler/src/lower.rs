use crate::ir::*;
use crate::layout::Layout;
mod index;
mod instances;
mod integer;
mod product;
mod rights;
mod scoped;
mod sums;
use crate::tree::*;
use scoped::{Exit, Guard};
use std::collections::{BTreeMap, BTreeSet};
use sums::Projection;

type Result<T> = std::result::Result<T, String>;

pub(crate) use instances::Instances;

pub fn lower(source: &crate::specialize::Concrete) -> Result<Module> {
    make(source).map(|(module, _)| module)
}

pub(crate) fn make(source: &crate::specialize::Concrete) -> Result<(Module, Instances)> {
    let affine = crate::layout::classify(&source.records)?;
    let memory = crate::storage::Memory::new(&source.records)?;
    let instances = instances::Instances::new(source, affine)?;
    let mut graphs = Vec::new();
    for (id, f) in source.functions.iter().enumerate() {
        graphs.push(emit(&source.records, &memory, &instances, id, f)?);
    }
    for (&id, &workers) in &source.workers {
        graphs[id].workers = Some(workers);
        graphs[id].uses_parallel = true;
    }
    check_workers(&graphs, &memory)?;
    storage_dependencies(&mut graphs)?;
    let specializations = source.specializations.clone();
    Ok((
        Module {
            graphs,
            memory,
            specializations,
        },
        instances,
    ))
}

fn check_workers(graphs: &[Graph], memory: &crate::storage::Memory) -> Result<()> {
    let mut pending = vec![];
    for g in graphs {
        if let Some(workers) = g.workers {
            if !g.calls().eq(workers) {
                return Err("inconsistent parallel worker selection".into());
            }
            for layout in g.sig.parameters.iter().flat_map(Layout::arguments) {
                if let Type::Record(id, _) = layout.ty {
                    if memory.frames[id]
                        .fields
                        .iter()
                        .any(|(_, ty, _)| matches!(ty, Type::View(..)))
                    {
                        return Err("pass a borrowed view directly to a parallel worker".into());
                    }
                }
            }
            pending.extend(workers);
        }
    }
    let mut checked = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !checked.insert(id) {
            continue;
        }
        let target = &graphs[id];
        if target
            .interface
            .as_ref()
            .is_some_and(|i| i.policy.is_some())
        {
            return Err(format!(
                "line {}: parallel workers cannot call imported proof functions",
                target.file_line
            ));
        }
        pending.extend(target.calls());
    }
    Ok(())
}

fn storage_dependencies(graphs: &mut [Graph]) -> Result<()> {
    let mut pending = (0..graphs.len())
        .filter(|&i| {
            graphs[i].data != StaticData::Absent
                || graphs[i].uses_le_view
                || graphs[i].uses_parallel
        })
        .collect::<Vec<_>>();
    if pending.is_empty() && graphs.iter().all(|g| g.local_bytes == 0) {
        return Ok(());
    }
    let mut callers = vec![Vec::new(); graphs.len()];
    for (id, graph) in graphs.iter().enumerate() {
        for callee in graph.calls() {
            callers[callee].push(id);
        }
    }
    while let Some(callee) = pending.pop() {
        for &caller in &callers[callee] {
            let data = graphs[callee].data != StaticData::Absent
                && graphs[caller].data == StaticData::Absent;
            let view = graphs[callee].uses_le_view && !graphs[caller].uses_le_view;
            let concurrent = graphs[callee].uses_parallel && !graphs[caller].uses_parallel;
            if concurrent {
                graphs[caller].uses_parallel = true;
            }
            if data {
                graphs[caller].data = StaticData::Callee;
            }
            if view {
                graphs[caller].uses_le_view = true;
            }
            if data || view || concurrent {
                pending.push(caller);
            }
        }
    }
    let mut visited = vec![None; graphs.len()];
    for root in 0..graphs.len() {
        if graphs[root].local_bytes == 0 {
            continue;
        }
        graphs[root].uses_local_array = true;
        pending.extend(&callers[root]);
        while let Some(i) = pending.pop() {
            if i == root {
                return Err(format!(
                    "line {}: local_array is not supported in recursive functions",
                    graphs[i].file_line
                ));
            }
            if visited[i].replace(root) != Some(root) {
                graphs[i].uses_local_array = true;
                pending.extend(&callers[i]);
            }
        }
    }
    Ok(())
}

pub(crate) fn rebuild(
    records: &[Record],
    module: &Module,
    instances: &Instances,
    id: usize,
    f: &Function,
) -> Option<Result<Graph>> {
    if Instances::layout(f, records).ok()? != module.graphs[id].sig {
        return None;
    }
    let mut graph = match emit(records, &module.memory, instances, id, f) {
        Ok(graph) => graph,
        Err(error) => return Some(Err(error)),
    };
    let old = &module.graphs[id];
    let direct = old.uses_le_view
        && old
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .any(|s| matches!(s.op, Op::LeView(_)));
    if graph.local_bytes != old.local_bytes || graph.uses_le_view != direct {
        return None;
    }
    graph.workers = old.workers;
    graph.uses_parallel = old.uses_parallel;
    graph.uses_local_array = old.uses_local_array;
    graph.uses_le_view = old.uses_le_view;
    match (graph.data, old.data) {
        (StaticData::Local(_), StaticData::Local(_)) => {}
        (StaticData::Local(_), _) | (_, StaticData::Local(_)) => return None,
        (_, before) => graph.data = before,
    }
    Some(Ok(graph))
}

fn emit(
    records: &[Record],
    memory: &crate::storage::Memory,
    instances: &Instances,
    id: usize,
    f: &Function,
) -> Result<Graph> {
    let decl = instances.signature(id);
    let sig = (*decl).clone();
    if sig.public
        && sig
            .inputs
            .iter()
            .any(|ty| matches!(ty, Type::View(u, _) if memory.sealed(*u)))
    {
        return Err(format!(
            "line {}: public slices cannot convey sealed values",
            f.line
        ));
    }
    if sig.public
        && sig
            .inputs
            .iter()
            .any(|ty| matches!(ty,Type::View(unit,_) if memory.managed(*unit).is_some()))
    {
        return Err(format!(
            "line {}: public slices cannot contain owned allocations",
            f.line
        ));
    }
    let graph = Graph {
        structure: Structure::default(),
        workers: None,
        uses_parallel: false,
        iterations: Vec::new(),
        short_circuits: BTreeMap::new(),
        input_checks: BTreeMap::new(),
        data: StaticData::Absent,
        local_bytes: 0,
        uses_local_array: false,
        uses_le_view: false,
        interface: match &f.specification {
            Specification::Imported(text) => Some(Interface {
                name: f.name.clone(),
                abi: ForeignAbi::Adapter,
                args: Default::default(),
                policy: Some(text.clone()),
                stack: f.stack,
            }),
            Specification::Host { abi, args, symbol } => Some(Interface {
                name: symbol.clone(),
                abi: *abi,
                args: *args,
                policy: None,
                stack: None,
            }),
            _ => None,
        },
        sig,
        file_line: f.line,
        body: (0, 0),
        places: Vec::new(),
        alternatives: BTreeMap::new(),
        regs: Vec::new(),
        blocks: Vec::new(),
        cleanup: BTreeMap::new(),
        obligations: Default::default(),
        captures: Default::default(),
        contract: crate::contracts::validate(f, &decl, records)?,
    };
    let mut build = Build {
        graph,
        seal: f.seal,
        records,
        instances,
        memory,
        names: Vec::new(),
        rights: Default::default(),
        argument_groups: BTreeSet::new(),
        elements: Default::default(),
        heads: Vec::new(),
        loops: Vec::new(),
        guards: Vec::new(),
        staged: Vec::new(),
        failure_code: None,
        next_temporary: 0,
        statement_start: 0,
        recover: None,
        at: Some(0),
        line: f.line,
    };
    build.block();
    let params = &decl.parameters;
    for ((name, _), layout) in f.inputs.iter().zip(params) {
        for leaf in &layout.leaves {
            let p = build.bind(&format!("{name}{}", leaf.path), leaf.ty, leaf.address, None)?;
            if leaf.ty.owned() {
                build.push(Op::Adopt(p), None, None);
            }
        }
    }
    for ((name, _), layout) in f.inputs.iter().zip(params) {
        build.groups(
            name,
            layout,
            matches!(layout.ty, Type::Record(_, Mode::Unique)),
        )?;
        if layout.grouped() {
            build.argument_groups.insert(build.slot(name)?);
        }
        if instances.affine(layout.ty) {
            build.link_value(build.slot(name)?)?;
        }
    }
    build.stage_result(&f.body)?;
    for (clause, guard) in f.requires.iter().enumerate() {
        build.line = guard.line;
        if let Kind::Forall(name, lo, hi, test) = &guard.kind {
            let at = build.at.unwrap();
            let region = build.block();
            build.close(End::Jump(region));
            build.at = Some(region);
            let iteration = build.counted(name, lo, hi, Counted::Check(test))?;
            let exit = build.at.unwrap();
            build.graph.input_checks.insert(
                at,
                InputCheck {
                    clause,
                    iteration,
                    exit,
                },
            );
        } else {
            let pred = build.truth(guard)?;
            build.push(Op::Guard(pred), None, None);
        }
    }
    let entry = build.at.unwrap();
    build.graph.body = (entry, build.graph.blocks[entry].steps.len());
    if build.graph.interface.is_some() {
        let args = (0..params.len())
            .map(|i| Actual::Value(build.load(i)))
            .collect();
        let value = f.result.value().map(|ty| build.reg(ty, None));
        let error = f.result.fails().then(|| build.reg(WORD, None));
        build.push(Op::Foreign(args), value, error);
        build.close(End::Return(value, error));
    } else {
        build.scope(&f.body)?;
    }
    if build.at.is_some() {
        if f.result != ResultType::Void {
            return Err(build.error("missing return"));
        }
        build.leave(0, Exit::Return(None, None))?;
    }
    build.rights.verify(&build.graph)?;
    Ok(build.graph)
}

#[derive(Clone, Copy)]
struct Loop {
    next: Label,
    exit: Option<Label>,
    scope: usize,
}

enum Counted<'a> {
    Body(&'a [Stmt]),
    Check(&'a Expr),
}

struct Build<'a, 'b> {
    graph: Graph,
    seal: Option<usize>,
    records: &'a [Record],
    instances: &'b Instances,
    memory: &'b crate::storage::Memory,
    names: Vec<Slot>,
    rights: rights::Rights,
    argument_groups: BTreeSet<Slot>,
    elements: BTreeMap<Slot, Slot>,
    heads: Vec<Option<Slot>>,
    loops: Vec<Loop>,
    guards: Vec<Guard>,
    staged: Vec<Slot>,
    failure_code: Option<Slot>,
    next_temporary: usize,
    statement_start: usize,
    recover: Option<sums::Handler>,
    at: Option<Label>,
    line: usize,
}

impl Build<'_, '_> {
    fn error(&self, s: impl std::fmt::Display) -> String {
        format!("line {}: {s}", self.line)
    }
    fn need(&self, effect: Effects) -> Result<()> {
        if self.graph.sig.effects < effect {
            return Err(self.error(format!("operation needs {effect:?} effects")));
        }
        Ok(())
    }
    fn block(&mut self) -> Label {
        let id = self.graph.blocks.len();
        self.graph.blocks.push(Block {
            steps: Vec::new(),
            end: End::Open,
            unwind: None,
        });
        id
    }
    fn head(&self) -> Option<Slot> {
        self.names.last().and_then(|&p| self.heads[p])
    }
    fn close(&mut self, end: End) {
        let id = self.at.take().unwrap();
        if matches!(end, End::Return(..) | End::Fail(_)) {
            self.graph.blocks[id].unwind = self.head();
        }
        self.graph.blocks[id].end = end;
    }
    fn reg(&mut self, ty: Type, from: Option<Slot>) -> Value {
        let id = self.graph.regs.len();
        self.graph.regs.push(Register {
            ty,
            from,
            assignment_base: false,
        });
        id
    }
    fn push(&mut self, op: Op, value: Option<Value>, error: Option<Value>) {
        let call = matches!(op, Op::Call(..));
        self.graph.blocks[self.at.unwrap()].steps.push(Step {
            op,
            value,
            error,
            line: self.line,
        });
        if call {
            self.complete_call();
        }
    }
    fn raw(&mut self, op: Op, ty: Type, from: Option<Slot>) -> Value {
        let id = self.reg(ty, from);
        self.push(op, Some(id), None);
        id
    }
    fn num(&mut self, n: u64) -> Value {
        self.raw(Op::Constant(n), WORD, None)
    }
    fn emit(
        &mut self,
        op: Op,
        ty: Option<Type>,
        from: Option<Slot>,
        fails: bool,
    ) -> Result<Option<Value>> {
        let value = ty.map(|t| self.reg(t, from));
        let status = fails.then(|| self.reg(WORD, None));
        self.push(op, value, status);
        if let Some(code) = status {
            self.check_status(code)?;
        }
        Ok(value)
    }
    fn check_status(&mut self, code: Value) -> Result<()> {
        let good = self.block();
        let bad = self.block();
        let zero = self.num(0);
        let test = self.raw(Op::Binary(Binary::Eq, code, zero), Type::Bool, None);
        self.close(End::Branch(test, good, bad));
        self.at = Some(bad);
        self.propagate(code)?;
        self.at = Some(good);
        Ok(())
    }
    fn checked(&mut self, op: Op, ty: Type, from: Option<Slot>) -> Result<Value> {
        self.emit(op, Some(ty), from, true)?
            .ok_or_else(|| self.error("expected operation result"))
    }
    fn bind(&mut self, name: &str, ty: Type, mutable: bool, parent: Option<Slot>) -> Result<Slot> {
        self.memory.validate(ty).map_err(|e| self.error(e))?;
        if !name.is_empty() && (self.lookup_name(name).is_some() || name == "result") {
            return Err(self.error(format!("duplicate or reserved binding '{name}'")));
        }
        let id = self.graph.places.len();
        self.graph.places.push(Place {
            name: name.into(),
            ty,
            mutable,
            parent,
            reborrow: None,
            address: None,
            home: None,
        });
        let mut head = self.head();
        if ty.owned() {
            self.graph.cleanup.insert(id, head);
            head = Some(id);
        }
        self.heads.push(head);
        self.names.push(id);
        self.start_value(id);
        Ok(id)
    }
    fn lookup_name(&self, n: &str) -> Option<Slot> {
        self.names
            .iter()
            .rev()
            .copied()
            .find(|&p| self.graph.places[p].name == n)
    }
    fn slot(&self, n: &str) -> Result<Slot> {
        self.lookup_name(n)
            .ok_or_else(|| self.error(format!("unknown binding '{n}'")))
    }
    fn temporary(&mut self) -> String {
        let id = self.next_temporary;
        self.next_temporary += 1;
        format!("$temporary{id}")
    }
    fn inspect(&self, ty: Type) -> Result<()> {
        if let Type::Record(id, _) = ty {
            let r = &self.records[id];
            if !r.representation.visible(self.seal) {
                return Err(self.error(format!("representation of '{}' is sealed", r.name)));
            }
        }
        Ok(())
    }
    fn mismatch(&self, expected: Type, actual: Type) -> String {
        let describe = |ty| match ty {
            Type::Record(id, _) if crate::parse::callable::is_function(&self.records[id]) => None,
            _ => Some(ty.spelling(self.records)),
        };
        match (describe(expected), describe(actual)) {
            (None, None) => "different function signatures".into(),
            (want, got) => format!(
                "expected {}, found {}",
                want.as_deref().unwrap_or("a function value"),
                got.as_deref().unwrap_or("a function value")
            ),
        }
    }
    fn member(&mut self, p: Slot, name: &str) -> Result<Slot> {
        self.inspect(self.graph.places[p].ty)?;
        self.field_slot(p, name)
    }
    fn field_slot(&mut self, p: Slot, name: &str) -> Result<Slot> {
        let record = &self.graph.places[p];
        let field = self.slot(&format!("{}.{name}", record.name))?;
        let slot = &self.graph.places[field];
        let (Type::Record(id, _), Type::View(_, unique)) = (record.ty, slot.ty) else {
            return Ok(field);
        };
        let shape = &self.records[id];
        if self.argument_groups.contains(&p)
            || !shape
                .fields
                .iter()
                .any(|(key, ty)| key == name && ty.requires_place())
        {
            return Ok(field);
        }
        let edit = record.mutable && unique;
        let temp = format!("{}.$element{}", slot.name, self.statement_start);
        self.observe(field);
        if let Some(root) = self.lookup_name(&temp) {
            return Ok(root);
        }
        self.element_payload(field, &temp, edit)?;
        self.slot(&temp)
    }
    fn operand(&mut self, x: &Expr) -> Result<Slot> {
        if x.path().is_some() {
            return self.place(x);
        }
        match &x.kind {
            Kind::Field(base, name) => {
                let p = self.operand(base)?;
                self.member(p, name)
            }
            Kind::Record(..) | Kind::Variant(..) | Kind::Call(..) => {
                let name = self.temporary();
                self.declaration(&name, false, None, x)?;
                self.slot(&name)
            }
            _ => Err(self.error("expected a record operand")),
        }
    }
    fn trim(&mut self, mark: usize) {
        self.cleanup(mark);
        self.names.truncate(mark);
    }
    fn condition(&mut self, x: &Expr) -> Result<Value> {
        let mark = self.names.len();
        let value = self.truth(x)?;
        self.trim(mark);
        Ok(value)
    }
    fn place(&mut self, x: &Expr) -> Result<Slot> {
        let p = self.resolve_place(x)?;
        self.observe(p);
        Ok(p)
    }
    fn resolve_place(&mut self, x: &Expr) -> Result<Slot> {
        match &x.kind {
            Kind::Name(name) => self.slot(name),
            Kind::Field(base, name) => {
                let p = self.resolve_place(base)?;
                self.member(p, name)
            }
            _ => Err(self.error("expected a named binding or field")),
        }
    }
    fn load(&mut self, p: Slot) -> Value {
        let ty = self.graph.view(p);
        self.raw(Op::Load(p), ty, (!ty.scalar()).then_some(p))
    }
    fn ty(&self, v: Value) -> Type {
        self.graph.regs[v].ty
    }
    fn fit(&mut self, v: Value, to: Type) -> Result<Value> {
        let actual = self.ty(v);
        if actual == to {
            return Ok(v);
        }
        if let (Type::Number(from), Type::Number(to)) = (actual, to) {
            return self.fit_integer(v, from, to);
        }
        if let (Type::View(a, true), Type::View(b, false)) = (actual, to) {
            if a == b {
                return Ok(v);
            }
        }
        Err(self.error(self.mismatch(to, actual)))
    }
    fn truth(&mut self, x: &Expr) -> Result<Value> {
        let v = self.eval(x)?;
        self.fit(v, Type::Bool)
    }
    fn word(&mut self, x: &Expr) -> Result<Value> {
        let v = self.eval(x)?;
        self.fit(v, WORD)
    }
    fn slice(&mut self, x: &Expr) -> Result<(Value, Unit, bool)> {
        let v = self.eval(x)?;
        match self.ty(v) {
            Type::View(u, w) => Ok((v, u, w)),
            _ => Err(self.error("expected a slice")),
        }
    }
    fn eval(&mut self, x: &Expr) -> Result<Value> {
        self.line = x.line;
        if let Some(access) = self.indexed(x)? {
            return self.read_value(&access);
        }
        match &x.kind {
            Kind::Bytes(bytes) => {
                let ty = Type::View(Unit::BYTE, false);
                let root = if let StaticData::Local(slot) = self.graph.data {
                    slot
                } else {
                    let slot = self.bind("", ty, false, None)?;
                    self.graph.data = StaticData::Local(slot);
                    slot
                };
                Ok(self.raw(Op::Bytes(bytes.clone()), ty, Some(root)))
            }
            Kind::Number(n, unit, _) => Ok(self.raw(Op::Constant(*n), Type::Number(*unit), None)),
            Kind::Forall(..) => {
                Err(self.error("use forall in ensures or as a complete requires clause"))
            }
            Kind::Neg(arg) => self.negative(arg),
            Kind::Cast(to, arg) => self.cast(*to, arg),
            Kind::Truth(b) => Ok(self.raw(Op::Constant(u64::from(*b)), Type::Bool, None)),
            Kind::Name(_) | Kind::Field(..) => {
                let p = self.operand(x)?;
                if matches!(self.graph.places[p].ty, Type::Record(..)) {
                    return Err(self.error("expected a field or scalar value"));
                }
                Ok(self.load(p))
            }
            Kind::Record(..) | Kind::Variant(..) => Err(self.error("expected a scalar expression")),
            Kind::Length(view) => {
                let (v, _, _) = self.slice(view)?;
                Ok(self.raw(Op::Len(v), WORD, None))
            }
            Kind::Index(..) => unreachable!(),
            Kind::Range(view, first, last) => {
                let (v, _, _) = self.slice(view)?;
                let lo = if let Some(e) = first {
                    self.word(e)?
                } else {
                    self.num(0)
                };
                let hi = if let Some(e) = last {
                    self.word(e)?
                } else {
                    self.raw(Op::Len(v), WORD, None)
                };
                self.checked(Op::Part(v, lo, hi), self.ty(v), self.graph.regs[v].from)
            }
            Kind::Zeros(op, e) => {
                let v = self.eval(e)?;
                if !self.ty(v).number() {
                    return Err(self.error("zero count needs an integer"));
                }
                Ok(self.raw(Op::Zeros(*op, v), WORD, None))
            }
            Kind::Not(e) => self.complement(e),
            Kind::Binary(op @ (Binary::And | Binary::Or), l, r) => {
                let or = *op == Binary::Or;
                let a = self.truth(l)?;
                let dest = self.bind("", Type::Bool, true, None)?;
                self.push(Op::Bind(dest, a), None, None);
                self.graph
                    .short_circuits
                    .insert(self.at.unwrap(), (*op, dest));
                let right = self.block();
                let join = self.block();
                self.graph
                    .structure
                    .joins
                    .insert(self.at.unwrap(), Some(join));
                self.close(if or {
                    End::Branch(a, join, right)
                } else {
                    End::Branch(a, right, join)
                });
                self.at = Some(right);
                let b = self.condition(r)?;
                self.push(Op::Bind(dest, b), None, None);
                self.close(End::Jump(join));
                self.at = Some(join);
                Ok(self.load(dest))
            }
            Kind::Binary(op, l, r) => self.binary(*op, l, r),
            Kind::Call(n, _, _, false) if n == "take" => {
                let p = self.operand(x)?;
                if matches!(self.graph.places[p].ty, Type::Record(..)) {
                    return Err(self.error("expected a field or scalar value"));
                }
                Ok(self.load(p))
            }
            Kind::Call(n, spec, args, q) => self
                .call(n, spec, args, *q)?
                .ok_or_else(|| self.error("expected a result")),
        }
    }
    fn le_view(&mut self, types: &[Type], args: &[Expr]) -> Result<Value> {
        let ([Type::Number(unit)], [source]) = (types, args) else {
            return Err(self.error("le_view needs one integer type and one byte slice"));
        };
        if !unit.integer() {
            return Err(self.error("le_view needs an integer type"));
        }
        let (v, element, _) = self.slice(source)?;
        if element != Unit::BYTE {
            return Err(self.error("le_view needs a byte slice"));
        }
        self.graph.uses_le_view = true;
        self.checked(
            Op::LeView(v),
            Type::View(*unit, false),
            self.graph.regs[v].from,
        )
    }
    fn buffer(&mut self, e: &Expr) -> Result<(Slot, Unit)> {
        let p = self.buffer_place(e)?;
        let b = &self.graph.places[p];
        match b.ty {
            Type::Buffer(u) if b.mutable => Ok((p, u)),
            Type::Edit(u) => Ok((p, u)),
            _ => Err(self.error(format!("'{}' needs to own a mutable buffer", b.name))),
        }
    }
    fn call(
        &mut self,
        name: &str,
        spec: &Arguments,
        args: &[Expr],
        q: bool,
    ) -> Result<Option<Value>> {
        if q && self.typed_status() && self.fallible_result(name, spec).is_some() {
            return self.lift_status(|this| this.call(name, spec, args, q));
        }
        match self.call_projection(name, args, q)? {
            Projection::Empty => return Ok(None),
            Projection::Value(p, ty) if ty.requires_place() => {
                return self.eval(&self.case_value(p, ty)).map(Some);
            }
            Projection::Value(_, Type::Record(..)) => {
                return Err(self.error("expected a field or scalar value"));
            }
            Projection::Value(p, _) => return Ok(Some(self.load(p))),
            Projection::Direct => {}
        }
        if q && !self.can_propagate() {
            return Err(self.error("propagating an error needs a fallible result"));
        }
        match (name, args, q) {
            ("needs_drop", [], false) if spec.types.len() == 1 => {
                self.memory.validate(spec.types[0])?;
                let owns = self.memory.needs_drop(spec.types[0]);
                Ok(Some(self.raw(
                    Op::Constant(u64::from(owns)),
                    Type::Bool,
                    None,
                )))
            }
            ("needs_drop", _, _) => {
                Err(self.error("use needs_drop[T]() with one type and no arguments"))
            }
            ("le_view", _, true) => self.le_view(&spec.types, args).map(Some),
            ("le_view", _, false) => {
                Err(self.error("use le_view with ? in a fallible function or with match try"))
            }
            ("local_array", _, _) => Err(self.error("local_array needs a direct let mut binding")),
            ("move", [x], false) => {
                let p = self.place(x)?;
                if !self.graph.places[p].ty.scalar() {
                    return Err(self.error("expected a scalar value"));
                }
                Ok(Some(self.load(p)))
            }
            ("resize", [x, size], true) => {
                self.need(Effects::Alloc)?;
                let (p, _) = self.buffer(x)?;
                let n = self.word(size)?;
                self.observe(p);
                self.emit(Op::Resize(p, n), None, None, true)
            }
            ("drop", [x], false) => {
                let p = self.place(x)?;
                if !self.graph.places[p].ty.owned() {
                    return Err(self.error("only an owner can release a buffer"));
                }
                self.push(Op::Drop(p), None, None);
                Ok(None)
            }
            ("read" | "write", [fd, s], true) => {
                self.need(Effects::Io)?;
                let f = self.word(fd)?;
                let v = self.eval(s)?;
                let v = self.fit(v, Type::View(Unit::BYTE, name == "read"))?;
                let op = if name == "read" {
                    Op::Input(f, v)
                } else {
                    Op::Output(f, v)
                };
                self.emit(op, Some(WORD), None, true)
            }
            _ => {
                let id = self
                    .instances
                    .get(name)
                    .ok_or_else(|| self.error(format!("unknown call to '{name}'")))?;
                let sig = self.instances.signature(id);
                if sig.output.is_some() {
                    if matches!(sig.result.value(), Some(Type::Record(..))) {
                        return Err(self.error("expected a field or scalar value"));
                    }
                    let name = self.temporary();
                    self.project_call(id, &name, false, args, q, false)?;
                    let p = self.slot(&name)?;
                    return Ok(Some(self.load(p)));
                }
                let inputs = self.actuals(id, args, q, false)?;
                self.emit(Op::Call(id, inputs), sig.result.value(), None, q)
            }
        }
    }
    fn fallible_result(&self, name: &str, spec: &Arguments) -> Option<ResultType> {
        let result = match (name, spec.types.as_slice()) {
            ("allocate", [t]) => ResultType::Fallible(Type::Buffer(t.element().ok()?)),
            ("le_view", [Type::Number(u)]) => ResultType::Fallible(Type::View(*u, false)),
            ("read" | "write", []) => ResultType::Fallible(WORD),
            ("resize", []) => ResultType::Status,
            _ => self.instances.signature(self.instances.get(name)?).result,
        };
        result.fails().then_some(result)
    }
    fn forward(&mut self, expr: &Expr) -> Result<bool> {
        let Kind::Call(name, spec, args, false) = &expr.kind else {
            return Ok(false);
        };
        let Some(ty) = self.fallible_result(name, spec) else {
            return Ok(false);
        };
        if ty != self.graph.sig.result {
            return Err(self.error("forwarding a call requires matching fallible results"));
        }
        if self.graph.sig.output.is_some() {
            self.publish(&Expr {
                line: expr.line,
                kind: Kind::Call(name.clone(), spec.clone(), args.clone(), true),
            })?;
        } else {
            let (value, status) = if let Some(id) = self.instances.get(name) {
                self.fallible_call(id, args)?
            } else {
                (self.call(name, spec, args, true)?, self.num(0))
            };
            self.leave(0, Exit::Return(value, Some(status)))?;
        }
        Ok(true)
    }
    fn return_values(&mut self, values: &[Expr]) -> Result<()> {
        let result = self.graph.sig.result;
        if let [x] = values {
            if result.fails() && self.forward(x)? {
                return Ok(());
            }
        }
        if self.graph.sig.output.is_some() {
            let x = match (result, values) {
                (ResultType::Value(_), [x]) => x,
                (
                    ResultType::Fallible(_),
                    [x, Expr {
                        kind: Kind::Number(0, Unit::WORD, _),
                        ..
                    }],
                ) => x,
                _ => return Err(self.error("return a complete value on success or use fail")),
            };
            return self.publish(x);
        }
        let pair = match (result, values) {
            (ResultType::Void, []) => (None, None),
            (
                ResultType::Void,
                [Expr {
                    kind: Kind::Call(name, spec, args, false),
                    ..
                }],
            ) => {
                if self.call(name, spec, args, false)?.is_some() {
                    return Err(self.error("cannot return a value from a function with no result"));
                }
                (None, None)
            }
            (ResultType::Value(t), [x]) => {
                let v = self.eval(x)?;
                (Some(self.fit(v, t)?), None)
            }
            (ResultType::Status, [e]) => (None, Some(self.word(e)?)),
            (ResultType::Fallible(t), [x, e]) => {
                let v = self.eval(x)?;
                (Some(self.fit(v, t)?), Some(self.word(e)?))
            }
            _ => return Err(self.error("wrong return shape")),
        };
        self.leave(0, Exit::Return(pair.0, pair.1))
    }
    fn fallible_call(&mut self, id: usize, args: &[Expr]) -> Result<(Option<Value>, Value)> {
        let inputs = self.actuals(id, args, true, false)?;
        let result = self.instances.signature(id).result;
        let value = result.value().map(|ty| self.reg(ty, None));
        let status = self.reg(WORD, None);
        self.push(Op::Call(id, inputs), value, Some(status));
        Ok((value, status))
    }
    fn cleanup(&mut self, n: usize) {
        for i in (n..self.names.len()).rev() {
            let p = self.names[i];
            if self.graph.places[p].ty.owned() {
                self.push(Op::Release(p), None, None);
            }
        }
    }
    fn counted(
        &mut self,
        name: &str,
        start: &Expr,
        end: &Expr,
        work: Counted<'_>,
    ) -> Result<Iteration> {
        let before = self.names.len();
        let lo = self.word(start)?;
        let hi = self.word(end)?;
        self.trim(before);
        let i = self.bind(name, WORD, false, None)?;
        self.push(Op::Bind(i, lo), None, None);
        let head = self.block();
        let entry = self.block();
        let next = self.block();
        let exit = self.block();
        let iteration = Iteration {
            enter: self.at.unwrap(),
            first: entry,
            next,
            cursor: i,
            low: lo,
            high: hi,
        };
        self.close(End::Jump(head));
        self.at = Some(head);
        let cursor = self.load(i);
        let cond = self.raw(Op::Binary(Binary::Lt, cursor, hi), Type::Bool, None);
        self.close(End::Branch(cond, entry, exit));
        self.at = Some(entry);
        self.loops.push(Loop {
            next,
            exit: Some(exit),
            scope: self.names.len(),
        });
        match work {
            Counted::Body(stmts) => {
                self.graph.iterations.push(iteration);
                self.scope(stmts)?;
            }
            Counted::Check(test) => {
                let pred = self.condition(test)?;
                self.push(Op::Guard(pred), None, None);
            }
        }
        self.loops.pop();
        if self.at.is_some() {
            self.close(End::Jump(next));
        }
        self.at = Some(next);
        let one = self.num(1);
        let inc = self.raw(Op::Binary(Binary::Add, cursor, one), WORD, None);
        self.push(Op::Bind(i, inc), None, None);
        self.close(End::Jump(head));
        self.at = Some(exit);
        self.names.truncate(before);
        Ok(iteration)
    }

    fn scope(&mut self, stmts: &[Stmt]) -> Result<()> {
        let start = self.names.len();
        let registered = self.guards.len();
        for s in stmts {
            self.line = s.line;
            if self.at.is_none() {
                return Err(self.error("unreachable statement"));
            }
            let mark = self.names.len();
            self.stmt(&s.kind)?;
            if self.at.is_some() && matches!(s.kind, Action::Put(..) | Action::Do(_)) {
                self.trim(mark);
            }
        }
        if self.at.is_some() {
            self.leave(start, Exit::Next)?;
        }
        self.guards.truncate(registered);
        self.names.truncate(start);
        Ok(())
    }
    fn declaration(
        &mut self,
        name: &str,
        mutable: bool,
        annotation: Option<Type>,
        x: &Expr,
    ) -> Result<()> {
        self.initialize(name, mutable, annotation, x)?;
        self.home(name)
    }
    fn home(&mut self, name: &str) -> Result<()> {
        let root = self.slot(name)?;
        self.link_value(root)?;
        if let Type::Record(id, _) = self.graph.places[root].ty {
            for (i, (path, _, _)) in self.memory.frames[id].fields.iter().enumerate() {
                let field = self.slot(&format!("{name}{path}"))?;
                let place = &mut self.graph.places[field];
                if place.address.is_none() {
                    place.home = Some((root, i));
                }
            }
        }
        Ok(())
    }
    fn binding_name(&self, name: &str) -> Result<()> {
        if self.lookup_name(name).is_some() || matches!(name, "result" | "error") {
            return Err(self.error(format!("duplicate or reserved binding '{name}'")));
        }
        Ok(())
    }
    fn initialize(
        &mut self,
        name: &str,
        mutable: bool,
        annotation: Option<Type>,
        x: &Expr,
    ) -> Result<()> {
        self.binding_name(name)?;
        if let Some(ty) = annotation.filter(|t| t.requires_place()) {
            let storage = self.temporary();
            self.lend_element(&storage, false, ty.field_storage()?, x)?;
            return self.element_payload(self.slot(&storage)?, name, mutable);
        }
        if let Kind::Call(f, _, args, q) = &x.kind {
            match self.call_projection(f, args, *q)? {
                Projection::Empty => return Err(self.error("this call has no success value")),
                Projection::Value(p, ty) if ty.requires_place() && annotation.is_none() => {
                    return self.element_payload(p, name, mutable);
                }
                Projection::Value(p, ty) => {
                    return self.initialize(name, mutable, annotation, &self.case_value(p, ty));
                }
                Projection::Direct => {}
            }
        }
        if let Some(access) = self.indexed(x)? {
            return self.read_element(&access, name, mutable, annotation, false);
        }
        if let Kind::Call(f, _, args, false) = &x.kind {
            if f == "take" {
                let [item] = args.as_slice() else {
                    return Err(self.error("take needs one mutable place"));
                };
                if let Some(access) = self.indexed(item)? {
                    return self.read_element(&access, name, mutable, annotation, true);
                }
                return self.take_place(item, name, mutable, annotation);
            }
        }
        if self.product_binding(name, mutable, annotation, x)? {
            return Ok(());
        }
        if let Kind::Call(f, u, args, q) = &x.kind {
            if let ("allocate", [t], [size], true) =
                (f.as_str(), u.types.as_slice(), args.as_slice(), *q)
            {
                if self.typed_status() {
                    return self.lift_status(|this| this.initialize(name, mutable, annotation, x));
                }
                self.need(Effects::Alloc)?;
                if !self.can_propagate() {
                    return Err(self.error("allocation needs a fallible result"));
                }
                let ty = Type::Buffer(t.element().map_err(|e| self.error(e))?);
                if annotation.is_some_and(|a| a != ty) {
                    return Err(self.error("different buffer type"));
                }
                let n = self.word(size)?;
                let p = self.bind(name, ty, mutable, None)?;
                self.push(Op::New(p), None, None);
                self.emit(Op::Resize(p, n), None, None, true)?;
                return Ok(());
            }
            if let ("move", [], [src], false) =
                (f.as_str(), u.types.as_slice(), args.as_slice(), *q)
            {
                let from = self.place(src)?;
                let ty = self.graph.places[from].ty;
                if ty.scalar() {
                    let value = self.load(from);
                    return self.bind_value(name, mutable, annotation, value);
                }
                if !ty.owned() || annotation.is_some_and(|t| t != ty) {
                    return Err(self.error("move needs an owner of the same type"));
                }
                let to = self.bind(name, ty, mutable, None)?;
                self.push(Op::Move(from, to), None, None);
                return Ok(());
            }
        }
        let id = self.eval(x)?;
        self.bind_value(name, mutable, annotation, id)
    }

    fn bind_value(
        &mut self,
        name: &str,
        mutable: bool,
        annotation: Option<Type>,
        id: Value,
    ) -> Result<()> {
        let ty = annotation.unwrap_or_else(|| match self.ty(id) {
            Type::View(u, _) => Type::View(u, mutable),
            other => other,
        });
        let v = self.fit(id, ty)?;
        let parent = self.graph.regs[v].from;
        let p = self.bind(name, ty, mutable, parent)?;
        self.push(Op::Bind(p, v), None, None);
        Ok(())
    }

    fn local_array(
        &mut self,
        name: &str,
        mutable: bool,
        annotation: Option<Type>,
        types: &[Type],
        args: &[Expr],
        propagate: bool,
    ) -> Result<()> {
        const LIMIT: usize = 2048;
        if !self.loops.is_empty() {
            return Err(self.error("declare local_array outside the loop"));
        }
        if !mutable || propagate {
            return Err(self.error("local_array needs let mut without error propagation"));
        }
        let [Type::Number(unit)] = types else {
            return Err(self.error("local_array needs an integer element type"));
        };
        let [Expr {
            kind: Kind::Number(count, _, _),
            ..
        }] = args
        else {
            return Err(self
                .error("local_array length must be a positive integer literal or named constant"));
        };
        let ty = Type::View(*unit, true);
        if annotation.is_some_and(|t| t != ty) {
            return Err(self.error("local_array provides a mutable slice of its element type"));
        }
        if *count == 0 {
            return Err(self.error("local_array length must be positive"));
        }
        if *count > ((LIMIT - self.graph.local_bytes) / unit.width()) as u64 {
            return Err(self.error(format!("local arrays exceed {LIMIT} bytes per function")));
        }
        let count = *count as usize;
        self.graph.local_bytes += (count * unit.width()).next_multiple_of(8);
        let p = self.bind(name, ty, true, None)?;
        self.push(Op::LocalArray(p, count), None, None);
        Ok(())
    }

    fn stmt(&mut self, action: &Action) -> Result<()> {
        self.statement_start = self.graph.places.len();
        match action {
            Action::Match(kind, subject, arms) => self.matching(*kind, subject, arms)?,
            Action::LetElse(binding) => self.let_else(binding)?,
            Action::Using(name, acquisition, _) => self.acquire(name, acquisition)?,
            Action::Let {
                name,
                mutable,
                annotation,
                init,
                ..
            } => {
                if let Kind::Call(f, spec, args, q) = &init.kind {
                    if f == "local_array" {
                        self.binding_name(name)?;
                        return self.local_array(
                            name,
                            *mutable,
                            *annotation,
                            &spec.types,
                            args,
                            *q,
                        );
                    }
                }
                self.declaration(name, *mutable, *annotation, init)?;
            }
            Action::Put(place, x) => {
                if let Some(access) = self.indexed(place)? {
                    return self.write_element(&access, x);
                }
                let p = self
                    .borrowed_place(place, true)?
                    .ok_or_else(|| self.error("expected an assignable place"))?;
                self.assign(p, x)?;
            }
            Action::Do(x) => {
                let Kind::Call(name, spec, args, q) = &x.kind else {
                    return Err(self.error("expected a call"));
                };
                if self.call(name, spec, args, *q)?.is_some() {
                    return Err(self.error("unused result"));
                }
            }
            Action::Fail(x) => {
                if self.returns_record() {
                    return self.typed_failure(x);
                }
                if !self.graph.sig.result.fails() {
                    return Err(self.error("fail needs a fallible result"));
                }
                let code = self.word(x)?;
                let zero = self.num(0);
                let ok = self.raw(Op::Binary(Binary::Ne, code, zero), Type::Bool, None);
                self.push(Op::Assert(ok), None, None);
                self.failure(code)?;
            }
            Action::Return(xs) => self.return_values(xs)?,
            Action::Block(body) => self.scope(body)?,
            Action::Branch(test, a, b) => {
                let cond = self.condition(test)?;
                let split = self.at.unwrap();
                let yes = self.block();
                let no = self.block();
                self.close(End::Branch(cond, yes, no));
                self.at = Some(yes);
                self.scope(a)?;
                let one = self.at.take();
                self.at = Some(no);
                self.scope(b)?;
                let two = self.at.take();
                let next = match (one, two) {
                    (Some(i), Some(j)) => {
                        let k = self.block();
                        self.graph.blocks[i].end = End::Jump(k);
                        self.graph.blocks[j].end = End::Jump(k);
                        Some(k)
                    }
                    _ => one.or(two),
                };
                let join = match (one, two) {
                    (Some(_), None) => Some(yes),
                    (None, Some(_)) => Some(no),
                    _ => next,
                };
                self.graph.structure.joins.insert(split, join);
                self.at = next;
            }
            Action::While(test, body) => {
                let head = self.block();
                self.close(End::Jump(head));
                self.at = Some(head);
                let exit = if matches!(test.kind, Kind::Truth(true)) {
                    None
                } else {
                    let entry = self.block();
                    let exit = self.block();
                    let cond = self.condition(test)?;
                    self.graph
                        .structure
                        .joins
                        .insert(self.at.unwrap(), Some(entry));
                    self.close(End::Branch(cond, entry, exit));
                    self.at = Some(entry);
                    Some(exit)
                };
                self.loops.push(Loop {
                    next: head,
                    exit,
                    scope: self.names.len(),
                });
                self.scope(body)?;
                if self.at.is_some() {
                    self.close(End::Jump(head));
                }
                self.at = self.loops.pop().unwrap().exit;
                self.graph.structure.loops.insert(head, self.at);
            }
            Action::For(name, start, end, body) => {
                self.counted(name, start, end, Counted::Body(body))?;
            }
            Action::Break | Action::Continue => {
                let block = *self
                    .loops
                    .last()
                    .ok_or_else(|| self.error("outside a loop"))?;
                let target = if matches!(action, Action::Continue) {
                    block.next
                } else if let Some(exit) = block.exit {
                    exit
                } else {
                    let exit = self.block();
                    self.loops.last_mut().unwrap().exit = Some(exit);
                    exit
                };
                self.leave(block.scope, Exit::Jump(target))?;
            }
        }
        Ok(())
    }
}
