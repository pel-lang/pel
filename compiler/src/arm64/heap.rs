use super::columns::{Columns, Split};
use super::machine::*;
use crate::storage::{Destruction, Memory};
use crate::tree::Unit;
use std::collections::{BTreeMap, BTreeSet};

const RELEASE: &str = "pel.release";
const RESIZE: &str = "pel.resize";
const ALLOCATE: &str = "pel.allocate";
const OVERWRITE: &str = "pel.allocate.overwrite";
const TRIM: &str = "pel.trim";
const LAST_ROW_BIT: Arg = Num(1 << 63);
const MAX_LENGTH: Arg = Num(i64::MAX as u64);

pub(super) struct Heap<'a> {
    memory: &'a Memory,
    hooks: bool,
    pub(super) columns: Columns,
    fresh: bool,
    overwrite: bool,
    releases: BTreeSet<Unit>,
    resizes: BTreeSet<Unit>,
}

impl<'a> Heap<'a> {
    pub fn new(memory: &'a Memory, hooks: bool) -> Self {
        Self {
            memory,
            hooks,
            columns: Columns::default(),
            fresh: false,
            overwrite: false,
            releases: BTreeSet::new(),
            resizes: BTreeSet::new(),
        }
    }

    fn symbol(&self, op: &str, unit: Unit) -> String {
        match self.memory.release_name(unit) {
            Some(name) => format!("{op}.{name}"),
            None => op.to_owned(),
        }
    }

    pub fn release(&mut self, unit: Unit) -> String {
        self.releases.insert(unit);
        self.symbol(RELEASE, unit)
    }

    pub fn resize(&mut self, unit: Unit) -> String {
        self.resizes.insert(unit);
        self.symbol(RESIZE, unit)
    }

    pub fn allocate(&mut self, overwrite: bool) -> String {
        if overwrite {
            self.overwrite = true;
            OVERWRITE.to_owned()
        } else {
            self.fresh = true;
            ALLOCATE.to_owned()
        }
    }

    pub fn finish(self, search: bool) -> Vec<Body> {
        let mut bodies = Vec::new();
        let realloc = if self.hooks { "pel_realloc" } else { "realloc" };
        if self.fresh {
            let request = if search && !self.hooks {
                Request::Calloc
            } else {
                Request::Allocate
            };
            bodies.push(resize(realloc, request));
        }
        if self.overwrite {
            bodies.push(resize(realloc, Request::Overwrite));
        }
        if self.releases.is_empty() && self.resizes.is_empty() {
            return bodies;
        }
        bodies.push(release(if self.hooks { "pel_free" } else { "free" }));
        if !self.resizes.is_empty() {
            bodies.push(resize(realloc, Request::Resize));
        }
        let units = self.releases.union(&self.resizes).copied();
        let rows = self.memory.releases(units);
        if !rows.is_empty() {
            let mut walk = Walk::new(rows.iter().map(|&(unit, _)| unit));
            for (unit, mut row) in rows {
                let split = self.columns.get(unit);
                let stride = if let Some(shape) = split {
                    for (offset, _) in &mut row.to_mut().fields {
                        *offset = shape.field(*offset).1;
                    }
                    shape.owners
                } else {
                    self.memory.stride(unit)
                };
                let release = self.releases.contains(&unit);
                let resize = self.resizes.contains(&unit);
                if release || resize {
                    let tag = walk.root(unit, stride);
                    if release {
                        bodies.push(managed_release(&self.symbol(RELEASE, unit), tag));
                    }
                    if resize {
                        bodies.push(managed_resize(&self.symbol(RESIZE, unit), tag, split));
                    }
                }
                walk.row(unit, stride, &row);
            }
            bodies.push(walk.finish());
        }
        bodies
    }
}

fn release(free: &str) -> Body {
    let mut b = Body::new(RELEASE, false);
    let slot = b.argument();
    let data = b.load(slot, 0, 8);
    let dealloc = b.block();
    let done = b.block();
    b.end(Exit::If(Test(Cc::Ne, data, Num(0)), dealloc, done));
    b.at = dealloc;
    b.call(free, vec![data], &[]);
    b.store(slot, 0, 8, Num(0));
    b.store(slot, 8, 8, Num(0));
    b.end(Exit::Jump(done));
    b.at = done;
    b.end(Exit::Return(vec![]));
    b
}

enum Request {
    Resize,
    Allocate,
    Calloc,
    Overwrite,
}

fn resize(realloc: &str, request: Request) -> Body {
    let name = match request {
        Request::Resize => RESIZE,
        Request::Allocate | Request::Calloc => ALLOCATE,
        Request::Overwrite => OVERWRITE,
    };
    let fresh = !matches!(request, Request::Resize);
    let mut b = Body::new(name, false);
    let slot = b.argument();
    let n = b.argument();
    let stride = b.argument();
    let inspect = b.block();
    let overflow = b.block();
    let shape = b.block();
    let allocate = b.block();
    let empty = b.block();
    let failed = b.block();
    let success = b.block();
    let init = matches!(request, Request::Resize | Request::Allocate).then(|| b.block());
    let publish = b.block();
    let done = b.block();

    let limit = b.math(Alu::Div, MAX_LENGTH, stride);
    b.end(Exit::If(Test(Cc::Ls, n, limit), inspect, overflow));
    b.at = overflow;
    b.end(Exit::Return(vec![Num(75)]));
    b.at = inspect;
    let old = if fresh { Num(0) } else { b.load(slot, 8, 8) };
    b.end(Exit::If(
        Test(Cc::Ne, n, old),
        if fresh { allocate } else { shape },
        done,
    ));
    b.at = shape;
    b.end(Exit::If(Test(Cc::Ne, n, Num(0)), allocate, empty));
    b.at = empty;
    b.call(RELEASE, vec![slot], &[]);
    b.end(Exit::Jump(done));
    b.at = allocate;
    let bytes = b.math(Alu::Mul, n, stride);
    let base = if matches!(request, Request::Calloc) {
        b.invoke("calloc", vec![n, stride])
    } else {
        let data = if fresh { Num(0) } else { b.load(slot, 0, 8) };
        b.invoke(realloc, vec![data, bytes])
    };
    b.end(Exit::If(Test(Cc::Ne, base, Num(0)), success, failed));
    b.at = failed;
    b.end(Exit::Return(vec![Num(12)]));
    b.at = success;
    if let Some(init) = init {
        b.end(if fresh {
            Exit::Jump(init)
        } else {
            Exit::If(Test(Cc::Hi, n, old), init, publish)
        });
        b.at = init;
        let prior = b.math(Alu::Mul, old, stride);
        let start = b.math(Alu::Add, base, prior);
        let extra = b.math(Alu::Sub, bytes, prior);
        b.call("memset", vec![start, Num(0), extra], &[]);
    }
    b.end(Exit::Jump(publish));
    b.at = publish;
    b.store(slot, 0, 8, base);
    b.store(slot, 8, 8, n);
    b.end(Exit::Jump(done));
    b.at = done;
    b.end(Exit::Return(vec![Num(0)]));
    b
}

fn managed_release(name: &str, tag: Arg) -> Body {
    let mut b = Body::new(name, false);
    let slot = b.argument();
    b.call(TRIM, vec![slot, Num(0), tag], &[]);
    b.end(Exit::Return(vec![]));
    b
}

fn managed_resize(name: &str, tag: Arg, split: Option<&Split>) -> Body {
    let mut b = Body::new(name, false);
    let slot = b.argument();
    let n = b.argument();
    let stride = b.argument();
    let old = b.load(slot, 8, 8);
    let trim = b.block();
    let grow = b.block();
    b.end(Exit::If(Test(Cc::Lo, n, old), trim, grow));
    b.at = trim;
    b.call(TRIM, vec![slot, n, tag], &[]);
    if let Some(shape) = split {
        let compact = b.block();
        let done = b.block();
        b.end(Exit::If(Test(Cc::Ne, n, Num(0)), compact, done));
        b.at = compact;
        let base = b.load(slot, 0, 8);
        let from = b.index(base, old, shape.owners);
        let to = b.index(base, n, shape.owners);
        let bytes = b.math(Alu::Mul, n, Num(shape.scalars as u64));
        b.call("memmove", vec![to, from, bytes], &[]);
        b.end(Exit::Jump(done));
        b.at = done;
    }
    b.end(Exit::Return(vec![Num(0)]));
    b.at = grow;
    let status = b.invoke(RESIZE, vec![slot, n, stride]);
    if let Some(shape) = split {
        let check = b.block();
        let nonempty = b.block();
        let update = b.block();
        let done = b.block();
        b.end(Exit::If(Test(Cc::Eq, status, Num(0)), check, done));
        b.at = check;
        b.end(Exit::If(Test(Cc::Ne, old, Num(0)), nonempty, done));
        b.at = nonempty;
        b.end(Exit::If(Test(Cc::Hi, n, old), update, done));
        b.at = update;
        let base = b.load(slot, 0, 8);
        let from = b.index(base, old, shape.owners);
        let to = b.index(base, n, shape.owners);
        let bytes = b.math(Alu::Mul, old, Num(shape.scalars as u64));
        b.call("memmove", vec![to, from, bytes], &[]);
        let gap = b.math(Alu::Sub, to, from);
        b.call("memset", vec![from, Num(0), gap], &[]);
        b.end(Exit::Jump(done));
        b.at = done;
    }
    b.end(Exit::Return(vec![status]));
    b
}

struct Walk {
    body: Body,
    entries: BTreeMap<Unit, Label>,
    roots: Vec<Label>,
    resumes: Vec<Label>,
    slot: Arg,
    keep: Arg,
    tag: Arg,
    cell: Reg,
    count: Reg,
    link: Reg,
    last: Reg,
    pop: Label,
}

impl Walk {
    fn new(units: impl Iterator<Item = Unit>) -> Self {
        let mut body = Body::new(TRIM, false);
        Self {
            entries: units.map(|unit| (unit, body.block())).collect(),
            roots: vec![],
            resumes: vec![],
            slot: body.argument(),
            keep: body.argument(),
            tag: body.argument(),
            cell: body.reg(),
            count: body.reg(),
            link: body.reg(),
            last: body.reg(),
            pop: body.block(),
            body,
        }
    }

    fn root(&mut self, unit: Unit, stride: usize) -> Arg {
        let b = &mut self.body;
        b.at = b.block();
        let tag = self.roots.len();
        self.roots.push(b.at);
        let base = b.load(self.slot, 0, 8);
        let first = b.index(base, self.keep, stride);
        b.set(self.cell, Expr::Copy(first));
        b.end(Exit::Jump(self.entries[&unit]));
        Num(tag as u64)
    }

    fn row(&mut self, unit: Unit, stride: usize, row: &Destruction) {
        let b = &mut self.body;
        b.at = self.entries[&unit];
        let first = b.value(Expr::Copy(Var(self.cell)));
        let marker = row
            .fields
            .iter()
            .find_map(|&(offset, child)| self.entries.contains_key(&child).then_some(offset + 8));
        if let Some(mark) = marker {
            let size = b.load(first, mark, 8);
            let marked = b.math(Alu::Or, size, LAST_ROW_BIT);
            b.store(first, mark, 8, marked);
        }
        let index = b.math(Alu::Sub, Var(self.count), Num(1));
        let top = b.index(Var(self.cell), index, stride);
        b.set(self.cell, Expr::Copy(top));
        let visit = b.block();
        b.end(Exit::Jump(visit));
        b.at = visit;
        let at_end = if let Some(mark) = marker {
            let size = b.load(Var(self.cell), mark, 8);
            b.set(self.last, Expr::Math(Alu::And, size, LAST_ROW_BIT));
            let length = b.math(Alu::And, size, MAX_LENGTH);
            b.store(Var(self.cell), mark, 8, length);
            Test(Cc::Ne, Var(self.last), Num(0))
        } else {
            Test(Cc::Eq, Var(self.cell), first)
        };

        for &(offset, inner) in &row.fields {
            self.field(offset, inner);
        }
        let b = &mut self.body;
        let prev = b.block();
        b.end(Exit::If(at_end, self.pop, prev));
        b.at = prev;
        b.set(
            self.cell,
            Expr::Math(Alu::Sub, Var(self.cell), Num(stride as u64)),
        );
        b.end(Exit::Jump(visit));
    }

    fn field(&mut self, offset: usize, inner: Unit) {
        let b = &mut self.body;
        let slot = b.offset(Var(self.cell), offset);
        let Some(&child) = self.entries.get(&inner) else {
            b.call(RELEASE, vec![slot], &[]);
            return;
        };
        let down = b.block();
        let resume = b.block();
        let next = b.block();
        let n = b.load(slot, 8, 8);
        b.end(Exit::If(Test(Cc::Ne, n, Num(0)), down, next));
        b.at = down;
        let base = b.load(slot, 0, 8);
        let tag = b.math(Alu::Or, Var(self.last), Num(self.resumes.len() as u64));
        self.resumes.push(resume);
        b.store(slot, 0, 8, Var(self.link));
        b.store(slot, 8, 8, tag);
        b.set(self.link, Expr::Copy(slot));
        b.set(self.cell, Expr::Copy(base));
        b.set(self.count, Expr::Copy(n));
        b.end(Exit::Jump(child));
        b.at = resume;
        b.set(
            self.cell,
            Expr::Math(Alu::Sub, Var(self.cell), Num(offset as u64)),
        );
        b.end(Exit::Jump(next));
        b.at = next;
    }

    fn finish(mut self) -> Body {
        let b = &mut self.body;
        b.at = 0;
        let start = b.block();
        let finish = b.block();
        let full = b.block();
        let partial = b.block();
        let prior = b.load(self.slot, 8, 8);
        b.end(Exit::If(Test(Cc::Hi, prior, self.keep), start, finish));
        b.at = start;
        b.set(self.link, Expr::Copy(Num(0)));
        b.set(self.count, Expr::Math(Alu::Sub, prior, self.keep));
        dispatch(b, self.tag, 0, &self.roots);
        b.at = self.pop;
        if self.resumes.is_empty() {
            b.end(Exit::Jump(finish));
        } else {
            let up = b.block();
            b.end(Exit::If(Test(Cc::Ne, Var(self.link), Num(0)), up, finish));
            b.at = up;
            let previous = b.load(Var(self.link), 0, 8);
            let saved = b.load(Var(self.link), 8, 8);
            b.store(Var(self.link), 0, 8, Var(self.cell));
            b.call(RELEASE, vec![Var(self.link)], &[]);
            b.set(self.cell, Expr::Copy(Var(self.link)));
            b.set(self.link, Expr::Copy(previous));
            b.set(self.last, Expr::Math(Alu::And, saved, LAST_ROW_BIT));
            let tag = b.math(Alu::And, saved, MAX_LENGTH);
            dispatch(b, tag, 0, &self.resumes);
        }
        b.at = finish;
        b.end(Exit::If(Test(Cc::Eq, self.keep, Num(0)), full, partial));
        b.at = full;
        b.call(RELEASE, vec![self.slot], &[]);
        b.end(Exit::Return(vec![]));
        b.at = partial;
        b.store(self.slot, 8, 8, self.keep);
        b.end(Exit::Return(vec![]));
        self.body
    }
}

fn dispatch(b: &mut Body, tag: Arg, start: usize, targets: &[Label]) {
    match targets {
        [] => unreachable!(),
        &[only] => return b.end(Exit::Jump(only)),
        &[left, right] => {
            return b.end(Exit::If(Test(Cc::Eq, tag, Num(start as u64)), left, right))
        }
        _ => {}
    }
    let split = targets.len() / 2;
    let mid = start + split;
    let left = b.block();
    let right = b.block();
    b.end(Exit::If(Test(Cc::Lo, tag, Num(mid as u64)), left, right));
    b.at = left;
    dispatch(b, tag, start, &targets[..split]);
    b.at = right;
    dispatch(b, tag, mid, &targets[split..]);
}

#[test]
fn plain_buffers_share_helpers_without_a_walker() {
    let memory = Memory::new(&[]).unwrap();
    assert!(Heap::new(&memory, false).finish(true).is_empty());
    let mut heap = Heap::new(&memory, false);
    assert_eq!(heap.resize(Unit::WORD), heap.resize(Unit::BYTE));
    assert_eq!(heap.release(Unit::WORD), heap.release(Unit::BYTE));
    let bodies = heap.finish(true);
    assert_eq!(bodies.len(), 2);
    let names = bodies
        .iter()
        .map(|b| b.name.as_str())
        .collect::<BTreeSet<_>>();
    assert_eq!(names, BTreeSet::from([RESIZE, RELEASE]));
}

#[test]
fn recursive_release_calls_are_acyclic_and_need_only_free() {
    let module = crate::build(
        "struct Node { data: Buffer[u8], edges: Buffer[Buffer[Node]] }
         pub fn root() -> error with alloc { let v = allocate[Node](1)?; return 0; }",
    )
    .unwrap();
    let node = module.memory.layout("Node").unwrap().ty.element().unwrap();
    let mut heap = Heap::new(&module.memory, true);
    let release = heap.release(node);
    assert_eq!(heap.release(node), release);
    let mut pending = heap.finish(true);
    let mut ready = BTreeSet::from([String::from("pel_free")]);
    let mut obj = crate::object::Object::default();
    while !pending.is_empty() {
        let leaf = pending
            .iter()
            .position(|b| {
                b.blocks
                    .iter()
                    .flat_map(|block| &block.ops)
                    .all(|op| match op {
                        Inst::Call(name, ..) => ready.contains(name),
                        _ => true,
                    })
            })
            .expect("recursive or unexpected call during cleanup");
        let body = pending.swap_remove(leaf);
        assert!(!body.public && ready.insert(body.name.clone()));
        super::encode::function(&mut obj, body).unwrap();
    }
    assert!(ready.contains(&release));
    obj.encode(true).unwrap();
}
