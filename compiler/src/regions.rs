mod captures;
mod owners;
pub(crate) use captures::{Capture, Captures};
mod paths;
use crate::ir::*;
use crate::tree::Type;
pub(crate) use owners::Obligations;
use owners::Ownership;
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Live {
    Name(Slot),
    Saved(usize),
    Temp(Value),
}

type Set = BTreeSet<Live>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Access {
    Read,
    Write,
    Relocate,
}

#[derive(Clone, Copy)]
struct Use(Live, Access);

impl Live {
    fn slot(self, g: &Graph) -> Slot {
        match self {
            Self::Name(p) => p,
            Self::Saved(i) => g.captures.slot(i),
            Self::Temp(v) => g.regs[v].from.unwrap(),
        }
    }

    fn origins(self, g: &Graph) -> impl Iterator<Item = Self> + '_ {
        let choices = if g.alternatives.is_empty() {
            None
        } else {
            g.alternatives.get(&g.root(self.slot(g)))
        };
        choices.is_none().then_some(self).into_iter().chain(
            choices
                .into_iter()
                .flatten()
                .map(|edge| edge.via.map_or(Self::Name(edge.parent), Self::Temp)),
        )
    }
}

impl End {
    pub(crate) fn targets(self) -> impl Iterator<Item = Label> {
        match self {
            End::Branch(_, t, f) => [Some(t), Some(f)],
            End::Jump(next) => [Some(next), None],
            _ => [None, None],
        }
        .into_iter()
        .flatten()
    }
}

fn owners(g: &Graph) -> Result<Obligations, String> {
    let mut actions = Obligations::default();
    let mut incoming = vec![None; g.blocks.len()];
    incoming[0] = Some((Ownership::default(), None));
    let mut queued = vec![false; g.blocks.len()];
    let mut queue = VecDeque::from([0]);
    while let Some(k) = queue.pop_front() {
        queued[k] = false;
        actions.local.remove(&k);
        let b = &g.blocks[k];
        let (mut live, mut head) = incoming[k].clone().unwrap();
        for (index, step) in b.steps.iter().enumerate() {
            let valid = |p| -> Result<(), String> {
                for source in g.roots(p) {
                    if g.places[source].ty.owned() && !live.contains(source) {
                        return Err(format!(
                            "line {}: '{}' has been moved or released",
                            step.line, g.places[source].name
                        ));
                    }
                }
                Ok(())
            };
            if let Op::New(p) | Op::Adopt(p) | Op::Move(_, p) | Op::Take(_, p) = step.op {
                if !g.places[p].ty.owned()
                    || g.cleanup.get(&p) != Some(&head)
                    || head.is_some_and(|q| q >= p)
                {
                    return Err(format!(
                        "line {}: owner initialization order disagrees with cleanup",
                        step.line
                    ));
                }
                head = Some(p);
            }
            match &step.op {
                Op::New(p) | Op::Adopt(p) => {
                    if !live.insert(*p) {
                        return Err("owner initialized twice".into());
                    }
                }
                Op::Move(p, q) | Op::Take(p, q) => {
                    valid(*p)?;
                    if matches!(step.op, Op::Move(..)) {
                        live.remove(*p);
                    }
                    if !live.insert(*q) {
                        return Err("owner initialized twice".into());
                    }
                }
                Op::Load(p) | Op::Resize(p, _) => valid(*p)?,
                Op::Install(dst, src) => {
                    valid(*dst)?;
                    valid(*src)?;
                    if !live.remove(*src) {
                        return Err("install requires an owner".into());
                    }
                }
                Op::Drop(p) => {
                    valid(*p)?;
                    live.remove(*p);
                }
                Op::Release(p) => {
                    if head != Some(*p) {
                        return Err(format!("line {}: non-LIFO release", step.line));
                    }
                    head = g.cleanup[p];
                    if live.release(*p) {
                        actions.release(k, index, *p);
                    }
                }
                Op::Publish(fields) => {
                    for x in fields {
                        if let Payload::Owner(p) = x {
                            if !live.remove(*p) {
                                return Err(format!(
                                    "line {}: returned storage was moved or released",
                                    step.line
                                ));
                            }
                        }
                    }
                }
                Op::Call(_, args) => {
                    for v in args {
                        if let Actual::Edit(p) | Actual::Transfer(p) = v {
                            valid(*p)?;
                        }
                    }
                    for v in args {
                        if let Actual::Transfer(p) = v {
                            if !live.remove(*p) {
                                return Err("expected a live transferred owner".into());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if matches!(b.end, End::Open) {
            return Err("unterminated block".into());
        }
        let exit = matches!(b.end, End::Return(..) | End::Fail(_));
        if b.unwind != if exit { head } else { None } {
            return Err(format!("incomplete cleanup at exit in '{}'", g.symbol()));
        }
        if exit {
            let remaining = live.remaining();
            if !remaining.is_empty() {
                actions.exits.insert(k, remaining);
            }
        }
        for to in b.end.targets() {
            let changed = match &mut incoming[to] {
                None => {
                    incoming[to] = Some((live.clone(), head));
                    true
                }
                Some((_, other)) if *other != head => {
                    return Err(format!(
                        "cleanup order differs on incoming paths of '{}'",
                        g.symbol()
                    ))
                }
                Some((prior, _)) => prior.join(&live, &mut actions.conditional),
            };
            if changed && !queued[to] {
                queued[to] = true;
                queue.push_back(to);
            }
        }
    }
    Ok(actions)
}

fn previous(step: &Step, g: &Graph, set: &mut Set) {
    if let Some(v) = step.value {
        set.remove(&Live::Temp(v));
    }
    let temp = |set: &mut Set, v: Value| {
        if g.regs[v].from.is_some() {
            set.insert(Live::Temp(v));
        }
    };
    let address = |set: &mut Set, p: Slot| {
        if g.places[p].address.is_some() {
            set.insert(Live::Name(p));
        }
    };
    match &step.op {
        Op::Project(p) => {
            set.remove(&Live::Name(*p));
            temp(set, g.places[*p].address.unwrap().0);
        }
        Op::Resize(p, _) | Op::Move(p, _) | Op::Take(p, _) | Op::Install(p, _) => address(set, *p),
        Op::Load(p) if g.places[*p].parent.is_some() || g.alternatives.contains_key(p) => {
            set.insert(Live::Name(*p));
        }
        Op::Bind(p, x) => {
            set.remove(&Live::Name(*p));
            address(set, *p);
            temp(set, *x);
        }
        Op::Len(x)
        | Op::Locate(x, _, _)
        | Op::Read(x, _)
        | Op::Write(x, _, _)
        | Op::Part(x, _, _)
        | Op::LeView(x)
        | Op::Input(_, x)
        | Op::Output(_, x) => temp(set, *x),
        Op::Publish(fields) => {
            for x in fields {
                if let Payload::Value(v) = x {
                    temp(set, *v);
                }
            }
        }
        Op::Call(_, args) | Op::Foreign(args) => {
            for arg in args {
                if let Actual::Edit(p) = arg {
                    address(set, *p);
                }
                if let Actual::Out(p) = arg {
                    set.remove(&Live::Name(*p));
                }
                if let Actual::Value(x) = arg {
                    temp(set, *x);
                }
            }
        }
        _ => {}
    }
}

fn successors(g: &Graph, at: Label, live: &[Set]) -> Set {
    let mut out = Set::new();
    for k in g.blocks[at].end.targets() {
        out.extend(live[k].iter().copied());
    }
    out
}

fn liveness(g: &Graph) -> Vec<Set> {
    let mut predecessors = vec![Vec::new(); g.blocks.len()];
    for (i, b) in g.blocks.iter().enumerate() {
        for k in b.end.targets() {
            predecessors[k].push(i);
        }
    }
    let mut entry = vec![Set::new(); g.blocks.len()];
    let mut queue = (0..g.blocks.len()).rev().collect::<VecDeque<_>>();
    let mut queued = vec![true; g.blocks.len()];
    while let Some(k) = queue.pop_front() {
        queued[k] = false;
        let mut live = successors(g, k, &entry);
        g.captures.previous(k, g.blocks[k].steps.len(), &mut live);
        for (index, step) in g.blocks[k].steps.iter().enumerate().rev() {
            previous(step, g, &mut live);
            g.captures.previous(k, index, &mut live);
        }
        if live != entry[k] {
            entry[k] = live;
            for &p in &predecessors[k] {
                if !queued[p] {
                    queue.push_back(p);
                    queued[p] = true;
                }
            }
        }
    }
    entry
}

fn effects(module: &Module, g: &Graph, step: &Step) -> Vec<Use> {
    use Access::*;
    use Live::{Name, Temp};
    let view = |v: Value, write: bool| Use(Temp(v), if write { Write } else { Read });
    match &step.op {
        Op::Resize(p, _) | Op::Move(p, _) | Op::Take(p, _) | Op::Drop(p) | Op::Release(p) => {
            vec![Use(Name(*p), Relocate)]
        }
        Op::Install(dest, src) => vec![Use(Name(*dest), Relocate), Use(Name(*src), Relocate)],
        Op::Load(p) if g.places[*p].address.is_some() => vec![Use(Name(*p), Read)],
        Op::LeView(v) | Op::Read(v, _) | Op::Output(_, v) => vec![Use(Temp(*v), Read)],
        Op::Write(v, _, _) | Op::Input(_, v) => vec![Use(Temp(*v), Write)],
        Op::Bind(p, _)
            if g.places[*p].address.is_some()
                || g.captures.active() && g.places[*p].ty.scalar() =>
        {
            vec![Use(Name(*p), Write)]
        }
        Op::Bind(p, v) if g.places[*p].parent.is_some() => {
            vec![view(*v, matches!(g.places[*p].ty, Type::View(_, true)))]
        }
        Op::Publish(fields) => fields
            .iter()
            .filter_map(|x| match *x {
                Payload::Owner(p) => Some(Use(Name(p), Relocate)),
                Payload::Value(v) => g.regs[v]
                    .from
                    .map(|_| view(v, matches!(g.regs[v].ty, Type::View(_, true)))),
            })
            .collect(),
        Op::Foreign(args) => args
            .iter()
            .zip(&g.sig.inputs)
            .filter_map(|(arg, t)| match (arg, t) {
                (Actual::Value(v), Type::View(_, write)) => Some(view(*v, *write)),
                _ => None,
            })
            .collect(),
        Op::Call(id, args) => args
            .iter()
            .zip(&module.graphs[*id].sig.inputs)
            .filter_map(|(arg, t)| match (arg, t) {
                (Actual::Edit(p) | Actual::Transfer(p), _) => Some(Use(Name(*p), Relocate)),
                (Actual::Value(v), Type::View(_, write)) => Some(view(*v, *write)),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

pub(crate) fn invalidates_view(module: &Module, g: &Graph, step: &Step, view: Slot) -> bool {
    match &step.op {
        Op::Bind(p, _) | Op::Vacant(p) | Op::Project(p) if *p == view => return true,
        Op::Call(_, args)
            if args
                .iter()
                .any(|a| matches!(a, Actual::Out(p) if *p == view)) =>
        {
            return true
        }
        _ => {}
    }
    effects(module, g, step)
        .into_iter()
        .any(|Use(at, mode)| mode != Access::Read && g.may_alias(at.slot(g), view))
}

fn loans(module: &Module, g: &Graph) -> Result<(), String> {
    let live = liveness(g);
    let paths = paths::Paths::new(g);
    for (k, block) in g.blocks.iter().enumerate() {
        let mut after = successors(g, k, &live);
        g.captures.previous(k, block.steps.len(), &mut after);
        for (index, step) in block.steps.iter().enumerate().rev() {
            let uses = effects(module, g, step);
            for (i, &usage) in uses.iter().enumerate() {
                let Use(at, access) = usage;
                let name = &g.places[at.slot(g)].name;
                if uses[..i]
                    .iter()
                    .any(|&other| paths.conflicts(usage, other, None))
                {
                    return Err(format!(
                        "line {}: conflicting arguments through '{name}'",
                        step.line
                    ));
                }
                for &loan in &after {
                    let (q, ty) = match loan {
                        Live::Saved(i) => {
                            if paths.conflicts(usage, Use(loan, Access::Read), None) {
                                let source = &g.places[g.root(g.captures.slot(i))].name;
                                let display = source.split(['.', '$']).next().unwrap_or_default();
                                let origin = if display.is_empty() {
                                    "the borrowed value".to_owned()
                                } else {
                                    format!("'{display}'")
                                };
                                return Err(format!(
                                    "line {}: cannot change {origin} during a live affine loan",
                                    step.line
                                ));
                            }
                            continue;
                        }
                        Live::Name(to) if matches!(step.op,Op::Bind(dst,_) if dst==to) => continue,
                        Live::Name(to) if matches!(&step.op,Op::Call(_,args) if args.iter().any(|a|matches!(a,Actual::Out(dst) if *dst==to))) => {
                            continue
                        }
                        Live::Name(q) => (q, g.places[q].ty),
                        Live::Temp(v) if step.value == Some(v) => continue,
                        Live::Temp(v) => (g.regs[v].from.unwrap(), g.regs[v].ty),
                    };
                    let mode = if matches!(ty, Type::View(_, true) | Type::Cell(_, true))
                        || matches!(loan, Live::Name(_) if g.places[q].mutable && g.places[q].address.is_some())
                    {
                        Access::Write
                    } else {
                        Access::Read
                    };
                    if paths.conflicts(usage, Use(loan, mode), Some(q)) {
                        return Err(format!(
                            "line {}: {access:?} on '{name}' conflicts with live view through '{}'",
                            step.line, g.places[q].name
                        ));
                    }
                }
            }
            previous(step, g, &mut after);
            g.captures.previous(k, index, &mut after);
        }
    }
    Ok(())
}

pub(crate) fn unit(m: &Module, g: &Graph) -> Result<Obligations, String> {
    let obligations = owners(g)?;
    loans(m, g)?;
    Ok(obligations)
}

pub fn check(m: &mut Module) -> Result<(), String> {
    for i in 0..m.graphs.len() {
        m.graphs[i].obligations = unit(m, &m.graphs[i])?;
    }
    Ok(())
}

#[test]
fn writes_to_any_possible_source_invalidate_the_view() {
    let module = crate::build(
        "fn longer(a:&[u8],b:&[u8])->&[u8]{if a.len()<b.len(){return b;}return a;}
         pub fn f(a:&mut[u8],b:&mut[u8],c:&mut[u8],d:&mut[u8])->usize{
             let v=longer(longer(c,b),a);
             let part=v[1..];
             let n=part.len();
             a[0]=1;b[0]=2;c[0]=3;d[0]=4;
             return n;
         }",
    )
    .unwrap();
    let g = &module.graphs[module.find("f").unwrap()];
    let view = g.places.iter().position(|p| p.name == "part").unwrap();
    assert_eq!(
        g.roots(view).collect::<BTreeSet<_>>(),
        BTreeSet::from([0, 1, 2])
    );
    let changed = g
        .blocks
        .iter()
        .flat_map(|b| &b.steps)
        .filter(|s| matches!(s.op, Op::Write(..)))
        .map(|s| invalidates_view(&module, g, s, view))
        .collect::<Vec<_>>();
    assert_eq!(changed, [true, true, true, false]);
}
