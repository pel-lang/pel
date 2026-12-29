use super::{bound, build::Body, plain, Execution, Flow, Slot};
use crate::arm::word;
use crate::flow::{Node, Term};
use crate::model::{Declaration, Region, Size, DIRECT};
use crate::module::rename;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

#[derive(Default)]
pub(super) struct Checks {
    pub reads: BTreeMap<usize, Vec<String>>,
    pub edges: BTreeMap<(usize, usize), Vec<String>>,
}

fn prior(flow: &Flow, mut memory: Term, slot: usize) -> (Option<usize>, Option<(Term, Size)>) {
    let mut write = None;
    while let Node::Store(prev, base, start, _, size) = flow.node(memory) {
        if base.0 == slot && write.is_none() {
            write = Some((start, size));
        }
        memory = prev;
    }
    let heap = match flow.node(memory) {
        Node::Param(p) => Some(p),
        _ => None,
    };
    (heap, write)
}

fn cursor(flow: &Flow, offset: Term) -> bool {
    match flow.node(offset) {
        Node::Param(_) => true,
        Node::Mul(x, n) => matches!(flow.node(x), Node::Param(_)) && flow.number(n).is_some(),
        _ => false,
    }
}

fn prefixes(flow: &Flow, slot: usize) -> BTreeMap<usize, Term> {
    let mut prefix = BTreeMap::new();
    for &k in &flow.order {
        let Some(p) = flow.blocks[k].fresh else {
            continue;
        };
        for (_, args) in flow.edges(k) {
            let Some(&memory) = args.get(&p) else {
                continue;
            };
            let (base, write) = prior(flow, memory, slot);
            if let Some((at, _)) = write.filter(|(at, _)| base == Some(p) && cursor(flow, *at)) {
                prefix.insert(p, at);
            } else if let Some(old) = base.and_then(|q| prefix.get(&q)).copied() {
                prefix.entry(p).or_insert(old);
            }
        }
    }
    prefix
}

fn covered(flow: &Flow, mut memory: Term, region: Region, offset: Term, width: Size) -> bool {
    while let Node::Store(prev, base, start, _, size) = flow.node(memory) {
        if base == region {
            if start == offset && width.bytes() <= size.bytes() {
                return true;
            }
            if let (Some(a), Some(b)) = (flow.number(start), flow.number(offset)) {
                if a <= b && b - a <= size.bytes() && width.bytes() <= size.bytes() - (b - a) {
                    return true;
                }
            }
        }
        memory = prev;
    }
    false
}

pub(super) fn checks(body: &Body, scopes: &BTreeMap<usize, Vec<usize>>) -> Result<Checks, String> {
    let flow = &body.graph;
    let locals = flow.arrays().map(|(slot, _)| slot).collect::<BTreeSet<_>>();
    let mut out = Checks::default();
    if locals.is_empty() {
        return Ok(out);
    }
    if locals.iter().any(|&slot| slot + 1 >= DIRECT) {
        return Err("local arrays need direct register slots in an execution proof".into());
    }
    for &node in &flow.nodes {
        match node {
            Node::Arg(slot) if locals.contains(&slot) => {
                return Err("an execution rule cannot expose a local address".into())
            }
            Node::Scan(_, region, ..) if locals.contains(&region.0) => {
                return Err("an execution rule cannot scan a local array".into())
            }
            _ => {}
        }
    }
    for slot in locals {
        let mut reads = Vec::new();
        for (&k, loads) in &body.local_reads {
            for &value in loads {
                let Node::Load(mem, region, offset, width) = flow.node(value) else {
                    return Err("missing local read".into());
                };
                if region.0 == slot {
                    let mut used = BTreeSet::new();
                    flow.mentions(value, &mut used);
                    bound(&scopes[&k], used)?;
                    if !covered(flow, mem, region, offset, width) {
                        reads.push((k, mem, offset, width.bytes()));
                    }
                }
            }
        }
        if reads.is_empty() {
            continue;
        }
        let prefix = prefixes(flow, slot);
        let limit = |k, term| -> Result<String, String> {
            let mut used = BTreeSet::new();
            flow.mentions(term, &mut used);
            bound(&scopes[&k], used)?;
            Ok(flow.show(term, &plain))
        };
        for &to in &flow.order {
            for (from, args) in flow.edges(to) {
                for &p in &scopes[&to] {
                    let Some(&end) = prefix.get(&p) else { continue };
                    limit(to, end)?;
                    let given = |s| match s {
                        Slot::Param(j) if args.contains_key(&j) => flow.show(args[&j], &plain),
                        _ => plain(s),
                    };
                    let next = flow.show(end, &given);
                    let (base, write) = args
                        .get(&p)
                        .map_or((Some(p), None), |&x| prior(flow, x, slot));
                    let before = base
                        .and_then(|q| prefix.get(&q))
                        .map(|&x| limit(from, x))
                        .transpose()?
                        .unwrap_or_else(|| "0".into());
                    if next == before {
                        continue;
                    }
                    let edge = out.edges.entry((from, to)).or_default();
                    if let Some((at, width)) = write {
                        let start = limit(from, at)?;
                        if start != before {
                            edge.push(format!("{start} <= {before}"));
                        }
                        edge.push(format!("{next} <= {start} + {}", width.bytes()));
                    } else {
                        edge.push(format!("{next} <= {before}"));
                    }
                }
            }
        }
        for (k, memory, offset, n) in reads {
            let (base, _) = prior(flow, memory, slot);
            let Some(&end) = base.and_then(|p| prefix.get(&p)) else {
                return Err(
                    "an execution rule needs a covering write before each local read".into(),
                );
            };
            out.reads.entry(k).or_default().push(format!(
                "{} + {n} <= {}",
                limit(k, offset)?,
                limit(k, end)?
            ));
        }
    }
    Ok(out)
}

impl Execution {
    pub(in crate::flow) fn project(
        &mut self,
        outer: &Declaration,
        flow: &Flow,
    ) -> Result<String, String> {
        let arrays = flow
            .arrays()
            .map(|(slot, count)| (slot, count * flow.unit(Region(slot)).stride))
            .collect::<Vec<_>>();
        if arrays.is_empty() {
            return Ok(self.finish.clone());
        }
        let room = outer
            .signature
            .stack
            .ok_or("an execution with a local array needs a stack bound")?;
        let mut conditions = Vec::new();
        let mut ranges = Vec::new();
        let mut layout = "r".to_string();
        for (i, &(slot, n)) in arrays.iter().enumerate() {
            let at = format!("(q {slot})");
            layout = format!("(UPDATE {layout} {slot} {at})");
            ranges.push(format!("byte_in {at} {n} x"));
            conditions.push(format!("r 31 <= {at} + {room}"));
            conditions.push(format!("{at} + {n} <= r 31"));
            conditions.push(format!("ordinary {at} {n} e"));
            for b in outer.signature.placed() {
                let base = word(b.region.0);
                let bytes = outer.signature.room(b.region);
                conditions.push(format!("separate ({base}) ({bytes}) {at} {n}"));
            }
            for &(earlier, bytes) in &arrays[..i] {
                conditions.push(format!("separate (q {earlier}) {bytes} {at} {n}"));
            }
        }
        conditions.push(format!("q = {layout}"));
        conditions.push(format!("(!x. A x <=> ({}))", ranges.join(" \\/ ")));
        conditions.push("(!x. ~A x ==> e x = h x)".into());
        conditions.push("(!x. ~A x ==> after x = m x)".into());
        let inner = HashMap::from([
            ("r", "q".to_string()),
            ("h", "e".to_string()),
            ("after", "m".to_string()),
        ]);
        conditions.push(rename(&inner, &self.finish));
        let terms = conditions.join(" /\\\n    ");
        let answers = (0..flow.answers)
            .map(|k| plain(Slot::Answer(k)))
            .collect::<Vec<_>>();
        let formals = answers
            .iter()
            .map(|name| format!("({name}:num) "))
            .collect::<String>();
        writeln!(
            self.rules,
            r#"define local_exit (r:num -> num) (h:num -> num) {formals}(after:num -> num) =
  ?(q:num -> num) (e:num -> num) (m:num -> num) (A:num -> bool).
    {terms};"#
        )
        .unwrap();
        Ok(format!("local_exit r h {} after", answers.join(" ")))
    }
}
