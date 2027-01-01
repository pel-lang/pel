mod calls;
mod dispatch;
pub(super) mod literals;
mod stack;
use super::{build, plain, spec::Render, BTreeMap, Block, End, Flow, Slot};
use crate::model::Declaration;
pub(super) use calls::{EventPaths, Source};
use sharing::Terms;
use std::collections::BTreeSet;

mod sharing;
mod traversal;
mod tree;
pub use traversal::{local_client, traversal};
pub(crate) use tree::prove_tree;

#[derive(Default)]
pub(super) struct Execution {
    pub(super) events: bool,
    pub(super) prefixes: bool,
    pub(super) private_history: bool,
    pub(super) entry: String,
    pub(super) rules: String,
    pub(super) finish: String,
    pub(super) local: String,
    pub(super) at: BTreeMap<usize, String>,
    pub(super) anchors: BTreeMap<usize, String>,
    pub(super) pause: BTreeMap<usize, (usize, String)>,
    pub(super) edges: BTreeMap<(usize, usize), String>,
    pub(super) step: BTreeMap<(usize, usize), String>,
    intro: Introductions,
}

#[derive(Default)]
struct Introductions {
    ids: BTreeMap<(usize, usize), usize>,
    definitions: String,
}

pub(super) fn bindings(flow: &Flow) -> BTreeMap<usize, Vec<usize>> {
    flow.order
        .iter()
        .map(|&k| {
            let mut ids = BTreeSet::new();
            let mut at = Some(k);
            while let Some(j) = at {
                ids.extend(flow.blocks[j].owned());
                at = flow.blocks[j].above;
            }
            (k, ids.into_iter().collect())
        })
        .collect()
}

fn source_bindings(flow: &Flow, events: bool) -> BTreeMap<usize, Vec<usize>> {
    let mut scopes = bindings(flow);
    if events {
        let hidden = flow
            .blocks
            .iter()
            .filter_map(|b| b.tank())
            .collect::<BTreeSet<_>>();
        for ids in scopes.values_mut() {
            ids.retain(|p| !hidden.contains(p));
        }
    }
    scopes
}

fn bound(bindings: &[usize], used: BTreeSet<usize>) -> Result<(), String> {
    if used.iter().any(|p| bindings.binary_search(p).is_err()) {
        return Err("an execution step depends on an out-of-scope value".into());
    }
    Ok(())
}

fn compatible(a: &Block, b: &Block) -> bool {
    a.params.len() == b.params.len()
        && a.fresh.is_some() == b.fresh.is_some()
        && a.tanks.iter().map(|t| t.0).eq(b.tanks.iter().map(|t| t.0))
}

fn parameters(source: &Flow, emitted: &Flow) -> Option<BTreeMap<usize, usize>> {
    let mut map = BTreeMap::new();
    let mut targets = BTreeSet::new();
    let (before, after) = (source.heaps(), emitted.heaps());
    for &k in &source.order {
        let a = &source.blocks[k];
        let b = emitted.blocks.get(k)?;
        if !compatible(a, b) {
            return None;
        }
        for (p, q) in a.owned().zip(b.owned()) {
            if before.contains(&p) != after.contains(&q)
                || map.insert(p, q).is_some()
                || !targets.insert(q)
            {
                return None;
            }
        }
    }
    if source.blocks.len() == emitted.blocks.len() {
        let mut scopes = bindings(source);
        for ids in scopes.values_mut() {
            for p in ids.iter_mut() {
                *p = *map.get(p)?;
            }
            ids.sort_unstable();
        }
        if scopes != bindings(emitted) {
            return None;
        }
    }
    map.retain(|p, q| *p != *q);
    Some(map)
}

impl Execution {
    fn for_code(
        body: &build::Body,
        emitted: &Flow,
        fused: &BTreeSet<usize>,
        family: &calls::Family<'_>,
    ) -> Result<Self, String> {
        let source = &body.graph;
        let n = source.blocks.len();
        let last = emitted.blocks.len();
        let calls = |flow: &Flow| {
            flow.order
                .iter()
                .filter(|&&k| matches!(flow.blocks[k].end, End::Call(..)))
                .count()
        };
        let retained = calls(emitted);
        if calls(source) > retained {
            if !family.earlier.is_empty() {
                return calls::expand(body, emitted, fused, family);
            }
            if retained == 0 {
                return Err("an event proof needs the helper calls in the ordinary code".into());
            }
        }
        if !emitted.dispatch_exits.is_empty() && !family.events {
            if let Some(paths) = dispatch::align(body, emitted, fused, family)? {
                return Ok(paths);
            }
        }
        let direct = Self::direct(body, emitted, fused, family);
        if direct.is_err()
            && n < last
            && emitted.glides.is_empty()
            && emitted.vector_loops.is_empty()
        {
            return calls::expand(body, emitted, fused, family).or(direct);
        }
        direct
    }

    fn direct(
        body: &build::Body,
        emitted: &Flow,
        fused: &BTreeSet<usize>,
        family: &calls::Family<'_>,
    ) -> Result<Self, String> {
        let source = &body.graph;
        let n = source.blocks.len();
        let last = emitted.blocks.len();
        let miss = "the optimized graph needs a separate proof against the selected execution";
        if n > last {
            return Err(miss.into());
        }
        let names = parameters(source, emitted).ok_or(miss)?;
        if family.events && !names.is_empty() {
            return Err(miss.into());
        }
        let mut paths = Self::using(body, fused, Some(emitted), family, &names)?;
        if n == last {
            if source
                .order
                .iter()
                .any(|&k| source.blocks[k].targets() != emitted.blocks[k].targets())
            {
                return Err(miss.into());
            }
            return Ok(paths);
        }
        let mut owners = BTreeMap::new();
        let mut gates = BTreeSet::new();
        for (&top, group) in &emitted.vector_loops {
            let k = group.outer;
            let h = group.header;
            let entrance = paths.edges.get(&(k, h)).ok_or(miss)?.clone();
            let step = paths.step.get(&(k, h)).ok_or(miss)?.clone();
            if source.blocks[k].targets() != [h] || !gates.insert(k) {
                return Err(miss.into());
            }
            if !family.events && emitted.blocks[k].targets() == [top] {
                paths.step.insert((k, top), step);
                continue;
            }
            for gate in emitted.blocks[k].targets() {
                if gate < n || owners.insert(gate, top).is_some() {
                    return Err(miss.into());
                }
                let links = emitted.blocks[gate].targets();
                if links != [top] && links != [h] {
                    return Err(miss.into());
                }
                paths.at.insert(gate, entrance.clone());
                paths.step.insert((k, gate), step.clone());
                paths.step.insert((gate, links[0]), "assumption".into());
            }
        }
        let scans = emitted.glides.iter().map(|(&k, g)| (k, g.header));
        let groups = emitted.vector_loops.iter().map(|(&k, g)| (k, g.header));
        for (top, header) in scans.chain(groups) {
            if header >= n || top < n {
                return Err(miss.into());
            }
            let mut pending = vec![top];
            let from = &emitted.blocks[header].params;
            let to = &emitted.blocks[top].params;
            if from.len() > to.len() {
                return Err(miss.into());
            }
            let names = from
                .iter()
                .copied()
                .zip(to.iter().copied())
                .chain(emitted.blocks[header].fresh.zip(emitted.blocks[top].fresh))
                .map(|(p, q)| (plain(Slot::Param(p)), plain(Slot::Param(q))))
                .collect::<Vec<_>>();
            let mapping = names.iter().map(|(x, y)| (x.as_str(), y.clone())).collect();
            let head = crate::module::rename(&mapping, paths.at.get(&header).ok_or(miss)?);
            while let Some(k) = pending.pop() {
                if let Some(previous) = owners.insert(k, top) {
                    if previous != top {
                        return Err(miss.into());
                    }
                    continue;
                }
                paths.at.insert(k, head.clone());
                for j in emitted.blocks[k].targets() {
                    if j >= n {
                        pending.push(j);
                    } else if j != header {
                        return Err(miss.into());
                    }
                    paths.step.insert((k, j), "assumption".into());
                }
            }
        }
        let mut joins = BTreeSet::new();
        for &k in &source.order {
            if gates.contains(&k) {
                continue;
            }
            if let (End::Return(..), End::Jump(to, _)) =
                (&source.blocks[k].end, &emitted.blocks[k].end)
            {
                if *to < n || owners.contains_key(to) {
                    return Err(miss.into());
                }
                if joins.insert(*to) {
                    paths.exit_block(emitted, *to)?;
                }
                let step = paths.step.remove(&(k, n)).ok_or(miss)?;
                paths.step.insert((k, *to), step);
                continue;
            }
            let targets = source.blocks[k].targets();
            let compiled = emitted.blocks[k].targets();
            if targets.len() != compiled.len() {
                return Err(miss.into());
            }
            for (to, next) in targets.into_iter().zip(compiled) {
                if next != to {
                    if emitted.glides.get(&next).is_none_or(|g| g.header != to) {
                        return Err(miss.into());
                    }
                    let step = paths.step.get(&(k, to)).ok_or(miss)?.clone();
                    paths.step.insert((k, next), step);
                }
            }
            if matches!(source.blocks[k].end, End::Return(..)) {
                let step = paths.step.remove(&(k, n)).ok_or(miss)?;
                paths.step.insert((k, last), step);
            }
        }
        if owners.len() + joins.len() != last - n {
            return Err(miss.into());
        }
        Ok(paths)
    }

    fn returned(&self, flow: &Flow, k: usize) -> Result<String, String> {
        let block = &flow.blocks[k];
        let End::Return(_, values) = &block.end else {
            return Err("expected a common exit".into());
        };
        let left = block.left.ok_or("missing exit memory")?;
        let mut names = values
            .iter()
            .enumerate()
            .map(|(i, &v)| (plain(Slot::Answer(i)), flow.show(v, &plain)))
            .collect::<Vec<_>>();
        names.push(("after".into(), flow.show(left, &plain)));
        let map = names.iter().map(|(n, t)| (n.as_str(), t.clone())).collect();
        Ok(crate::module::rename(&map, &self.finish))
    }

    fn exit_block(&mut self, flow: &Flow, k: usize) -> Result<(), String> {
        self.at.insert(k, self.returned(flow, k)?);
        self.step
            .insert((k, flow.blocks.len()), "assumption".into());
        Ok(())
    }

    fn of(
        body: &build::Body,
        fused: &BTreeSet<usize>,
        emitted: Option<&Flow>,
        family: &calls::Family<'_>,
    ) -> Result<Self, String> {
        Self::using(body, fused, emitted, family, &BTreeMap::new())
    }

    fn using(
        body: &build::Body,
        fused: &BTreeSet<usize>,
        emitted: Option<&Flow>,
        family: &calls::Family<'_>,
        parameters: &BTreeMap<usize, usize>,
    ) -> Result<Self, String> {
        let labels = parameters
            .iter()
            .map(|(&p, &q)| (plain(Slot::Param(p)), plain(Slot::Param(q))))
            .collect::<Vec<_>>();
        let labels = labels
            .iter()
            .map(|(p, q)| (p.as_str(), q.clone()))
            .collect();
        let mapped = |text: String| {
            if parameters.is_empty() {
                text
            } else {
                crate::module::rename(&labels, &text)
            }
        };
        let flow = &body.graph;
        let heap = flow.heaps();
        let scopes = source_bindings(flow, family.events);
        let tables = family.tables;
        let text = Terms::new(flow, &heap, &family.tag, tables);
        let relation = format!("follow{}", family.tag);
        let first = *flow.order.first().ok_or("missing entry")?;
        if !scopes[&first].is_empty() {
            return Err("the graph needs additional entry parameters".into());
        }
        let locals = stack::checks(body, &scopes)?;
        let mut scalars = flow.answers;
        let mut memories = 1;
        for ids in scopes.values() {
            let n = ids.iter().filter(|p| heap.contains(p)).count();
            memories = memories.max(n);
            scalars = scalars.max(ids.len() - n);
        }
        let last = flow.blocks.len();
        let apply = |point: usize, mut words: Vec<String>, mut states: Vec<String>| {
            words.resize(scalars, "0".into());
            states.resize(memories, "h".into());
            format!(
                "{relation} r h{} {point} {} {}",
                tables.args,
                words.join(" "),
                states.join(" ")
            )
        };
        let state = |point: usize, from: Option<usize>| {
            let mut words = Vec::new();
            let mut states = Vec::new();
            let map = from.and_then(|k| flow.edges(point).into_iter().find(|(x, _)| *x == k));
            let mut used = BTreeSet::new();
            for &p in &scopes[&point] {
                let x = match map.as_ref().and_then(|(_, args)| args.get(&p)) {
                    Some(&x) => {
                        flow.mentions(x, &mut used);
                        text.show(x, &plain)
                    }
                    None => {
                        used.insert(p);
                        plain(Slot::Param(p))
                    }
                };
                if heap.contains(&p) {
                    states.push(x);
                } else {
                    words.push(x);
                }
            }
            if let Some(k) = from {
                bound(&scopes[&k], used)?;
            }
            Ok::<_, String>(apply(point, words, states))
        };
        let private = family.events && !family.tag.is_empty();
        let mut out = Execution {
            events: family.events,
            private_history: private,
            entry: format!(" {{ {} }}", tables.start(&relation)),
            finish: apply(
                last,
                (0..flow.answers).map(|k| plain(Slot::Answer(k))).collect(),
                vec!["after".into()],
            ),
            ..Execution::default()
        };
        let (prior, current, later, initial) = if private {
            (
                " (prior:journal)",
                " prior log",
                " prior later",
                " prior prior",
            )
        } else if family.events {
            ("", " log", " later", " NoEvents")
        } else {
            ("", "", "", "")
        };
        out.finish.push_str(current);
        let waiting = format!("waiting{}", family.tag);
        let history = if private { " prior" } else { "" };
        let mut pauses = Vec::new();
        let mut steps = vec![format!(
            "(!(r:num -> num) (h:num -> num){}{prior}. {}{}{initial})",
            tables.typed,
            tables.entry,
            state(first, None)?
        )];
        for &k in &flow.order {
            let block = &flow.blocks[k];
            let here = state(k, None)? + current;
            out.at.insert(k, mapped(here.clone()));
            let prefix = match block.entries.as_slice() {
                [from] if fused.contains(&k) => out
                    .step
                    .get(&(*from, k))
                    .map(|rule| format!(" {{ {rule} }}"))
                    .unwrap_or_default(),
                _ => String::new(),
            };
            let mut guards = vec![here];
            let mut seen = BTreeSet::new();
            let evaluated = body.evaluation.get(&k).into_iter().flatten();
            for claim in evaluated.chain(block.needs.iter().map(|(given, _)| given)) {
                bound(&scopes[&k], flow.claim_scope(claim))?;
                let guard = text.announce(claim, &plain);
                if seen.insert(guard.clone()) {
                    guards.push(guard);
                }
            }
            guards.extend(locals.reads.get(&k).into_iter().flatten().cloned());
            let mut typed = scopes[&k]
                .iter()
                .map(|&p| {
                    let sort = if heap.contains(&p) {
                        "num -> num"
                    } else {
                        "num"
                    };
                    format!(" ({}:{sort})", plain(Slot::Param(p)))
                })
                .collect::<String>();
            let params = scopes[&k]
                .iter()
                .map(|&p| plain(Slot::Param(p)))
                .collect::<Vec<_>>();
            let mut names = mapped(
                params
                    .iter()
                    .map(|n| format!(" \"{n}\""))
                    .collect::<String>(),
            );
            if private {
                typed.push_str(prior);
                names.push_str(" \"prior\"");
            }
            if family.events {
                typed.push_str(" (log:journal)");
                names.push_str(" \"log\"");
            }
            let mut advances = false;
            if let End::Call(index, args, next) = &block.end {
                let position = guards.len() + args.len();
                let (bound, passed, changed) =
                    family.call(&text, args, *index, (k, *next), &scopes[&k], &mut guards)?;
                if changed {
                    let callee = index + 1;
                    let before = text.show(block.left.ok_or("missing memory before call")?, &plain);
                    let conditions = guards[..position]
                        .iter()
                        .map(|t| format!("({t}) ==> "))
                        .collect::<String>();
                    let nested = format!("waiting_{callee} sent {before} log trail pending seen");
                    pauses.push(format!("(!r h{}{typed} (sent:num -> num) (trail:journal) (pending:num -> num) (seen:num -> num). {conditions}{nested} ==> {waiting} r h{history} trail pending seen)", tables.typed));
                    if let Some(emitted) = emitted {
                        let apply = format!(
                            "apply {waiting}_rule{} \"r\" \"h\"{}{names} \"q\"",
                            pauses.len(),
                            tables.names
                        );
                        let proof = text.justify(
                            emitted,
                            k,
                            &apply,
                            &prefix,
                            position + 1,
                            &format!("{waiting} r h{history} trail pending seen"),
                        );
                        out.pause.insert(k, (callee, proof));
                    }
                }
                typed.push_str(&bound);
                names.push_str(&passed);
                advances = changed;
            }
            let mut edge = |to, extra: Option<String>, mut result: String| {
                if advances {
                    result.push_str(later);
                } else {
                    result.push_str(current);
                }
                if emitted.is_some_and(|f| !f.vector_loops.is_empty())
                    && !matches!(block.end, End::Return(..))
                {
                    out.edges.insert((k, to), mapped(result.clone()));
                }
                let mut terms = guards.clone();
                terms.extend(extra);
                terms.extend(locals.edges.get(&(k, to)).into_iter().flatten().cloned());
                let conditions = terms
                    .iter()
                    .map(|t| format!("({t}) ==> "))
                    .collect::<String>();
                steps.push(format!(
                    "(!r h{}{typed}. {conditions}{result})",
                    tables.typed
                ));
                out.intro.ids.insert((k, to), steps.len());
                if let Some(emitted) = emitted {
                    let apply = format!(
                        "apply {relation}_rule{} \"r\" \"h\"{}{names}",
                        steps.len(),
                        tables.names
                    );
                    let mut value = result;
                    if matches!(block.end, End::Call(..)) {
                        value = calls::received(flow, to, &value);
                    }
                    let proof =
                        text.justify(emitted, k, &apply, &prefix, terms.len(), &mapped(value));
                    out.step.insert((k, to), proof);
                }
            };
            match &block.end {
                End::Call(_, _, to) => edge(*to, None, state(*to, None)?),
                End::Jump(to, _) => edge(*to, None, state(*to, Some(k))?),
                End::Branch(test, yes, no) if yes != no => {
                    bound(&scopes[&k], flow.scope(*test))?;
                    for (to, guard) in [(*yes, *test), (*no, test.invert())] {
                        edge(to, Some(text.state(guard, &plain)), state(to, Some(k))?);
                    }
                }
                End::Return(_, values) if values.len() == flow.answers => {
                    let left = block.left.ok_or("missing final memory")?;
                    let mut used = BTreeSet::new();
                    for &word in values {
                        flow.mentions(word, &mut used);
                    }
                    flow.mentions(left, &mut used);
                    bound(&scopes[&k], used)?;
                    let words = values.iter().map(|&word| text.show(word, &plain)).collect();
                    let memory = text.show(left, &plain);
                    let result = apply(last, words, vec![memory]);
                    edge(last, None, result);
                }
                _ => return Err("expected a control graph with matching returns".into()),
            }
        }
        out.intro.definitions = text.names().join(", ");
        out.rules = text.definitions()
            + &format!(
                "inductive {relation} [rules]:\n  {};\n",
                steps.join(" /\\\n  ")
            );
        if family.events {
            if pauses.is_empty() {
                out.rules.push_str(&format!("define {waiting} (r:num -> num) (h:num -> num){prior} (trail:journal) (pending:num -> num) (seen:num -> num) = F;\n"));
            } else {
                out.rules.push_str(&format!(
                    "inductive {waiting} [rules]:\n  {};\n",
                    pauses.join(" /\\\n  ")
                ));
            }
        }
        tables.project(&family.tag, flow, &mut out);
        Ok(out)
    }
}

pub(super) fn promise(law: &Declaration, finish: &str) -> String {
    let mut clauses = law.clauses();
    if law.signature.stack.is_some() {
        clauses.push(finish.to_string());
        law.published(&clauses)
    } else {
        format!("({}) /\\ {finish}", law.published(&clauses))
    }
}

pub(super) fn covered(room: u64, pair: bool, far: bool) -> String {
    let law = if pair {
        "(\\r h answer after. T)"
    } else {
        "agreed"
    };
    let goal = if far {
        "!p. covered_at p 16 (admitted_here p)"
    } else {
        "covered 16 admitted"
    };
    format!("{goal} expected {law} {room} image")
}

pub struct Behavior {
    pub name: String,
    pub reference: String,
    pub demands: String,
}

pub fn behavior(src: &str) -> Result<Behavior, String> {
    let f = super::prefix::source(src)?;
    let mut source = Source::new(&f)?;
    let mut law = crate::model::declare(&f)?;
    if !f.tables.is_empty() {
        law = literals::public(&f, &law)?;
    }
    let (mut paths, graph) = source.selected()?;
    let finish = paths.project(&law, graph)?;
    let mut before = law.library.definitions.clone();
    before.push_str(&paths.rules);
    let admitted = law.admitted();
    let promise = promise(&law, &finish);
    let (asked, given) = match law.signature.stack {
        Some(room) => (covered(room, graph.answers > 1, false), "request image"),
        None if !f.tables.is_empty() => (
            "conforms_data admitted expected image".to_string(),
            "certified_data 16 admitted expected laws image",
        ),
        None => (
            "conforms admitted expected image".to_string(),
            "certified 16 admitted expected laws image",
        ),
    };
    let outcome = super::proof::outcome(&mut before, graph.answers, &promise);
    let extra = outcome.formals;
    let expected = outcome.expected;
    let laws = outcome.laws;
    let reference = format!(
        r#"{before}define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {admitted};

define agreed (r:num -> num) (h:num -> num) (answer:num) {extra}(after:num -> num) = {promise};
define expected (r:num -> num) (h:num -> num) t = {expected};
define request image = {asked};
"#
    );
    let demands = format!(
        r#"define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {laws};
define possible = ?r h. admitted (\i. T) (\i. T) r h;
define guaranteed image = {given};
define offered = !image. request image ==> guaranteed image;
define safe_steps = possible;
define definition_ok = safe_steps /\ offered;
"#
    );
    Ok(Behavior {
        name: f.name,
        reference,
        demands,
    })
}
