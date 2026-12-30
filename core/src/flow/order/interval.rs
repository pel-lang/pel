use super::{orders, Cmp, Function};
use crate::flow::{Actual, End, Fact, Flow, Item, Node, Term};
use crate::model::{Reason, Region};

struct Probe {
    k: usize,
    lo: Term,
    hi: Term,
    region: Region,
    at: Term,
}

fn probe(flow: &Flow, k: usize) -> Option<Probe> {
    let block = &flow.blocks[k];
    let End::Branch(Fact(a, _, b), ..) = block.end else {
        return None;
    };
    let head = *block.loops.last()?;
    let (hi, lo) = flow.blocks[head].rank?;
    let (Node::Param(h), Node::Param(l)) = (flow.node(hi), flow.node(lo)) else {
        return None;
    };
    [a, b].into_iter().find_map(|x| {
        let Node::Load(mem, region, off, size) = flow.node(x) else {
            return None;
        };
        if flow.node(mem) != Node::Memory {
            return None;
        }
        let at = match flow.node(off) {
            Node::Mul(i, w) if flow.number(w) == Some(size.bytes()) => i,
            _ if size.bytes() == 1 => off,
            _ => return None,
        };
        let params = &flow.free[at.0];
        if !params.contains(&l) || !params.contains(&h) {
            return None;
        }
        let checked = Fact(at, Cmp::Lt, hi);
        if flow.facts_before(k).contains(&checked) {
            return None;
        }
        Some(Probe {
            k,
            lo,
            hi,
            region,
            at,
        })
    })
}

pub(in crate::flow) fn intervals(flow: &mut Flow, f: &Function) -> Result<(), String> {
    if !flow.bare {
        return Ok(());
    }
    let mut probes = Vec::new();
    for k in flow.order.clone() {
        let Some(p) = probe(flow, k) else {
            continue;
        };
        let facts = [Fact(p.lo, Cmp::Le, p.at), Fact(p.at, Cmp::Lt, p.hi)];
        let block = &mut flow.blocks[k];
        for fact in facts {
            block
                .items
                .push(Item::Need(block.line, Reason::Access, fact.into()));
        }
        probes.push(p);
    }
    if probes.is_empty()
        || !flow
            .asked
            .iter()
            .chain(&flow.ensures)
            .any(|c| c.bound.is_some())
    {
        return Ok(());
    }
    for mut own in orders(f, 0) {
        let Some(b) = f.signature.buffer(&own.slice) else {
            continue;
        };
        let sites = probes
            .iter()
            .filter(|p| p.region == b.region)
            .collect::<Vec<_>>();
        if sites.is_empty()
            || !matches!(
                own.lemma.params.as_slice(),
                [(_, super::Kind::Slice(_)), _, _]
            )
        {
            continue;
        }
        while flow
            .lemmas
            .iter()
            .any(|l| l.name.strip_prefix("lemma_") == Some(own.lemma.name.as_str()))
        {
            own.lemma.name.push('_');
        }
        let index = flow.lemmas.len();
        flow.prove(&own.lemma, false)?;
        let lemma = flow.lemmas[index].clone();
        let span = flow.length(b.region);
        let zero = flow.constant(0);
        let one = flow.constant(1);
        let memory = flow.term(Node::Memory);
        let slice = Actual::Slice(memory, b.region, zero, span);
        for p in sites {
            let next = flow.term(Node::Add(p.at, one));
            for (lo, hi, left) in [(zero, next, true), (p.at, span, false)] {
                let id = flow.params;
                flow.params += 1;
                let x = flow.term(Node::Param(id));
                let (from, to) = if left { (x, p.at) } else { (p.at, x) };
                let list = flow.list(vec![slice, Actual::Scalar(from), Actual::Scalar(to)]);
                let claim = flow.rebase_claim(&lemma.ensures[0], list, None);
                let claim = flow.spread_result(claim, Some((id, lo, hi)))?;
                flow.blocks[p.k]
                    .items
                    .push(Item::Learned(claim, index, list, 0));
            }
        }
    }
    Ok(())
}
