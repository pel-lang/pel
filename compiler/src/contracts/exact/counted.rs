use super::*;
use crate::contracts::same;
use crate::ir::{checked_success, Iteration, Label};
use crate::range::{classify::unit_stride, scan::skips};

pub(super) fn covers(c: &Contract, extent: &Term, length: &Term) -> bool {
    same(extent, length)
        || matches!((&extent.node, &length.node), (Node::Literal(a), Node::Literal(b)) if a <= b)
        || c.pre
            .iter()
            .any(|t| updates::ordered(t, &|a, b| same(a, extent) && same(b, length)))
}

pub(super) fn in_bounds(c: &Contract, guard: &Term, check: &Term) -> bool {
    let (Node::Binary(Binary::Lt, cursor, end), Node::Binary(Binary::Lt, index, length)) =
        (&guard.node, &check.node)
    else {
        return false;
    };
    matches!(cursor.node, Node::Bound(0))
        && cursor == index
        && matches!(length.node, Node::Length(_))
        && covers(c, end, length)
}

pub(super) fn pure(path: &mut Path, g: &Graph, steps: &[Step], out: &mut Output) -> Result<()> {
    for step in steps {
        if step.error.is_some() || matches!(step.op, Op::Bind(p, _) if path.slots[p].is_some()) {
            return Err(UNSUPPORTED);
        }
        path.step(g, step, out)?;
    }
    Ok(())
}

fn direct(x: &Expr) -> bool {
    matches!(
        x.term.node,
        Node::Literal(_) | Node::Input(_) | Node::Length(_)
    )
}

fn returned(
    path: &mut Path,
    g: &Graph,
    at: Label,
    expected: &Expr,
    out: &mut Output,
) -> Result<Expr> {
    let block = &g.blocks[at];
    let v = match (g.sig.result, block.end) {
        (ResultType::Value(WORD), End::Return(Some(v), None))
        | (ResultType::Status, End::Return(None, Some(v)) | End::Fail(v)) => v,
        _ => return Err(UNSUPPORTED),
    };
    pure(path, g, &block.steps, out)?;
    let answer = path.get(v)?;
    let valid = if g.sig.result == ResultType::Status {
        direct(&answer)
    } else {
        answer.term == expected.term
    };
    valid.then_some(answer).ok_or(UNSUPPORTED)
}

pub(super) fn predicate(
    g: &Graph,
    it: Iteration,
    path: &mut Path,
    out: &mut Output,
) -> Result<(Expr, Label)> {
    let mut at = it.first;
    for _ in 0..=g.blocks.len() {
        let block = &g.blocks[at];
        let End::Branch(test, yes, no) = block.end else {
            return Err(UNSUPPORTED);
        };
        if let Some(access) = checked_success(block, test) {
            let fail = &g.blocks[no];
            if !matches!(access.op, Op::Locate(..))
                || !fail.steps.is_empty()
                || !matches!(fail.end, End::Fail(v) if Some(v) == access.error)
            {
                return Err(UNSUPPORTED);
            }
            pure(path, g, &block.steps[..block.steps.len() - 3], out)?;
            path.step(g, access, out)?;
            at = yes;
            continue;
        }
        pure(path, g, &block.steps, out)?;
        let hit = path.get(test)?;
        if skips(g, no, it.next) {
            return Ok((hit, yes));
        }
        if skips(g, yes, it.next) {
            return Ok((hit.opposite(), no));
        }
        return Err(UNSUPPORTED);
    }
    Err(LIMIT)
}

pub(super) fn clauses(
    g: &Graph,
    it: Iteration,
    mut entry: Path,
    out: &mut Output,
    writer: Option<usize>,
) -> Result<Derived> {
    if g.body.0 != it.enter || g.blocks.iter().any(|b| b.unwind.is_some()) {
        return Err(UNSUPPORTED);
    }
    let exit = unit_stride(g, it).ok_or(UNSUPPORTED)?;
    let init = &g.blocks[it.enter].steps[g.body.1..];
    pure(&mut entry, g, init, out)?;
    let lo = entry.get(it.low)?;
    let hi = entry.get(it.high)?;
    if !direct(&lo)
        || !direct(&hi)
        || !matches!(init.last().map(|s| &s.op), Some(Op::Bind(p, v)) if *p == it.cursor && *v == it.low)
    {
        return Err(UNSUPPORTED);
    }
    let cursor = Expr::new(WORD, Node::Bound(0));
    entry.slots[it.cursor] = Some(cursor.clone());
    if matches!(lo.term.node, Node::Literal(0)) && matches!(hi.term.node, Node::Length(_)) {
        if let Some(total) = tally::Counter::returned(g, exit, &entry) {
            let claim = if let Some(dest) = writer {
                total.retain(g, it, dest, &hi.term)
            } else {
                let mut path = entry.clone();
                path.enter(cursor.binary(Binary::Lt, &hi, Type::Bool)?)?;
                total.claim(g, it, path, &hi, out)
            };
            match claim {
                Err(UNSUPPORTED) => {}
                result => return result,
            }
        }
    }
    let words = g.word_signature();
    if writer.is_none() && !words {
        return Err(UNSUPPORTED);
    }
    let answer = returned(&mut entry.clone(), g, exit, &hi, out)?;
    entry.enter(cursor.binary(Binary::Lt, &hi, Type::Bool)?)?;
    let c = &g.contract;
    let mut name = "j".to_string();
    while c.names.contains(&name) || g.symbol() == name {
        name.push('j');
    }
    let first = lo.term.display(c);
    let end = hi.term.display(c);
    if let Some(dest) = writer {
        let prefix = matches!(lo.term.node, Node::Literal(0));
        if !prefix && !covers(c, &lo.term, &hi.term) {
            return Err(UNSUPPORTED);
        }
        let value = updates::element(g, it, entry, &hi, out, dest)?;
        if !words && !updates::fill_input(g, dest, &value.term) {
            return Err(UNSUPPORTED);
        }
        let rhs = value.term.at(c, &name);
        let target = &c.names[dest];
        let unchanged = |start: &str, stop: &str| {
            format!("forall {name} in {start}..{stop}: {target}[{name}] == old({target}[{name}])")
        };
        let mut clauses = vec![format!("result == {}", answer.term.display(c))];
        if !prefix {
            clauses.push(unchanged("0", &first));
        }
        clauses.push(format!(
            "forall {name} in {first}..{end}: {target}[{name}] == {rhs}"
        ));
        if !prefix || !updates::byte_adjustment(g, &hi.term, &value.term) {
            clauses.push(unchanged(&end, &format!("{target}.len()")));
        }
        return Derived::new(clauses);
    }
    let (hit, action) = predicate(g, it, &mut entry, out)?;
    returned(&mut entry, g, action, &cursor, out)?;
    let matched = hit.term.at(c, "result");
    let missed = hit.opposite().term.at(c, &name);
    let mut result = vec![
        format!("result <= {end}"),
        format!("result < {end} ==> {matched}"),
    ];
    if !matches!(lo.term.node, Node::Literal(0)) {
        result.push(format!("{first} <= {end} ==> {first} <= result"));
        result.push(format!("{end} <= {first} ==> result == {end}"));
    }
    result.push(format!("forall {name} in {first}..result: {missed}"));
    Derived::new(result)
}
