use super::*;
use crate::contracts::same;
use crate::ir::{checked_success, Iteration, Label};
use crate::range::scan::skips;

fn bounds(extent: &Term, length: &Term, clause: &Term) -> bool {
    use Binary::*;
    match &clause.node {
        Node::Binary(And, a, b) => bounds(extent, length, a) || bounds(extent, length, b),
        Node::Binary(op, a, b) => {
            matches!(op, Le | Lt | Eq) && same(a, extent) && same(b, length)
                || matches!(op, Ge | Gt | Eq) && same(a, length) && same(b, extent)
        }
        _ => false,
    }
}

pub(super) fn covers(c: &Contract, extent: &Term, length: &Term) -> bool {
    same(extent, length) || c.pre.iter().any(|t| bounds(extent, length, t))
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

fn returned(
    path: &mut Path,
    g: &Graph,
    at: Label,
    expected: &Expr,
    out: &mut Output,
) -> Result<()> {
    let block = &g.blocks[at];
    let End::Return(Some(v), None) = block.end else {
        return Err(UNSUPPORTED);
    };
    pure(path, g, &block.steps, out)?;
    if path.get(v)?.term != expected.term {
        return Err(UNSUPPORTED);
    }
    Ok(())
}

fn iteration(g: &Graph, it: Iteration) -> Result<Label> {
    let End::Jump(head) = g.blocks[it.enter].end else {
        return Err(UNSUPPORTED);
    };
    let test = &g.blocks[head];
    let End::Branch(value, first, exit) = test.end else {
        return Err(UNSUPPORTED);
    };
    let [load, lt] = test.steps.as_slice() else {
        return Err(UNSUPPORTED);
    };
    let next = &g.blocks[it.next];
    let [one, sum, update] = next.steps.as_slice() else {
        return Err(UNSUPPORTED);
    };
    if first != it.first
        || !matches!(load.op, Op::Load(p) if p == it.cursor)
        || !matches!(lt.op, Op::Binary(Binary::Lt, x, y) if Some(x) == load.value && y == it.high)
        || lt.value != Some(value)
        || !matches!(one.op, Op::Constant(1))
        || !matches!(sum.op, Op::Binary(Binary::Add, x, y) if Some(x) == load.value && Some(y) == one.value)
        || !matches!(update.op, Op::Bind(p, v) if p == it.cursor && Some(v) == sum.value)
        || !matches!(next.end, End::Jump(to) if to == head)
        || test
            .steps
            .iter()
            .chain(&next.steps)
            .any(|s| s.error.is_some())
    {
        return Err(UNSUPPORTED);
    }
    Ok(exit)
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
    let exit = iteration(g, it)?;
    let init = &g.blocks[it.enter].steps[g.body.1..];
    pure(&mut entry, g, init, out)?;
    let lo = entry.get(it.low)?;
    let hi = entry.get(it.high)?;
    if !matches!(
        lo.term.node,
        Node::Input(_) | Node::Literal(_) | Node::Length(_)
    ) || !matches!(
        hi.term.node,
        Node::Input(_) | Node::Literal(_) | Node::Length(_)
    ) || !matches!(init.last().map(|s| &s.op), Some(Op::Bind(p, v)) if *p == it.cursor && *v == it.low)
    {
        return Err(UNSUPPORTED);
    }
    let cursor = Expr::new(WORD, Node::Bound(0));
    entry.slots[it.cursor] = Some(cursor.clone());
    if writer.is_none()
        && matches!(lo.term.node, Node::Literal(0))
        && matches!(hi.term.node, Node::Length(_))
    {
        if let Some(total) = tally::Counter::returned(g, exit, &entry) {
            let mut path = entry.clone();
            path.enter(cursor.binary(Binary::Lt, &hi, Type::Bool)?)?;
            match total.claim(g, it, path, &hi, out) {
                Err(UNSUPPORTED) => {}
                result => return result,
            }
        }
    }
    if !g.word_signature() {
        return Err(UNSUPPORTED);
    }
    returned(&mut entry.clone(), g, exit, &hi, out)?;
    entry.enter(cursor.binary(Binary::Lt, &hi, Type::Bool)?)?;
    let c = &g.contract;
    let mut name = "j".to_string();
    while c.names.contains(&name) || g.symbol() == name {
        name.push('j');
    }
    let end = hi.term.display(c);
    if let Some(dest) = writer {
        if !matches!(lo.term.node, Node::Literal(0)) {
            return Err(UNSUPPORTED);
        }
        let value = updates::element(g, it, entry, &hi, out, dest)?;
        let rhs = value.term.at(c, &name);
        let target = &c.names[dest];
        return Derived::new(vec![
            format!("result == {end}"),
            format!("forall {name} in 0..{end}: {target}[{name}] == {rhs}"),
            format!(
                "forall {name} in {end}..{target}.len(): {target}[{name}] == old({target}[{name}])"
            ),
        ]);
    }
    let first = lo.term.display(c);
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
