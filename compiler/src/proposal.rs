use crate::contracts::{forward_offset, page_type, same, Contract, Frame, Node, Term};
use crate::ir::{Graph, WORD};
use crate::tree::{Binary, Effects, ResultType, Type};

type Result<T> = std::result::Result<T, String>;

fn input(t: &Term, id: usize) -> bool {
    matches!(t.node, Node::Input(i) if i == id)
}

fn cell(t: &Term, id: usize) -> bool {
    matches!(&t.node, Node::Index(a, i) if input(a,id) && matches!(i.node, Node::Bound(0)))
}

fn equation(t: &Term, identifies: impl Fn(&Term) -> bool) -> Option<&Term> {
    if let Node::Binary(Binary::Eq, a, b) = &t.node {
        match (identifies(a), identifies(b)) {
            (true, false) => return Some(b),
            (false, true) => return Some(a),
            _ => {}
        }
    }
    None
}

fn stable(t: &Term, allow_bound: bool) -> bool {
    match &t.node {
        Node::Literal(_) => true,
        Node::Input(_) => t.ty.number(),
        Node::Bound(0) => allow_bound,
        Node::Length(a) => matches!(a.node, Node::Input(_)),
        Node::Index(a, i) => {
            matches!(a.node, Node::Input(_))
                && matches!(a.ty, Type::View(_, false))
                && stable(i, allow_bound)
        }
        Node::Binary(_, a, b) => stable(a, allow_bound) && stable(b, allow_bound),
        _ => false,
    }
}

fn read_before_write(t: &mut Term, dest: usize) -> bool {
    match &mut t.node {
        Node::Old(value)
            if cell(value, dest)
                || matches!(&value.node, Node::Index(a, i) if input(a, dest) && forward_offset(i).is_some()) =>
        {
            *t = value.as_ref().clone();
            true
        }
        Node::Binary(_, a, b) => read_before_write(a, dest) && read_before_write(b, dest),
        _ => stable(t, true),
    }
}

#[derive(Clone, Copy)]
enum Relation<'a> {
    Changes(&'a Frame),
    Inferred,
    Stated(ResultType),
}

struct Mapping<'a> {
    result: &'a Term,
    low: &'a Term,
    high: &'a Term,
    value: &'a Term,
    step: Term,
}

fn map<'a>(g: &'a Contract, dest: usize, relation: Relation<'_>) -> Result<Mapping<'a>> {
    let post = &g.post;
    if matches!(relation, Relation::Changes(_)) && post.len() != 2
        || matches!(relation, Relation::Inferred) && post.len() != 3
    {
        return Err("expected the result, every output element and the untouched suffix".into());
    }
    let stated = matches!(relation, Relation::Stated(_));
    let cells = post.iter().filter_map(|clause| {
        let Node::Forall(_, lo, hi, test) = &clause.node else {
            return None;
        };
        let rhs = equation(test, |v| cell(v, dest))?;
        Some((lo.as_ref(), hi.as_ref(), rhs))
    });
    let preserved = |rhs: &Term| matches!(&rhs.node, Node::Old(a) if cell(a, dest));
    let frames = cells.clone().filter(|(_, _, rhs)| preserved(rhs));
    let identity = cells.clone().all(|(_, _, rhs)| preserved(rhs));
    let zero = |t: &Term| matches!(t.node, Node::Literal(0));
    for (low, high, value) in cells {
        if !identity && preserved(value) || !stable(low, false) || !stable(high, false) {
            continue;
        }
        let prefix = zero(low) || stated && frames.clone().any(|(a, b, _)| zero(a) && same(b, low));
        let suffix = matches!(relation, Relation::Changes(x) if x.place == dest && same(&x.hi, high))
            || frames.clone().any(|(a, b, _)| {
                same(a, high) && matches!(&b.node, Node::Length(x) if input(x,dest))
            });
        let mut step = value.clone();
        if !prefix
            || !suffix
            || !(stable(value, true) || stated && read_before_write(&mut step, dest))
        {
            continue;
        }
        let results = post
            .iter()
            .filter_map(|t| equation(t, |v| matches!(v.node, Node::Result)));
        for result in results {
            if stable(result, false) && (stated || same(result, high)) {
                return Ok(Mapping {
                    result,
                    low,
                    high,
                    value,
                    step,
                });
            }
        }
    }
    Err("missing result, element relation or preservation outside the update".into())
}

pub fn synthesize(g: &Graph) -> Result<String> {
    g.require_plain_image()?;
    if g.sig.effects != Effects::Pure || !g.sig.public || g.sig.result != ResultType::Value(WORD) {
        return Err("expected a pure public operation returning usize".into());
    }
    let claim = g.contract.selected.as_ref();
    emit(
        g.symbol(),
        &g.sig.inputs,
        &g.contract,
        claim
            .and_then(|c| c.frame.as_ref())
            .map_or(Relation::Inferred, Relation::Changes),
        claim.and_then(|c| c.stack),
    )
}

pub fn from_policy(text: &str) -> Result<String> {
    let (f, change) = crate::parse::interface(text)?;
    if f.effects != Effects::Pure
        || !matches!(
            (f.result, &change),
            (ResultType::Value(WORD), _) | (ResultType::Status, None)
        )
    {
        return Err(
            "expected a pure declaration returning usize or a status with explicit postconditions"
                .into(),
        );
    }
    let inputs = f.inputs.iter().map(|(_, ty)| *ty).collect::<Vec<_>>();
    for ty in &inputs {
        page_type(*ty)?;
    }
    if let Some(change) = change {
        let (contract, frame) = crate::contracts::declaration(&f, &change)?;
        emit(
            &f.name,
            &inputs,
            &contract,
            Relation::Changes(&frame),
            f.stack,
        )
    } else {
        let contract = crate::contracts::policy(&f, &inputs, ResultType::Value(WORD))?;
        emit(
            &f.name,
            &inputs,
            &contract,
            Relation::Stated(f.result),
            f.stack,
        )
    }
}

fn emit(
    symbol: &str,
    inputs: &[Type],
    g: &Contract,
    relation: Relation<'_>,
    stack: Option<u64>,
) -> Result<String> {
    let args = inputs
        .iter()
        .enumerate()
        .map(|(i, &ty)| Ok(format!("{}: {}", g.names[i], page_type(ty)?)))
        .collect::<Result<Vec<_>>>()?;
    let writers: Vec<_> = inputs
        .iter()
        .enumerate()
        .filter_map(|(i, t)| matches!(t, Type::View(_, true)).then_some(i))
        .collect();
    let [dest] = writers[..] else {
        return Err("expected exactly one writable slice".into());
    };
    let Mapping {
        result,
        low,
        high,
        value,
        step,
    } = map(g, dest, relation)?;
    let fresh = |prefix: &str| {
        let mut name = prefix.to_owned();
        while g.names.contains(&name) || symbol == name {
            name.push('_');
        }
        name
    };
    let i = fresh("i");
    let j = fresh("j");
    let out = &g.names[dest];
    let start = low.display(g);
    let n = high.display(g);
    let answer = result.display(g);
    let prefix = if matches!(low.node, Node::Literal(0)) {
        String::new()
    } else {
        format!(
            "{start} <= {i},
            forall {j} in 0..{start}: {out}[{j}] == old({out}[{j}]),
            "
        )
    };
    let at_i = step.at(g, &i);
    let at_j = value.at(g, &j);
    let kind = match relation {
        Relation::Stated(ResultType::Status) => "error",
        _ => "usize",
    };
    let mut header = format!("pub fn {symbol}({}) -> {kind}", args.join(", "));
    if let Some(n) = stack {
        header.push_str(&format!(" stack {n}"));
    }
    if !g.pre.is_empty() {
        header.push_str("\n    requires ");
        header.push_str(
            &g.pre
                .iter()
                .map(|t| t.display(g))
                .collect::<Vec<_>>()
                .join(", "),
        );
    }
    if matches!(relation, Relation::Stated(_)) {
        header.push_str("\n    ensures ");
        header.push_str(
            &g.post
                .iter()
                .map(|t| t.display(g))
                .collect::<Vec<_>>()
                .join(",\n        "),
        );
    } else {
        header.push_str(&format!(
            "
    changes {out}[0..{n}]
    ensures result == {n},
        forall {i} in 0..{n}: {out}[{i}] == {at_i}"
        ));
    }
    Ok(format!(
        "{header}
{{
    for {i} in {start}..{n}
        invariant {prefix}forall {j} in {start}..{i}: {out}[{j}] == {at_j},
            forall {j} in {i}..{out}.len(): {out}[{j}] == old({out}[{j}])
    {{
        {out}[{i}] = {at_i};
    }}
    return {answer};
}}
"
    ))
}
