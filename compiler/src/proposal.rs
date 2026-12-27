use crate::contracts::{page_type, Contract, Frame, Node, Term};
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

fn same(a: &Term, b: &Term) -> bool {
    if a.ty != b.ty {
        return false;
    }
    match (&a.node, &b.node) {
        (Node::Literal(i), Node::Literal(j)) => i == j,
        (Node::Input(i), Node::Input(j)) => i == j,
        (Node::Length(a), Node::Length(b)) => same(a, b),
        (Node::Index(v, i), Node::Index(w, j)) => same(v, w) && same(i, j),
        (Node::Binary(op, x, y), Node::Binary(other, u, v)) => {
            op == other && same(x, u) && same(y, v)
        }
        _ => false,
    }
}

fn map<'a>(g: &'a Contract, dest: usize, frame: Option<&Frame>) -> Result<(&'a Term, &'a Term)> {
    let post = &g.post;
    if post.len() != if frame.is_some() { 2 } else { 3 } {
        return Err("expected the result, every output element and the untouched suffix".into());
    }
    let result = |t: &Term| matches!(t.node, Node::Result);
    let limit = post
        .iter()
        .find_map(|t| equation(t, result))
        .filter(|t| stable(t, false))
        .ok_or("missing a stable result extent")?;
    let mut body = None;
    let mut suffix = frame.is_some_and(|x| x.place == dest && same(&x.hi, limit));
    for clause in post {
        if equation(clause, result).is_some() {
            continue;
        }
        let Node::Forall(_, lo, hi, relation) = &clause.node else {
            return Err("expected a quantified mapping or preservation".into());
        };
        let rhs =
            equation(relation, |v| cell(v, dest)).ok_or("expected the indexed destination")?;
        if matches!(lo.node, Node::Literal(0)) && same(hi, limit) && stable(rhs, true) {
            body = Some(rhs);
        } else if same(lo, limit)
            && matches!(&hi.node, Node::Length(a) if input(a, dest))
            && matches!(&rhs.node, Node::Old(a) if cell(a, dest))
        {
            suffix = true;
        } else {
            return Err(format!(
                "line {}: unsupported mapping or frame",
                clause.line
            ));
        }
    }
    if !suffix {
        return Err("missing suffix preservation".into());
    }
    Ok((limit, body.ok_or("missing element relation")?))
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
        claim.and_then(|c| c.frame.as_ref()),
        claim.and_then(|c| c.stack),
    )
}

pub fn from_policy(text: &str) -> Result<String> {
    let (f, change) = crate::parse::declaration(text)?;
    if f.effects != Effects::Pure || f.result != ResultType::Value(WORD) {
        return Err("expected a pure declaration returning usize".into());
    }
    let inputs = f.inputs.iter().map(|(_, ty)| *ty).collect::<Vec<_>>();
    for ty in &inputs {
        page_type(*ty)?;
    }
    let (contract, frame) = crate::contracts::declaration(&f, &change)?;
    emit(&f.name, &inputs, &contract, Some(&frame), f.stack)
}

fn emit(
    symbol: &str,
    inputs: &[Type],
    g: &Contract,
    frame: Option<&Frame>,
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
    let (extent, value) = map(g, dest, frame)?;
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
    let n = extent.display(g);
    let at_i = value.at(g, &i);
    let at_j = value.at(g, &j);
    let mut header = format!("pub fn {symbol}({}) -> usize", args.join(", "));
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
    Ok(format!(
        "{header}
    changes {out}[0..{n}]
    ensures result == {n},
        forall {i} in 0..{n}: {out}[{i}] == {at_i}
{{
    for {i} in 0..{n}
        invariant forall {j} in 0..{i}: {out}[{j}] == {at_j},
            forall {j} in {i}..{out}.len(): {out}[{j}] == old({out}[{j}])
    {{
        {out}[{i}] = {at_i};
    }}
    return {n};
}}
"
    ))
}
