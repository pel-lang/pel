use super::super::boundary::{names, signature};
use super::{Abi, Contract, Decision, Graph, Module, Result, Type, LIMIT};
use crate::contracts::{consequences, write_clauses};
use std::collections::BTreeSet;

fn model(
    g: &Graph,
    symbol: &str,
    boundary: &Contract,
    stem: &str,
    body: &Decision,
    out: &mut String,
) -> Result<String> {
    let mut used = BTreeSet::new();
    body.inputs(&mut used)?;
    let mut unique = BTreeSet::new();
    let mut locals = vec![];
    let mut actuals = vec![];
    let mut names_in_body = vec![];
    for (i, n) in g.contract.names.iter().enumerate() {
        let field = n.split_once('.').map_or(n.as_str(), |(_, field)| field);
        let mut var = format!("v_{}", field.replace('.', "_"));
        while !unique.insert(var.clone()) {
            var.push('_');
        }
        if used.contains(&i) {
            locals.push(format!("{var}: usize"));
            actuals.push(boundary.names[i].clone());
        }
        names_in_body.push(var);
    }
    let params = locals.join(", ");
    let params = if params.len() > 72 {
        format!("\n    {}\n", locals.join(",\n    "))
    } else {
        params
    };
    let terms = names(g, names_in_body);
    let formula = body.render(&terms, "    ");
    let mut name = super::super::fresh(g, stem);
    while name == symbol
        || boundary
            .names
            .iter()
            .any(|s| s.split('[').next() == Some(name.as_str()))
    {
        name.push('_');
    }
    out.push_str(&format!(
        "spec fn {name}({params}) -> bool {{\n{formula}\n}}\n\n"
    ));
    Ok(format!("{name}({})", actuals.join(", ")))
}

pub(super) fn page(
    m: &Module,
    g: &Graph,
    symbol: &str,
    abi: Abi,
    body: Decision,
    stack: u64,
) -> Result<String> {
    let mut pre = vec![];
    let (arguments, boundary, _) = signature(m, g, abi, &mut pre)?;
    use super::{Binary::*, Node};
    let mut page = String::new();
    let mut post = vec![];
    for (i, term) in g.contract.post.iter().enumerate() {
        if let Node::Binary(op @ (Eq | Ne), left, right) = &term.node {
            let (result, test) = if matches!(left.node, Node::Result) {
                (left, right)
            } else {
                (right, left)
            };
            if matches!(result.node, Node::Result)
                && matches!(test.node, Node::Binary(And | Or, _, _))
            {
                let condition = Decision::Value(super::facts::formula(test)?);
                let name = format!("required_{}", i + 1);
                let call = model(g, symbol, &boundary, &name, &condition, &mut page)?;
                let op = if *op == Eq { "==" } else { "!=" };
                post.push(format!("result {op} {call}"));
                continue;
            }
        }
        post.extend(consequences(term, &boundary));
    }
    let stem = if g
        .sig
        .parameters
        .iter()
        .any(|p| matches!(p.ty, Type::Record(..)))
    {
        "accepts_record"
    } else {
        "accepts"
    };
    let call = model(g, symbol, &boundary, stem, &body, &mut page)?;
    post.push(format!("result == {call}"));
    page.push_str(&format!(
        "fn {symbol}({arguments}) -> bool\n    stack {stack}"
    ));
    pre.extend(g.contract.pre.iter().map(|c| c.display(&boundary)));
    write_clauses(&mut page, "requires", pre.into_iter());
    write_clauses(&mut page, "ensures", post.into_iter());
    page.push_str(";\n");
    if page.len() > 16384 {
        return Err(LIMIT);
    }
    Ok(page)
}
