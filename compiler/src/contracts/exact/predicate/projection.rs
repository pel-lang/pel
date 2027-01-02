use super::super::boundary::{names, signature};
use super::{Abi, Contract, Decision, Graph, Module, Result, Type, LIMIT};
use crate::contracts::{consequences, input_type, page_type, write_clauses};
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
            let ty = match g.sig.inputs[i] {
                ty @ Type::View(..) => page_type(ty).map_err(|_| super::UNSUPPORTED)?,
                _ => "usize".into(),
            };
            locals.push(format!("{var}: {ty}"));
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

fn specialized(
    g: &Graph,
    body: &Decision,
    fixed: &[String],
    pre: &mut Vec<String>,
) -> Result<(String, Contract)> {
    let mut used = BTreeSet::new();
    body.inputs(&mut used)?;
    let mut values = vec![None; g.sig.inputs.len()];
    for pair in fixed {
        let (field, value) = pair
            .split_once('=')
            .ok_or("expected --specialize NAME=NUMBER")?;
        let index = g
            .contract
            .names
            .iter()
            .position(|n| n == field)
            .filter(|i| used.contains(i))
            .ok_or("--specialize needs a field or input used in the result")?;
        let number = value
            .parse::<u64>()
            .ok()
            .filter(|v| *v <= g.sig.inputs[index].maximum())
            .ok_or("specialized value is outside the input type")?;
        if values[index].replace(number).is_some() {
            return Err("repeated specialization for the same input");
        }
    }
    let mut labels = BTreeSet::new();
    let mut variables = vec![];
    let mut terms = vec![];
    for (i, field) in g.contract.names.iter().enumerate() {
        if let Some(value) = values[i] {
            terms.push(value.to_string());
        } else if used.contains(&i) {
            let name = field.replace('.', "_");
            if !labels.insert(name.clone()) {
                return Err("ambiguous field names in specialized predicate");
            }
            let ty =
                input_type(false, &name, g.sig.inputs[i], pre).map_err(|_| super::UNSUPPORTED)?;
            variables.push(format!("{name}: {ty}"));
            terms.push(name);
        } else {
            terms.push(String::new());
        }
    }
    if !(1..=8).contains(&variables.len()) {
        return Err("--specialize must leave between one and eight scalar inputs");
    }
    Ok((variables.join(", "), names(g, terms)))
}

pub(super) fn page(
    m: &Module,
    g: &Graph,
    symbol: &str,
    abi: Abi,
    body: Decision,
    stack: u64,
    fixed: &[String],
) -> Result<String> {
    let mut pre = vec![];
    let (arguments, boundary, _) = signature(m, g, abi, &mut pre)?;
    let (arguments, boundary) = if fixed.is_empty() {
        (arguments, boundary)
    } else {
        pre.clear();
        specialized(g, &body, fixed, &mut pre)?
    };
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
