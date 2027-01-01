use super::{entry, page_type, Module, Result, ResultType, Type, WORD};
use crate::ir::Comparison;
use crate::range::{scan, sequence, transfer::Scalar};
use std::collections::BTreeSet;

pub struct OrderedGuide {
    pub source: String,
    pub declaration: String,
}

pub fn ordered_guide(module: &Module, name: &str, start: u16) -> Result<OrderedGuide> {
    let id = module
        .find(name)
        .ok_or_else(|| format!("no public function '{name}'"))?;
    ordered_entry(module, id, name, start)
}

pub fn ordered_entry(module: &Module, id: usize, symbol: &str, start: u16) -> Result<OrderedGuide> {
    let g = module.graphs.get(id).ok_or("unknown function")?;
    let unsupported = "expected a full-range first-hit scan with an ordered input";
    let [it] = g.iterations.as_slice() else {
        return Err(unsupported.into());
    };
    if g.input_checks.is_empty()
        || g.sig.result != ResultType::Value(WORD)
        || g.sig
            .inputs
            .iter()
            .any(|t| matches!(t, Type::View(_, true)))
    {
        return Err(unsupported.into());
    }
    let mut declaration = entry(module, id, symbol, true)?;
    let scans = scan::collect(g);
    let lookup = sequence::lookups(g, &scans)
        .remove(&it.enter)
        .filter(|s| !s.exact && s.full && s.start == Some(0))
        .ok_or(unsupported)?;
    let order = g
        .input_checks
        .values()
        .find(|p| p.iteration.enter == lookup.order)
        .ok_or(unsupported)?;
    let premise = g.contract.pre[order.clause].display(&g.contract);
    let table = &g.contract.names[lookup.table];
    let ty = page_type(g.sig.inputs[lookup.table])?;
    let key = match lookup.needle {
        Scalar::Slot(i) if g.sig.inputs.get(i) == Some(&WORD) => g.contract.names[i].clone(),
        Scalar::Literal(n) => n.to_string(),
        _ => return Err("expected a word input or literal lookup key".into()),
    };
    let (monotone, skip, hit) = match lookup.skip {
        Comparison::Lo => ("<=", "<", "<="),
        Comparison::Ls => ("<=", "<=", "<"),
        Comparison::Hi => (">=", ">", ">="),
        Comparison::Hs => (">=", ">=", ">"),
        _ => return Err(unsupported.into()),
    };
    let mut used = crate::lex::tokens(&declaration)?
        .into_iter()
        .map(|t| t.text.to_owned())
        .collect::<BTreeSet<_>>();
    let mut fresh = |base: &str| {
        let mut value = base.to_string();
        while !used.insert(value.clone()) {
            value.push('_');
        }
        value
    };
    let sorted = fresh("sorted");
    let i = fresh("i");
    let n = fresh("n");
    let lo = fresh("lo");
    let hi = fresh("hi");
    let mid = fresh("mid");
    if start != 0 {
        let marker = "    requires ";
        let at = declaration.find(marker).ok_or(unsupported)? + marker.len();
        let prefix = format!(
            "{start} <= {table}.len(), forall {i} in 0..{start}: {table}[{i}] {skip} {key}, "
        );
        declaration.insert_str(at, &prefix);
    }
    let (signature, clauses) = declaration
        .strip_suffix(";\n")
        .and_then(|page| page.split_once("\n    stack 0\n"))
        .ok_or("unexpected ordered declaration")?;
    let source = format!(
        "lemma {sorted}({table}: {ty}, {i}: usize, {n}: usize)
    requires {premise}
    ensures {i} <= {n} && {n} < {table}.len() ==> {table}[{i}] {monotone} {table}[{n}]
{{
    induction {n};
}}

{signature}
{clauses}
{{
    let mut {lo} = {start};
    let mut {hi} = {table}.len();
    while {lo} < {hi}
        invariant {lo} <= {hi}, {hi} <= {table}.len(),
            forall {i} in 0..{lo}: {table}[{i}] {skip} {key},
            forall {i} in {hi}..{table}.len(): {key} {hit} {table}[{i}]
    {{
        let {mid} = {lo} + ({hi} - {lo}) / 2;
        forall {i} in 0..{mid}: {sorted}({table}, {i}, {mid});
        forall {i} in {mid}..{table}.len(): {sorted}({table}, {mid}, {i});
        if {table}[{mid}] {skip} {key} {{ {lo} = {mid} + 1; }} else {{ {hi} = {mid}; }}
    }}
    return {lo};
}}
"
    );
    Ok(OrderedGuide {
        source,
        declaration,
    })
}
