use super::super::module;
use super::{head::Head, scan, Condition, Function, Guard, Token, PURE};

pub(super) fn prefix(
    src: &str,
    tokens: &[Token],
    header: &Head,
    function: &Function,
) -> Result<String, String> {
    let text = &function.interface;
    let flat = scan(text)?;
    let mut before = flat.iter().rposition(|t| t.1 == "fn").ok_or(PURE)?;
    if before > 0 && flat[before - 1].1 == "inline" {
        before -= 1;
    }
    let mut prefix = String::new();
    if function.helpers.is_empty() && function.lemmas.is_empty() && function.specs.is_empty() {
        prefix.push_str(&src[..tokens[header.own.start].2]);
    } else {
        for decl in module::declarations(tokens)? {
            let last = tokens[decl.end - 1];
            prefix.push_str(&src[tokens[decl.start].2..last.2 + last.1.len()]);
            prefix.push('\n');
        }
    }
    if scan(&prefix)?
        .iter()
        .take_while(|t| !t.1.is_empty())
        .map(|t| t.1)
        .eq(flat[..before].iter().map(|t| t.1))
    {
        return Ok(prefix);
    }
    Ok(format!("{}\n", &text[..flat[before].2]))
}

pub(super) fn requirements(
    helper: &Function,
    head: &Head,
    tokens: &[Token],
) -> Result<Vec<(usize, Guard)>, String> {
    let unsupported = || format!("cannot evaluate the preconditions of '{}'", helper.name);
    let mut clauses = head.clauses.iter().filter(|(kind, _)| *kind == "requires");
    let mut required = helper.requires.iter().map(|(_, claim)| claim);
    let mut guards = Vec::new();
    for chain in &head.guards {
        let (_, range) = clauses.next().ok_or_else(unsupported)?;
        if tokens[range.clone()].iter().any(|t| t.1 == "forall") {
            return Err(unsupported());
        }
        let (last, given) = chain.split_last().ok_or_else(unsupported)?;
        let guard = given.iter().rev().fold(last.clone(), |rhs, lhs| {
            Guard::Or(Box::new(Guard::Not(Box::new(lhs.clone()))), Box::new(rhs))
        });
        for mut clause in guard.clauses(true)? {
            let claim = required.next().ok_or_else(unsupported)?;
            if claim.range.is_some()
                || clause.pop().as_ref() != Some(&claim.goal)
                || !clause
                    .into_iter()
                    .map(Condition::invert)
                    .eq(claim.guards.iter().cloned())
            {
                return Err(unsupported());
            }
        }
        guards.push((tokens[range.start].0, guard));
    }
    if clauses.next().is_some() || required.next().is_some() {
        return Err(unsupported());
    }
    Ok(guards)
}
