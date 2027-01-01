use super::{generate, head, scan, Arithmetic, Scalar, Size, Token};
use crate::parse::place::Places;

mod equations;
mod expression;
mod walk;

pub use equations::equations;

const LARGE: &str = "too many paths or expressions for a concise precondition suggestion";

pub struct Suggested {
    pub source: String,
    pub edits: Vec<Addition>,
    pub example: String,
}

pub struct Addition {
    pub function: String,
    pub module: String,
    pub line: usize,
    pub at: usize,
    pub text: String,
}

fn words(text: &str) -> Result<Vec<&str>, String> {
    Ok(scan(text)?
        .into_iter()
        .filter_map(|(_, s, _)| (!s.is_empty()).then_some(s))
        .collect())
}

fn insertion(
    src: &str,
    header: &head::Head,
    tokens: &[Token],
    mut clauses: Vec<String>,
) -> Result<Option<Addition>, String> {
    let prior = header
        .clauses
        .iter()
        .filter(|(kind, _)| *kind == "requires")
        .map(|(_, span)| span)
        .collect::<Vec<_>>();
    clauses.retain(|clause| {
        let Ok(added) = words(clause) else {
            return true;
        };
        !prior.iter().any(|r| {
            tokens[(*r).clone()]
                .iter()
                .map(|token| token.1)
                .eq(added.iter().copied())
        })
    });
    if clauses.is_empty() {
        return Ok(None);
    }
    let body = clauses.join(", ");
    if body.len() > 4096 {
        return Err(LARGE.into());
    }
    let (row, at, text) = if let Some(range) = prior.last() {
        let (line, word, start) = tokens[range.end - 1];
        (line, start + word.len(), format!(", {body}"))
    } else {
        let token = header
            .clauses
            .iter()
            .filter(|(kind, _)| matches!(*kind, "ensures" | "changes" | "example" | "releases"))
            .map(|(_, r)| r.start - 1)
            .min()
            .unwrap_or(header.own.end);
        let (line, word, start) = tokens[token - 1];
        (line, start + word.len(), format!(" requires {body}"))
    };
    let (line, module) = Places::of(src).origin(row);
    if line == 0
        || module != "."
            && !module
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err("cannot locate this function in its source".into());
    }
    Ok(Some(Addition {
        function: header.name.clone(),
        module: module.into(),
        line,
        at,
        text,
    }))
}

fn stage(src: &str, edits: &[Addition]) -> Result<(String, super::Generated), String> {
    let mut source = src.to_string();
    for edit in edits.iter().rev() {
        source.insert_str(edit.at, &edit.text);
    }
    let revised = generate(&source)
        .map_err(|e| format!("cannot express these bounds as a definition: {e}"))?;
    Ok((source, revised))
}

fn feasible(model: &super::Generated) -> Result<(), String> {
    let entry = crate::model::declare(&model.function)?;
    entry.witness("inhabited", "possible", "admitted", 0)?;
    Ok(())
}

pub fn suggest_requires(src: &str) -> Result<Suggested, String> {
    let model = generate(src)?;
    if model.graph.iteration.is_some() {
        return Err("a counted loop needs bounds for its iterations".into());
    }
    let tokens = scan(src)?;
    let heads = head::definition(src)?.heads;
    if heads.len() > 24 {
        return Err(LARGE.into());
    }
    let mut edits = vec![];
    for header in &heads {
        let (params, body) = if header.name == model.function.name {
            (&model.params, &model.body)
        } else {
            let helper = model.helpers.get(&header.name).ok_or(LARGE)?;
            let (params, body, _) = model.graph.parts.get(helper.target).ok_or(LARGE)?;
            (params, body)
        };
        let clauses = walk::infer(&model.graph, params, body, header)?;
        if let Some(addition) = insertion(src, header, &tokens, clauses)? {
            edits.push(addition)
        }
    }
    if edits.is_empty() {
        return Err("no additional input bounds found".into());
    }
    if edits.len() > 8 {
        return Err(LARGE.into());
    }
    edits.sort_by_key(|edit| edit.at);
    let (mut source, mut revised) = stage(src, &edits)?;
    let mut example = revised.witness(&source)?;
    if let Err(reason) = feasible(&revised) {
        let entry = edits
            .iter_mut()
            .find(|e| e.function == revised.function.name);
        if let Some(edit) = entry.filter(|_| revised.function.example.is_empty()) {
            edit.text.push_str(&revised.written_example(&example)?);
            (source, revised) = stage(src, &edits)?;
            feasible(&revised)?;
            example = revised.witness(&source)?;
        } else {
            return Err(reason);
        }
    }
    let helpers = std::mem::take(&mut revised.function.helpers);
    let headers = head::definition(&source)?.heads;
    for (function, header) in helpers.into_iter().zip(headers) {
        if edits.iter().any(|edit| edit.function == function.name) {
            let helper = revised.helpers.get(&function.name).ok_or(LARGE)?;
            revised.graph.result = helper.result.clone();
            revised.params = helper.params.clone();
            revised.body = revised.graph.parts[helper.target].1.clone();
            revised.function = function;
            revised.header = header;
            revised.witness(&source)?;
        }
    }
    Ok(Suggested {
        source,
        edits,
        example,
    })
}
