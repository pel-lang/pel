use super::{calls, Contract, Expr, Node, Output, Path, Result, LIMIT};
use crate::calling::{Abi, Argument, Parameters};
use crate::contracts::{consequences, input_type, write_clauses};
use crate::ir::{Graph, Module, Payload, WORD};
use crate::storage::Frame;
use crate::tree::{Binary, Mode, ResultType, Type, Unit};
use std::collections::BTreeSet;

const UNSUPPORTED: &str =
    "exact record entry needs unsigned numeric fields and a supported memory layout";
const MISMATCH: &str = "record field does not match its ABI location";

pub(super) fn names(g: &Graph, names: Vec<String>) -> Contract {
    Contract {
        names,
        result: g.sig.result,
        pre: vec![],
        post: vec![],
        selected: None,
    }
}

fn width(ty: Type) -> Result<usize> {
    match ty {
        Type::Number(u) if u.unsigned() => Ok(u.width()),
        _ => Err(UNSUPPORTED),
    }
}

#[derive(Default)]
struct ParametersAtEntry {
    declarations: Vec<String>,
    labels: BTreeSet<String>,
    words: usize,
    places: Vec<String>,
    padding: Vec<String>,
}

impl ParametersAtEntry {
    fn bind(&mut self, name: &str, ty: String, words: usize) -> Result<()> {
        self.words += words;
        if self.words > 8 {
            return Err(LIMIT);
        }
        if !self.labels.insert(name.to_owned()) {
            return Err("ambiguous field names at the call boundary");
        }
        self.declarations.push(format!("{name}: {ty}"));
        Ok(())
    }

    fn output_name(&self, field: &str) -> String {
        let mut name = format!("output{}", field.replace('.', "_"));
        while self.labels.contains(&name) {
            name.push('_');
        }
        name
    }

    fn record(&mut self, name: &str, frame: &Frame, write: bool) -> Result<()> {
        let mut stride = width(frame.fields.first().ok_or(UNSUPPORTED)?.1)?;
        if frame.fields.iter().any(|(_, t, _)| width(*t) != Ok(stride)) {
            stride = 1;
        }
        let mode = if write { "mut " } else { "" };
        self.bind(
            name,
            format!("&{mode}[u{}; {}]", stride * 8, frame.bytes / stride),
            1,
        )?;
        let mut stop = 0;
        for (_, ty, offset) in &frame.fields {
            let bytes = width(*ty)?;
            if offset + bytes > frame.bytes || !offset.is_multiple_of(stride) || *offset < stop {
                return Err(MISMATCH);
            }
            if write {
                self.preserve(name, stride, stop, *offset)?;
            }
            stop = offset + bytes;
            self.places.push(if stride == bytes {
                format!("{name}[{}]", offset / stride)
            } else {
                format!("{name}[{offset}: le u{}]", 8 * bytes)
            });
        }
        if write {
            self.preserve(name, stride, stop, frame.bytes)?;
        }
        Ok(())
    }

    fn preserve(&mut self, name: &str, stride: usize, first: usize, end: usize) -> Result<()> {
        if !first.is_multiple_of(stride) || !end.is_multiple_of(stride) {
            return Err(MISMATCH);
        }
        for i in first / stride..end / stride {
            if self.padding.len() >= 64 {
                return Err(LIMIT);
            }
            self.padding
                .push(format!("{name}[{i}] == old({name}[{i}])"));
        }
        Ok(())
    }
}

pub(super) fn signature(
    m: &Module,
    g: &Graph,
    abi: Abi,
    pre: &mut Vec<String>,
) -> Result<(String, Contract, Vec<String>)> {
    let params = Parameters::new(&g.sig, &m.memory, abi);
    let mut entry = ParametersAtEntry::default();
    for layout in g.sig.parameters.iter().chain(&g.sig.output) {
        if let Type::Record(row, _) = layout.ty {
            if m.memory.sealed(Unit::row(row)) {
                return Err("an exact declaration cannot open a sealed record");
            }
        }
    }
    for argument in params.inputs {
        match argument {
            Argument::Field(i) => {
                let name = g.contract.names[i].replace('.', "_");
                let arg = g.sig.inputs[i];
                if g.sig.by_address[i] {
                    let bits = 8 * width(arg)?;
                    entry.bind(&name, format!("&mut [u{bits}; 1]"), 1)?;
                    entry.places.push(format!("{name}[0]"));
                    continue;
                }
                let ty = input_type(g.sig.public, &name, arg, pre).map_err(|_| UNSUPPORTED)?;
                entry.bind(&name, ty, if matches!(arg, Type::View(..)) { 2 } else { 1 })?;
                entry.places.push(name);
            }
            Argument::Record(first, row, mode) => {
                let write = mode == Mode::Unique;
                if first != entry.places.len() {
                    return Err(MISMATCH);
                }
                let frame = &m.memory.frames[row];
                let Some((name, _)) = g.contract.names.get(first).and_then(|n| n.split_once('.'))
                else {
                    return Err(UNSUPPORTED);
                };
                for (j, (path, ty, offset)) in frame.fields.iter().enumerate() {
                    let i = entry.places.len() + j;
                    if params.locations.get(i) != Some(&Some((first, *offset)))
                        || g.sig.inputs.get(i) != Some(ty)
                        || g.sig.by_address.get(i) != Some(&write)
                        || g.contract.names[i] != format!("{name}{path}")
                    {
                        return Err(MISMATCH);
                    }
                }
                entry.record(name, frame, write)?;
            }
        }
    }
    if entry.places.len() != g.sig.inputs.len() {
        return Err(MISMATCH);
    }
    if let Some(out) = &g.sig.output {
        if let Some(row) = params.output {
            let frame = &m.memory.frames[row];
            if frame.fields.len() != out.leaves.len()
                || frame
                    .fields
                    .iter()
                    .zip(&out.leaves)
                    .any(|((path, ty, _), leaf)| *ty != leaf.ty || *path != leaf.path)
            {
                return Err(MISMATCH);
            }
            entry.record(&entry.output_name(""), frame, true)?;
        } else {
            for leaf in &out.leaves {
                let name = entry.output_name(&leaf.path);
                let bits = width(leaf.ty)? * 8;
                entry.bind(&name, format!("&mut [u{bits}; 1]"), 1)?;
                entry.places.push(format!("{name}[0]"));
            }
        }
    }
    if entry.places.len() > 64 {
        return Err(LIMIT);
    }
    Ok((
        entry.declarations.join(", "),
        names(g, entry.places),
        entry.padding,
    ))
}

pub(super) fn publish(g: &Graph, path: &Path, out: &mut Output, values: &[Payload]) -> Result<()> {
    let layout = g.sig.output.as_ref().ok_or(UNSUPPORTED)?;
    if values.is_empty()
        || layout.leaves.len() != values.len()
        || out.contract.names.len() != g.sig.inputs.len() + values.len()
        || g.sig.result.fails()
    {
        return Err(UNSUPPORTED);
    }
    path.returns(out, Some(Expr::word(0)), None, &[])?;
    for (index, (leaf, payload)) in layout.leaves.iter().zip(values).enumerate() {
        let Payload::Value(v) = payload else {
            return Err(UNSUPPORTED);
        };
        let dst = Expr::new(leaf.ty, Node::Input(g.sig.inputs.len() + index));
        path.require(out, dst.binary(Binary::Eq, &path.get(*v)?, Type::Bool)?)?;
    }
    Ok(())
}

pub(in crate::contracts) fn derive(
    m: &Module,
    g: &Graph,
    symbol: &str,
    abi: Abi,
) -> Result<String> {
    if !g.record_signature() || g.require_plain_image().is_err() || !g.iterations.is_empty() {
        return Err(UNSUPPORTED);
    }
    if g.regs.len() > 512 || g.places.len() > 128 {
        return Err(LIMIT);
    }
    let mut pre = vec![];
    let (arguments, mut contract, padding) = signature(m, g, abi, &mut pre)?;
    pre.extend(g.contract.pre.iter().map(|term| term.display(&contract)));
    let mut post: Vec<String> = g
        .contract
        .post
        .iter()
        .flat_map(|term| consequences(term, &contract))
        .collect();
    let mut entry = Path::new(g);
    let mut outputs = Vec::new();
    for (i, &ty) in g.sig.inputs.iter().enumerate() {
        entry.slots[i] = Some(Expr::new(ty, Node::Input(i)));
        if g.sig.by_address[i] {
            let place = contract.names[i].clone();
            contract.names[i] = format!("old({place})");
            outputs.push((i, Expr::new(ty, Node::Input(contract.names.len()))));
            contract.names.push(place);
        }
    }
    let mut premises = Path::new(g);
    for t in &g.contract.pre {
        if let Ok(term) = super::facts::formula(t) {
            premises.enter(term)?;
        }
    }
    let mut out = Output {
        contract: &contract,
        premises: Some(&premises),
        clauses: vec![],
        in_loop: false,
        checks: None,
    };
    calls::run(g, &m.graphs, entry, &mut out, &outputs)?;
    for clause in out.clauses {
        if !post.contains(&clause) {
            post.push(clause);
        }
    }
    if post.is_empty() {
        return Err(UNSUPPORTED);
    }
    post.extend(padding);
    let result = match g.sig.physical_result() {
        ResultType::Value(WORD) => "usize",
        ResultType::Status => "error",
        ResultType::Fallible(WORD) => "(usize, error)",
        _ => return Err(UNSUPPORTED),
    };
    let mut page = format!("fn {symbol}({arguments}) -> {result}\n    stack 0");
    write_clauses(&mut page, "requires", pre.into_iter());
    write_clauses(&mut page, "ensures", post.into_iter());
    page.push_str(";\n");
    if page.len() > 16384 {
        return Err(LIMIT);
    }
    Ok(page)
}
