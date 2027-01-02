use super::{scalar, Model, Result};
use crate::ir::{Graph, Module, Op, Slot, Step};
use crate::tree::{Effects, ResultType, Type, Unit};
use std::fmt::Write;

fn name(ty: Type) -> Result<&'static str> {
    match ty {
        Type::Bool => Ok("bool"),
        Type::Number(Unit::WORD | Unit::BYTE) => Ok("usize"),
        Type::View(Unit::BYTE, false) => Ok("&[u8]"),
        Type::View(Unit::BYTE, true) => Ok("&mut [u8]"),
        _ => Err("expected a scalar or byte slice in the Linux event model".into()),
    }
}

fn room(graph: &Graph) -> Result<(Slot, usize)> {
    if graph.sig.result != ResultType::Status || !graph.sig.inputs.is_empty() {
        return Err("expected 'fn main() -> error'".into());
    }
    let Some(Step {
        op: Op::LocalArray(room, size),
        ..
    }) = graph.blocks[0].steps.first()
    else {
        return Err("start a static Linux program with let mut data = local_array[u8](N)".into());
    };
    if graph.places[*room].ty != Type::View(Unit::BYTE, true) {
        return Err("a static Linux program needs a byte array".into());
    }
    Ok((*room, *size))
}

fn order(module: &Module, entry: usize) -> Result<Vec<usize>> {
    let mut work = vec![(entry, false)];
    let mut finished = Vec::new();
    let mut state = vec![0; module.graphs.len()];
    while let Some((id, returning)) = work.pop() {
        if returning {
            state[id] = 2;
            finished.push(id);
        } else if state[id] == 1 {
            return Err("recursion is unavailable with --static-linux".into());
        } else if state[id] == 0 {
            state[id] = 1;
            work.push((id, true));
            work.extend(module.graphs[id].calls().map(|callee| (callee, false)));
        }
    }
    Ok(finished)
}

pub(super) fn symbol(id: usize, graph: &Graph) -> String {
    let end = graph.symbol().rsplit('.').next().unwrap_or("");
    let hint: String = end
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    format!("f{id}_{hint}")
}

impl<'a> Model<'a> {
    fn new(module: &'a Module, id: usize, local: Option<(Slot, usize)>) -> Result<Self> {
        let g = &module.graphs[id];
        if g.body != (0, 0)
            || g.uses_parallel
            || g.uses_le_view
            || !g.cleanup.is_empty()
            || g.interface.is_some()
            || g.sig.output.is_some()
            || g.sig.effects == Effects::Alloc
        {
            return Err(format!(
                "{} needs a sequential body without hosts, heap storage or preconditions",
                g.symbol()
            ));
        }
        let mut result = Model {
            graph: g,
            module,
            room: local.map(|(slot, _)| slot),
            size: local.map(|(_, size)| size),
            declared: Default::default(),
            values: vec![None; g.regs.len()],
            emitted: Default::default(),
            text: String::new(),
            depth: 1,
            read: false,
            write: false,
        };
        if let Some((_, size)) = local {
            writeln!(result.text, "pub fn start(room: &mut [u8]) -> usize with io\n    requires room.len() == {size}\n{{").unwrap();
        } else {
            let mut parameters = Vec::new();
            for (slot, &ty) in g.sig.inputs.iter().enumerate() {
                if ty != g.places[slot].ty {
                    return Err("unsupported argument layout in static Linux program".into());
                }
                let item = if scalar(ty) {
                    result.declared.insert(slot);
                    result.local(slot)
                } else if matches!(ty, Type::View(Unit::BYTE, _))
                    && result.room.replace(slot).is_none()
                {
                    "room".into()
                } else {
                    return Err("static Linux helpers accept scalars and one byte slice".into());
                };
                parameters.push(format!("{item}: {}", name(ty)?));
            }
            let returns =
                match g.sig.result {
                    ResultType::Value(ty) if scalar(ty) => name(ty)?,
                    ResultType::Status => "error",
                    ResultType::Fallible(Type::Number(Unit::WORD | Unit::BYTE)) => "(usize, error)",
                    _ => return Err(
                        "static Linux helpers return a scalar, status or fallible unsigned integer"
                            .into(),
                    ),
                };
            let effect = if g.sig.effects == Effects::Io {
                " with io"
            } else {
                ""
            };
            writeln!(
                result.text,
                "fn {}({}) -> {returns}{effect} {{",
                symbol(id, g),
                parameters.join(", ")
            )
            .unwrap();
        }
        Ok(result)
    }
}

pub fn lower(module: &Module) -> Result<(usize, String)> {
    let entry = module
        .entry("main")
        .ok_or("expected 'fn main() -> error'")?;
    let local = room(&module.graphs[entry])?;
    let mut need_read = false;
    let mut need_write = false;
    let mut program = String::new();
    for id in order(module, entry)? {
        let mut model = Model::new(module, id, (id == entry).then_some(local))?;
        model.path(0, None, None, false)?;
        need_read |= model.read;
        need_write |= model.write;
        program.push_str(&model.text);
        program.push_str("}\n\n");
    }
    let mut text = String::from("use system;\n\n");
    let (read, write) = include_str!("io.pel").split_once("\n\n").unwrap();
    for (needed, helper) in [(need_read, read), (need_write, write)] {
        if needed {
            writeln!(text, "{}\n", helper.trim()).unwrap();
        }
    }
    text.push_str(program.trim_end());
    text.push('\n');
    Ok((local.1, text))
}
