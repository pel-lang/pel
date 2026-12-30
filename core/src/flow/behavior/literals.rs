use super::{plain, Execution, Flow, Slot};
use crate::arm::word;
use crate::model::{Access, Declaration};
use crate::parse::Function;
use std::fmt::Write;

pub(in crate::flow) fn public(
    function: &Function,
    inner: &Declaration,
) -> Result<Declaration, String> {
    let mut law = crate::model::declare(&function.bare())?;
    law.library.definitions = inner.library.definitions.clone();
    Ok(law)
}

#[derive(Default)]
pub(super) struct Tables {
    pub(super) args: String,
    pub(super) typed: String,
    pub(super) names: String,
    pub(super) entry: String,
    witnesses: String,
}

impl Tables {
    pub(super) fn of(function: &Function, flow: &Flow) -> Result<Self, String> {
        let mut view = Self::default();
        let missing = "missing source table in the execution";
        if function.tables.len() != flow.tabled.len() {
            return Err(missing.into());
        }
        if function.tables.is_empty() {
            return Ok(view);
        }
        let signature = &function.signature;
        for table in &function.tables {
            let buffer = signature.buffer(&table.name).ok_or(missing)?;
            let region = buffer.region;
            if !buffer.table() || flow.tabled.get(&region) != Some(&table.spec) {
                return Err(missing.into());
            }
            let at = word(region.0);
            let room = signature.room(region);
            write!(view.args, " {at}").unwrap();
            write!(view.typed, " ({at}:num)").unwrap();
            write!(view.names, " \"{at}\"").unwrap();
            write!(view.witnesses, "exists \"{at}\"; ").unwrap();
            write!(view.entry, "ordinary {at} {room} h ==> ").unwrap();
            for b in signature.real().filter(|b| b.access == Access::Write) {
                let base = word(b.region.0);
                let bytes = signature.room(b.region);
                write!(view.entry, "separate ({base}) ({bytes}) {at} {room} ==> ").unwrap();
            }
            for (slot, n) in flow.arrays() {
                let base = word(slot);
                let bytes = n * flow.unit(crate::model::Region(slot)).stride;
                write!(view.entry, "separate {at} {room} ({base}) {bytes} ==> ").unwrap();
            }
            let count = table.count;
            let value = match table.size.bytes() {
                1 => format!("h ({at} + i)"),
                width => format!("load {width} h ({at} + i * {width})"),
            };
            let name = &flow.specs.get(table.spec).ok_or(missing)?.name;
            write!(
                view.entry,
                "(!i. 0 <= i ==> i < {count} ==> {value} = {name} i) ==> "
            )
            .unwrap();
        }
        Ok(view)
    }

    pub(super) fn start(&self, relation: &str) -> String {
        if self.entry.is_empty() {
            format!("apply {relation}_rule1")
        } else {
            format!("apply {relation}_rule1 >> assumption")
        }
    }

    pub(super) fn expose(&self, tag: &str) -> String {
        if self.args.is_empty() {
            String::new()
        } else {
            format!("unfold [literal_exit{tag}_def]; {}", self.witnesses)
        }
    }

    pub(super) fn project(&self, tag: &str, flow: &Flow, paths: &mut Execution) {
        if self.args.is_empty() {
            return;
        }
        let mut args = String::new();
        let mut typed = String::new();
        for k in 0..flow.answers {
            let answer = plain(Slot::Answer(k));
            write!(args, " {answer}").unwrap();
            write!(typed, " ({answer}:num)").unwrap();
        }
        let (history, logs) = if paths.private_history {
            (" (prior:journal) (log:journal)", " prior log")
        } else if paths.events {
            (" (log:journal)", " log")
        } else {
            ("", "")
        };
        writeln!(
            paths.rules,
            "define literal_exit{tag} (r:num -> num) (h:num -> num){typed} (after:num -> num){history} = ?{}. {};",
            self.typed, paths.finish
        )
        .unwrap();
        paths.finish = format!("literal_exit{tag} r h{args} after{logs}");
        let expose = self.expose(tag);
        for ((_, to), step) in &mut paths.step {
            if *to == flow.blocks.len() {
                step.insert_str(0, &expose);
            }
        }
    }
}
