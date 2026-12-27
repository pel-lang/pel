use super::{encode, process};
use crate::{
    ir::{Graph, WORD},
    object::Object,
    tree::{ResultType, Type, Unit},
};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Service {
    Count,
    Argument,
}

pub struct Platform(BTreeSet<Service>);

impl Platform {
    pub fn select(hosts: &[(&Graph, &str)]) -> Result<Self, String> {
        use ResultType::*;
        use Service::*;
        const OUTPUT: Type = Type::View(Unit::BYTE, true);
        let mut selected = BTreeSet::new();
        for &(g, name) in hosts {
            let (service, inputs, result): (_, &[Type], _) = match name {
                "pel_host_os_arg_count" => (Count, &[], Value(WORD)),
                "pel_host_os_argument" => (Argument, &[WORD, OUTPUT], Fallible(WORD)),
                _ => continue,
            };
            if g.sig.inputs != inputs || g.sig.result != result {
                return Err(format!("incompatible platform declaration for '{name}'"));
            }
            selected.insert(service);
        }
        Ok(Self(selected))
    }

    pub fn emit<'a>(
        &self,
        linux: bool,
        symbols: impl Iterator<Item = &'a str>,
    ) -> Result<Vec<u8>, String> {
        use Service::*;
        let args = !self.0.is_empty();
        let mut image = Object::default();
        if args {
            process::storage(&mut image);
        }
        encode::function(&mut image, process::main(args))?;
        for operation in &self.0 {
            let body = match operation {
                Count => process::count(),
                Argument => process::argument(),
            };
            encode::function(&mut image, body)?;
        }
        let imports = image
            .relocations
            .iter()
            .map(|r| r.name.as_str())
            .collect::<BTreeSet<_>>();
        for name in symbols {
            if imports.contains(name) {
                return Err(format!(
                    "public symbol '{name}' conflicts with a platform call"
                ));
            }
        }
        if args {
            image.encode_writable(linux)
        } else {
            image.encode(linux)
        }
    }
}
