use super::{encode, files, process};
use crate::{
    ir::{Module, WORD},
    object::Object,
    tree::{ResultType, Type, Unit},
};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Service {
    Count,
    Argument,
    Open,
    Close,
    Sync,
}

pub struct Platform(BTreeSet<Service>);

impl Platform {
    pub fn select(module: &Module) -> Result<Self, String> {
        use ResultType::*;
        use Service::*;
        const INPUT: Type = Type::View(Unit::BYTE, false);
        const OUTPUT: Type = Type::View(Unit::BYTE, true);
        let mut selected = BTreeSet::new();
        for (g, name) in module.host_functions() {
            let (service, inputs, result): (_, &[Type], _) = match name {
                "pel_host_os_arg_count" => (Count, &[], Value(WORD)),
                "pel_host_os_argument" => (Argument, &[WORD, OUTPUT], Fallible(WORD)),
                "pel_host_os_open" => (Open, &[INPUT, WORD], Fallible(WORD)),
                "pel_host_os_close" => (Close, &[WORD], Status),
                "pel_host_os_sync" => (Sync, &[WORD], Status),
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
        let args = self.0.contains(&Count) || self.0.contains(&Argument);
        let mut image = Object::default();
        if args {
            process::storage(&mut image);
        }
        encode::function(&mut image, process::main(args))?;
        for operation in &self.0 {
            let body = match operation {
                Count => process::count(),
                Argument => process::argument(),
                Open => files::open(linux),
                Close => files::close(linux),
                Sync => files::sync(linux),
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
