use super::{Fact, Flow};
use std::collections::BTreeSet;
use std::sync::OnceLock;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Licence {
    Readable,
    Writable,
    Order,
    Range,
    Released,
    Vectors,
}

const NAMES: [(&str, Licence); 6] = [
    ("readable", Licence::Readable),
    ("writable", Licence::Writable),
    ("order", Licence::Order),
    ("range", Licence::Range),
    ("released", Licence::Released),
    ("vectors", Licence::Vectors),
];

static WITHOUT: OnceLock<BTreeSet<Licence>> = OnceLock::new();

pub fn without(names: &str) -> Result<(), String> {
    let find = |name: &str| NAMES.iter().find(|n| n.0 == name).map(|n| n.1);
    let mut out = BTreeSet::new();
    for name in names.split(',') {
        let all = NAMES.map(|n| n.0).join(", ");
        out.insert(
            find(name).ok_or_else(|| format!("no fact is called '{name}', expected {all}"))?,
        );
    }
    WITHOUT
        .set(out)
        .map_err(|_| "the facts are chosen twice".into())
}

impl Licence {
    pub(super) fn name(self) -> &'static str {
        let found = NAMES.iter().find(|n| n.1 == self);
        found.expect("a named fact").0
    }

    pub(super) fn open(self) -> bool {
        WITHOUT.get().is_none_or(|w| !w.contains(&self))
    }
}

impl Flow {
    pub(super) fn grants(&self, kind: Licence, known: &[Fact], fact: Fact) -> bool {
        kind.open() && self.entails(known, fact)
    }

    pub(super) fn told_of(&mut self, header: usize, kind: Licence, fact: Fact) {
        let line = self.blocks[header].line;
        let text = self.claimed(&fact.into());
        self.licences
            .push(format!("{line}\t{}\t{text}\n", kind.name()));
    }
}
