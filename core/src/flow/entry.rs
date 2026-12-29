use super::separate::{Image, Session};
use super::{build, drive, Flow};
use crate::parse::{parse, Function};
use std::cell::{Cell, OnceCell};

pub struct Entry {
    function: Function,
    contract: OnceCell<Result<Flow, String>>,
    stage: Cell<Option<Box<build::Stage>>>,
}

impl Entry {
    pub fn parse(src: &str, previous: Option<Self>) -> Result<Self, String> {
        Ok(Self::parsed(parse(src)?.bare(), previous))
    }

    fn parsed(function: Function, previous: Option<Self>) -> Self {
        let stage = match previous {
            Some(old) if old.function == function => return old,
            Some(old) => old.stage,
            None => Cell::default(),
        };
        Self {
            function,
            contract: OnceCell::new(),
            stage,
        }
    }

    pub fn sizes(&self) -> Vec<Option<u64>> {
        drive::size_hints(&self.function)
    }

    pub fn fits(&self, rooms: &[u64]) -> Result<(), String> {
        let result = self.contract.get_or_init(|| {
            let mut stage = self.stage.take().unwrap_or_default();
            stage.keep_prefix = true;
            let flow = build::prepared(&self.function, false, &mut stage)?;
            self.stage.set(Some(stage));
            Ok(flow)
        });
        drive::fits_contract(result.as_ref().map_err(Clone::clone)?, rooms)
    }
}

pub struct Prepared {
    text: String,
    entry: Entry,
    pending: Option<Function>,
}

impl Prepared {
    pub fn new(
        text: &str,
        previous: Option<Self>,
        launch: &mut crate::parse::Launch,
    ) -> Result<Self, String> {
        let main = launch.program(text)?;
        let entry = Entry::parsed(main.bare(), previous.map(|p| p.entry));
        Ok(Self {
            text: text.to_owned(),
            entry,
            pending: Some(main),
        })
    }

    pub fn source(&self) -> &str {
        &self.text
    }

    pub fn entry(&self) -> &Entry {
        &self.entry
    }

    pub fn compile(&mut self, session: &mut Session) -> Result<Image, String> {
        match self.pending.take() {
            Some(main) => session.parsed(&self.text, main),
            None => session.compile(&self.text),
        }
    }
}
