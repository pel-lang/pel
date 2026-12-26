use super::record::form;
use super::{Parser, Stmt};
use crate::model::Signature;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kernel {
    Linux,
    Macos,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    Slot(usize),
    Num(u64),
}

#[derive(Clone, Debug)]
pub struct System {
    pub line: usize,
    pub kernel: Kernel,
    pub number: u16,
    pub words: Vec<Word>,
}

impl Parser<'_> {
    pub(super) fn effects(&mut self) -> Result<bool, String> {
        if !self.eat("with") {
            return Ok(false);
        }
        self.expect("io")?;
        Ok(true)
    }

    pub(super) fn system(&mut self, signature: &Signature) -> Result<System, String> {
        self.expect("=")?;
        let line = self.line();
        let kernel = match self.ident()?.as_str() {
            "linux" => Kernel::Linux,
            "macos" => Kernel::Macos,
            other => return Err(format!("unknown kernel '{other}', expected linux or macos")),
        };
        let number = u16::try_from(self.fixed()?).map_err(|_| "a call number has 16 bits")?;
        self.expect("(")?;
        let mut words = Vec::new();
        while !self.eat(")") {
            if !words.is_empty() {
                self.expect(",")?;
            }
            words.push(self.word(signature)?);
        }
        self.expect(";")?;
        if words.len() > 6 {
            return Err("a system call takes at most six words".into());
        }
        Ok(System {
            line,
            kernel,
            number,
            words,
        })
    }

    fn word(&mut self, signature: &Signature) -> Result<Word, String> {
        if let Some(buffer) = signature.buffer(self.token()) {
            let region = buffer.region;
            let known = signature.known(region);
            self.pos += 1;
            if !self.eat(".") {
                return Ok(Word::Slot(region.0));
            }
            for token in ["len", "(", ")"] {
                self.expect(token)?;
            }
            let size = signature.size(region).plain();
            let size = size.ok_or("write the formula in place of this length")?;
            return Ok(known.map_or(Word::Slot(size), Word::Num));
        }
        let scalar = signature.scalars.iter().find(|s| s.name == self.token());
        if let Some(scalar) = scalar {
            self.pos += 1;
            return Ok(Word::Slot(scalar.slot));
        }
        Ok(Word::Num(self.fixed()?))
    }

    pub(super) fn dropped(&self, name: &str) -> Result<(), String> {
        match form(&self.functions, name) {
            Some(f) if f.effects => Err(format!("the result of '{name}' must be handled")),
            _ => Ok(()),
        }
    }

    pub(super) fn watch(&mut self, stmt: &Stmt) -> Result<(), String> {
        let Stmt::Unpack(names, function, _) = stmt else {
            return Ok(());
        };
        if !form(&self.functions, function).is_some_and(|f| f.outside) {
            return Ok(());
        }
        let error = names.last().map_or("_", |n| n.0.as_str());
        let end = self.tokens.len();
        let mut depth = 0;
        for at in self.pos..end {
            let token = self.tokens[at].1;
            depth += i32::from(token == "{") - i32::from(token == "}");
            if depth < 0 {
                break;
            }
            if error != "_" && token == error {
                return Ok(());
            }
        }
        Err(format!("the error of '{function}' must be handled"))
    }
}
