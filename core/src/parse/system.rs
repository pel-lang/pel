use super::record::form;
use super::{Parser, Stmt};
use crate::model::{Access, Count, Signature, Unit};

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pages {
    pub name: String,
    pub unit: Unit,
    pub count: Word,
    pub line: usize,
}

impl Pages {
    pub(crate) fn bind(&self, signature: &mut Signature) {
        let name = self.name.clone();
        match self.count {
            Word::Num(n) => signature.add_known(name, Access::Write, self.unit, n),
            Word::Slot(i) => {
                signature.add_sized(name, Access::Write, self.unit, Some(Count::of(i)))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct System {
    pub line: usize,
    pub kernel: Kernel,
    pub number: u16,
    pub words: Vec<Word>,
}

impl Parser<'_> {
    pub(super) fn pages(&mut self, signature: &Signature) -> Result<Option<Pages>, String> {
        let token = |n: usize| self.tokens.get(self.pos + n).map_or("", |t| t.1);
        if [
            token(0),
            token(1),
            token(3),
            token(4),
            token(6),
            token(7),
            token(8),
            token(9),
        ] != ["let", "mut", ":", "[", "]", "=", "pages", "("]
        {
            return Ok(None);
        }
        let line = self.line();
        self.pos += 2;
        let name = self.ident()?;
        self.pos += 2;
        let unit = self.unit()?;
        if unit.record.is_some() {
            return Err("pages holds a slice of integers".into());
        }
        for t in ["]", "=", "pages", "("] {
            self.expect(t)?;
        }
        let field = matches!(self.typed(self.token()), Some(super::Shape::Group(_)));
        let name_of_count = if field {
            self.place_name()?
        } else {
            self.token().to_string()
        };
        let count = if let Some(buffer) = signature.buffer(&name_of_count) {
            if buffer.ghost || buffer.crew || buffer.table() {
                return Err("pages needs the length of an input slice".into());
            }
            let region = buffer.region;
            self.pos += usize::from(!field);
            for t in [".", "len", "(", ")"] {
                self.expect(t)?;
            }
            match signature.known(region) {
                Some(n) => Word::Num(n),
                None => Word::Slot(
                    signature
                        .size(region)
                        .plain()
                        .ok_or("use a simple slice length for pages")?,
                ),
            }
        } else if let Some(arg) = signature.scalars.iter().find(|s| s.name == name_of_count) {
            if arg.width != crate::model::Width::Word || arg.shade() {
                return Err("pages needs an unsigned word count".into());
            }
            self.pos += usize::from(!field);
            Word::Slot(arg.slot)
        } else if field {
            return Err(format!(
                "'{name_of_count}' is not a slice or word parameter"
            ));
        } else {
            Word::Num(self.fixed()?)
        };
        for token in [")", "?", ";"] {
            self.expect(token)?;
        }
        if name == "result" || self.typed(&name).is_some() {
            return Err(format!("reserved or repeated binding '{name}'"));
        }
        self.declare(&name, super::Shape::Slice(unit))?;
        Ok(Some(Pages {
            name,
            unit,
            count,
            line,
        }))
    }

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
