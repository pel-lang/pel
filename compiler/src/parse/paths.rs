use super::*;

#[derive(Clone, Copy)]
pub(super) struct Path<'a> {
    pub(super) module: Option<Token<'a>>,
    pub(super) name: Token<'a>,
}

impl<'a> From<Token<'a>> for Path<'a> {
    fn from(name: Token<'a>) -> Self {
        Self { module: None, name }
    }
}

impl Path<'_> {
    pub(super) fn spelling(self) -> String {
        match self.module {
            Some(module) => format!("{}::{}", module.text, self.name.text),
            None => self.name.text.to_owned(),
        }
    }

    pub(super) fn site(self, text: &str, usage: Use) -> Reference {
        let offset = |token: Token<'_>| token.text.as_ptr() as usize - text.as_ptr() as usize;
        let label = offset(self.name);
        Reference {
            at: self.module.map_or(label, offset),
            label,
            end: label + self.name.text.len(),
            name: self.spelling(),
            usage,
        }
    }
}

pub(crate) fn qualifier(word: &str) -> bool {
    word.as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_lowercase() || *b == b'_')
        && !crate::lex::keyword(word)
}

impl<'a> Parser<'a> {
    pub(super) fn member(&self) -> usize {
        if self.references.is_some()
            && qualifier(self.here().text)
            && self.ts.get(self.i + 1).is_some_and(|t| t.text == "::")
        {
            self.i + 2
        } else {
            self.i
        }
    }

    pub(super) fn path(&mut self) -> Checked<Path<'a>> {
        if self.references.is_none() && !self.receiver {
            self.eat("::");
        }
        let module = if self.member() != self.i {
            let head = self.identifier()?;
            self.i += 1;
            Some(head)
        } else {
            None
        };
        let name = self.identifier()?;
        Ok(Path { module, name })
    }
}
