use super::{Condition, Operation, Scope, Test, Value, Width, Word, PURE};
use crate::model::Cmp;

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Scalar {
    Bool,
    Byte,
    Half,
    Long,
    #[default]
    Word,
}

impl Scalar {
    pub(super) fn of(width: Width) -> Result<Self, String> {
        Ok(match width {
            Width::Bool => Self::Bool,
            Width::Byte => Self::Byte,
            Width::Half => Self::Half,
            Width::Long => Self::Long,
            Width::Word => Self::Word,
            _ => return Err(PURE.into()),
        })
    }

    pub(super) fn declared(width: Width, text: &str) -> Result<Self, String> {
        if super::super::builtin(text) != Some(width) {
            return Err(PURE.into());
        }
        Self::of(width)
    }

    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::Byte => "u8",
            Self::Half => "u16",
            Self::Long => "u32",
            Self::Word => "usize",
        }
    }

    pub(super) fn most(self) -> u64 {
        match self {
            Self::Bool => 1,
            Self::Byte => u8::MAX.into(),
            Self::Half => u16::MAX.into(),
            Self::Long => u32::MAX.into(),
            Self::Word => u64::MAX,
        }
    }

    pub(super) fn field(self) -> Self {
        if self == Self::Bool {
            Self::Bool
        } else {
            Self::Word
        }
    }

    pub(super) fn accepts(self, other: Self) -> Result<(), String> {
        if self.field() != other.field() {
            return Err(format!("expected {}, found {}", self.name(), other.name()));
        }
        Ok(())
    }

    pub(super) fn check(self, word: &Word, ops: &mut Vec<Operation>) -> Result<(), String> {
        self.accepts(word.shape())?;
        if self.most() < word.shape().most() {
            word.bound(self.most(), ops);
        }
        Ok(())
    }
}

impl Word {
    pub(super) fn source(&self) -> String {
        match self {
            Self::Name(name, _) => name.clone(),
            _ => self.to_string(),
        }
    }

    pub(super) fn temporary(id: usize) -> Self {
        Self::Local(id, Scalar::Word)
    }

    pub(super) fn shape(&self) -> Scalar {
        match self {
            Self::Name(_, kind) | Self::Local(_, kind) | Self::Slot(_, kind) => *kind,
            Self::Truth(_) => Scalar::Bool,
            Self::Number(_) | Self::Length(_) | Self::Query => Scalar::Word,
        }
    }

    pub(super) fn bound(&self, most: u64, ops: &mut Vec<Operation>) {
        match self {
            Self::Number(n) if *n > most => ops.push(Operation::Fail),
            Self::Number(_) => {}
            _ if most == u64::MAX => {}
            _ => ops.push(Operation::Require(Test::Compare(
                self.clone(),
                Cmp::Le,
                Self::Number(most),
            ))),
        }
    }
}

impl Value {
    pub(super) fn local(&self, id: usize) -> Word {
        match self {
            Self::Predicate(..) => Word::Local(id, Scalar::Bool),
            _ => Word::temporary(id),
        }
    }
}

impl super::Builder {
    pub(super) fn comparison(
        &mut self,
        Condition(a, cmp, b): &Condition,
        names: &Scope,
        ops: &mut Vec<Operation>,
    ) -> Result<(Word, Cmp, Word), String> {
        let a = self.value(a, names, ops)?;
        let b = self.value(b, names, ops)?;
        a.shape().accepts(b.shape())?;
        if a.shape() == Scalar::Bool && !matches!(cmp, Cmp::Eq | Cmp::Ne) {
            return Err("booleans support only equality and inequality".into());
        }
        Ok((a, *cmp, b))
    }
}
