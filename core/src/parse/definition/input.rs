use super::{head, path::Word, Scalar, Token, PURE};
use crate::model::{Access, Part, Signature, Size, Unit};
use std::fmt;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Slice {
    pub name: String,
    pub size: Size,
    pub writable: bool,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Input {
    Scalar(Word),
    Slice(Slice),
}

impl fmt::Display for Input {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Scalar(word) => word.fmt(f),
            Self::Slice(s) => s.name.fmt(f),
        }
    }
}

impl Input {
    pub(super) fn parameter(&self) -> String {
        match self {
            Self::Scalar(word) => format!("{self}: {}", word.shape().name()),
            Self::Slice(s) => format!("{self}: &[u{}]", s.size.bytes() * 8),
        }
    }

    pub(super) fn source(&self) -> String {
        match self {
            Self::Scalar(word) => word.source(),
            _ => self.to_string(),
        }
    }

    pub(super) fn entry(&self) -> String {
        match self {
            Self::Slice(s) if s.writable => format!("old({self})"),
            _ => self.source(),
        }
    }

    pub(super) fn slots(&self) -> usize {
        match self {
            Self::Scalar(_) => 1,
            Self::Slice(_) => 2,
        }
    }

    pub(super) fn capture(self) -> Option<Self> {
        match self {
            Self::Scalar(Word::Number(_) | Word::Truth(_)) => None,
            Self::Scalar(Word::Length(s)) => Some(Self::Slice(s)),
            _ => Some(self),
        }
    }
}

pub(super) fn parameters(
    signature: &Signature,
    header: &head::Head,
    tokens: &[Token],
) -> Result<Vec<Input>, String> {
    if header.parameters.len() != header.passed.len() {
        return Err(PURE.into());
    }
    let mut inputs = vec![];
    let mut slot = 0;
    let mut words = signature.scalars.iter();
    let mut slices = signature.buffers.iter();
    for (range, fields) in header.parameters.iter().zip(&header.passed) {
        let input = match &tokens[range.clone()] {
            [(_, name, _), (_, ":", _), (_, width, _)] => {
                if fields.is_empty() {
                    return Err(PURE.into());
                }
                for (field, ty) in fields {
                    let a = words.next().ok_or(PURE)?;
                    if a.slot != slot || &a.name != field {
                        return Err(PURE.into());
                    }
                    if field == name {
                        Scalar::declared(a.width, width)?;
                    } else if !field.starts_with(&format!("{name}.")) || field.contains('[') {
                        return Err(PURE.into());
                    }
                    let kind = Scalar::declared(a.width, ty)?;
                    inputs.push(Input::Scalar(Word::Name(a.name.clone(), kind)));
                    slot += 1;
                }
                continue;
            }
            [(_, name, _), (_, ":", _), (_, "&", _), (_, "[", _), _, (_, "]", _)]
            | [(_, name, _), (_, ":", _), (_, "&", _), (_, "mut", _), (_, "[", _), _, (_, "]", _)] =>
            {
                let writable = range.len() == 7;
                let access = if writable {
                    Access::Write
                } else {
                    Access::Read
                };
                let a = slices.next().ok_or(PURE)?;
                let (_, size) = a.unit.part(Part::Element)?;
                if a.region.0 != slot
                    || a.name != *name
                    || a.access != access
                    || a.unit != Unit::of(size)
                    || a.known
                    || a.fixed.is_some()
                    || a.sized.is_some()
                    || a.ghost
                    || a.crew
                {
                    return Err(PURE.into());
                }
                Input::Slice(Slice {
                    name: a.name.clone(),
                    size,
                    writable,
                })
            }
            _ => return Err(PURE.into()),
        };
        slot += input.slots();
        inputs.push(input);
    }
    if words.next().is_some() || slices.next().is_some() {
        return Err(PURE.into());
    }
    Ok(inputs)
}
