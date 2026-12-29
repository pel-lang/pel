use super::{head::Head, Function, Operation, Scalar, Token, Word, PURE};
use std::fmt::Write;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Results(pub Vec<Scalar>);

impl Default for Results {
    fn default() -> Self {
        Self(vec![Scalar::Word])
    }
}

impl Results {
    pub(super) fn declared(
        function: &Function,
        head: &Head,
        tokens: &[Token],
    ) -> Result<Self, String> {
        if !function.signature.returned.is_empty() || head.results.len() != head.given.len() {
            return Err(PURE.into());
        }
        let mut widths = function.results().into_iter();
        let mut kinds = Vec::new();
        for (range, fields) in head.results.iter().zip(&head.given) {
            if range.len() != 1 || fields.is_empty() {
                return Err(PURE.into());
            }
            for (field, ty) in fields {
                let width = widths.next().ok_or(PURE)?;
                let kind = Scalar::declared(width, ty)?;
                if field.is_empty() {
                    Scalar::declared(width, tokens[range.start].1)?;
                } else if !field.starts_with('.') || field.contains('[') {
                    return Err(PURE.into());
                }
                kinds.push(kind);
            }
        }
        if widths.next().is_some() {
            return Err(PURE.into());
        }
        Ok(Self(kinds))
    }

    pub(super) fn fields(&self) -> Self {
        Self(self.0.iter().map(|w| w.field()).collect())
    }

    pub(super) fn locals(&self, id: usize) -> impl Iterator<Item = Word> + '_ {
        self.0
            .iter()
            .enumerate()
            .map(move |(i, kind)| Word::Local(id + i, *kind))
    }

    pub(super) fn arity(&self, count: usize) -> Result<(), String> {
        if self.0.len() != count {
            return Err(format!("expected {} results, found {count}", self.0.len()));
        }
        Ok(())
    }

    pub(super) fn fits(&self, source: &Self) -> Result<bool, String> {
        self.arity(source.0.len())?;
        let mut fits = true;
        for (target, from) in self.0.iter().zip(&source.0) {
            target.accepts(*from)?;
            fits &= target.most() >= from.most();
        }
        Ok(fits)
    }

    pub(super) fn check(&self, values: &[Word], ops: &mut Vec<Operation>) -> Result<(), String> {
        self.arity(values.len())?;
        for (target, value) in self.0.iter().zip(values) {
            target.check(value, ops)?;
        }
        Ok(())
    }
}

pub(super) fn field(i: usize) -> String {
    if i == 0 {
        "value".into()
    } else {
        format!("value_{i}")
    }
}

pub(super) fn names(head: &Head) -> Vec<String> {
    let mut names = vec![];
    for (i, group) in head.given.iter().enumerate() {
        let root = if head.given.len() == 1 {
            "result".into()
        } else {
            format!("result.{i}")
        };
        names.extend(group.iter().map(|(suffix, _)| format!("{root}{suffix}")));
    }
    names
}

pub(super) fn claim(head: &Head, call: &str) -> String {
    let mut claim = format!("{call}.ok");
    for (i, result) in names(head).iter().enumerate() {
        write!(claim, ", {result} == {call}.{}", field(i)).unwrap();
    }
    claim
}

pub(super) struct Reply {
    pub name: String,
    pub fields: Results,
}

impl Reply {
    pub(super) fn new(entry: &Results, value: &Results) -> Self {
        let fields = value.fields();
        let name = if entry.fields() == fields {
            "PathResult".into()
        } else if entry.0.len() == 1 && fields.0.len() == 1 {
            "path_word_other_result".into()
        } else {
            let tags = fields
                .0
                .iter()
                .map(|w| if *w == Scalar::Bool { 'b' } else { 'n' })
                .collect::<String>();
            format!("path_word_result_{tags}")
        };
        Self { name, fields }
    }

    pub(super) fn declare(&self, text: &mut String, cells: &[String]) {
        write!(text, "struct {} {{ ok: bool", self.name).unwrap();
        for (i, kind) in self.fields.0.iter().enumerate() {
            write!(text, ", {}: {}", field(i), kind.name()).unwrap();
        }
        for cell in cells {
            write!(text, ", {cell}: usize").unwrap();
        }
        text.push_str(" }\n");
    }
}
