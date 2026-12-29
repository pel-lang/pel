use super::{Expr, Line, Part, Scope, Size, Slice, Stmt, Word};
use std::fmt::Write;

pub(super) fn possible(lines: &[Line]) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::Return(Expr::At(_, _, Part::Wide(_))) => true,
        Stmt::If(_, yes, no) => possible(yes) || possible(no),
        _ => false,
    })
}

#[derive(Default)]
pub(super) struct Rows(Vec<(String, Word, Size)>);

impl Rows {
    pub(super) fn used(&self) -> bool {
        !self.0.is_empty()
    }

    pub(super) fn select(&mut self, expr: &Expr, scope: &Scope, slices: &[Slice]) -> Option<Word> {
        let Expr::At(name, at, Part::Wide(size @ (Size::Half | Size::Word | Size::Double))) = expr
        else {
            return None;
        };
        let slice = slices.iter().find(|s| s.name == *name)?;
        if !scope.changed(slice) {
            return None;
        }
        let start = match &**at {
            Expr::Num(n) => Word::Number(*n),
            Expr::Name(x) => {
                let word = &scope.locals.iter().rev().find(|v| v.0 == x)?.2;
                if matches!(word, Word::Local(..) | Word::Slot(..)) {
                    return None;
                }
                word.clone()
            }
            _ => return None,
        };
        if scope
            .covering(slice, &start, *size)
            .is_some_and(|(_, _, width)| width == *size)
        {
            return None;
        }
        let row = (name.clone(), start, *size);
        let i = self.0.iter().position(|r| r == &row).unwrap_or_else(|| {
            self.0.push(row);
            self.0.len() - 1
        });
        Some(Word::Number((i + 1) as u64))
    }

    pub(super) fn claim(&self, call: &str, head: &super::head::Head) -> String {
        if !self.used() {
            return super::result::claim(head, call);
        }
        let result = &super::result::names(head)[0];
        let row = format!("{call}.result_row");
        let mut claim = format!(
            "{call}.ok, {row} <= {}, {row} == 0 ==> {result} == {call}.value",
            self.0.len()
        );
        for (i, (name, at, size)) in self.0.iter().enumerate() {
            let at = at.source();
            let guard = format!("{row} == {}", i + 1);
            let mut total = format!("{name}[{at}]");
            for k in 1..size.bytes() {
                write!(total, " + {name}[{at} + {k}] * {}", 1u64 << (8 * k)).unwrap();
            }
            write!(
                claim,
                ", {guard} ==> {result} == {total}, {guard} ==> {total} == {call}.value"
            )
            .unwrap();
        }
        claim
    }
}
