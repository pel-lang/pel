use super::path::Answer;
use super::{
    Builder, Expr, Input, Line, Operation, Part, Path, Scope, Size, Slice, Stmt, Term, Value, Word,
};
use std::collections::BTreeSet;
use std::fmt::Write;

#[derive(Clone)]
pub(super) struct Change {
    slice: Slice,
    index: Word,
    value: Word,
    size: Size,
}

pub(super) fn prelude(text: &mut String, outputs: &[Slice], packed: &BTreeSet<Size>, run: bool) {
    let (kind, start, end) = if run {
        ("", "return ", ";")
    } else {
        ("spec ", "", "")
    };
    writeln!(
        text,
        "{kind}fn path_word_store(index: usize, at: usize, value: usize, prior: usize) -> usize {{"
    )
    .unwrap();
    writeln!(
        text,
        "    if index == at {{ {start}value{end} }} else {{ {start}prior{end} }}\n}}"
    )
    .unwrap();
    for size in packed {
        let width = size.bytes();
        writeln!(text,"{kind}fn path_word_store_{}(index: usize, at: usize, value: usize, prior: usize) -> usize {{",8 * width).unwrap();
        writeln!(text, "    if index < at {{ {start}prior{end} }} else {{").unwrap();
        writeln!(text, "        let offset = index - at;").unwrap();
        for i in 0..width {
            let shift = if i == 0 {
                String::new()
            } else {
                format!(" / {}", 1u64 << (8 * i))
            };
            let mask = if i + 1 == width { "" } else { " % 256" };
            write!(
                text,
                "        if offset == {i} {{ {start}value{shift}{mask}{end} }} else"
            )
            .unwrap();
            if i + 1 != width {
                text.push('\n');
            }
        }
        writeln!(text, " {{ {start}prior{end} }}\n    }}\n}}").unwrap();
    }
    let widths = outputs
        .iter()
        .map(|s| s.size.bytes() * 8)
        .collect::<BTreeSet<_>>();
    for bits in widths {
        writeln!(
            text,
            "{kind}fn path_word_before_{bits}(data: &[u{bits}], index: usize) -> usize {{"
        )
        .unwrap();
        writeln!(
            text,
            "    if index < data.len() {{ {start}data[index]{end} }} else {{ {start}0{end} }}\n}}"
        )
        .unwrap();
    }
}

pub(super) fn claim(
    target: &str,
    params: &[Input],
    outputs: &[Slice],
    rows: &super::row::Rows,
    head: &super::head::Head,
) -> String {
    let passed = params
        .iter()
        .map(Input::entry)
        .collect::<Vec<_>>()
        .join(", ");
    let call = match outputs.is_empty() {
        true => format!("{target}({passed})"),
        false => format!("{target}({passed}, 0)"),
    };
    let mut claim = rows.claim(&call, head);
    let index = Word::Query;
    for (i, s) in outputs.iter().enumerate() {
        let name = &s.name;
        write!(claim, ", forall {index} in 0..{name}.len(): {name}[{index}] == {target}({passed}, {index}).after_{i}").unwrap();
    }
    claim
}

impl Builder {
    pub(super) fn changes(&self, lines: &[Line]) -> bool {
        lines.iter().any(|Line(_, stmt)| match stmt {
            Stmt::Write(..) => true,
            Stmt::BindCall(_, name, ..) | Stmt::Unpack(_, name, _) | Stmt::Call(name, _) => {
                self.mutating(name)
            }
            Stmt::If(_, yes, no) => self.changes(yes) || self.changes(no),
            _ => false,
        })
    }
    pub(super) fn outputs(&self) -> impl Iterator<Item = &Slice> {
        self.slices.iter().filter(|s| s.writable)
    }

    pub(super) fn write(
        &mut self,
        scope: &mut Scope,
        name: &str,
        at: &Expr,
        value: &Expr,
        part: Part,
        ops: &mut Vec<Operation>,
    ) -> Result<(), String> {
        let slice = scope.view(self, name)?;
        if !slice.writable {
            return Err(format!("expected a writable slice named '{name}'"));
        }
        let index = self.value(at, scope, ops)?;
        let Some(size) = self.access(&slice, &index, part, ops)? else {
            return Ok(());
        };
        if size != slice.size {
            self.packed.insert(size);
        }
        let value = self.value(value, scope, ops)?;
        super::Scalar::Word.accepts(value.shape())?;
        value.bound((size.limit() - 1) as u64, ops);
        scope
            .writes
            .retain(|w| w.slice != slice || w.index != index || w.size > size);
        scope.writes.push(Change {
            slice,
            index,
            value,
            size,
        });
        Ok(())
    }

    pub(super) fn current(
        &mut self,
        scope: &Scope,
        slice: &Slice,
        at: Word,
        mut value: Word,
        ops: &mut Vec<Operation>,
    ) -> Result<Word, String> {
        for w in scope.writes.iter().filter(|w| &w.slice == slice) {
            let packed = (w.size != slice.size).then_some(w.size);
            if at == w.index && packed.is_none() {
                value = w.value.clone();
            } else if let Some(distance) = w.distance(&at) {
                if distance >= 0 && distance < i128::from(w.count()) {
                    value = self.projected(w.value.clone(), distance as u64, Size::Byte, ops)?;
                }
            } else {
                self.step()?;
                let args = [at.clone(), w.index.clone(), w.value.clone(), value];
                ops.push(Operation::Bind(
                    self.count,
                    Value::Select(packed, Box::new(args)),
                ));
                value = Word::temporary(self.count);
            }
        }
        Ok(value)
    }

    pub(super) fn finish(
        &mut self,
        scope: &Scope,
        value: Word,
        row: Option<Word>,
        ops: &mut Vec<Operation>,
    ) -> Result<Term, String> {
        self.finish_values(scope, vec![value], row, ops)
    }

    pub(super) fn finish_values(
        &mut self,
        scope: &Scope,
        values: Vec<Word>,
        row: Option<Word>,
        ops: &mut Vec<Operation>,
    ) -> Result<Term, String> {
        scope.result(self).check(&values, ops)?;
        if let Some(frame) = scope.frame {
            return frame.resume(self, scope, values, ops);
        }
        let mut cells = vec![];
        let outputs = self.outputs().cloned().collect::<Vec<_>>();
        for slice in outputs {
            self.step()?;
            let prior = Word::temporary(self.count);
            ops.push(Operation::Bind(self.count, Value::Initial(slice.clone())));
            cells.push(self.current(scope, &slice, Word::Query, prior, ops)?);
        }
        cells.extend(row);
        Ok(Path::Done(Some(Answer { values, cells })).into())
    }
}

impl Change {
    fn count(&self) -> u64 {
        self.size.bytes() / self.slice.size.bytes()
    }

    fn distance(&self, at: &Word) -> Option<i128> {
        match (at, &self.index) {
            (Word::Number(x), Word::Number(y)) => Some(i128::from(*x) - i128::from(*y)),
            (x, y) if x == y => Some(0),
            _ => None,
        }
    }
}

impl Scope<'_> {
    pub(super) fn covering(
        &self,
        slice: &Slice,
        at: &Word,
        size: Size,
    ) -> Option<(Word, u64, Size)> {
        for w in self.writes.iter().rev().filter(|w| &w.slice == slice) {
            let start = w.distance(at)?;
            let end = start + i128::from(size.bytes());
            let width = i128::from(w.count());
            if start >= width || end <= 0 {
                continue;
            }
            return (start >= 0 && end <= width).then(|| (w.value.clone(), start as u64, w.size));
        }
        None
    }

    pub(super) fn changed(&self, slice: &Slice) -> bool {
        self.writes.iter().any(|w| &w.slice == slice)
    }
}
