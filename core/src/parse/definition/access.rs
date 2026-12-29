use super::{Arithmetic, Binary, Builder, Operation, Part, Scope, Size, Slice, Test, Value, Word};
use crate::model::Cmp;

impl Builder {
    pub(super) fn access(
        &mut self,
        slice: &Slice,
        index: &Word,
        part: Part,
        ops: &mut Vec<Operation>,
    ) -> Result<Option<Size>, String> {
        use Word::Number;
        super::Scalar::Word.accepts(index.shape())?;
        let len = Word::Length(slice.clone());
        let (size, check) = match part {
            Part::Element => (slice.size, Test::Compare(index.clone(), Cmp::Lt, len)),
            Part::Wide(Size::Byte) if slice.size == Size::Byte => {
                (Size::Byte, Test::Compare(index.clone(), Cmp::Lt, len))
            }
            Part::Wide(size @ (Size::Half | Size::Word | Size::Double))
                if slice.size == Size::Byte =>
            {
                let width = size.bytes();
                let check = if let Number(start) = index {
                    let Some(end) = start.checked_add(width) else {
                        ops.push(Operation::Fail);
                        return Ok(None);
                    };
                    Test::Compare(Number(end), Cmp::Le, len)
                } else {
                    self.step()?;
                    let left = Binary(len, Arithmetic::Sub, index.clone()).bind(self.count, ops);
                    Test::Compare(left, Cmp::Ge, Number(width))
                };
                (size, check)
            }
            _ => {
                return Err("expected an indexed element or a little-endian access to bytes".into())
            }
        };
        ops.push(Operation::Require(check));
        Ok(Some(size))
    }

    pub(super) fn read(
        &mut self,
        id: usize,
        scope: &Scope,
        s: Slice,
        index: Word,
        part: Part,
        ops: &mut Vec<Operation>,
    ) -> Result<Word, String> {
        let Some(size) = self.access(&s, &index, part, ops)? else {
            return Ok(Word::Number(0));
        };
        let wide = (size != s.size).then_some(size);
        if wide.is_some() && scope.changed(&s) {
            return self.updated(scope, &s, index, size, ops);
        }
        ops.push(Operation::Bind(
            id,
            Value::Read(s.clone(), index.clone(), wide),
        ));
        self.current(scope, &s, index, Word::temporary(id), ops)
    }
}

impl Builder {
    pub(super) fn projected(
        &mut self,
        value: Word,
        offset: u64,
        size: Size,
        ops: &mut Vec<Operation>,
    ) -> Result<Word, String> {
        let mut word = value;
        if offset != 0 {
            self.step()?;
            let scale = 1 << (8 * offset);
            word = Binary(word, Arithmetic::Div, Word::Number(scale)).bind(self.count, ops);
        }
        if let Ok(base) = u64::try_from(size.limit()) {
            self.step()?;
            word = Binary(word, Arithmetic::Rem, Word::Number(base)).bind(self.count, ops);
        }
        Ok(word)
    }

    fn arithmetic(&mut self, binary: Binary, ops: &mut Vec<Operation>) -> Result<Word, String> {
        self.step()?;
        if matches!(binary, Binary(Word::Number(_), _, Word::Number(_))) {
            return Ok(binary.bind(self.count, ops));
        }
        ops.push(Operation::Bind(self.count, Value::Math(binary)));
        Ok(Word::temporary(self.count))
    }

    fn updated(
        &mut self,
        scope: &Scope,
        s: &Slice,
        index: Word,
        size: Size,
        ops: &mut Vec<Operation>,
    ) -> Result<Word, String> {
        use Arithmetic::{Add, Mul};
        use Word::Number;
        if let Some((word, offset, width)) = scope.covering(s, &index, size) {
            if width == size {
                return Ok(word);
            }
            return self.projected(word, offset, size, ops);
        }
        let mut result = None;
        for i in 0..size.bytes() {
            let at = if i == 0 {
                index.clone()
            } else {
                self.arithmetic(Binary(index.clone(), Add, Number(i)), ops)?
            };
            self.step()?;
            let prior = Word::temporary(self.count);
            ops.push(Operation::Bind(
                self.count,
                Value::Read(s.clone(), at.clone(), None),
            ));
            let byte = self.current(scope, s, at, prior, ops)?;
            result = Some(match result {
                None => byte,
                Some(low) => {
                    let high = self.arithmetic(Binary(byte, Mul, Number(1 << (8 * i))), ops)?;
                    self.arithmetic(Binary(low, Add, high), ops)?
                }
            });
        }
        Ok(result.unwrap())
    }
}
