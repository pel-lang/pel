use super::{Insn, Reg};
use crate::model::{Model, Outcome, Size, Value, Version};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Transfer {
    pub dst: Reg,
    pub src: Reg,
    pub len: Reg,
    pub to: u16,
    pub from: u16,
}

impl Transfer {
    pub(crate) const WORDS: usize = 11;
    pub(super) fn select(m: &Model) -> Option<Self> {
        let Outcome::Traverse { header, step, .. } = &m.effect else {
            return None;
        };
        let [start] = header.initial[..] else {
            return None;
        };
        let Outcome::Next(_, memory) = &**step else {
            return None;
        };
        let store = m.store(*memory)?;
        let Value::Read(Version::Entry, src, j, Size::Byte) = m.value(store.value) else {
            return None;
        };
        if m.value(start) != Value::Num(0)
            || !header.unit_step
            || store.size != Size::Byte
            || store.parent != Version::Loop
            || src == store.region
        {
            return None;
        }
        let offset = |id| {
            u16::try_from(m.cursor_offset(id)?)
                .ok()
                .filter(|n| *n < 4096)
        };
        Some(Self {
            to: offset(store.index)?,
            from: offset(j)?,
            dst: store.region.0 as Reg,
            src: src.0 as Reg,
            len: header.length as Reg,
        })
    }

    fn prefix(self) -> [Insn; Self::WORDS] {
        use Insn::*;
        [
            Mov(9, self.len),
            Movz(10, 16),
            Addi(11, self.src, self.from),
            Addi(12, self.dst, self.to),
            Jump(16),
            LoadPair(13, 14, 11),
            StorePair(13, 14, 12),
            Subi(9, 9, 16),
            Cmp(9, 10),
            RepeatHs(16),
            Sub(8, self.len, 9),
        ]
    }

    pub(super) fn lower(self, code: &mut Vec<Insn>) {
        let prefix = self.prefix();
        if matches!(code[..], [Insn::Movz(8, 0), Insn::Jump(_), ..])
            && code.len() - 1 + prefix.len() <= 1024
        {
            code.splice(..1, prefix);
        }
    }

    pub(crate) fn inspect(code: &[Insn]) -> Option<(Self, usize)> {
        use Insn::*;
        let [Mov(9, len), _, Addi(11, src, from), Addi(12, dst, to), ..] = *code else {
            return None;
        };
        let block = Self {
            src,
            dst,
            len,
            to,
            from,
        };
        let prefix = block.prefix();
        code.starts_with(&prefix).then_some((block, prefix.len()))
    }
}
