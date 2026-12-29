use super::super::{Generated, Input, Scalar, Size};
use crate::model::LONGEST;
use std::collections::BTreeMap;
use std::fmt::{self, Display};

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Argument {
    Word(u64),
    Bool(bool),
    Slice(Cells),
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Cells {
    pub(super) len: u64,
    fill: u64,
    entries: BTreeMap<u64, u64>,
}

impl Cells {
    fn repeated(fill: u64, len: u64, size: Size) -> Result<Self, String> {
        if len >= LONGEST / size.bytes() {
            return Err("a slice must be shorter than 2^63 bytes".into());
        }
        Ok(Self::uniform(fill, len))
    }

    pub(super) fn uniform(fill: u64, len: u64) -> Self {
        Self {
            len,
            fill,
            entries: BTreeMap::new(),
        }
    }

    pub(super) fn get(&self, at: u64) -> Option<u64> {
        (at < self.len).then(|| self.entries.get(&at).copied().unwrap_or(self.fill))
    }

    pub(super) fn resize(&mut self, len: u64) {
        self.len = len;
        self.entries.retain(|&i, _| i < len);
        if len == 0 {
            self.fill = 0;
        }
    }

    pub(super) fn change(&mut self, index: u64, value: u64) -> bool {
        if index >= self.len {
            return false;
        }
        if value == self.fill {
            self.entries.remove(&index);
        } else {
            self.entries.insert(index, value);
        }
        self.entries.len() <= 64
    }

    pub(super) fn read(&self, index: u64, wide: Option<Size>) -> Option<u64> {
        let Some(width) = wide else {
            return self.get(index);
        };
        let mut n = 0;
        for i in 0..width.bytes() {
            n |= self.get(index.checked_add(i)?)? << (8 * i);
        }
        Some(n)
    }
}

impl Display for Argument {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let data = match self {
            Self::Word(n) => return write!(f, "{n}"),
            Self::Bool(b) => return write!(f, "{b}"),
            Self::Slice(data) => data,
        };
        if data.len > 4 && data.entries.is_empty() {
            return write!(f, "[{};{}]", data.fill, data.len);
        }
        if data.len > 8 {
            write!(f, "[{};{};", data.fill, data.len)?;
            for (n, (at, value)) in data.entries.iter().enumerate() {
                if n != 0 {
                    f.write_str(",")?;
                }
                write!(f, "{at}={value}")?;
            }
            return f.write_str("]");
        }
        let values = (0..data.len)
            .filter_map(|i| data.get(i))
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(",");
        write!(f, "[{values}]")
    }
}

impl Argument {
    pub(super) fn scalar(kind: Scalar, n: u64) -> Result<Self, String> {
        if n > kind.most() {
            return Err(format!(
                "expected {} from 0 to {}",
                kind.name(),
                kind.most()
            ));
        }
        Ok(if kind == Scalar::Bool {
            Self::Bool(n == 1)
        } else {
            Self::Word(n)
        })
    }

    fn read(kind: Scalar, text: &str) -> Result<Self, String> {
        if kind == Scalar::Bool {
            return text
                .parse::<bool>()
                .map(Self::Bool)
                .map_err(|_| "expected true or false".into());
        }
        Self::scalar(kind, number(text)?)
    }
}

fn number(text: &str) -> Result<u64, String> {
    let text = text.trim();
    if text.bytes().all(|b| b.is_ascii_digit()) {
        if let Ok(n) = text.parse() {
            return Ok(n);
        }
    }
    Err("expected an unsigned 64-bit decimal number".into())
}

fn slice(text: &str, size: Size) -> Result<Argument, String> {
    let text = text
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or("expected a slice such as [1,2] or [0;64]")?
        .trim();
    let element = |text| {
        let value = number(text)?;
        if u128::from(value) >= size.limit() {
            return Err(format!("{value} does not fit in u{}", 8 * size.bytes()));
        }
        Ok(value)
    };
    let data = if text.is_empty() {
        Cells::repeated(0, 0, size)?
    } else if let Some((value, count)) = text.split_once(';') {
        let (count, changes) = count
            .split_once(';')
            .map_or((count, None), |(n, c)| (n, Some(c)));
        let mut data = Cells::repeated(element(value)?, number(count)?, size)?;
        if let Some(changes) = changes {
            for change in changes.split(',') {
                let (at, value) = change
                    .split_once('=')
                    .ok_or("expected an element such as 5=1")?;
                let at = number(at)?;
                if at >= data.len {
                    return Err("example index outside the slice".into());
                }
                if data.entries.insert(at, element(value)?).is_some() {
                    return Err("duplicate example index".into());
                }
            }
        }
        data
    } else {
        let mut data = Cells::repeated(0, text.split(',').count() as u64, size)?;
        for (i, item) in text.split(',').enumerate() {
            let n = element(item)?;
            if n != 0 {
                data.entries.insert(i as u64, n);
            }
        }
        data
    };
    Ok(Argument::Slice(data))
}

impl Generated {
    pub(super) fn supplied(&self, args: &[&str]) -> Result<Vec<Argument>, String> {
        if args.is_empty() {
            return self.written();
        }
        let mut named = BTreeMap::new();
        for arg in args {
            let (name, value) = arg.split_once('=').ok_or("expected NAME=VALUE")?;
            if named.insert(name, value.trim()).is_some() {
                return Err(format!("duplicate example input '{name}'"));
            }
        }
        let mut values = vec![];
        for param in &self.params {
            let name = param.source();
            let text = named
                .remove(name.as_str())
                .ok_or_else(|| format!("missing example input '{name}'"))?;
            values.push(
                match param {
                    Input::Scalar(w) => Argument::read(w.shape(), text),
                    Input::Slice(s) => slice(text, s.size),
                }
                .map_err(|why| format!("input '{name}': {why}"))?,
            );
        }
        if let Some(name) = named.keys().next() {
            return Err(format!("unknown example input '{name}'"));
        }
        Ok(values)
    }

    pub(in crate::parse::definition) fn written_example(
        &self,
        report: &str,
    ) -> Result<String, String> {
        let inputs = report
            .lines()
            .next()
            .unwrap_or_default()
            .split_whitespace()
            .skip(1)
            .collect::<Vec<_>>();
        let mut entries = vec![];
        let limit = "cannot express this input as a short source example";
        for (param, value) in self.params.iter().zip(self.supplied(&inputs)?) {
            let name = param.source();
            match value {
                Argument::Word(n) if n != 0 => entries.push(format!("{name} == {n}")),
                Argument::Bool(true) => entries.push(format!("{name} == 1")),
                Argument::Slice(data) if data.len != 0 => {
                    entries.push(format!("{name}.len() == {}", data.len));
                    if data.fill == 0 {
                        for (i, n) in data.entries {
                            entries.push(format!("{name}[{i}] == {n}"));
                        }
                    } else if data.len <= 64 {
                        for i in 0..data.len {
                            entries.push(format!("{name}[{i}] == {}", data.get(i).ok_or(limit)?));
                        }
                    } else {
                        return Err(limit.into());
                    }
                }
                _ => (),
            }
        }
        if entries.is_empty() || entries.len() > 64 {
            return Err(limit.into());
        }
        Ok(format!(" example {}", entries.join(", ")))
    }

    fn written(&self) -> Result<Vec<Argument>, String> {
        if self.function.example.is_empty() && !self.params.is_empty() {
            return Err(
                "supply NAME=VALUE for each input or write an example in the source".into(),
            );
        }
        let given = self.function.example()?;
        let find = |slot| {
            given
                .iter()
                .find(|g| g.slot == slot && g.bytes.is_none())
                .map_or(0, |g| g.value)
        };
        let mut slot = 0;
        let mut values = vec![];
        for param in &self.params {
            values.push(match param {
                Input::Scalar(w) => Argument::scalar(w.shape(), find(slot))?,
                Input::Slice(s) => {
                    let mut data = Cells::repeated(0, find(slot + 1), s.size)?;
                    let stride = s.size.bytes();
                    for g in given.iter().filter(|g| g.slot == slot) {
                        let (at, size) =
                            g.bytes.ok_or("expected an element in the source example")?;
                        if size.bytes() > 8 {
                            return Err("expected a word in the source example".into());
                        }
                        for i in 0..size.bytes() {
                            let byte = at.checked_add(i).ok_or("invalid source example offset")?;
                            let index = byte / stride;
                            if index >= data.len {
                                return Err("source example outside the slice".into());
                            }
                            let cell = data.entries.entry(index).or_default();
                            *cell |= ((g.value >> (8 * i)) & 255) << (8 * (byte % stride));
                        }
                    }
                    Argument::Slice(data)
                }
            });
            slot += param.slots();
        }
        Ok(values)
    }
}
