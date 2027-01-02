mod elf;
mod macho;

use std::borrow::Cow;
use std::collections::BTreeMap;

pub(crate) fn local_label(name: &str) -> Option<String> {
    let id = name.strip_prefix("pel_local.")?;
    let Some((base, args)) = id.split_once('.') else {
        return (!id.is_empty()).then(|| format!("pel_local_{id}"));
    };
    if base.is_empty()
        || !args.split('.').all(|s| {
            matches!(
                s,
                "8" | "16" | "32" | "64" | "bool" | "i8" | "i16" | "i32" | "i64"
            )
        })
    {
        return None;
    }
    Some(format!(
        "pel_instance_{}_{base}_{}",
        base.len(),
        args.replace('.', "_")
    ))
}

fn label(name: &str) -> Cow<'_, str> {
    local_label(name).map_or(Cow::Borrowed(name), Cow::Owned)
}

#[derive(Default)]
pub struct Object {
    pub text: Vec<u8>,
    pub data: Vec<u8>,
    pub functions: Vec<Symbol>,
    pub constants: Vec<Symbol>,
    pub relocations: Vec<Relocation>,
}

pub struct Symbol {
    pub name: String,
    pub offset: usize,
    pub size: usize,
    pub public: bool,
}

pub struct Relocation {
    pub offset: usize,
    pub name: String,
    pub kind: Kind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Branch26,
    Page21,
    PageOff12,
    CodePage21,
    CodePageOff12,
}

type Result<T> = std::result::Result<T, String>;

const UNDEFINED: u8 = 0;
const TEXT: u8 = 1;
const DATA: u8 = 2;

struct Entry<'a> {
    name: Cow<'a, str>,
    hidden: bool,
    section: u8,
    offset: usize,
    size: usize,
}

struct Table<'a> {
    symbols: Vec<Entry<'a>>,
    locals: usize,
    defined: usize,
    relocations: Vec<(&'a Relocation, usize)>,
}

impl Object {
    pub fn encode(&self, linux: bool) -> Result<Vec<u8>> {
        self.encode_group(linux, 0)
    }

    pub fn encode_writable(&self, linux: bool) -> Result<Vec<u8>> {
        self.write(linux, 0, true)
    }

    pub(crate) fn encode_group(&self, linux: bool, shared: usize) -> Result<Vec<u8>> {
        self.write(linux, shared, false)
    }

    fn write(&self, linux: bool, shared: usize, writable: bool) -> Result<Vec<u8>> {
        let table = self.table(shared)?;
        if linux {
            elf::encode(self, &table, writable)
        } else {
            macho::encode(self, &table, writable)
        }
    }

    fn functions_in_order(&self) -> Result<Vec<&Symbol>> {
        let mut functions: Vec<_> = self.functions.iter().collect();
        functions.sort_unstable_by_key(|f| f.offset);
        let mut end = 0;
        for f in &functions {
            if f.offset != end || f.size == 0 || f.size % 4 != 0 || f.size > self.text.len() - end {
                return Err(format!("invalid text extent for '{}'", f.name));
            }
            end += f.size;
        }
        if end != self.text.len() {
            return Err("function symbols must cover the text section".into());
        }

        Ok(functions)
    }

    fn table(&self, shared: usize) -> Result<Table<'_>> {
        let mut functions = self.functions_in_order()?;
        let end = functions.get(shared).map_or(self.text.len(), |s| s.offset);
        let global = |s: &&Symbol| s.public || s.offset < end;
        functions.sort_by_key(global);
        let locals = self.constants.len() + functions.partition_point(|s| !global(s));
        let constants = self.constants.iter().map(|s| (DATA, s));
        let mut symbols = Vec::new();
        let mut names = BTreeMap::new();
        for (section, s) in constants.chain(functions.into_iter().map(|f| (TEXT, f))) {
            if section == DATA
                && (s.public || s.offset > self.data.len() || s.size > self.data.len() - s.offset)
            {
                return Err(format!("invalid local constant '{}'", s.name));
            }
            if names.insert(s.name.as_str(), symbols.len()).is_some() {
                return Err(format!("duplicate object symbol '{}'", s.name));
            }
            symbols.push(Entry {
                name: label(&s.name),
                hidden: section == TEXT && !s.public && s.offset < end,
                section,
                offset: s.offset,
                size: s.size,
            });
        }
        let defined = symbols.len();

        let mut sites: Vec<_> = self.relocations.iter().collect();
        sites.sort_unstable_by_key(|r| r.offset);
        let mut relocations = Vec::with_capacity(sites.len());
        let mut previous = None;
        for r in sites {
            let at = r.offset;
            if at % 4 != 0 || at >= self.text.len() || previous == Some(at) {
                return Err(format!("invalid relocation offset {at}"));
            }
            previous = Some(at);
            let word = u32::from_le_bytes(self.text[at..at + 4].try_into().unwrap());
            let valid = match r.kind {
                Kind::Branch26 => matches!(word, 0x94000000 | 0x14000000),
                Kind::Page21 | Kind::CodePage21 => word & !31 == 0x90000000,
                Kind::PageOff12 | Kind::CodePageOff12 => word & !1023 == 0x91000000,
            };
            if !valid {
                return Err(format!("expected a zero-addend {:?} at byte {at}", r.kind));
            }
            let target = *names.entry(&r.name).or_insert_with(|| {
                symbols.push(Entry {
                    name: label(&r.name),
                    hidden: false,
                    section: UNDEFINED,
                    offset: 0,
                    size: 0,
                });
                symbols.len() - 1
            });
            match (r.kind, symbols[target].section) {
                (Kind::Branch26, TEXT | UNDEFINED)
                | (Kind::Page21 | Kind::PageOff12, DATA)
                | (Kind::CodePage21 | Kind::CodePageOff12, TEXT) => relocations.push((r, target)),
                _ => return Err(format!("invalid {:?} target '{}'", r.kind, r.name)),
            }
        }
        let mut emitted = std::collections::BTreeSet::new();
        if symbols
            .iter()
            .any(|s| s.name.is_empty() || s.name.contains('\0') || !emitted.insert(s.name.as_ref()))
        {
            return Err("invalid object symbol name".into());
        }
        Ok(Table {
            symbols,
            locals,
            defined,
            relocations,
        })
    }
}

fn narrow(value: usize) -> Result<u32> {
    u32::try_from(value).map_err(|_| "object field exceeds 32 bits".into())
}

#[derive(Default)]
struct Bytes(Vec<u8>);

impl Bytes {
    fn halves(&mut self, words: &[u16]) {
        for w in words {
            self.0.extend(w.to_le_bytes());
        }
    }

    fn words(&mut self, words: &[u32]) {
        for w in words {
            self.0.extend(w.to_le_bytes());
        }
    }

    fn wide(&mut self, words: &[usize]) {
        for &w in words {
            self.0.extend((w as u64).to_le_bytes());
        }
    }

    fn align(&mut self) {
        self.0.resize(self.0.len().next_multiple_of(8), 0);
    }

    fn string(&mut self, name: &str) -> Result<u32> {
        let start = narrow(self.0.len())?;
        self.0.extend(name.as_bytes());
        self.0.push(0);
        Ok(start)
    }
}
