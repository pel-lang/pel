use super::{narrow, Bytes, Kind, Object, Result, Table, DATA, TEXT};

const SYMTAB: u32 = 4;
const STRTAB: u32 = 5;

#[derive(Default)]
struct Section {
    name: u32,
    kind: u32,
    flags: usize,
    offset: usize,
    size: usize,
    link: u32,
    info: u32,
    align: usize,
    stride: usize,
}

pub(super) fn encode(object: &Object, table: &Table<'_>, writable: bool) -> Result<Vec<u8>> {
    let mut names = Bytes(vec![0]);
    let mut symbols = Bytes(vec![0; 24]);
    for (section, name, bytes) in [(TEXT, "$x", &object.text), (DATA, "$d", &object.data)] {
        if !bytes.is_empty() {
            symbols.words(&[names.string(name)?]);
            symbols.0.extend([0, 0, section, 0]);
            symbols.wide(&[0, 0]);
        }
    }
    let first = symbols.0.len() / 24;
    for (i, s) in table.symbols.iter().enumerate() {
        let kind = if s.section == DATA { 1 } else { 2 };
        let binding = u8::from(i >= table.locals) << 4;
        symbols.words(&[names.string(&s.name)?]);
        symbols
            .0
            .extend([binding | kind, if s.hidden { 2 } else { 0 }, s.section, 0]);
        symbols.wide(&[s.offset, s.size]);
    }

    let mut out = Bytes(vec![0; 64]);
    let text = out.0.len();
    out.0.extend(&object.text);
    out.align();
    let data = out.0.len();
    out.0.extend(&object.data);
    out.align();
    let rela = out.0.len();
    for &(r, target) in &table.relocations {
        let kind = match r.kind {
            Kind::Branch26 if object.text[r.offset + 3] == 0x14 => 282,
            Kind::Branch26 => 283,
            Kind::Page21 | Kind::CodePage21 => 275,
            Kind::PageOff12 | Kind::CodePageOff12 => 277,
        };
        out.wide(&[r.offset]);
        out.words(&[kind, narrow(first + target)?]);
        out.wide(&[0]);
    }
    let symtab = out.0.len();
    out.0.extend(symbols.0);
    let strtab = out.0.len();
    let mut sections = [
        Section::default(),
        Section {
            name: names.string(".text")?,
            kind: 1,
            flags: 6,
            offset: text,
            size: object.text.len(),
            align: 4,
            ..Section::default()
        },
        Section {
            name: names.string(if writable { ".data" } else { ".rodata" })?,
            kind: 1,
            flags: if writable { 3 } else { 2 },
            offset: data,
            size: object.data.len(),
            align: 8,
            ..Section::default()
        },
        Section {
            name: names.string(".rela.text")?,
            kind: 4,
            flags: 0x40,
            offset: rela,
            size: symtab - rela,
            link: SYMTAB,
            info: TEXT.into(),
            align: 8,
            stride: 24,
        },
        Section {
            name: names.string(".symtab")?,
            kind: 2,
            offset: symtab,
            size: strtab - symtab,
            link: STRTAB,
            info: narrow(first + table.locals)?,
            align: 8,
            stride: 24,
            ..Section::default()
        },
        Section {
            name: names.string(".strtab")?,
            kind: 3,
            offset: strtab,
            align: 1,
            ..Section::default()
        },
        Section {
            name: names.string(".note.GNU-stack")?,
            kind: 1,
            offset: strtab,
            align: 1,
            ..Section::default()
        },
    ];
    sections[STRTAB as usize].size = names.0.len();
    out.0.extend(names.0);
    out.align();

    let mut header = Bytes::default();
    header.0.extend(b"\x7fELF\x02\x01\x01");
    header.0.resize(16, 0);
    header.halves(&[1, 183]);
    header.words(&[1]);
    header.wide(&[0, 0, out.0.len()]);
    header.words(&[0]);
    header.halves(&[64, 0, 0, 64, sections.len() as u16, STRTAB as u16]);
    out.0[..64].copy_from_slice(&header.0);
    for s in sections {
        out.words(&[s.name, s.kind]);
        out.wide(&[s.flags, 0, s.offset, s.size]);
        out.words(&[s.link, s.info]);
        out.wide(&[s.align, s.stride]);
    }
    Ok(out.0)
}
