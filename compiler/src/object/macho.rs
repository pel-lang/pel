use super::{narrow, Bytes, Kind, Object, Result, Table, DATA, UNDEFINED};

const HEADER: usize = 32;
const SEGMENT: usize = 72 + 2 * 80;
const COMMANDS: usize = SEGMENT + 24 + 24 + 80;
const TEXT_OFFSET: usize = HEADER + COMMANDS;

fn section(out: &mut Bytes, segment: &str, name: &str, address: usize, size: usize) -> Result<()> {
    let start = out.0.len();
    out.0.extend(name.as_bytes());
    out.0.resize(start + 16, 0);
    out.0.extend(segment.as_bytes());
    out.0.resize(start + 32, 0);
    out.wide(&[address, size]);
    out.words(&[narrow(TEXT_OFFSET + address)?]);
    Ok(())
}

pub(super) fn encode(object: &Object, table: &Table<'_>, writable: bool) -> Result<Vec<u8>> {
    let data = object.text.len().next_multiple_of(8);
    let size = data + object.data.len();
    let relocations = narrow(TEXT_OFFSET + size.next_multiple_of(8))?;
    let symbols = narrow(relocations as usize + table.relocations.len() * 8)?;
    let strings = narrow(symbols as usize + table.symbols.len() * 16)?;
    let mut names = Bytes(vec![0]);
    let mut entries = Bytes::default();
    for (i, s) in table.symbols.iter().enumerate() {
        let kind = if s.section == UNDEFINED { 0 } else { 0x0e };
        let base = if s.section == DATA { data } else { 0 };
        entries.words(&[names.string(&format!("_{}", s.name))?]);
        entries.0.extend([
            kind | (u8::from(s.hidden) << 4) | u8::from(i >= table.locals),
            s.section,
            0,
            0,
        ]);
        entries.wide(&[base + s.offset]);
    }
    names.align();

    let nsyms = narrow(table.symbols.len())?;
    let locals = narrow(table.locals)?;
    let defined = narrow(table.defined)?;
    let nreloc = narrow(table.relocations.len())?;
    let mut out = Bytes::default();
    out.words(&[0xfeedfacf, 0x0100000c, 0, 1, 4, COMMANDS as u32, 0x2000, 0]);
    out.words(&[0x19, SEGMENT as u32, 0, 0, 0, 0]);
    out.wide(&[0, size, TEXT_OFFSET, size]);
    out.words(&[7, 7, 2, 0]);
    section(&mut out, "__TEXT", "__text", 0, object.text.len())?;
    out.words(&[
        2,
        if nreloc == 0 { 0 } else { relocations },
        nreloc,
        0x80000400,
        0,
        0,
        0,
    ]);
    let (segment, name) = if writable {
        ("__DATA", "__data")
    } else {
        ("__TEXT", "__const")
    };
    section(&mut out, segment, name, data, object.data.len())?;
    out.words(&[3, 0, 0, 0, 0, 0, 0]);
    out.words(&[0x32, 24, 1, 11 << 16, 0, 0]);
    out.words(&[2, 24, symbols, nsyms, strings, narrow(names.0.len())?]);
    out.words(&[
        0xb,
        80,
        0,
        locals,
        locals,
        defined - locals,
        defined,
        nsyms - defined,
    ]);
    out.words(&[0; 12]);
    debug_assert_eq!(out.0.len(), TEXT_OFFSET);

    out.0.extend(&object.text);
    out.align();
    out.0.extend(&object.data);
    out.align();
    for &(r, target) in table.relocations.iter().rev() {
        if target >= 1 << 24 || r.offset > i32::MAX as usize {
            return Err("Mach-O relocation out of range".into());
        }
        let (kind, relative) = match r.kind {
            Kind::Branch26 => (2, 1),
            Kind::Page21 | Kind::CodePage21 => (3, 1),
            Kind::PageOff12 | Kind::CodePageOff12 => (4, 0),
        };
        let flags = (kind << 28) | (1 << 27) | (2 << 25) | (relative << 24);
        out.words(&[r.offset as u32, flags | target as u32]);
    }
    out.0.extend(entries.0);
    out.0.extend(names.0);
    Ok(out.0)
}
