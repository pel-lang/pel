use std::cmp::Reverse;
use std::collections::HashMap;
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

type Result<T> = std::result::Result<T, ()>;

struct Row<'a> {
    name: &'a [u8],
    before: u64,
    after: u64,
}

#[derive(Default)]
struct Table<'a> {
    indices: HashMap<&'a [u8], usize>,
    rows: Vec<Row<'a>>,
}

fn half(data: &[u8], at: usize) -> usize {
    u16::from_le_bytes(data[at..at + 2].try_into().unwrap()) as usize
}

fn word(data: &[u8], at: usize) -> usize {
    u32::from_le_bytes(data[at..at + 4].try_into().unwrap()) as usize
}

fn wide(data: &[u8], at: usize) -> usize {
    u64::from_le_bytes(data[at..at + 8].try_into().unwrap()) as usize
}

fn span(data: &[u8], offset: usize, len: usize) -> Result<&[u8]> {
    data.get(offset..offset.checked_add(len).ok_or(())?)
        .ok_or(())
}

fn contents<'a>(data: &'a [u8], section: &[u8]) -> Result<&'a [u8]> {
    span(data, wide(section, 24), wide(section, 32))
}

impl<'a> Table<'a> {
    fn record(&mut self, names: &'a [u8], start: usize, size: u64, second: bool) -> Result<()> {
        let suffix = names.get(start..).ok_or(())?;
        let end = suffix.iter().position(|&c| c == 0).ok_or(())?;
        let name = &suffix[..end];
        if name.is_empty() || name.iter().any(|&c| !(32..=126).contains(&c)) {
            return Err(());
        }
        let rows = &mut self.rows;
        let i = *self.indices.entry(name).or_insert_with(|| {
            let id = rows.len();
            rows.push(Row {
                name,
                before: 0,
                after: 0,
            });
            id
        });
        let slot = if second {
            &mut rows[i].after
        } else {
            &mut rows[i].before
        };
        *slot = slot.checked_add(size).ok_or(())?;
        Ok(())
    }

    fn add(&mut self, file: &'a [u8], second: bool) -> Result<()> {
        if file.len() < 64
            || !file.starts_with(b"\x7fELF\x02\x01\x01")
            || half(file, 16) != 1
            || half(file, 18) != 183
            || word(file, 20) != 1
            || half(file, 52) != 64
            || half(file, 58) != 64
        {
            return Err(());
        }
        let count = half(file, 60);
        let start = wide(file, 40);
        if count == 0 || start < 64 {
            return Err(());
        }
        let headers = span(file, start, count * 64)?;
        for h in headers.chunks_exact(64).filter(|h| word(h, 4) == 2) {
            let symbols = contents(file, h)?;
            if wide(h, 56) != 24 || symbols.len() % 24 != 0 {
                return Err(());
            }
            let strings = span(headers, word(h, 40) * 64, 64)?;
            if word(strings, 4) != 3 {
                return Err(());
            }
            let names = contents(file, strings)?;
            self.indices
                .try_reserve(symbols.len() / 24)
                .map_err(|_| ())?;
            self.rows.try_reserve(symbols.len() / 24).map_err(|_| ())?;
            for symbol in symbols.chunks_exact(24) {
                let id = half(symbol, 6);
                if symbol[4] & 15 != 2 || !(1..0xff00).contains(&id) {
                    continue;
                }
                let section = span(headers, id * 64, 64)?;
                if wide(section, 8) & 4 == 0 {
                    continue;
                }
                if word(section, 4) != 1 {
                    return Err(());
                }
                let code = contents(file, section)?;
                let size = wide(symbol, 16);
                span(code, wide(symbol, 8), size)?;
                self.record(names, word(symbol, 0), size as u64, second)?;
            }
        }
        Ok(())
    }

    fn report(self) -> Result<()> {
        let mut rows = self.rows;
        drop(self.indices);
        rows.sort_by_key(|row| Reverse(row.before.abs_diff(row.after)));
        let mut output = Vec::new();
        output
            .try_reserve(rows.len().checked_mul(32).ok_or(())?)
            .map_err(|_| ())?;
        output.extend_from_slice(b"before\tafter\tname\n");
        for row in rows {
            write!(output, "{}\t{}\t", row.before, row.after).map_err(|_| ())?;
            output.extend_from_slice(row.name);
            output.push(b'\n');
        }
        let mut sink = io::stdout().lock();
        for chunk in output.chunks(65536) {
            sink.write_all(chunk).map_err(|_| ())?;
        }
        sink.flush().map_err(|_| ())
    }
}

fn compare(before: &Path, after: &Path) -> Result<()> {
    let a = fs::read(before).map_err(|_| ())?;
    let mut table = Table::default();
    table.add(&a, false)?;
    let b = fs::read(after).map_err(|_| ())?;
    table.add(&b, true)?;
    table.report()
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() != 2 {
        let _ = io::stderr().write_all(b"usage: size_diff BEFORE.o AFTER.o\n");
        return ExitCode::FAILURE;
    }
    if compare(Path::new(&args[0]), Path::new(&args[1])).is_ok() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
