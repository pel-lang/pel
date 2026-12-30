mod lines;
use lines::positions;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Write};
use std::os::unix::ffi::OsStrExt;

#[derive(Default)]
struct Stats {
    count: usize,
    over: usize,
    longest: usize,
    first: usize,
    start: usize,
}

impl Stats {
    #[inline]
    fn finish(&mut self, end: usize, width: usize) {
        let len = end - self.start;
        self.count += 1;
        self.over += usize::from(len > width);
        if len > self.longest {
            self.longest = len;
            self.first = self.start;
        }
        self.start = end;
    }
}

fn run() -> io::Result<bool> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.len() != 2 || args[1].is_empty() {
        return Ok(false);
    }
    let mut width = 0usize;
    for &byte in args[1].as_bytes() {
        if !byte.is_ascii_digit() {
            return Ok(false);
        }
        let Some(n) = width
            .checked_mul(10)
            .and_then(|n| n.checked_add((byte - b'0') as usize))
        else {
            return Ok(false);
        };
        width = n;
    }
    if args[0].is_empty() {
        return Ok(false);
    }
    let mut reader = BufReader::with_capacity(65536, File::open(&args[0])?);
    let mut stats = Stats::default();
    let mut base = 0;
    loop {
        if cfg!(scalar) {
            let n = reader.skip_until(b'\n')?;
            if n == 0 {
                break;
            }
            base += n;
            stats.finish(base, width);
            continue;
        }
        let data = match reader.fill_buf() {
            Ok(data) => data,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        if data.is_empty() {
            break;
        }
        let mut chunks = data.chunks_exact(64);
        for chunk in &mut chunks {
            let mut found = positions(chunk.try_into().unwrap());
            while found != 0 {
                let after = base + found.trailing_zeros() as usize + 1;
                stats.finish(after, width);
                found &= found - 1;
            }
            base += 64;
        }
        for &byte in chunks.remainder() {
            base += 1;
            if byte == b'\n' {
                stats.finish(base, width);
            }
        }
        let size = data.len();
        reader.consume(size);
    }
    if stats.start < base {
        stats.finish(base, width);
    }
    let mut out = io::stdout().lock();
    writeln!(
        out,
        "{} {} {} {}",
        stats.count, stats.over, stats.longest, stats.first
    )?;
    out.flush()?;
    Ok(true)
}

fn main() {
    std::process::exit(i32::from(!matches!(run(), Ok(true))));
}
