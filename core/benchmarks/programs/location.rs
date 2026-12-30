mod lines;
use lines::positions;
use std::fs::read;
use std::io::{self, Write};

const MAGIC: u64 = 0x3158494c;
const BLOCK: usize = 65536;
const LANES: usize = 8;
const HEADER: usize = 16;

enum Failure {
    System,
    Invalid(&'static [u8]),
}

impl From<io::Error> for Failure {
    fn from(_: io::Error) -> Self {
        Self::System
    }
}

use Failure::{Invalid, System};

fn word(data: &[u8]) -> u64 {
    u64::from_le_bytes(data[..8].try_into().unwrap())
}

fn make_index(data: &[u8]) -> Result<Vec<u64>, Failure> {
    let count = data.iter().filter(|&&b| b == b'\n').count();
    let mut out = Vec::new();
    out.try_reserve_exact(count + 3).map_err(|_| System)?;
    out.extend([MAGIC, data.len() as u64, 0]);
    for (i, &byte) in data.iter().enumerate() {
        if byte == b'\n' {
            out.push((i + 1) as u64);
        }
    }
    Ok(out)
}

fn bitmap_index(data: &[u8]) -> Result<Vec<u64>, Failure> {
    let mut out = Vec::with_capacity(1024);
    out.extend([MAGIC, data.len() as u64, 0]);
    let mut chunks = data.chunks_exact(64);
    let mut base = 0;
    for part in &mut chunks {
        let mut found = positions(part.try_into().unwrap());
        if found != 0 {
            out.try_reserve(64).map_err(|_| System)?;
            while found != 0 {
                out.push(base + found.trailing_zeros() as u64 + 1);
                found &= found - 1;
            }
        }
        base += 64;
    }
    out.try_reserve(chunks.remainder().len())
        .map_err(|_| System)?;
    for &byte in chunks.remainder() {
        base += 1;
        if byte == b'\n' {
            out.push(base);
        }
    }
    Ok(out)
}

#[inline]
fn last_start(starts: &[u64], offset: u64) -> usize {
    let mut at = 0;
    let mut width = starts.len();
    while width > 1 {
        let half = width / 2;
        let next = at + half;
        let marker = unsafe { *starts.get_unchecked(next) };
        at = if marker <= offset { next } else { at };
        width -= half;
    }
    at
}

fn locations(index: &[u8], requests: &[u8]) -> Result<Vec<u64>, Failure> {
    if index.len() < HEADER + 8 || index.len() % 8 != 0 || word(index) != MAGIC {
        return Err(Invalid(b"invalid index\n"));
    }
    let size = word(&index[8..]);
    if size > i64::MAX as u64 {
        return Err(Invalid(b"invalid index\n"));
    }
    let fallback;
    let starts = match unsafe { index[HEADER..].align_to::<u64>() } {
        ([], starts, []) => starts,
        _ => {
            fallback = index[HEADER..]
                .chunks_exact(8)
                .map(word)
                .collect::<Vec<_>>();
            &fallback
        }
    };
    let mut out = Vec::new();
    out.try_reserve_exact(requests.len() / 4)
        .map_err(|_| System)?;
    if starts[0] != 0 || !starts.is_sorted() || starts[starts.len() - 1] > size {
        return Err(Invalid(b"invalid index\n"));
    }
    if requests.len() % 8 != 0 {
        return Err(Invalid(b"incomplete offset\n"));
    }
    if cfg!(scalar) {
        for block in requests.chunks_exact(8) {
            let offset = word(block);
            if offset > size {
                return Err(Invalid(b"offset outside source\n"));
            }
            let at = last_start(starts, offset);
            out.extend([at as u64 + 1, offset - starts[at] + 1]);
        }
        return Ok(out);
    }
    let shift = (u64::BITS - size.leading_zeros()).saturating_sub(15);
    let buckets = if cfg!(directory) {
        (size >> shift) as usize + 1
    } else {
        0
    };
    let mut base = Vec::new();
    base.try_reserve_exact(buckets).map_err(|_| System)?;
    let mut last = 0;
    let mut span = if cfg!(directory) { 1 } else { starts.len() };
    base.extend((0..buckets).map(|b| {
        let lo = last;
        while last + 1 < starts.len() && starts[last + 1] >> shift == b as u64 {
            last += 1;
        }
        span = span.max(last - lo + 1);
        lo
    }));
    let words = requests.len() / 4;
    let mut answers = out.spare_capacity_mut()[..words].chunks_exact_mut(2 * LANES);
    let mut groups = requests.chunks_exact(8 * LANES);
    for (group, result) in groups.by_ref().zip(answers.by_ref()) {
        let mut offsets = [0; LANES];
        let mut at = [0; LANES];
        for (k, block) in group.chunks_exact(8).enumerate() {
            let offset = word(block);
            if offset > size {
                return Err(Invalid(b"offset outside source\n"));
            }
            offsets[k] = offset;
            if cfg!(directory) {
                let lo = base[(offset >> shift) as usize];
                at[k] = lo.min(starts.len() - span);
            }
        }
        let mut width = span;
        while width > 1 {
            let half = width / 2;
            for k in 0..LANES {
                let next = at[k] + half;
                let marker = unsafe { *starts.get_unchecked(next) };
                at[k] = if marker <= offsets[k] { next } else { at[k] };
            }
            width -= half;
        }
        for k in 0..LANES {
            result[2 * k].write(at[k] as u64 + 1);
            let start = unsafe { *starts.get_unchecked(at[k]) };
            result[2 * k + 1].write(offsets[k] - start + 1);
        }
    }
    let tail = answers.into_remainder().chunks_exact_mut(2);
    for (block, pair) in groups.remainder().chunks_exact(8).zip(tail) {
        let offset = word(block);
        if offset > size {
            return Err(Invalid(b"offset outside source\n"));
        }
        let at = last_start(starts, offset);
        pair[0].write(at as u64 + 1);
        pair[1].write(offset - starts[at] + 1);
    }
    unsafe {
        out.set_len(words);
    }
    Ok(out)
}

fn run() -> Result<(), Failure> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.len() != 2 {
        return Err(Invalid(
            b"usage: location --index SOURCE | location INDEX OFFSETS\n",
        ));
    }
    let result = if args[0] == "--index" {
        let data = read(&args[1])?;
        if cfg!(scalar) {
            make_index(&data)?
        } else {
            bitmap_index(&data)?
        }
    } else {
        locations(&read(&args[0])?, &read(&args[1])?)?
    };
    let bytes = unsafe {
        std::slice::from_raw_parts(
            result.as_ptr().cast::<u8>(),
            std::mem::size_of_val(result.as_slice()),
        )
    };
    let mut output = io::stdout().lock();
    for block in bytes.chunks(BLOCK) {
        output.write_all(block)?;
    }
    output.flush()?;
    Ok(())
}

fn main() {
    if let Err(problem) = run() {
        if let Invalid(message) = problem {
            let _ = io::stderr().lock().write_all(message);
        }
        std::process::exit(1);
    }
}
