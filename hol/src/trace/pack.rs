use crate::term::Name;
use std::collections::HashMap;

const OPS: [(&str, &str); 27] = [
    ("begin", "-"),
    ("tv", "y w"),
    ("ta", "y w y*"),
    ("v", "t x y"),
    ("c", "t w y"),
    ("b", "t n y"),
    ("a", "t t t"),
    ("l", "t y t"),
    ("REFL", "s t"),
    ("TRANS", "s s s"),
    ("COMB", "s s s"),
    ("ABS", "s t s"),
    ("BETA", "s t"),
    ("ASSUME", "s t"),
    ("EQMP", "s s s"),
    ("DEDUCT", "s s s"),
    ("SEALED", "s u"),
    ("INST", "s s t*"),
    ("INSTTYPE", "s s wy*"),
    ("DEF", "s w"),
    ("NAMED", "s w"),
    ("AXIOM", "s w"),
    ("ABSREP", "s w"),
    ("REPABS", "s w"),
    ("COMPUTE", "s n*"),
    ("seal", "- i s"),
    ("raw", "-"),
];

fn class(kind: u8) -> Option<usize> {
    b"yts".iter().position(|&c| c == kind)
}

#[derive(Default)]
pub struct Names {
    index: HashMap<String, usize>,
    pub list: Vec<String>,
}

impl Names {
    pub fn of(&mut self, name: &str) -> usize {
        if let Some(&n) = self.index.get(name) {
            return n;
        }
        self.index.insert(name.into(), self.list.len());
        self.list.push(name.into());
        self.list.len() - 1
    }
}

pub fn number(out: &mut Vec<u8>, mut n: usize) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

pub struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn byte(&mut self) -> Option<u8> {
        let (&first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(first)
    }

    pub fn number(&mut self) -> Option<usize> {
        let (mut n, mut shift) = (0usize, 0);
        loop {
            let byte = self.byte()?;
            n |= usize::from(byte & 127).checked_shl(shift)?;
            if byte < 128 {
                return Some(n);
            }
            shift += 7;
        }
    }

    pub fn bytes(&mut self, size: usize) -> Option<&'a [u8]> {
        let (head, rest) = (self.0.get(..size)?, self.0.get(size..)?);
        self.0 = rest;
        Some(head)
    }

    pub fn text(&mut self) -> Option<&'a str> {
        let size = self.number()?;
        std::str::from_utf8(self.bytes(size)?).ok()
    }
}

pub fn text(out: &mut Vec<u8>, text: &str) {
    number(out, text.len());
    out.extend(text.as_bytes());
}

fn shape(op: usize) -> (u8, &'static str) {
    let (kind, args) = OPS[op].1.split_at(1);
    (kind.as_bytes()[0], args.trim_start())
}

pub fn pack<'a>(
    block: &'a str,
    names: &mut Names,
    long: impl Fn(&'a str) -> Option<&'a str>,
    mut uses: impl FnMut(usize) -> usize,
) -> Option<Vec<u8>> {
    let ops: HashMap<&str, usize> = OPS.iter().enumerate().map(|(i, (name, _))| (*name, i)).collect();
    let mut out = Vec::with_capacity(block.len() / 4);
    let mut counts = [0usize; 3];
    for line in block.lines() {
        let mut words = line.split(' ');
        let op = *ops.get(words.next()?)?;
        let (kind, args) = shape(op);
        out.push(op as u8);
        let mut one = |out: &mut Vec<u8>, kind: u8, word: &'a str| -> Option<()> {
            if matches!(kind, b'w' | b'x') {
                number(out, names.of(if kind == b'x' { long(word)? } else { word }));
                return Some(());
            }
            let n = word.parse::<usize>().ok().filter(|n| n.to_string() == word)?;
            match (kind, class(kind)) {
                (b'i', _) => {}
                (b'u', _) => number(out, uses(n)),
                (_, Some(c)) => number(out, counts[c].checked_sub(n + 1)?),
                _ => number(out, n),
            }
            Some(())
        };
        for arg in args.split(' ').filter(|a| !a.is_empty()) {
            let Some(group) = arg.strip_suffix('*') else {
                one(&mut out, arg.as_bytes()[0], words.next()?)?;
                continue;
            };
            let rest = words.by_ref().collect::<Vec<_>>();
            if rest.len() % group.len() != 0 {
                return None;
            }
            number(&mut out, rest.len());
            for (word, kind) in rest.iter().zip(group.bytes().cycle()) {
                one(&mut out, kind, word)?;
            }
        }
        if words.next().is_some() {
            return None;
        }
        if let Some(c) = class(kind) {
            counts[c] += 1;
        }
    }
    Some(out)
}

pub fn unpack(
    body: &[u8],
    names: &[&str],
    variables: &[Name],
    uses: &[usize],
    id: usize,
    out: &mut String,
) -> Option<()> {
    let mut read = Reader(body);
    let mut counts = [0usize; 3];
    while !read.0.is_empty() {
        let op = usize::from(read.byte()?);
        let (kind, args) = OPS.get(op).map(|_| shape(op))?;
        out.push_str(OPS[op].0);
        let mut one = |read: &mut Reader, kind: u8| -> Option<()> {
            if matches!(kind, b'w' | b'x') {
                let n = read.number()?;
                out.push(' ');
                out.push_str(if kind == b'x' { variables.get(n)? } else { names.get(n)? });
                return Some(());
            }
            let n = match (kind, class(kind)) {
                (b'i', _) => id,
                (b'u', _) => *uses.get(read.number()?)?,
                (_, Some(c)) => counts[c].checked_sub(read.number()?)?.checked_sub(1)?,
                _ => read.number()?,
            };
            super::argument(out, n);
            Some(())
        };
        for arg in args.split(' ').filter(|a| !a.is_empty()) {
            let Some(group) = arg.strip_suffix('*') else {
                one(&mut read, arg.as_bytes()[0])?;
                continue;
            };
            let count = read.number()?;
            for kind in group.bytes().cycle().take(count) {
                one(&mut read, kind)?;
            }
        }
        out.push('\n');
        if let Some(c) = class(kind) {
            counts[c] += 1;
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const BLOCK: &str = "begin\ntv 'a\nta num\nta fun 1 0\nv x 1\nc f 2\na 1 0\nREFL 2\nSEALED 41\nSEALED 7\n\
        TRANS 0 1\nINST 3 0 2 1 1\nINSTTYPE 4 'a 1\nNAMED add_zero\nCOMPUTE 2 1 0 0 0\nseal 90 5\n";

    #[test]
    fn a_moved_block_only_changes_its_references() {
        let mut names = Names::default();
        let mut old = vec![];
        let body = pack(BLOCK, &mut names, Some, |id| {
            old.push(id);
            old.len() - 1
        })
        .unwrap();
        assert_eq!(old, [41, 7]);
        let list = names.list.iter().map(String::as_str).collect::<Vec<_>>();
        let plain = list.iter().map(|&n| n.into()).collect::<Vec<Name>>();
        let mut same = String::new();
        unpack(&body, &list, &plain, &[41, 7], 90, &mut same).unwrap();
        assert_eq!(same, BLOCK);
        let mut moved = String::new();
        unpack(&body, &list, &plain, &[3, 12], 100, &mut moved).unwrap();
        let expected = BLOCK.replace("SEALED 41", "SEALED 3").replace("SEALED 7", "SEALED 12");
        assert_eq!(moved, expected.replace("seal 90", "seal 100"));
        assert!(body.len() * 3 < BLOCK.len());
    }

    #[test]
    fn unknown_or_damaged_blocks_are_refused() {
        let mut names = Names::default();
        for text in ["begin\nNEW 1\n", "begin\nREFL 0\n", "begin\ntv\n", "begin\ntv a b\n", "seal 01 0\n"] {
            assert!(pack(text, &mut names, Some, |id| id).is_none(), "{text}");
        }
        let body = pack(BLOCK, &mut names, Some, |_| 0).unwrap();
        let list = names.list.iter().map(String::as_str).collect::<Vec<_>>();
        let plain = list.iter().map(|&n| n.into()).collect::<Vec<Name>>();
        for at in 0..body.len() {
            for bit in 0..8 {
                let mut bad = body.clone();
                bad[at] ^= 1 << bit;
                let _ = unpack(&bad, &list, &plain, &[1], 2, &mut String::new());
            }
            let _ = unpack(&body[..at], &list, &plain, &[1], 2, &mut String::new());
        }
        assert!(unpack(&body, &list, &plain, &[], 2, &mut String::new()).is_none());
    }
}
