use super::super::{literal, SOURCE};
use super::{items, scan, Entries, Modules, Text};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

mod retained;
pub use retained::Retained;

#[derive(Default)]
pub(super) struct Record {
    pub proof: Origins,
    pub read: Origins,
}

struct Origin {
    input: usize,
    tokens: Range<usize>,
    renamed: BTreeMap<usize, String>,
}

struct Piece {
    end: usize,
    output: Option<Range<usize>>,
}

#[derive(Default)]
pub(super) struct Origins {
    names: HashMap<String, Origin>,
    pieces: BTreeMap<(usize, usize), Piece>,
    pub expanded: usize,
}

fn ordinary(item: &super::Item) -> bool {
    item.kind == "fn" && !item.outside && item.parameters.is_empty()
}

impl Origins {
    pub(super) fn omitted(&mut self, text: &Text, own: &[usize]) {
        for (k, item) in text.items.iter().enumerate() {
            if ordinary(item) && own.binary_search(&k).is_err() {
                let piece = Piece {
                    end: item.tokens.end,
                    output: None,
                };
                self.pieces.insert((text.input, item.tokens.start), piece);
            }
        }
    }

    pub(super) fn add(
        &mut self,
        text: &Text,
        own: &[usize],
        gone: &BTreeSet<usize>,
        changes: &BTreeMap<usize, &str>,
    ) {
        for &k in own {
            let item = &text.items[k];
            if !ordinary(item) || gone.range(item.tokens.clone()).next().is_some() {
                continue;
            }
            let start = item.tokens.start + usize::from(item.public);
            let tokens = start..item.tokens.end;
            let name = changes.get(&item.word()).copied().unwrap_or(item.name);
            let renamed = changes
                .range(tokens.clone())
                .map(|(&at, &word)| (at, word.to_owned()))
                .collect();
            self.names.insert(
                name.to_owned(),
                Origin {
                    input: text.input,
                    tokens,
                    renamed,
                },
            );
        }
    }

    fn finish(mut self, text: String, files: &[&Text]) -> Option<Output> {
        let words = scan(&text).ok()?;
        for item in items(&words).ok()?.iter().filter(|i| ordinary(i)) {
            let Some(origin) = self.names.remove(item.name) else {
                continue;
            };
            let input = files[origin.input];
            let matches = |(a, b): (usize, usize)| {
                let expected = origin
                    .renamed
                    .get(&a)
                    .map_or_else(|| input.word(a), String::as_str);
                expected == words[b].1
            };
            if item.tokens.len() != origin.tokens.len()
                || !origin.tokens.clone().zip(item.tokens.clone()).all(matches)
            {
                continue;
            }
            let first = words[item.tokens.start].2;
            let (_, last, at) = words[item.tokens.end - 1];
            let piece = Piece {
                end: origin.tokens.end,
                output: Some(first..at + last.len()),
            };
            self.pieces
                .insert((origin.input, origin.tokens.start), piece);
        }
        Some(Output {
            text,
            pieces: self.pieces,
            expanded: self.expanded,
        })
    }
}

impl Record {
    pub(super) fn finish(
        self,
        modules: &Modules,
        name: &str,
        proof: &str,
        read: String,
    ) -> Option<Projection> {
        let files = projectable(modules)?;
        Some(Projection {
            focus: Focus::new(&files, name, self.proof, proof)?,
            read: self.read.finish(read, &files)?,
        })
    }
}

fn projectable<'a, 'b>(modules: &'a Modules<'b>) -> Option<Vec<&'a Text<'b>>> {
    let plain = |s: &str| {
        s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    };
    if !modules.declarations.keys().all(|n| plain(n)) {
        return None;
    }
    let mut files = modules.texts.iter().collect::<Vec<_>>();
    files.sort_unstable_by_key(|text| text.input);
    let mut total = 0;
    for text in &files {
        total += text.source.len();
        if total > SOURCE
            || !text.name.is_empty() && !plain(text.name)
            || text.items.iter().any(|item| {
                item.parameters.iter().any(|n| !plain(n))
                    || item.kind == "io" && text.fields(item).iter().any(|n| !plain(n))
            })
        {
            return None;
        }
    }
    Some(files)
}

#[derive(Default)]
pub(in super::super) struct Projection {
    focus: Focus,
    read: Output,
}

#[derive(Default)]
struct Focus {
    sources: Vec<Source>,
    name: String,
    proof: Output,
}

struct Source {
    text: String,
    first: Vec<(usize, usize)>,
}

impl Source {
    fn of(input: &Text) -> Self {
        let mut first = Vec::new();
        let mut previous = 0;
        for (token, &(line, _, _)) in input.tokens.iter().enumerate() {
            if line != previous {
                first.push((line, token));
                previous = line;
            }
        }
        Self {
            text: input.source.to_owned(),
            first,
        }
    }

    fn changes<'a>(&'a self, file: usize, new: &'a str, edits: &mut Vec<Change<'a>>) -> Option<()> {
        if self.text == new {
            return Some(());
        }
        if new.len() > SOURCE {
            return None;
        }
        let mut lines = new.split_inclusive('\n');
        for (index, old) in self.text.split_inclusive('\n').enumerate() {
            let line = lines.next()?;
            if line != old {
                let at = self
                    .first
                    .binary_search_by_key(&(index + 1), |&(n, _)| n)
                    .ok()?;
                changes(file, self.first[at].1, old, line, edits)?;
            }
        }
        lines.next().is_none().then_some(())
    }
}

#[derive(Default)]
pub(crate) struct Isolates {
    source: Option<Source>,
    outputs: BTreeMap<String, Output>,
}

impl Isolates {
    pub(crate) fn record(&mut self, entries: &Entries, name: &str) -> Result<String, String> {
        let mut origins = Origins::default();
        let text = entries.project(name, Some(&mut origins))?;
        if self.source.is_none() && entries.0.texts.len() == 1 && projectable(&entries.0).is_some()
        {
            self.source = Some(Source::of(entries.0.main()));
        }
        if self.source.is_some() {
            if let Some(out) = origins.finish(text.clone(), &[entries.0.main()]) {
                self.outputs.insert(name.to_owned(), out);
            }
        }
        Ok(text)
    }

    pub(crate) fn apply(&self, src: &str) -> Option<BTreeMap<String, String>> {
        let mut edits = Vec::new();
        self.source.as_ref()?.changes(0, src, &mut edits)?;
        self.outputs
            .iter()
            .map(|(name, output)| Some((name.clone(), output.render(&edits)?)))
            .collect()
    }
}

#[derive(Default)]
struct Output {
    text: String,
    pieces: BTreeMap<(usize, usize), Piece>,
    expanded: usize,
}

struct Change<'a> {
    file: usize,
    token: usize,
    gap: bool,
    from: &'a str,
    to: &'a str,
}

fn local_edit(old: &str, new: &str) -> bool {
    let operator = |s: &str| {
        matches!(
            s,
            "+" | "-"
                | "*"
                | "/"
                | "%"
                | "|"
                | "^"
                | "<<"
                | ">>"
                | "=="
                | "!="
                | "<"
                | ">"
                | "<="
                | ">="
                | "&&"
                | "||"
        )
    };
    let quoted = |mark: &str| old.starts_with(mark) && new.starts_with(mark);
    quoted("b\"")
        || quoted("b'")
        || literal::number(old).is_some() && literal::number(new).is_some()
        || operator(old) && operator(new)
}

fn changes<'a>(
    file: usize,
    start: usize,
    old: &'a str,
    new: &'a str,
    out: &mut Vec<Change<'a>>,
) -> Option<()> {
    let a = scan(old).ok()?;
    let b = scan(new).ok()?;
    if a.len() != b.len() {
        return None;
    }
    let (mut left, mut right) = (0, 0);
    for (k, ((_, x, i), (_, y, j))) in a.into_iter().zip(b).enumerate() {
        let token = start + k;
        let from = &old[left..i];
        let to = &new[right..j];
        if from != to {
            let space = |s: &str| !s.is_empty() && s.bytes().all(|c| matches!(c, b' ' | b'\t'));
            if k == 0 || x.is_empty() || !space(from) || !space(to) {
                return None;
            }
            out.push(Change {
                file,
                token,
                gap: true,
                from,
                to,
            });
        }
        if x != y {
            if !local_edit(x, y) {
                return None;
            }
            out.push(Change {
                file,
                token,
                gap: false,
                from: x,
                to: y,
            });
        }
        left = i + x.len();
        right = j + y.len();
    }
    Some(())
}

impl Output {
    fn render(&self, mut edits: &[Change]) -> Option<String> {
        let mut replacements = Vec::new();
        let mut growth = 0;
        while let Some(edit) = edits.first() {
            let (&(file, start), piece) =
                self.pieces.range(..=(edit.file, edit.token)).next_back()?;
            if file != edit.file || edit.token >= piece.end || edit.token == start && edit.gap {
                return None;
            }
            let count = edits.partition_point(|e| e.file == file && e.token < piece.end);
            let (here, rest) = edits.split_at(count);
            edits = rest;
            let Some(piece) = &piece.output else {
                continue;
            };
            let words = scan(&self.text[piece.clone()]).ok()?;
            for edit in here {
                let k = edit.token - start;
                let (_, word, at) = *words.get(k)?;
                let region = if edit.gap {
                    let (_, last, before) = words[k.checked_sub(1)?];
                    piece.start + before + last.len()..piece.start + at
                } else {
                    piece.start + at..piece.start + at + word.len()
                };
                if self.text.get(region.clone())? != edit.from {
                    return None;
                }
                growth += edit.to.len().saturating_sub(edit.from.len());
                replacements.push((region, edit.to));
            }
        }
        if self.text.len().max(self.expanded) + growth > SOURCE {
            return None;
        }
        replacements.sort_unstable_by_key(|(r, _)| r.start);
        let mut out = String::with_capacity(self.text.len() + growth);
        let mut at = 0;
        for (range, replacement) in replacements {
            out.push_str(self.text.get(at..range.start)?);
            out.push_str(replacement);
            at = range.end;
        }
        out.push_str(&self.text[at..]);
        Some(out)
    }
}

impl Focus {
    fn new(files: &[&Text], name: &str, origins: Origins, text: &str) -> Option<Self> {
        Some(Self {
            sources: files.iter().map(|t| Source::of(t)).collect(),
            name: name.into(),
            proof: origins.finish(text.to_owned(), files)?,
        })
    }

    fn edits<'a>(&'a self, src: &'a str, name: &str, used: &[&'a str]) -> Option<Vec<Change<'a>>> {
        if self.name != name || self.sources.len() != used.len() + 1 {
            return None;
        }
        let mut edits = Vec::new();
        for (file, (old, new)) in self
            .sources
            .iter()
            .zip([src].into_iter().chain(used.iter().copied()))
            .enumerate()
        {
            old.changes(file, new, &mut edits)?;
        }
        Some(edits)
    }
}

impl Projection {
    pub(super) fn validated(&self, read: &str) -> bool {
        self.read.text == read
    }

    pub(super) fn apply(&self, src: &str, name: &str, used: &[&str]) -> Option<(String, String)> {
        let edits = self.focus.edits(src, name, used)?;
        Some((self.focus.proof.render(&edits)?, self.read.render(&edits)?))
    }
}

#[cfg(test)]
mod tests {
    use crate::parse::{module, Launch};

    #[test]
    fn reuse_requires_unambiguous_origins_in_both_outputs() {
        let source = "use pair;
            pub fn run(n: usize) -> usize { return pick(n) + 6; }
            fn spare() -> usize { return b\"idle\"; }";
        let file = "fn other() -> usize { return 24; }
            fn pick(n: usize) -> usize { return n + 13; }";
        let mut session = Launch::default();
        let index = module::Imports::new(&[file]);
        let initial = session.select(&index, source, "run", &[file]).unwrap();
        let plan = &session.projection;
        let unused = file.replace("24", "65536");
        let (selected, read) = plan.apply(source, "run", &[&unused]).unwrap();
        assert_eq!(selected, initial);
        assert!(plan.validated(&read));
        let edit = source.replace("+ 6", "-\t128").replace("idle", "busy");
        let imported = unused.replace("n + 13", "n  * 0xFF");
        let (selected, read) = plan.apply(&edit, "run", &[&imported]).unwrap();
        assert_eq!(
            selected,
            module::select(&edit, "run", &[&imported]).unwrap()
        );
        assert!(read.contains("busy") && !selected.contains("busy"));
        assert!(!plan.validated(&read));
        for change in [
            source.replace("pick(n)", "missing(n)"),
            source.replace("n: usize", "m: usize"),
            source.replace("+ 6", "+\n6"),
            source.replace("6;", "6 + 1;"),
            source.replace("6;", "6; // moved\n"),
            source.replace("6;", "6; }"),
        ] {
            assert!(plan.apply(&change, "run", &[file]).is_none());
        }
        assert!(plan.apply(source, "spare", &[file]).is_none());
        assert!(plan.apply(source, "run", &[]).is_none());
        let bad = source.replace("idle", "bad\\z");
        assert!(plan.apply(&bad, "run", &[file]).is_some());
        let error = session.select(&index, &bad, "run", &[file]).unwrap_err();
        assert_eq!(error, module::select(&bad, "run", &[file]).unwrap_err());
        assert_eq!(
            session.select(&index, source, "run", &[file]).unwrap(),
            initial
        );
    }

    #[test]
    fn expansions_and_reordered_items_keep_their_source_locations() {
        let source = "pub fn run(x: usize) -> usize { return later(x) + 5; }
            fn id[T](x: T) -> T { return x; }
            fn later(x: usize) -> usize { return id[usize](x) + 3; }";
        let mut session = Launch::default();
        session
            .select(&module::Imports::new(&[]), source, "run", &[])
            .unwrap();
        let plan = &session.projection;
        let changed = source.replace("+ 5", "+ 9");
        let (proof, read) = plan.apply(&changed, "run", &[]).unwrap();
        assert_eq!(proof, module::select(&changed, "run", &[]).unwrap());
        assert!(read.contains("later(x) + 9"));
        for edit in [
            source.replace("+ 3", "+ 7"),
            source.replace("return x;", "return  x;"),
            source.replace("[usize]", "[u64]"),
        ] {
            assert!(plan.apply(&edit, "run", &[]).is_none());
        }
    }
}
