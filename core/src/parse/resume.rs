use super::{equal, scope, Function, Parse, Parser};
use std::cell::Cell;
use std::mem::take;
use std::ops::{Index, Range};

mod local;

type Word<'a> = (usize, &'a str);

#[derive(Clone, PartialEq, Default)]
pub(super) struct Tokens<'a> {
    changes: Vec<(Range<usize>, Vec<Word<'a>>)>,
    recording: bool,
    words: Vec<Word<'a>>,
    high: Cell<usize>,
    low: Cell<usize>,
    changed: usize,
    watch: local::Watch,
}

impl<'a> FromIterator<Word<'a>> for Tokens<'a> {
    fn from_iter<T: IntoIterator<Item = Word<'a>>>(input: T) -> Self {
        Self {
            words: input.into_iter().collect(),
            ..Self::default()
        }
    }
}

impl<'a> IntoIterator for Tokens<'a> {
    type Item = Word<'a>;
    type IntoIter = std::vec::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.words.into_iter()
    }
}

impl<'a> Tokens<'a> {
    fn record(&self, start: usize, end: usize) {
        if self.recording {
            self.low.set(self.low.get().min(start));
            self.high.set(self.high.get().max(end));
        }
    }

    fn read(&self, start: usize, end: usize) {
        self.record(start, end);
        self.watch.read(start, end);
    }

    pub(super) fn punctuation(&self, k: usize) -> &str {
        self.record(k, k + 1);
        match self.words[k].1 {
            s @ ("(" | ")" | "[" | "]" | "{" | "}" | "." | ";") => s,
            _ => "",
        }
    }

    pub(super) fn text_name_free(&self, name: &str) -> bool {
        self.record(0, self.words.len());
        self.words.iter().all(|t| t.1 != name)
    }

    pub(super) fn len(&self) -> usize {
        self.words.len()
    }

    pub(super) fn get(&self, k: usize) -> Option<&Word<'a>> {
        self.read(k, k.saturating_add(1));
        self.words.get(k)
    }

    pub(super) fn read_from(&self, k: usize) -> impl Iterator<Item = &Word<'a>> {
        self.words[k..].iter().enumerate().map(move |(i, t)| {
            self.read(k + i, k + i + 1);
            t
        })
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &Word<'a>> {
        self.read_from(0)
    }

    pub(super) fn splice(&mut self, range: Range<usize>, words: Vec<Word<'a>>) {
        self.watch.splice(&range, words.len());
        self.changed = self.changed.max(range.end) - range.len() + words.len();
        if self.recording {
            self.read(range.start, range.end);
            self.changes.push((range.clone(), words.clone()));
            self.high
                .set((self.high.get() - range.len()).saturating_add(words.len()));
        }
        self.words.splice(range, words);
    }

    pub(super) fn remove(&mut self, k: usize) {
        self.splice(k..k + 1, Vec::new());
    }
}

impl<'a> Index<usize> for Tokens<'a> {
    type Output = Word<'a>;
    fn index(&self, k: usize) -> &Self::Output {
        self.read(k, k + 1);
        &self.words[k]
    }
}

impl<'a> Index<Range<usize>> for Tokens<'a> {
    type Output = [Word<'a>];
    fn index(&self, range: Range<usize>) -> &Self::Output {
        self.read(range.start, range.end);
        &self.words[range]
    }
}

#[derive(Default)]
pub struct Launch {
    read: Saved,
    chosen: Saved,
    pub(super) projection: super::module::Projection,
}

impl Launch {
    pub(super) fn validate(&mut self, src: &str) -> Result<(), String> {
        if self.read.local.update(src) {
            return Ok(());
        }
        self.read.run(src, Parse::Readability).map(drop)
    }

    pub(crate) fn program(&mut self, src: &str) -> Result<Function, String> {
        if self.chosen.local.update(src) {
            if let Some(result) = &self.chosen.local.program {
                return Ok(result.clone());
            }
        }
        self.chosen.run(src, Parse::Program)
    }
}

#[derive(Default)]
pub(super) struct Saved {
    banks: [Vec<Checkpoint>; 2],
    local: local::Local,
}

impl Saved {
    fn run(&mut self, src: &str, mode: Parse) -> Result<Function, String> {
        let (renamed, plain) = scope::scoped(src)?;
        let text = renamed.as_deref().unwrap_or(src);
        self.local.prepare(src, text, plain);
        let (found, _) = equal::matching(text, mode, Some(self))?;
        self.local.keep(src, renamed, plain, mode, &found);
        Ok(found)
    }

    pub(super) fn pass<'a>(&mut self, src: &'a str, known: bool) -> Pass<'a, '_> {
        let bank = &mut self.banks[usize::from(known)];
        Pass {
            src,
            bank,
            local: self.local.pass(),
            capture: false,
            step: 0,
        }
    }
}

pub(super) struct Pass<'a, 'b> {
    src: &'a str,
    capture: bool,
    bank: &'b mut Vec<Checkpoint>,
    local: Option<&'b mut local::Round>,
    step: usize,
}

type State = Parser<'static>;

pub(super) struct Frame {
    state: Box<State>,
    start: usize,
    count: usize,
    pub(super) skipped: Vec<Range<usize>>,
    systems: Vec<Function>,
    total: usize,
}

struct Checkpoint {
    frame: Frame,
    helpers: Vec<Function>,
    previous: Option<Segment>,
}

struct Segment {
    text: Box<[u8]>,
    changes: Vec<Edit>,
    line: usize,
    stop: usize,
}

enum Origin {
    Inserted(&'static str),
    From(Range<usize>),
}

type Edit = (Range<usize>, Vec<(usize, Origin)>);

impl Origin {
    fn capture(word: &str, src: &str) -> Option<Self> {
        if let Some(at) = offset(src, word) {
            let range = at..at + word.len();
            src.get(range.clone())?;
            return Some(Self::From(range));
        }
        ["{", "}", "(", ")", ";", "return"]
            .into_iter()
            .find(|&s| s == word)
            .map(Self::Inserted)
    }

    fn word<'a>(&self, src: &'a str) -> &'a str {
        match self {
            Self::Inserted(w) => w,
            Self::From(range) => &src[range.clone()],
        }
    }
}

impl Frame {
    fn context<T>(p: &mut Parser<'_>, inspect: impl FnOnce(&Parser<'_>) -> T) -> T {
        let words = take(&mut p.tokens);
        let heads = take(&mut p.heads);
        let result = inspect(p);
        p.tokens = words;
        p.heads = heads;
        result
    }

    fn matches(
        &self,
        p: &mut Parser<'_>,
        start: usize,
        skipped: &[Range<usize>],
        helpers: &[Function],
    ) -> bool {
        self.start == start
            && self.skipped == skipped
            && self.total == helpers.len()
            && Self::context(p, |state| state == self.state.as_ref())
            && helpers
                .iter()
                .filter(|f| f.system.is_some())
                .eq(&self.systems)
    }

    fn snapshot(p: &mut Parser<'_>) -> Box<State> {
        Self::context(p, |p| {
            Box::new(Parser {
                tokens: Tokens::default(),
                import: None,
                ..p.clone()
            })
        })
    }

    fn capture(
        p: &mut Parser<'_>,
        start: usize,
        skipped: &[Range<usize>],
        helpers: &[Function],
    ) -> Self {
        Self {
            state: Self::snapshot(p),
            start,
            skipped: skipped.to_vec(),
            total: helpers.len(),
            systems: helpers
                .iter()
                .filter(|h| h.system.is_some())
                .cloned()
                .collect(),
            count: p.tokens.len(),
        }
    }
}

fn offset(src: &str, word: &str) -> Option<usize> {
    let at = (word.as_ptr() as usize).checked_sub(src.as_ptr() as usize)?;
    (at < src.len()).then_some(at)
}

impl Segment {
    fn capture(src: &str, before: &Frame, p: &Parser<'_>) -> Option<Self> {
        let tokens = &p.tokens;
        let from = before.state.pos;
        let high = tokens.high.get();
        if tokens.low.get() < from || high >= tokens.len() - 1 {
            return None;
        }
        let (line, first) = tokens.words[from];
        let at = offset(src, first)?;
        let end = offset(src, tokens.words[high].1)?;
        let stop = (high + before.count).checked_sub(tokens.len())?;
        let text = src.get(at..end)?;
        let mut changes = Vec::new();
        for (range, replacement) in &tokens.changes {
            if range.start <= from {
                return None;
            }
            let mut saved = Vec::new();
            for &(line, word) in replacement {
                saved.push((line, Origin::capture(word, text)?));
            }
            changes.push((range.clone(), saved));
        }
        Some(Self {
            text: text.as_bytes().into(),
            changes,
            line,
            stop,
        })
    }

    fn source<'a>(&self, src: &'a str, before: &Frame, tokens: &Tokens<'a>) -> Option<&'a str> {
        let from = before.state.pos;
        let (line, first) = *tokens.words.get(from)?;
        if tokens.changed > from || line != self.line || tokens.len() != before.count {
            return None;
        }
        let at = offset(src, first)?;
        let end = offset(src, tokens.words.get(self.stop)?.1)?;
        let text = src.get(at..end)?;
        (text.as_bytes() == self.text.as_ref()).then_some(text)
    }

    fn apply<'a>(&self, src: &'a str, tokens: &mut Tokens<'a>) {
        for (range, replacement) in &self.changes {
            tokens.watch.splice(range, replacement.len());
            let words = replacement
                .iter()
                .map(|(line, item)| (*line, item.word(src)));
            tokens.words.splice(range.clone(), words);
        }
    }
}

impl<'a> Pass<'a, '_> {
    pub(super) fn begin(&mut self, p: &mut Parser<'a>) {
        if let Some(round) = &mut self.local {
            round.start(self.src, p);
        }
    }

    pub(super) fn before(&mut self, p: &mut Parser<'a>, index: usize) {
        if let Some(round) = &mut self.local {
            round.before(self.src, p, index);
        }
    }

    pub(super) fn after(&mut self, p: &mut Parser<'a>, f: &Function, end: usize) {
        if let Some(round) = &mut self.local {
            round.after(p, f, end);
        }
    }

    pub(super) fn finish(&mut self, p: &mut Parser<'a>) {
        if let Some(round) = &mut self.local {
            round.finish(p);
        }
    }

    pub(super) fn visit(
        &mut self,
        p: &mut Parser<'a>,
        start: usize,
        skipped: &[Range<usize>],
        helpers: &mut Vec<Function>,
    ) -> Option<&Frame> {
        let count = p.tokens.len();
        if count < 256 || p.tokens.changed > p.pos {
            return None;
        }
        if helpers.is_empty() {
            self.capture = self.bank.len() < 2 || self.bank[0].frame.count != count;
            if self.capture {
                self.bank.clear();
                p.tokens.recording = true;
            }
        }
        if helpers.last().is_some_and(|h| h.signature.shaded()) {
            return None;
        }
        if self.capture {
            if self.bank.len() >= 8 {
                p.tokens.recording = false;
                return None;
            }
            let previous = match self.bank.last() {
                Some(old) => {
                    let from = old.frame.state.pos;
                    let gap = count.div_ceil(6).max(256);
                    let near = count.saturating_sub(gap / 4);
                    if p.pos < from + gap
                        && !(from < near && p.pos >= near)
                        && p.tokens.high.get() < count - 1
                    {
                        return None;
                    }
                    Segment::capture(self.src, &old.frame, p)
                }
                None => None,
            };
            let frame = Frame::capture(p, start, skipped, helpers);
            let start = self.bank.last().map_or(0, |step| step.frame.total);
            self.bank.push(Checkpoint {
                frame,
                helpers: helpers[start..].to_vec(),
                previous,
            });
            p.tokens.high.set(p.pos);
            p.tokens.low.set(p.pos);
            p.tokens.changes.clear();
            return None;
        }
        while self.step < self.bank.len() && self.bank[self.step].frame.state.pos < p.pos {
            self.step += 1;
        }
        let first = self.step;
        let here = &self.bank.get(first)?.frame;
        if p.pos != here.state.pos {
            return None;
        }
        while let Some(next) = self.bank.get(self.step + 1) {
            let Some(read) = &next.previous else {
                break;
            };
            if self.local.as_ref().is_some_and(|round| {
                round.strings && next.frame.state.texts.is_some()
                    || p.tokens.watch.within(p.pos..read.stop)
            }) {
                break;
            }
            let Some(src) = read.source(self.src, &self.bank[self.step].frame, &p.tokens) else {
                break;
            };
            if first == self.step && !here.matches(p, start, skipped, helpers) {
                break;
            }
            read.apply(src, &mut p.tokens);
            helpers.extend_from_slice(&next.helpers);
            self.step += 1;
        }
        if first == self.step {
            return None;
        }
        let after = &self.bank[self.step].frame;
        *p = Parser {
            tokens: take(&mut p.tokens),
            import: None,
            ..(*after.state).clone()
        };
        Some(after)
    }
}

#[cfg(test)]
mod tests {
    use super::Launch;
    use crate::parse::{parse, validate, Function, Spec};
    use std::sync::Arc;

    fn example() -> String {
        let mut s = String::from(
            "const SPAN: usize = 9;
fn width(s: &[u8]) -> usize { return s.len(); }
fn check(a: &[u8], b: &[u8]) -> bool requires a == b { return true; }
fn f0(x: usize) -> usize { return x; }
",
        );
        for n in 1..=80 {
            let k = n - 1;
            let value = match n {
                35 => "width(b\"first\")".into(),
                60 => "width(b\"middle\")".into(),
                _ => (100 + n).to_string(),
            };
            if n % 8 == 0 {
                s.push_str(&format!("inline fn f{n}(x: usize) -> usize {{ let mut y = x; y += {value}; f{k}(y) }}\n"));
            } else {
                s.push_str(&format!(
                    "fn f{n}(x: usize) -> usize {{ return f{k}(x + {value}); }}\n"
                ));
            }
        }
        s + "fn run(tape: &[u8; SPAN]) -> usize { return f80(tape.len()) + width(b\"end\"); }"
    }

    fn compared(session: &mut Launch, src: &str) -> Result<Function, String> {
        assert_eq!(session.validate(src), validate(src));
        let expected = parse(src);
        let actual = session.program(src);
        assert!(expected == actual);
        actual
    }

    fn table(f: &Function) -> &Arc<Spec> {
        f.specs
            .iter()
            .find(|s| s.name.starts_with("texts_"))
            .unwrap()
    }

    #[test]
    fn unchanged_blocks_rejoin_after_a_body_edit_but_changed_tables_are_rebuilt() {
        let src = example();
        let mut session = Launch::default();
        let base = compared(&mut session, &src).unwrap();
        let edit = src.replace("x + 102", "x * 200");
        let changed = compared(&mut session, &edit).unwrap();
        assert!(Arc::ptr_eq(table(&base), table(&changed)));
        for (from, to) in [("first", "start"), ("middle", "other word"), ("end", "fin")] {
            let changed = compared(&mut session, &src.replace(from, to)).unwrap();
            assert!(Arc::ptr_eq(&base.specs[0], &changed.specs[0]));
            assert_ne!(table(&changed).body, table(&base).body);
        }
        let named = compared(&mut session, &src.replace("f69(", "texts_1(")).unwrap();
        assert_ne!(table(&base).name, table(&named).name);
        let wider = compared(&mut session, &src.replace("= 9;", "= 11;")).unwrap();
        assert_ne!(base.signature, wider.signature);
    }

    #[test]
    fn scalar_sites_rejoin_across_strings_without_reusing_changed_tables() {
        let src = example();
        let mut session = Launch::default();
        let base = compared(&mut session, &src).unwrap();
        let changed = src.replace("x + 173", "x + 200");
        let next = compared(&mut session, &changed).unwrap();
        assert!(next.helpers != base.helpers);
        assert!(Arc::ptr_eq(table(&base), table(&next)));
        let shifted = changed.replace("first", "longer word");
        let texts = compared(&mut session, &shifted).unwrap();
        assert_ne!(table(&next).body, table(&texts).body);
        let extra = shifted.replace("x + 115", "x + width(b\"early\")");
        let edited = extra.replace("x + 200", "x + 300");
        let fewer = edited.replace("width(b\"middle\")", "100");
        let same = fewer.replace("longer word", "short");
        for text in [&extra, &edited, &fewer, &same, &changed, &src] {
            compared(&mut session, text).unwrap();
        }
        assert!(base == compared(&mut session, &src).unwrap());
    }

    #[test]
    fn comparisons_reparse_the_enclosing_function_and_check_the_header() {
        let source = r#"fn width(s: &[u8]) -> usize { return s.len(); }
fn first() -> usize { return width(b"first"); }
fn choose(x: usize, y: usize) -> usize requires x >= 1 {
    if x < y && x != 0 { return x; }
    return y;
}
fn run() -> usize { return choose(first(), 7); }"#;
        let mut session = Launch::default();
        compared(&mut session, source).unwrap();
        let with = |op| source.replace("x < y", &format!("x {op} y"));
        let base = compared(&mut session, &with(">")).unwrap();
        for op in ["==", "!=", "<=", ">=", "<"] {
            let updated = compared(&mut session, &with(op)).unwrap();
            assert!(Arc::ptr_eq(table(&base), table(&updated)));
            assert!(base.helpers != updated.helpers);
        }
        let header = source.replace("x >= 1", "x == 1");
        let changed = compared(&mut session, &header).unwrap();
        assert!(changed.helpers != base.helpers);
        assert!(compared(&mut session, &with("< =")).is_err());
        assert!(base == compared(&mut session, &with(">")).unwrap());
    }

    #[test]
    fn distinct_comparison_misses_drop_unused_snapshots_and_repeats_recover() {
        let make = |a, b| {
            format!(
                r#"fn width(s: &[u8]) -> usize {{ return s.len(); }}
fn seed() -> usize {{ return width(b"first"); }}
fn left(x: usize) -> usize {{ if x {a} 3 {{ return 1; }} return x; }}
fn right(x: usize) -> usize {{ if x {b} 2 {{ return 0; }} return x; }}
fn run() -> usize {{ return left(right(seed())); }}"#
            )
        };
        let mut session = Launch::default();
        let mut previous = compared(&mut session, &make("<", "<")).unwrap();
        for (a, b, reused) in [
            ("<=", "<", false),
            ("<=", ">", false),
            ("<", ">", false),
            ("<", "<=", false),
            (">=", "<=", true),
            (">=", "==", true),
            ("<", "==", true),
            ("<", "!=", true),
        ] {
            let next = compared(&mut session, &make(a, b)).unwrap();
            assert_eq!(
                Arc::ptr_eq(table(&previous), table(&next)),
                reused,
                "{a} {b}"
            );
            previous = next;
        }
    }

    #[test]
    fn retained_segments_preserve_edits_on_both_sides() {
        let src = example();
        let mut session = Launch::default();
        let base = compared(&mut session, &src).unwrap();
        for i in 1..=30 {
            let first = format!("x + {}", 100 + i);
            let last = format!("x + {}", 145 + i);
            let changed = src.replace(&first, "x + 239").replace(&last, "x + 240");
            if changed != src {
                let actual = compared(&mut session, &changed).unwrap();
                assert!(actual.helpers != base.helpers);
            }
        }
        assert!(base == compared(&mut session, &src).unwrap());
    }

    #[test]
    fn rewritten_tokens_and_diagnostics_follow_the_current_source() {
        let src = example();
        let mut session = Launch::default();
        compared(&mut session, &src).unwrap();
        for (from, to) in [
            ("y += 124", "y + = 124"),
            ("x + 131", "x + )"),
            ("fn f42", "fn f2"),
            ("x + 165", "x + ;"),
            ("y += 180", "y += ;"),
        ] {
            let bad = src.replace(from, to);
            let shifted = format!("\n\n{bad}");
            let error = compared(&mut session, &bad).err().unwrap();
            let moved = compared(&mut session, &shifted).err().unwrap();
            assert_ne!(error, moved);
            compared(&mut session, &src).unwrap();
        }
    }

    #[test]
    fn forward_body_edits_preserve_the_complete_parse() {
        let mut src = String::from(
            r#"fn width(s: &[u8]) -> usize { return s.len(); }
fn same(a: &[u8], b: &[u8]) -> bool requires a == b { return true; }
fn first() -> usize { return width(b"start"); }
fn code(n: usize) -> usize {
    let n = n + 1;
    if n == b"one" { return 77; }
    return 0;
}
fn next() -> usize { return width(b"two"); }
fn tail() -> usize { return width(b"three"); }
fn run() -> usize { return width(b"end") + first() + code(1) + next() + tail(); }"#,
        );
        let mut launch = Launch::default();
        let mut last = compared(&mut launch, &src).unwrap();
        for (a, b, retained) in [
            ("one", "unit", false),
            ("unit", "element", true),
            ("77", "200", false),
            ("200", "31", true),
            ("two", "start", false),
            ("start\"); }\nfn tail", "part\"); }\nfn tail", true),
            ("part", "loooooooooong", true),
            ("loooooooooong", "end", true),
            ("element", "root", true),
            ("31", "500", true),
            ("  return 0", "   return 0", true),
        ] {
            let edited = src.replace(a, b);
            assert!(edited != src, "{a}");
            src = edited;
            let current = compared(&mut launch, &src).unwrap();
            assert_eq!(
                Arc::ptr_eq(&last.specs[0], &current.specs[0]),
                retained,
                "{a}"
            );
            last = current;
        }
        for broken in [
            src.replace("root", "123456789"),
            src.replace("b\"end\"", "b\"\\z\""),
            src.replace("500", "18446744073709551616"),
            src.replace("let n = n", "let n = ;"),
            src.replace("next()", "first()"),
        ] {
            assert!(compared(&mut launch, &broken).is_err(), "{broken}");
            assert!(compared(&mut launch, &src).unwrap() == last);
        }
        let _ = compared(&mut launch, &src.replace("let n = n", "let n = absent"));
    }

    #[test]
    fn literal_replay_observes_nonlocal_reads_and_rewrites() {
        let src = r#"fn width(a: &[u8]) -> usize { return a.len(); }
fn seed() -> usize { return width(b"initial"); }
fn shift(x: usize) -> usize { let mut y = x; y += 13; return y; }
fn value() -> usize { return width(b"xyz"); }
fn run() -> usize { let n = shift(1); return n + value() + width(b"yz"); }"#;
        let mut launch = Launch::default();
        for part in ["xyz", "xyyz", "a", "za", "yz", "initial", "q"] {
            let text = src.replace("xyz", part);
            compared(&mut launch, &text).unwrap();
        }
        for n in [2, 4, 9, 20, 8] {
            let changed = src.replace("13", &n.to_string());
            compared(&mut launch, &changed).unwrap();
        }
        for bad in [
            src.replace("+=", "+ ="),
            src.replace("13", "1+;"),
            src.replace("xyz", "\\xzz"),
            src.replace("xyz", &"s".repeat(260)),
        ] {
            assert!(compared(&mut launch, &bad).is_err());
            compared(&mut launch, src).unwrap();
        }
    }

    #[test]
    fn changed_declarations_and_local_arrays_invalidate_the_old_body() {
        let mut launch = Launch::default();
        let mut src = String::from(
            "const N: usize = 4;
spec fn low(n: usize) -> bool { n >= 3 }
lemma known(n: usize) ensures n == n {}
fn work(n: usize) -> usize {
    let mut a: [u8; 16];
    return a.len() + n + 11;
}
fn run(input: &[u8; N]) -> usize requires low(input.len()) == true {
    return work(input.len());
}",
        );
        compared(&mut launch, &src).unwrap();
        for (a, b) in [
            ("+ 11", "+ 14"),
            ("+ 14", "+ 19"),
            ("; 16]", "; 17]"),
            ("; 17]", "; 24]"),
            ("; 24]", "; 33]"),
            ("= 4;", "= 5;"),
            (">= 3", ">= 8"),
            ("n == n", "n == 1"),
            ("+ 19", "+ 41"),
            ("+ 41", "+ 53"),
        ] {
            let edited = src.replace(a, b);
            assert_ne!(src, edited);
            src = edited;
            compared(&mut launch, &src).unwrap();
        }
        for bad in ["; 0]", "; 32769]", "; 1__2]"] {
            assert!(compared(&mut launch, &src.replace("; 33]", bad)).is_err());
            compared(&mut launch, &src).unwrap();
        }
    }

    #[test]
    fn failed_table_scans_may_be_retried() {
        let src = r#"fn width(a: &[u8]) -> usize { return a.len(); }
fn seed() -> usize { return 1 + width(b"init"); }
fn prefix() -> usize { return width(b"one"); }
fn suffix() -> usize { return width(b"two"); }
fn run() -> usize { return seed() + prefix() + suffix(); }"#;
        let mut launch = Launch::default();
        for value in ["one", "first", "second"] {
            compared(&mut launch, &src.replace("one", value)).unwrap();
        }
        let hot = src.replace("one", "second");
        let broken = hot.replace("two", "\\z");
        assert!(compared(&mut launch, &broken).is_err());
        compared(&mut launch, &hot.replace("two", "correct")).unwrap();
    }
}
