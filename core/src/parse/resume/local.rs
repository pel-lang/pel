use super::{offset, Frame, State, Tokens, Word};
use crate::parse::{literal, scan, Function, Line, Parse, Parser, SOURCE};
use std::cell::Cell;
use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::Arc;

mod pool;
use pool::Pool;

const SITES: usize = 8;
const FRAMES: usize = 16;
const WORDS: usize = 1 << 20;

struct Revision {
    bodies: Vec<(usize, Vec<Line>)>,
    table: Option<Arc<[u8]>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Site {
    line: usize,
    token: usize,
}

struct Spot {
    site: Site,
    start: usize,
    value: String,
}

impl Site {
    fn remember(self, sites: &mut Vec<Self>) {
        sites.retain(|&site| site != self);
        sites.insert(0, self);
        sites.truncate(SITES);
    }

    fn locate(self, src: &str, canonical: &str) -> Option<Spot> {
        let raw = src.split('\n').nth(self.line)?;
        let line = canonical.split('\n').nth(self.line)?;
        let words = scan(line).ok()?;
        let word = words.get(self.token)?.1;
        if !replayable(word, word) {
            return None;
        }
        if raw != line {
            let original = scan(raw).ok()?;
            if original.len() != words.len() || original.get(self.token)?.1 != word {
                return None;
            }
        }
        Some(Spot {
            site: self,
            start: offset(canonical, word)?,
            value: word.into(),
        })
    }
}

#[derive(Default)]
pub(super) struct Local {
    source: Option<String>,
    renamed: Option<String>,
    sites: Vec<Site>,
    comparison_misses: Vec<Site>,
    replayed: bool,
    slots: Vec<Spot>,
    rounds: Vec<Round>,
    pub(super) program: Option<Function>,
    plain: bool,
    expansion: usize,
}

fn comparison(s: &str) -> bool {
    matches!(s, "==" | "!=" | "<" | "<=" | ">" | ">=")
}

fn replayable(left: &str, right: &str) -> bool {
    let both = |s: &str| left.starts_with(s) && right.starts_with(s);
    both("b\"")
        || both("b'")
        || literal::number(left).is_some() && literal::number(right).is_some()
        || comparison(left) && comparison(right)
}

enum Edit<'a> {
    Space,
    Value(Site, &'a str),
}

fn change<'a>(old: &str, new: &'a str) -> Option<Edit<'a>> {
    if new.len() > SOURCE {
        return None;
    }
    let at = old
        .as_bytes()
        .chunks(256)
        .zip(new.as_bytes().chunks(256))
        .take_while(|(a, b)| a == b)
        .count()
        * 256;
    let same = old.as_bytes()[at..]
        .iter()
        .zip(&new.as_bytes()[at..])
        .take_while(|(a, b)| a == b)
        .count()
        + at;
    let from = old.as_bytes()[..same]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |at| at + 1);
    let end = |s: &str| from + s[from..].find('\n').unwrap_or(s.len() - from);
    let (a, b) = (end(old), end(new));
    if old[a..] != new[b..] {
        return None;
    }
    let before = &old[from..a];
    let after = &new[from..b];
    let left = scan(before).ok()?;
    let right = scan(after).ok()?;
    if left.len() != right.len() {
        return None;
    }
    let (mut i, mut j) = (0, 0);
    let mut found = None;
    for (k, ((_, x, l), (_, y, r))) in left.into_iter().zip(right).enumerate() {
        let space = |s: &str| !s.is_empty() && s.bytes().all(|b| b == b' ' || b == b'\t');
        if before[i..l] != after[j..r] && !(space(&before[i..l]) && space(&after[j..r])) {
            return None;
        }
        if x != y {
            if found.is_some() || !replayable(x, y) {
                return None;
            }
            found = Some(Edit::Value(
                Site {
                    line: old[..from].lines().count(),
                    token: k,
                },
                y,
            ));
        }
        i = l + x.len();
        j = r + y.len();
    }
    Some(found.unwrap_or(Edit::Space))
}

impl Local {
    fn track_comparison(&mut self, site: Site) -> bool {
        let admit = self.comparison_misses.is_empty() || self.comparison_misses.contains(&site);
        site.remember(&mut self.comparison_misses);
        if !admit && !self.replayed {
            self.sites.clear();
        }
        self.replayed = false;
        admit
    }

    pub(super) fn update(&mut self, src: &str) -> bool {
        let Some(old) = self.source.as_ref() else {
            return false;
        };
        if old == src {
            return true;
        }
        let Some(edit) = change(old, src) else {
            self.sites.clear();
            self.comparison_misses.clear();
            self.replayed = false;
            return false;
        };
        if !self.plain || src.len() + self.expansion > SOURCE {
            return false;
        }
        if let Edit::Value(site, token) = edit {
            let slot = self.slots.iter().position(|s| s.site == site);
            if slot.is_none() && comparison(token) && !self.track_comparison(site) {
                return false;
            }
            site.remember(&mut self.sites);
            let Some(slot) = slot else {
                return false;
            };
            let Some(new) = self.renew(slot, token) else {
                self.source = None;
                return false;
            };
            if let Some(main) = &mut self.program {
                if new
                    .table
                    .is_some_and(|bytes| main.replace_texts(bytes).is_none())
                {
                    self.source = None;
                    return false;
                }
                for (index, body) in new.bodies {
                    if index == main.helpers.len() {
                        main.body = body;
                    } else {
                        main.helpers[index].body = body;
                    }
                }
            }
            self.slots[slot].value = token.to_owned();
            self.replayed = true;
        }
        if self.renamed.is_none() {
            self.renamed = self.source.take();
        }
        self.source = Some(src.to_owned());
        true
    }

    fn renew(&mut self, slot: usize, new: &str) -> Option<Revision> {
        let src = self.renamed.as_deref().or(self.source.as_deref())?;
        let mut result = None;
        for round in &mut self.rounds {
            let helper = round.ready.iter().find(|h| h.sites.contains(&slot))?;
            let mut affected = BTreeSet::from([helper.before.index]);
            let changed = round.pool.update(slot, new, &mut affected)?;
            let mut bodies = Vec::new();
            for index in affected {
                let h = round.ready.iter().find(|h| h.before.index == index)?;
                bodies.push(h.parse(src, &self.slots, slot, new, &round.pool)?);
            }
            result = Some(Revision {
                bodies,
                table: if changed {
                    round.pool.active.clone()
                } else {
                    None
                },
            });
        }
        result
    }

    pub(super) fn prepare(&mut self, src: &str, canonical: &str, plain: bool) {
        self.expansion = canonical.len().saturating_sub(src.len());
        self.source = None;
        self.program = None;
        self.rounds.clear();
        self.slots.clear();
        if !plain || self.sites.is_empty() {
            return;
        }
        self.slots.extend(
            self.sites
                .iter()
                .filter_map(|site| site.locate(src, canonical)),
        );
    }

    pub(super) fn pass(&mut self) -> Option<&mut Round> {
        if self.slots.is_empty() {
            return None;
        }
        self.rounds.push(Round {
            starts: self.slots.iter().map(|slot| slot.start).collect(),
            strings: self.slots.iter().any(|slot| slot.value.starts_with("b\"")),
            active: None,
            ready: Vec::new(),
            pool: Pool::default(),
        });
        self.rounds.last_mut()
    }

    pub(super) fn keep(
        &mut self,
        src: &str,
        renamed: Option<String>,
        plain: bool,
        mode: Parse<'_>,
        f: &Function,
    ) {
        self.source = Some(src.to_owned());
        self.renamed = renamed;
        self.plain = plain;
        if matches!(mode, Parse::Program) {
            self.program = Some(f.clone());
        }
    }
}

#[derive(Clone, PartialEq)]
struct Mark {
    at: usize,
    owner: usize,
    slot: usize,
    blocked: Cell<bool>,
}

#[derive(Default, Clone, PartialEq)]
pub(super) struct Watch {
    marks: Vec<Mark>,
    active: Option<usize>,
    changed: bool,
    pool: Option<Box<Pool>>,
    untracked: bool,
}

impl Watch {
    pub(super) fn within(&self, range: Range<usize>) -> bool {
        self.marks.iter().any(|m| range.contains(&m.at))
    }

    pub(super) fn read(&self, from: usize, to: usize) {
        for m in &self.marks {
            if from <= m.at && m.at < to && Some(m.owner) != self.active {
                m.blocked.set(true);
            }
        }
    }

    pub(super) fn splice(&mut self, range: &Range<usize>, inserted: usize) {
        if self.active.is_some() {
            self.changed = true;
        }
        for m in &mut self.marks {
            if range.contains(&m.at) || range.contains(&m.owner) {
                m.blocked.set(true);
            }
            for at in [&mut m.at, &mut m.owner] {
                if *at >= range.end {
                    *at = *at - range.len() + inserted;
                }
            }
        }
    }
}

const INSERTS: [&str; 7] = ["", "{", "}", "(", ")", ";", "return"];

struct Stored(u32, u32, u32);

impl Stored {
    fn record(src: &str, (line, word): Word<'_>) -> Option<Self> {
        let (at, len) = match offset(src, word) {
            Some(at) => {
                src.get(at..at + word.len())?;
                (at as u32, word.len() as u32)
            }
            None => (u32::MAX, INSERTS.iter().position(|w| *w == word)? as u32),
        };
        Some(Self(line as u32, at, len))
    }

    fn restore<'a>(&self, src: &'a str) -> Word<'a> {
        let at = self.1 as usize;
        let len = self.2 as usize;
        let word = if self.1 == u32::MAX {
            INSERTS[len]
        } else {
            &src[at..at + len]
        };
        (self.0 as usize, word)
    }
}

struct Input {
    words: Vec<Stored>,
    watch: Watch,
    parser: Box<State>,
    index: usize,
}

struct Helper {
    before: Input,
    after: Box<State>,
    header: Function,
    end: usize,
    sites: Vec<usize>,
}

fn header(mut f: Function, p: &Parser<'_>) -> Function {
    f.furnish(&p.tables, &p.functions);
    f.body.clear();
    f
}

impl Helper {
    fn parse(
        &self,
        src: &str,
        slots: &[Spot],
        slot: usize,
        new: &str,
        pool: &Pool,
    ) -> Option<(usize, Vec<Line>)> {
        let mut tokens: Tokens<'_> = self.before.words.iter().map(|w| w.restore(src)).collect();
        tokens.watch = self.before.watch.clone();
        tokens.watch.pool = Some(Pool::replay(self.before.index));
        for m in &tokens.watch.marks {
            tokens.words[m.at].1 = if m.slot == slot {
                new
            } else {
                &slots[m.slot].value
            };
        }
        let mut p = Parser {
            tokens,
            import: None,
            ..(*self.before.parser).clone()
        };
        let old = match (&mut p.texts, pool.active.as_deref()) {
            (Some((_, bytes)), Some(values)) => Some(std::mem::replace(bytes, values.to_vec())),
            _ => None,
        };
        let (mut result, end) = p.single(false, false, false).ok()?;
        if let Some(old) = old {
            if p.texts.as_ref()?.1.as_slice() != pool.active.as_deref()? {
                return None;
            }
            p.texts.as_mut()?.1 = old;
        }
        if end != self.end
            || p.tokens.watch.changed
            || p.tokens.watch.untracked
            || !pool.same_reads(self.before.index, p.tokens.watch.pool.as_deref()?)
            || p.tokens.watch.marks.iter().any(|m| m.blocked.get())
            || !Frame::context(&mut p, |p| p == self.after.as_ref())
        {
            return None;
        }
        let index = self.before.index;
        result.furnish(&p.tables, &p.functions);
        let body = std::mem::take(&mut result.body);
        (result == self.header).then_some((index, body))
    }
}

pub(super) struct Round {
    starts: Vec<usize>,
    pub(super) strings: bool,
    active: Option<Input>,
    ready: Vec<Helper>,
    pool: Pool,
}

impl Round {
    pub(super) fn start(&mut self, src: &str, p: &mut Parser<'_>) {
        let words = &p.tokens.words;
        if words.len() > WORDS {
            return;
        }
        for (slot, &start) in self.starts.iter().enumerate() {
            let ptr = src.as_ptr() as usize + start;
            let Ok(at) =
                words[..words.len() - 1].binary_search_by_key(&ptr, |w| w.1.as_ptr() as usize)
            else {
                continue;
            };
            let Some(owner) = words[..at].iter().rposition(|w| w.1 == "fn") else {
                continue;
            };
            p.tokens.watch.marks.push(Mark {
                at,
                owner,
                slot,
                blocked: Cell::new(false),
            });
        }
        p.tokens.watch.pool = Some(Box::default());
    }

    pub(super) fn before(&mut self, src: &str, p: &mut Parser<'_>, index: usize) {
        if let Some(pool) = &mut p.tokens.watch.pool {
            pool.current = Some(index);
        }
        let fits = |count| count <= FRAMES && p.tokens.len() * count <= WORDS;
        if p.outside || p.tokens.watch.untracked || !fits(self.ready.len() + 1) {
            return;
        }
        let owner = p.pos + usize::from(p.tokens.words.get(p.pos).is_some_and(|w| w.1 == "inline"));
        let follow = p.tokens.watch.pool.as_ref().is_some_and(|pool| {
            p.tokens
                .words
                .get(owner)
                .is_some_and(|w| pool.owners.contains(&(w.1.as_ptr() as usize)))
        });
        let marks = &p.tokens.watch.marks;
        if !marks.iter().any(|m| m.owner == owner && !m.blocked.get()) {
            let later = marks
                .iter()
                .filter(|m| m.owner > owner && !m.blocked.get())
                .count();
            if !follow || !fits(self.ready.len() + later + 1) {
                return;
            }
        }
        let Some(words) = p
            .tokens
            .words
            .iter()
            .map(|&w| Stored::record(src, w))
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        p.tokens.watch.active = Some(owner);
        p.tokens.watch.changed = false;
        let mut watch = Watch {
            marks: p.tokens.watch.marks.clone(),
            active: Some(owner),
            ..Watch::default()
        };
        watch.marks.retain(|m| !m.blocked.get());
        self.active = Some(Input {
            words,
            watch,
            parser: Frame::snapshot(p),
            index,
        });
    }

    pub(super) fn after(&mut self, p: &mut Parser<'_>, f: &Function, end: usize) {
        if let Some(pool) = &mut p.tokens.watch.pool {
            pool.current = None;
        }
        let Some(before) = self.active.take() else {
            return;
        };
        let owner = p.tokens.watch.active.take();
        if p.tokens.watch.changed || !p.teams.is_empty() || f.signature.shaded() {
            return;
        }
        let sites = before
            .watch
            .marks
            .iter()
            .filter(|m| Some(m.owner) == owner && m.at > end && m.at < p.pos)
            .map(|m| m.slot)
            .collect::<Vec<_>>();
        let header = header(f.clone(), p);
        self.ready.push(Helper {
            before,
            after: Frame::snapshot(p),
            header,
            end,
            sites,
        });
    }

    pub(super) fn finish(&mut self, p: &mut Parser<'_>) {
        if p.tokens.watch.untracked {
            self.ready.clear();
            return;
        }
        if let Some(mut pool) = p.tokens.watch.pool.take() {
            pool.owners.clear();
            pool.latest = None;
            self.pool = *pool;
        }
        let clear = |slot: &usize| {
            p.tokens
                .watch
                .marks
                .iter()
                .any(|m| m.slot == *slot && !m.blocked.get())
        };
        for helper in &mut self.ready {
            helper.sites.retain(clear);
            helper.before.watch.marks.retain(|m| clear(&m.slot));
        }
        self.ready
            .retain(|h| !h.sites.is_empty() || self.pool.affected(h.before.index));
    }
}

#[cfg(test)]
mod tests {
    use super::super::Launch;
    use super::SITES;

    #[test]
    fn infrequent_comparisons_do_not_fill_the_replay_slots() {
        let mut session = Launch::default();
        let mut signs = ["<"; SITES + 1];
        for n in 0..=2 * signs.len() {
            if n > 0 {
                let index = (n - 1) % signs.len();
                signs[index] = if n <= signs.len() { ">" } else { "<" };
            }
            let mut source = String::from("fn run(x: usize) -> usize {\n");
            for (i, op) in signs.iter().enumerate() {
                source.push_str(&format!("    if x {op} {i} {{ return {i}; }}\n"));
            }
            source.push_str("    return x;\n}");
            let program = session.program(&source).unwrap();
            assert!(program == crate::parse::parse(&source).unwrap());
            let local = &session.chosen.local;
            assert_eq!(local.slots.len(), usize::from(n == 1));
            assert!(local.comparison_misses.len() <= SITES);
        }
    }
}
