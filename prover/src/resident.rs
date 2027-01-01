mod shapes;

use crate::syntax::Tok;
use crate::tactic::{Context, Facts, Step as Intro};
use crate::{derive, request, stats, Res};
use pel_hol::term::{FxMap, Term};
use pel_hol::thm::{Step, Thm};
use pel_hol::trace::{
    self,
    segment::{self, Segment, Start},
};
use shapes::{Arena, Id, Shapes};
use std::cell::RefCell;
use std::sync::Arc;

const MAX_ARENA: usize = 32 << 20;
const MAX_BYTES: usize = 64 << 20;
const MAX_BOOKS: usize = 8;

struct Item {
    opening: Option<Id>,
    names: Vec<Id>,
    goal: Id,
    tokens: Vec<u8>,
    proof: Segment,
    reads: Vec<Id>,
    uses: Vec<Id>,
    outputs: Vec<Id>,
    fresh: usize,
}

impl Item {
    fn size(&self) -> usize {
        320 + 64 * self.outputs.len()
            + self.tokens.capacity()
            + self.names.capacity() * std::mem::size_of::<Id>()
            + self.proof.bytes()
            + (self.reads.capacity() + self.uses.capacity() + self.outputs.capacity())
                * std::mem::size_of::<Id>()
    }
}

#[derive(Default)]
struct Book {
    items: FxMap<String, Arc<Item>>,
    bytes: usize,
    aux: FxMap<Id, (Arc<Item>, usize)>,
    carried: FxMap<usize, Arc<Item>>,
    imports: Arc<[Box<str>]>,
    aliases: segment::Aliases,
}

impl Book {
    fn retain(&mut self, item: &Arc<Item>) {
        let key = Arc::as_ptr(item) as usize;
        if self.carried.contains_key(&key) {
            return;
        }
        if self.bytes + item.size() > MAX_BYTES {
            return;
        }
        self.bytes += item.size();
        self.carried.insert(key, item.clone());
        for (index, &id) in item.outputs.iter().enumerate().take(item.outputs.len() - 1) {
            self.aux.entry(id).or_insert_with(|| (item.clone(), index));
        }
    }

    fn add(&mut self, name: &str, item: Arc<Item>) {
        let bytes = item.size() + name.len();
        if self.bytes + bytes <= MAX_BYTES {
            self.retain(&item);
            self.bytes += name.len();
            self.items.insert(name.to_string(), item);
        }
    }
}

#[derive(Default)]
pub struct Shelf {
    prefix: usize,
    arena: Arena,
    prior: Arc<Book>,
    history: Vec<Arc<Book>>,
}

#[derive(Default)]
struct State {
    prefix: usize,
    base: Vec<Thm>,
    deferred: usize,
    shapes: Shapes,
    old: Arc<Book>,
    history: Vec<Arc<Book>>,
    new: Book,
    sealed: FxMap<usize, Id>,
    available: FxMap<Id, usize>,
    visiting: FxMap<Id, ()>,
    refresh: FxMap<Id, ()>,
}

impl State {
    fn bind(&mut self, seal: usize, claim: Id) {
        self.sealed.insert(seal, claim);
        self.available.insert(claim, seal);
    }

    fn supply(&mut self, old: usize, claim: Id, facts: &Facts) -> Res<Option<usize>> {
        if self.sealed.get(&old) == Some(&claim) {
            return Ok(Some(old));
        }
        if let Some(&other) = self.available.get(&claim) {
            return Ok(Some(other));
        }
        let Some((owner, part)) = self.old.aux.get(&claim).cloned() else {
            return Ok(None);
        };
        if self.visiting.len() >= 128 || self.visiting.insert(claim, ()).is_some() {
            return Ok(None);
        }
        let got = self.revive(&owner, part, facts);
        self.visiting.remove(&claim);
        got
    }

    fn revive(&mut self, item: &Arc<Item>, part: usize, facts: &Facts) -> Res<Option<usize>> {
        let (seals, symbols) = item.proof.dependencies(part);
        for &index in symbols {
            if self.shapes.read(&item.proof.reads()[index], facts) != Some(item.reads[index]) {
                return Ok(None);
            }
        }
        let mut inputs = Vec::with_capacity(seals.len());
        for &old in seals {
            let root = item.proof.base();
            let id = if old > root {
                item.outputs[old - root - 1]
            } else {
                item.uses[item.proof.inputs().binary_search(&old).unwrap()]
            };
            let Some(actual) = self.supply(old, id, facts)? else {
                return Ok(None);
            };
            inputs.push(actual);
        }
        let Some(base) = item.proof.append_one(part, &inputs)? else {
            return Ok(None);
        };
        self.bind(base + 1, item.outputs[part]);
        self.new.retain(item);
        stats::count("resident revived");
        Ok(Some(base + 1))
    }

    fn reuse(
        &mut self,
        name: &str,
        goal: &Term,
        id: Id,
        tokens: &[u8],
        names: &[Id],
        facts: &Facts,
    ) -> Res<Option<Thm>> {
        let Some(item) = self.old.items.get(name).cloned() else {
            return Ok(None);
        };
        if item.tokens != tokens || item.goal != id || item.names != names {
            stats::count("resident changed");
            return Ok(None);
        }
        if item
            .opening
            .is_some_and(|id| self.refresh.contains_key(&id))
        {
            stats::count("resident rederive");
            return Ok(None);
        }
        for (symbol, expected) in item.proof.reads().iter().zip(&item.reads) {
            if self.shapes.read(symbol, facts) != Some(*expected) {
                stats::count("resident declaration");
                return Ok(None);
            }
        }
        let mut inputs = Vec::with_capacity(item.uses.len());
        for (&old, &claim) in item.proof.inputs().iter().zip(&item.uses) {
            if let Some(source) = self.supply(old, claim, facts)? {
                inputs.push(source);
            } else {
                stats::count("resident dependency");
                return Ok(None);
            }
        }
        let Some(base) = item.proof.append(&inputs)? else {
            return Ok(None);
        };
        for (n, &claim) in item.outputs.iter().enumerate() {
            self.bind(base + n + 1, claim);
        }
        let result = trace::stored(goal, base + item.proof.count())?;
        derive::advance(item.fresh);
        self.new.add(name, item);

        stats::count("resident restored");
        Ok(Some(result))
    }
}

thread_local! {
    static ACTIVE: RefCell<Option<State>> = const { RefCell::new(None) };
}

fn observed(_: &Thm, saved: &Thm) {
    ACTIVE.with_borrow_mut(|state| {
        let Some(state) = state else { return };
        if state.shapes.arena.bytes() >= MAX_ARENA {
            return;
        }
        if let Step::Sealed(id) = saved.step() {
            let claim = state.shapes.fact(saved);
            state.bind(*id, claim);
        }
    });
}

impl Shelf {
    pub fn new(prefix: usize) -> Self {
        Self {
            prefix,
            ..Self::default()
        }
    }

    fn remember(&mut self, book: Book) {
        let previous = std::mem::replace(&mut self.prior, Arc::new(book));
        self.history.insert(0, previous);
        let mut remaining = MAX_BYTES - self.prior.bytes;
        self.history.retain(|old| {
            if old.items.is_empty()
                || old.bytes > remaining
                || old.imports != self.prior.imports
                || old.items.len() == self.prior.items.len()
                    && old.items.keys().all(|k| self.prior.items.contains_key(k))
            {
                return false;
            }
            remaining -= old.bytes;
            true
        });
        self.history.truncate(MAX_BOOKS - 1);
    }

    pub fn scoped(&mut self, enabled: bool, run: impl FnOnce() -> bool) -> bool {
        if !enabled
            || crate::cert::on()
            || crate::quick::focus().is_some()
            || crate::labels::giving()
            || std::env::var("PEL_FRESH").as_deref() == Ok("1")
            || [
                "PEL_ADMIT",
                "PEL_TRACE",
                "PEL_GOALS",
                "PEL_SKIP_FAILED",
                "PEL_LABEL_RECORD",
                "PEL_LABEL_GIVEN",
                "PEL_GIVEN",
                "PEL_GIVEN_CHECK",
                "PEL_LABEL_CERT",
            ]
            .iter()
            .any(|name| request::var(name).is_ok())
        {
            return run();
        }
        let mut state = State::default();
        state.prefix = self.prefix;
        state.shapes.arena = std::mem::take(&mut self.arena);
        state.old = self.prior.clone();
        state.history = self.history.clone();
        let old = ACTIVE.replace(Some(state));
        let hook = trace::observe(Some(observed));
        let ok = run();
        trace::observe(hook);
        let state = ACTIVE.replace(old).unwrap();
        if state.shapes.arena.bytes() < MAX_ARENA {
            self.arena = state.shapes.arena;
            if ok {
                self.remember(state.new);
            }
        } else {
            self.prior = Arc::default();
            self.history.clear();
        }
        ok
    }
}

pub fn imports(libraries: &[(&String, String)], ctx: &Context) {
    ACTIVE.with_borrow_mut(|slot| {
        let Some(state) = slot.as_mut() else { return };
        if state.prefix == 0
            || libraries.len() != state.prefix
            || libraries.iter().map(|(_, text)| text.len()).sum::<usize>() > 8 << 20
        {
            return;
        }
        let prior = &state.old.imports;
        if prior.len() == state.prefix
            && libraries
                .iter()
                .zip(prior.iter())
                .all(|((_, text), old)| text.as_str() == &**old)
        {
            state.new.imports = prior.clone();
        } else {
            state.old = Arc::default();
            state.history.clear();
            state.new.imports = libraries
                .iter()
                .map(|(_, text)| Box::<str>::from(text.as_str()))
                .collect();
        }
        let (rules, count) = ctx.resident_rules();
        state.base = rules.to_vec();
        state.deferred = count;
    });
}

fn encoded(tokens: &[(Tok, usize)]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(tokens.len() * 8);
    let mut previous = None;
    for (tok, line) in tokens {
        let newline = previous.replace(line).is_some_and(|n| n != line);
        let (tag, s) = match tok {
            Tok::Id(s) => (0, s),
            Tok::Str(s) => (1, s),
            Tok::Sym(s) => (2, s),
        };
        bytes.push(tag | (u8::from(newline) << 2));
        bytes.extend_from_slice(&(s.len() as u64).to_le_bytes());
        bytes.extend_from_slice(s.as_bytes());
    }
    bytes
}

pub(crate) fn prepare(mut tokens: &[(Tok, usize)]) {
    ACTIVE.with_borrow_mut(|slot| {
        let Some(state) = slot.as_mut() else { return };
        if state.old.items.is_empty() && state.history.is_empty() {
            return;
        }
        let mut choices = std::iter::once(state.old.clone())
            .chain(state.history.drain(..))
            .map(|book| (book, 0usize, Vec::new()))
            .collect::<Vec<_>>();
        while let Some(at) = tokens
            .iter()
            .position(|(t, _)| matches!(t,Tok::Id(w) if w=="theorem"))
        {
            let [(Tok::Id(name), _), rest @ ..] = &tokens[at + 1..] else {
                return;
            };
            let Some(stop) = rest
                .iter()
                .position(|(t, _)| matches!(t,Tok::Id(w) if w=="qed"))
            else {
                return;
            };
            let mut bytes = None;
            for (book, score, changed) in &mut choices {
                if let Some(item) = book.items.get(name) {
                    if item.tokens == *bytes.get_or_insert_with(|| encoded(&rest[..=stop])) {
                        *score += item.tokens.len();
                    } else {
                        changed.push(name);
                    }
                }
            }
            tokens = &rest[stop + 1..];
        }
        let (book, _, changed) = choices
            .into_iter()
            .rev()
            .max_by_key(|(_, score, _)| *score)
            .unwrap();
        book.aliases.reserve();
        for name in changed {
            state
                .refresh
                .extend(book.items[name].uses.iter().map(|id| (*id, ())));
        }
        state.old = book;
    });
}

pub(crate) fn finish() {
    ACTIVE.with_borrow_mut(|slot| {
        if let Some(state) = slot {
            state.new.aliases = segment::Aliases::capture();
        }
    });
}

pub(crate) struct Record {
    names: Vec<Id>,
    goal: Id,
    tokens: Vec<u8>,
    start: Start,
    before: usize,
}

pub(crate) fn begin(
    name: &str,
    goal: &Term,
    tokens: &[(Tok, usize)],
    ctx: &Context,
) -> Res<(Option<Thm>, Option<Record>)> {
    ACTIVE.with_borrow_mut(|state| {
        let Some(state) = state else {
            return Ok((None, None));
        };
        if state.shapes.arena.bytes() >= MAX_ARENA {
            return Ok((None, None));
        }
        let id = state.shapes.term(goal);
        let facts = &ctx.thms;
        let mut seen = FxMap::default();
        let (rules, deferred) = ctx.resident_rules();
        let Some(local) = rules.len().checked_sub(state.base.len()) else {
            return Ok((None, None));
        };
        if deferred != state.deferred
            || state.old.imports.len() != state.new.imports.len() && !state.old.imports.is_empty()
            || !state
                .base
                .iter()
                .zip(&rules[local..])
                .all(|(a, b)| std::ptr::eq(a.step(), b.step()))
        {
            return Ok((None, None));
        }
        let mut names = vec![state.shapes.rules(&rules[..local])];
        for (token, _) in tokens {
            let (Tok::Id(text) | Tok::Str(text)) = token else {
                continue;
            };
            for word in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '\''))
            {
                if !word.is_empty() && seen.insert(word, ()).is_none() {
                    names.extend(state.shapes.binding(word, facts));
                }
            }
        }
        let tokens = encoded(tokens);
        if let Some(th) = state.reuse(name, goal, id, &tokens, &names, facts)? {
            return Ok((Some(th), None));
        }
        let record = segment::start()?.map(|start| Record {
            goal: id,
            tokens,
            start,
            before: derive::counter(),
            names,
        });
        Ok((None, record))
    })
}

impl Record {
    pub fn complete(
        self,
        name: &str,
        facts: &Facts,
        open: &Option<(Vec<Intro>, Thm, Term)>,
    ) -> Res<()> {
        ACTIVE.with_borrow_mut(|state| {
            let Some(state) = state else { return Ok(()) };
            if state.shapes.arena.bytes() >= MAX_ARENA {
                return Ok(());
            }
            let Some(proof) = self.start.capture(MAX_BYTES - state.new.bytes)? else {
                return Ok(());
            };
            let Some(th) = facts.get(name) else {
                return Ok(());
            };
            if !matches!(th.step(),Step::Sealed(n) if *n==proof.base()+proof.count())
                || !th.hyps().is_empty()
                || state.shapes.term(th.concl()) != self.goal
            {
                return Ok(());
            }
            let Some(reads) = proof
                .reads()
                .iter()
                .map(|s| state.shapes.read(s, facts))
                .collect::<Option<Vec<_>>>()
            else {
                stats::count("resident missing symbol");
                return Ok(());
            };
            let Some(uses) = proof
                .inputs()
                .iter()
                .map(|n| state.sealed.get(n).copied())
                .collect()
            else {
                stats::count("resident missing seal");
                return Ok(());
            };
            let Some(outputs) = (1..=proof.count())
                .map(|n| state.sealed.get(&(proof.base() + n)).copied())
                .collect()
            else {
                return Ok(());
            };
            let fresh = derive::counter() - self.before;
            state.new.add(
                name,
                Arc::new(Item {
                    opening: open.as_ref().map(|(_, th, _)| state.shapes.fact(th)),
                    names: self.names,
                    goal: self.goal,
                    tokens: self.tokens,
                    proof,
                    reads,
                    uses,
                    outputs,
                    fresh,
                }),
            );
            stats::count("resident recorded");
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests;
