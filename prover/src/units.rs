use crate::syntax::Tok;
use crate::Res;
use pel_digest::store::{quick, Key, Store};
use pel_hol::term::{FxMap, Kind, Name, Term, Type};
use pel_hol::thm::{events_from, Event, Step, Thm};
use pel_hol::trace;
use std::collections::BTreeMap;
use std::path::Path;

const VERSION: &[u8] = b"pel-unit-1";
const LIMIT: u64 = 2 << 30;

type Facts = BTreeMap<String, Thm>;

pub struct Units {
    store: Store,
    again: bool,
    names: FxMap<String, Key>,
    local: FxMap<Key, usize>,
    sealed: FxMap<usize, Key>,
    known: FxMap<(char, Name), Key>,
    events: usize,
    pub found: usize,
    pub asked: usize,
}

fn short(data: &[u8]) -> Key {
    let halves = [quick(1, data), quick(2, data)].map(u64::to_le_bytes);
    halves.concat().try_into().expect("key")
}

#[derive(Default)]
struct Shape {
    out: Vec<u8>,
    types: FxMap<Type, u32>,
    terms: FxMap<*const Kind, u32>,
    rows: FxMap<Vec<u8>, u32>,
}

impl Shape {
    fn put(&mut self, kind: u8, name: &str, ids: &[u32]) -> u32 {
        let mut row = Vec::with_capacity(16 + name.len());
        row.push(kind);
        number(&mut row, name.len());
        row.extend(name.as_bytes());
        ids.iter().for_each(|&id| number(&mut row, id as usize));
        let next = self.rows.len() as u32;
        *self.rows.entry(row).or_insert_with_key(|row| {
            self.out.extend(row);
            next
        })
    }

    fn ty(&mut self, t: &Type) -> u32 {
        if let Some(&n) = self.types.get(t) {
            return n;
        }
        let n = match t {
            Type::Var(name) => self.put(0, name, &[]),
            Type::App(name, args) => {
                let ids = args.iter().map(|a| self.ty(a)).collect::<Vec<_>>();
                self.put(1, name, &ids)
            }
        };
        self.types.insert(t.clone(), n);
        n
    }

    fn term(&mut self, t: &Term) -> u32 {
        let key = std::ptr::from_ref(t.kind());
        if let Some(&n) = self.terms.get(&key) {
            return n;
        }
        let ty = self.ty(t.ty());
        let n = match t.kind() {
            Kind::Var(name) => self.put(2, name, &[ty]),
            Kind::Const(name) => self.put(3, name, &[ty]),
            Kind::Bound(i) => self.put(4, "", &[*i, ty]),
            Kind::App(f, x) => {
                let ids = [self.term(f), self.term(x)];
                self.put(5, "", &ids)
            }
            Kind::Abs(_, body) => {
                let ids = [ty, self.term(body)];
                self.put(6, "", &ids)
            }
        };
        self.terms.insert(key, n);
        n
    }
}

fn meaning(kind: &str, terms: &[&Term]) -> Key {
    let mut shape = Shape::default();
    let ids = terms.iter().map(|t| shape.term(t)).collect::<Vec<_>>();
    ids.into_iter().for_each(|id| number(&mut shape.out, id as usize));
    shape.out.extend(kind.as_bytes());
    short(&shape.out)
}

fn statement(t: &Thm) -> Key {
    let terms = t.hyps().iter().chain([t.concl()]).collect::<Vec<_>>();
    meaning("statement", &terms)
}

struct Entry<'a> {
    goal: &'a [u8],
    uses: Vec<Key>,
    reads: Vec<(char, Name, Key)>,
    body: &'a [u8],
}

fn number(out: &mut Vec<u8>, n: usize) {
    out.extend((n as u32).to_le_bytes());
}

fn encode(goal: &Key, uses: &[Key], reads: &[(char, Name, Key)], body: &[u8]) -> Vec<u8> {
    let mut out = goal.to_vec();
    number(&mut out, uses.len());
    uses.iter().for_each(|key| out.extend(key));
    number(&mut out, reads.len());
    for (kind, name, key) in reads {
        out.push(*kind as u8);
        out.extend(key);
        number(&mut out, name.len());
        out.extend(name.as_bytes());
    }
    out.extend(body);
    out
}

fn take<'a>(data: &mut &'a [u8], size: usize) -> Option<&'a [u8]> {
    let (head, rest) = (data.get(..size)?, data.get(size..)?);
    *data = rest;
    Some(head)
}

fn count(data: &mut &[u8]) -> Option<usize> {
    let bytes = take(data, 4)?.try_into().ok()?;
    Some(u32::from_le_bytes(bytes) as usize)
}

fn decode(mut data: &[u8]) -> Option<Entry<'_>> {
    let goal = take(&mut data, 16)?;
    let (mut uses, mut reads) = (vec![], vec![]);
    for _ in 0..count(&mut data)? {
        uses.push(take(&mut data, 16)?.try_into().ok()?);
    }
    for _ in 0..count(&mut data)? {
        let kind = char::from(take(&mut data, 1)?[0]);
        let key = take(&mut data, 16)?.try_into().ok()?;
        let size = count(&mut data)?;
        let name = std::str::from_utf8(take(&mut data, size)?).ok()?;
        reads.push((kind, name.into(), key));
    }
    Some(Entry { goal, uses, reads, body: data })
}

impl Units {
    pub fn open(folder: &Path, again: bool) -> Self {
        Self {
            store: Store::open(folder, "units", LIMIT),
            again,
            names: FxMap::default(),
            local: FxMap::default(),
            sealed: FxMap::default(),
            known: FxMap::default(),
            events: 0,
            found: 0,
            asked: 0,
        }
    }

    pub fn save(&self) {
        let _ = self.store.save();
    }

    pub fn note(&mut self, name: &str, th: &Thm) {
        let key = statement(th);
        self.names.insert(name.into(), key);
        if let Step::Sealed(id) = th.step() {
            self.local.insert(key, *id);
            self.sealed.insert(*id, key);
        }
    }

    pub fn key(&self, tokens: &[(Tok, usize)]) -> Key {
        let mut out = VERSION.to_vec();
        for (token, _) in tokens {
            let (kind, text) = match token {
                Tok::Id(text) => (b'i', text),
                Tok::Sym(text) => (b's', text),
                Tok::Str(text) => (b't', text),
            };
            match self.names.get(text).filter(|_| kind == b'i') {
                Some(key) => {
                    out.push(b'n');
                    out.extend(key);
                }
                None => {
                    out.push(kind);
                    number(&mut out, text.len());
                    out.extend(text.as_bytes());
                }
            }
        }
        short(&out)
    }

    fn read(&mut self, kind: char, name: &Name, facts: &Facts) -> Key {
        if kind == 'c' {
            return Key::default();
        }
        for event in events_from(self.events) {
            self.events += 1;
            let (name, key) = match &event {
                Event::Define(name, value) => (name, meaning("define", &[value])),
                Event::TypeDef { name, abs, rep, witness } => {
                    (name, meaning(&format!("type {abs} {rep}"), &[witness.concl()]))
                }
            };
            self.known.insert(('d', name.clone()), key);
        }
        let kind = if kind == 't' { 'd' } else { kind };
        if let Some(key) = self.known.get(&(kind, name.clone())) {
            return *key;
        }
        let key = match facts.get(&**name).filter(|_| kind == 'f') {
            Some(th) => statement(th),
            None => Key::default(),
        };
        self.known.insert((kind, name.clone()), key);
        key
    }

    pub fn find(&mut self, key: &Key, goal: &Term, facts: &Facts) -> Res<Option<Thm>> {
        self.asked += 1;
        if self.again {
            return Ok(None);
        }
        let Some(data) = self.store.get(key) else { return Ok(None) };
        let Some(entry) = decode(&data).filter(|e| e.goal == meaning("statement", &[goal])) else {
            return Ok(None);
        };
        let uses = entry.uses.iter().map(|k| self.local.get(k).copied()).collect::<Option<Vec<_>>>();
        let Some(uses) = uses else { return Ok(None) };
        if !entry.reads.iter().all(|(kind, name, key)| self.read(*kind, name, facts) == *key) {
            return Ok(None);
        }
        let reads = entry.reads.into_iter().map(|(kind, name, _)| (kind, name)).collect::<Vec<_>>();
        let th = trace::unpack(goal, entry.body, &uses, &reads)?;
        self.found += usize::from(th.is_some());
        Ok(th)
    }

    pub fn learn(&mut self, key: Key, th: &Thm, facts: &Facts) -> Res<()> {
        let own = match th.step() {
            Step::Sealed(id) => *id,
            _ => return Ok(()),
        };
        let sealed = &self.sealed;
        let outside = |id| id != own && sealed.contains_key(&id);
        let Some(packed) = trace::pack(th, outside)? else { return Ok(()) };
        let uses = packed.uses.iter().map(|id| self.sealed[id]).collect::<Vec<_>>();
        let reads = packed.reads.into_iter().map(|(kind, name)| {
            let key = self.read(kind, &name, facts);
            (kind, name, key)
        });
        let reads = reads.collect::<Vec<_>>();
        self.store.put(key, encode(&statement(th), &uses, &reads, &packed.body));
        Ok(())
    }
}
