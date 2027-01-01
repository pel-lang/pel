use crate::syntax::Tok;
use crate::Res;
use pel_digest::sha256;
use pel_digest::store::{room, Key, Store};
use pel_hol::term::{const_type, FxMap, Kind, Name, Term, Type};
use pel_hol::thm::{events_from, Event, Step, Thm};
use pel_hol::trace;
use std::collections::BTreeMap;
use std::path::Path;
use std::rc::Rc;

const VERSION: &[u8] = b"pel-unit-6";

type Facts = BTreeMap<String, Thm>;

type Read = (char, Name, Key);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Place {
    Fact(Key),
    Part(Key, usize),
}

struct Block {
    uses: Vec<Place>,
    reads: Vec<usize>,
    body: Vec<u8>,
}

struct Bundle {
    names: Vec<(String, Name)>,
    reads: Vec<Read>,
    blocks: Vec<Block>,
}

pub struct Units {
    store: Store,
    rules: Option<(Vec<Thm>, Key)>,
    again: bool,
    names: FxMap<String, Key>,
    local: FxMap<Place, usize>,
    sealed: FxMap<usize, Place>,
    bundles: FxMap<Key, Option<Rc<Bundle>>>,
    known: FxMap<(char, Name), Key>,
    pending: FxMap<Name, Event>,
    events: usize,
    pub found: usize,
    pub asked: usize,
}

fn short(data: &[u8]) -> Key {
    sha256(data)[..16].try_into().expect("key")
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

pub(crate) fn imported(name: &str, thm: &Thm) -> bool {
    matches!(thm.step(), Step::Named(provider) if provider.as_ref() == name)
}

fn statement(t: &Thm) -> Key {
    let terms = t.hyps().iter().chain([t.concl()]).collect::<Vec<_>>();
    meaning("statement", &terms)
}

#[derive(Default)]
struct Statement {
    out: Vec<u8>,
    types: FxMap<Type, usize>,
    terms: FxMap<*const Kind, usize>,
    held: Vec<Term>,
}

impl Statement {
    fn row(&mut self, kind: u8, name: &str, ids: &[usize]) {
        self.out.push(kind);
        text(&mut self.out, name);
        number(&mut self.out, ids.len());
        ids.iter().for_each(|&id| number(&mut self.out, id));
    }

    fn ty(&mut self, t: &Type) -> usize {
        if let Some(&n) = self.types.get(t) {
            return n;
        }
        match t {
            Type::Var(name) => self.row(b'v', name, &[]),
            Type::App(name, args) => {
                let ids = args.iter().map(|a| self.ty(a)).collect::<Vec<_>>();
                self.row(b't', name, &ids);
            }
        }
        self.types.insert(t.clone(), self.types.len());
        self.types.len() - 1
    }

    fn term(&mut self, t: &Term) -> Res<usize> {
        let key = std::ptr::from_ref(t.kind());
        if let Some(&n) = self.terms.get(&key) {
            return Ok(n);
        }
        match t.kind() {
            Kind::Var(name) | Kind::Const(name) => {
                let ty = self.ty(t.ty());
                if matches!(t.kind(), Kind::Var(_)) {
                    self.row(b'x', name, &[ty]);
                } else {
                    let general = self.ty(&const_type(name).ok_or("an unknown constant")?);
                    self.row(b'c', name, &[ty, general]);
                }
            }
            Kind::App(f, x) => {
                let ids = [self.term(f)?, self.term(x)?];
                self.row(b'a', "", &ids);
            }
            Kind::Abs(name, _) => {
                let (from, _) = t.ty().dest_fun().ok_or("an abstraction without a function type")?;
                let x = Term::var(name, from.clone())?;
                let ids = [self.term(&x)?, self.term(&t.open(&x)?)?];
                self.row(b'l', "", &ids);
            }
            Kind::Bound(_) => return Err("a loose bound variable".into()),
        }
        self.held.push(t.clone());
        self.terms.insert(key, self.terms.len());
        Ok(self.terms.len() - 1)
    }
}

fn written(goal: &Term) -> Option<Vec<u8>> {
    let mut statement = Statement::default();
    statement.term(goal).ok()?;
    Some(statement.out).filter(|out| read_back(out).is_some_and(|t| t == *goal))
}

fn read_back(mut data: &[u8]) -> Option<Term> {
    let (mut types, mut terms) = (Vec::<Type>::new(), Vec::<Term>::new());
    while !data.is_empty() {
        let (kind, name) = (take(&mut data, 1)?[0], word(&mut data)?);
        let ids = (0..count(&mut data)?).map(|_| count(&mut data)).collect::<Option<Vec<_>>>()?;
        let made = match (kind, ids.as_slice()) {
            (b'v', []) => {
                types.push(Type::Var(name.into()));
                continue;
            }
            (b't', ids) => {
                let args = ids.iter().map(|&id| types.get(id).cloned()).collect::<Option<Vec<_>>>()?;
                types.push(Type::App(name.into(), args.into()));
                continue;
            }
            (b'x', &[ty]) => Term::var(name, types.get(ty)?.clone()),
            (b'c', &[ty, general]) if const_type(name).as_ref() == types.get(general) => {
                Term::constant(name, types.get(ty)?.clone())
            }
            (b'a', &[f, x]) => Term::app(terms.get(f)?, terms.get(x)?),
            (b'l', &[x, body]) => Term::abs(terms.get(x)?, terms.get(body)?),
            _ => return None,
        };
        terms.push(made.ok()?);
    }
    terms.pop().filter(|t| *t.ty() == Type::bool())
}

struct Entry<'a> {
    goal: Key,
    unit: Key,
    root: Place,
    says: &'a [u8],
}

fn number(out: &mut Vec<u8>, mut n: usize) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

fn text(out: &mut Vec<u8>, text: &str) {
    number(out, text.len());
    out.extend(text.as_bytes());
}

fn put(out: &mut Vec<u8>, place: Place, own: &Key) {
    match place {
        Place::Fact(key) => {
            out.push(0);
            out.extend(key);
        }
        Place::Part(key, n) if key == *own => {
            out.push(1);
            number(out, n);
        }
        Place::Part(key, n) => {
            out.push(2);
            out.extend(key);
            number(out, n);
        }
    }
}

fn place(data: &mut &[u8], own: &Key) -> Option<Place> {
    let kind = take(data, 1)?[0];
    let mut key = || take(data, 16)?.try_into().ok();
    Some(match kind {
        0 => Place::Fact(key()?),
        1 => Place::Part(*own, count(data)?),
        2 => Place::Part(key()?, count(data)?),
        _ => return None,
    })
}

fn encode(names: &[String], reads: &[Read], blocks: &[Block], own: &Key) -> Vec<u8> {
    let mut out = VERSION.to_vec();
    number(&mut out, names.len());
    names.iter().for_each(|name| text(&mut out, name));
    number(&mut out, reads.len());
    for (kind, name, key) in reads {
        out.push(*kind as u8);
        out.extend(key);
        text(&mut out, name);
    }
    number(&mut out, blocks.len());
    for block in blocks {
        number(&mut out, block.uses.len());
        block.uses.iter().for_each(|&used| put(&mut out, used, own));
        number(&mut out, block.reads.len());
        block.reads.iter().for_each(|&n| number(&mut out, n));
        number(&mut out, block.body.len());
        out.extend(&block.body);
    }
    out
}

fn take<'a>(data: &mut &'a [u8], size: usize) -> Option<&'a [u8]> {
    let (head, rest) = (data.get(..size)?, data.get(size..)?);
    *data = rest;
    Some(head)
}

fn count(data: &mut &[u8]) -> Option<usize> {
    let (mut n, mut shift) = (0usize, 0);
    loop {
        let byte = take(data, 1)?[0];
        n |= usize::from(byte & 127).checked_shl(shift)?;
        if byte < 128 {
            return Some(n);
        }
        shift += 7;
    }
}

fn word<'a>(data: &mut &'a [u8]) -> Option<&'a str> {
    let size = count(data)?;
    std::str::from_utf8(take(data, size)?).ok()
}

fn list<T>(data: &mut &[u8], mut one: impl FnMut(&mut &[u8]) -> Option<T>) -> Option<Vec<T>> {
    (0..count(data)?).map(|_| one(data)).collect()
}

fn decode(mut data: &[u8], own: &Key) -> Option<(Vec<String>, Vec<Read>, Vec<Block>)> {
    if short(data) != *own || take(&mut data, VERSION.len())? != VERSION {
        return None;
    }
    let names = list(&mut data, |data| Some(word(data)?.to_owned()))?;
    let reads = list(&mut data, |data| {
        let kind = char::from(take(data, 1)?[0]);
        let key = take(data, 16)?.try_into().ok()?;
        Some((kind, word(data)?.into(), key))
    })?;
    let blocks = list(&mut data, |data| {
        let uses = list(data, |data| place(data, own))?;
        let reads = list(data, count)?;
        let size = count(data)?;
        Some(Block { uses, reads, body: take(data, size)?.to_vec() })
    })?;
    data.is_empty().then_some((names, reads, blocks))
}

impl Entry<'_> {
    fn encode(&self) -> Vec<u8> {
        let mut out = [self.goal, self.unit].concat();
        put(&mut out, self.root, &Key::default());
        out.extend(self.says);
        out
    }

    fn decode(mut data: &[u8]) -> Option<Entry<'_>> {
        let goal = take(&mut data, 16)?.try_into().ok()?;
        let unit = take(&mut data, 16)?.try_into().ok()?;
        let root = place(&mut data, &Key::default())?;
        Some(Entry { goal, unit, root, says: data })
    }
}

impl Units {
    pub fn open(folder: &Path, again: bool) -> Self {
        Self {
            store: Store::open(folder, "units", room()),
            rules: None,
            again,
            names: FxMap::default(),
            local: FxMap::default(),
            sealed: FxMap::default(),
            bundles: FxMap::default(),
            known: FxMap::default(),
            pending: FxMap::default(),
            events: 0,
            found: 0,
            asked: 0,
        }
    }

    pub fn save(&self) {
        let _ = self.store.save();
    }

    pub fn note(&mut self, name: &str, th: &Thm) {
        self.file(name, th, statement(th));
    }

    fn file(&mut self, name: &str, th: &Thm, key: Key) {
        self.names.insert(name.into(), key);
        if let Step::Sealed(id) = th.step() {
            self.local.insert(Place::Fact(key), *id);
            self.sealed.insert(*id, Place::Fact(key));
        }
    }

    fn rules(&mut self, rules: &[Thm]) -> Key {
        if let Some((known, key)) = &self.rules {
            if known.len() == rules.len() && known.iter().zip(rules).all(|(a, b)| std::ptr::eq(a.step(), b.step())) {
                return *key;
            }
        }
        let data = rules.iter().flat_map(statement).collect::<Vec<_>>();
        let key = short(&data);
        self.rules = Some((rules.to_vec(), key));
        key
    }

    pub fn key(&mut self, tokens: &[(Tok, usize)], rules: &[Thm]) -> Key {
        let mut out = VERSION.to_vec();
        out.extend(self.rules(rules));
        let mut previous = None;
        for (token, line) in tokens {
            if previous.replace(line).is_some_and(|n| n != line) {
                out.push(b'\n');
            }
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

    fn read(&mut self, kind: char, name: &Name, facts: &Facts) -> Option<Key> {
        let kind = if kind == 't' { 'd' } else { kind };
        if kind == 'd' {
            for event in events_from(self.events) {
                self.events += 1;
                let symbol = match &event {
                    Event::Define(symbol, _) | Event::TypeDef { name: symbol, .. } => symbol.clone(),
                };
                self.pending.insert(symbol, event);
            }
            if let Some(event) = self.pending.remove(name) {
                let key = match &event {
                    Event::Define(_, value) => meaning("define", &[value]),
                    Event::TypeDef { abs, rep, witness, .. } => meaning(&format!("type {abs} {rep}"), &[witness.concl()]),
                };
                self.known.insert((kind, name.clone()), key);
                return Some(key);
            }
        }
        if let Some(key) = self.known.get(&(kind, name.clone())) {
            return Some(*key);
        }
        let key = match kind {
            'f' => statement(facts.get(&**name).filter(|th| imported(name, th))?),
            'c' => {
                let mut shape = Statement::default();
                shape.ty(&const_type(name)?);
                short(&shape.out)
            }
            _ => return None,
        };
        self.known.insert((kind, name.clone()), key);
        Some(key)
    }

    pub fn find(&mut self, key: &Key, name: &str, facts: &Facts) -> Res<Option<Thm>> {
        self.asked += 1;
        if self.again {
            return Ok(None);
        }
        let Some(data) = self.store.get(key) else { return Ok(None) };
        let Some(entry) = Entry::decode(&data).filter(|e| e.unit == *key) else { return Ok(None) };
        let Some(goal) = read_back(entry.says) else { return Ok(None) };
        let Some(id) = self.fetch(entry.root, facts)? else { return Ok(None) };
        let th = trace::stored(&goal, id)?;
        self.found += 1;
        self.file(name, &th, entry.goal);
        Ok(Some(th))
    }

    fn bundle(&mut self, key: Key, facts: &Facts) -> Option<Rc<Bundle>> {
        if let Some(found) = self.bundles.get(&key) {
            return found.clone();
        }
        let found = self.store.get(&key).and_then(|data| decode(&data, &key));
        let found = found.filter(|(_, reads, _)| reads.iter().all(|(kind, name, key)| self.read(*kind, name, facts) == Some(*key)));
        let found = found.map(|(names, reads, blocks)| {
            let short = trace::shortened(&names);
            Rc::new(Bundle { names: names.into_iter().zip(short).collect(), reads, blocks })
        });
        self.bundles.insert(key, found.clone());
        found
    }

    fn fetch(&mut self, root: Place, facts: &Facts) -> Res<Option<usize>> {
        let mut order = vec![];
        let mut seen = FxMap::default();
        let mut todo = vec![(root, false)];
        while let Some((place, ready)) = todo.pop() {
            if ready {
                order.push(place);
                continue;
            }
            if self.local.contains_key(&place) || seen.insert(place, ()).is_some() {
                continue;
            }
            let Place::Part(key, n) = place else { return Ok(None) };
            let Some(bundle) = self.bundle(key, facts) else { return Ok(None) };
            let Some(block) = bundle.blocks.get(n) else { return Ok(None) };
            todo.push((place, true));
            todo.extend(block.uses.iter().map(|&used| (used, false)));
        }
        for place in order {
            let Place::Part(key, n) = place else { return Ok(None) };
            let Some(bundle) = self.bundle(key, facts) else { return Ok(None) };
            let block = &bundle.blocks[n];
            let uses = block.uses.iter().map(|used| self.local.get(used).copied()).collect::<Option<Vec<_>>>();
            let reads = block.reads.iter().map(|&n| bundle.reads.get(n).map(|(kind, name, _)| (*kind, name.clone())));
            let (Some(uses), Some(reads)) = (uses, reads.collect()) else { return Ok(None) };
            let Some(id) = trace::unpack(&block.body, &bundle.names, &uses, reads)? else { return Ok(None) };
            self.local.insert(place, id);
            self.sealed.entry(id).or_insert(place);
        }
        Ok(self.local.get(&root).copied())
    }

    pub fn learn(&mut self, key: Key, th: &Thm, facts: &Facts) -> Res<()> {
        let own = match th.step() {
            Step::Sealed(id) => *id,
            _ => return Ok(()),
        };
        let Some(says) = written(th.concl()).filter(|_| th.hyps().is_empty()) else { return Ok(()) };
        let Some(packed) = trace::pack(th, |id| self.sealed.contains_key(&id))? else { return Ok(()) };
        let mut places = FxMap::default();
        let mut listed = FxMap::default();
        let mut reads = vec![];
        let mut blocks = Vec::with_capacity(packed.parts.len());
        for (n, part) in packed.parts.iter().enumerate() {
            let place = |id: &usize| places.get(id).or_else(|| self.sealed.get(id)).copied();
            let Some(uses) = part.uses.iter().map(place).collect() else { return Ok(()) };
            let needs = part.reads.iter().map(|(kind, name)| {
                *listed.entry((*kind, name.clone())).or_insert_with(|| {
                    reads.push((*kind, name.clone()));
                    reads.len() - 1
                })
            });
            blocks.push(Block { uses, reads: needs.collect(), body: part.body.clone() });
            places.insert(part.id, Place::Part(Key::default(), n));
        }
        let reads = reads.into_iter().map(|(kind, name)| {
            let key = self.read(kind, &name, facts)?;
            Some((kind, name, key))
        });
        let Some(reads) = reads.collect::<Option<Vec<_>>>() else { return Ok(()) };
        let data = encode(&packed.names, &reads, &blocks, &Key::default());
        let bundle = short(&data);
        if self.store.get(&bundle).is_none() {
            self.store.put(bundle, data);
        }
        for (n, part) in packed.parts.iter().enumerate() {
            self.local.insert(Place::Part(bundle, n), part.id);
            if part.id != own {
                self.sealed.insert(part.id, Place::Part(bundle, n));
            }
        }
        let root = Place::Part(bundle, packed.parts.len() - 1);
        self.store.put(key, Entry { goal: statement(th), unit: key, root, says: &says }.encode());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{show, term};

    #[test]
    fn a_late_definition_replaces_a_miss_without_hashing_its_neighbors() -> Res<()> {
        let folder = std::env::temp_dir().join(format!("pel-reads-{}", std::process::id()));
        let mut units = Units::open(&folder, false);
        let mut script = crate::script::Script::new()?;
        let successor: Name = "SUC".into();
        assert_eq!(units.read('d', &successor, &script.ctx.thms), None);
        script.load(include_str!("../theories/bool.thy"))?;
        script.load(include_str!("../theories/num.thy"))?;
        let facts = &script.ctx.thms;
        assert_eq!(units.read('f', &"add_comm".into(), facts), None);
        let mut expected = BTreeMap::new();
        for event in events_from(0) {
            let (name, key) = match event {
                Event::Define(name, value) => (name, meaning("define", &[&value])),
                Event::TypeDef { name, abs, rep, witness } => (name, meaning(&format!("type {abs} {rep}"), &[witness.concl()])),
            };
            expected.insert(name, key);
        }
        assert_eq!(units.read('t', &"num".into(), facts), Some(expected["num"]));
        assert!(units.pending.contains_key(&successor));
        assert_eq!(units.read('d', &successor, facts), Some(expected["SUC"]));
        assert!(!units.pending.contains_key(&successor));
        for (name, key) in expected {
            assert_eq!(units.read('d', &name, facts), Some(key), "{name}");
        }
        assert!(units.pending.is_empty());
        Ok(())
    }

    #[test]
    fn a_stored_statement_reads_back_with_its_names() -> Res<()> {
        let mut script = crate::script::Script::new()?;
        for text in [include_str!("../theories/bool.thy"), include_str!("../theories/num.thy")] {
            script.load(text)?;
        }
        for text in [
            "!x y. x + y = y + (x:num)",
            "!x. (?x. x = SUC x) \\/ (!x:bool. x \\/ ~x) \\/ x = 0",
            "!f:num -> num. (\\x. f (f x)) = (\\x. f x) ==> (?y x. f x = y)",
            "!(p:'a -> bool) x. p x ==> (?y. p y)",
        ] {
            let goal = term(text)?;
            let out = written(&goal).ok_or(text)?;
            let back = read_back(&out).ok_or(text)?;
            assert_eq!(goal, back);
            assert_eq!(show(&goal), show(&back));
            for at in 0..out.len() {
                let _ = read_back(&out[..at]);
                let mut bad = out.clone();
                bad[at] ^= 1;
                let _ = read_back(&bad);
            }
        }
        assert!(written(&term("x + 1 = 1 + x")?).is_some());
        let mut other = written(&term("SUC 0 = 0")?).ok_or("a closed statement")?;
        assert!(read_back(&other).is_some());
        let at = other.windows(3).position(|w| w == b"SUC").ok_or("no name")?;
        other[at..at + 3].copy_from_slice(b"SUD");
        assert!(read_back(&other).is_none());
        assert!(written(&term("\\x. x + 1")?).is_none());
        Ok(())
    }

    fn run(folder: &Path, names: &[&str]) -> (usize, usize, Vec<String>) {
        std::thread::scope(|scope| {
            let work = || -> Res<_> {
                trace::record(&folder.join("proof"), Default::default())?;
                let mut script = crate::script::Script::new()?;
                script.load(include_str!("../theories/bool.thy"))?;
                script.load(include_str!("../theories/num.thy"))?;
                script.units = Some(Units::open(&folder.join("store"), false));
                for name in names {
                    script.load(&format!("theorem {name}: !x y. x + y = y + x /\\ x = x proof intro; conjs >> {{ apply add_comm | simp }} qed"))?;
                }
                let units = script.units.take().ok_or("no store")?;
                units.save();
                let shown = script.statements.iter().rev().take(names.len()).map(|(_, th, _)| show(th.concl()));
                Ok((units.found, units.asked, shown.collect()))
            };
            scope.spawn(move || work().expect("proofs")).join().expect("a run")
        })
    }

    #[test]
    fn stored_parts_are_found_and_damaged_ones_are_proved_again() {
        let folder = std::env::temp_dir().join(format!("pel-units-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let first = run(&folder, &["one", "two"]);
        let second = run(&folder, &["one", "two"]);
        assert_eq!(second.0, 2);
        assert_eq!((first.1, &first.2), (second.1, &second.2));
        for entry in std::fs::read_dir(folder.join("store")).unwrap().flatten() {
            let mut data = std::fs::read(entry.path()).unwrap();
            data.iter_mut().skip(60).step_by(97).for_each(|b| *b ^= 1);
            std::fs::write(entry.path(), data).unwrap();
        }
        let third = run(&folder, &["one", "two"]);
        assert_eq!(first.2, third.2);
        std::fs::remove_dir_all(&folder).unwrap();
    }

    fn attempt(path: &Path, text: &str, units: bool) -> Res<usize> {
        std::thread::scope(|scope| {
            scope.spawn(|| {
                trace::record(&path.join("proof"), Default::default())?;
                let mut script = crate::script::Script::new()?;
                script.load(include_str!("../theories/bool.thy"))?;
                if units {
                    script.units = Some(Units::open(&path.join("store"), false));
                }
                script.load(text)?;
                let Some(store) = script.units else { return Ok(0) };
                store.save();
                Ok(store.found)
            }).join().expect("proof worker")
        })
    }

    #[test]
    fn command_arguments_must_stay_on_the_same_line() {
        let dir = std::env::temp_dir().join(format!("pel-unit-lines-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let text = "theorem witness: !p. ~~p <=> p proof intro; apply nnf_not_not qed";
        let split = text.replace("apply nnf_not_not", "apply\nnnf_not_not");
        let fresh = attempt(&dir, &split, false).unwrap_err();
        assert!(fresh.contains("apply"), "{fresh}");
        assert_eq!(attempt(&dir, text, true), Ok(0));
        assert_eq!(attempt(&dir, &format!("\n{text}"), true), Ok(1));
        assert_eq!(attempt(&dir, &split, true), Err(fresh));
        assert_eq!(attempt(&dir, text, true), Ok(1));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn taking_a_rule_out_of_the_simplifier_forces_a_new_proof() {
        let dir = std::env::temp_dir().join(format!("pel-unit-rules-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let text = "define flag = T;
theorem prior [simp]: flag proof unfold [flag_def]; taut qed
theorem witness: flag proof simp qed";
        let without = text.replace(" [simp]", "");
        let fresh = attempt(&dir, &without, false).unwrap_err();
        assert!(fresh.contains("simp"), "{fresh}");
        assert_eq!(attempt(&dir, text, true), Ok(0));
        assert_eq!(attempt(&dir, text, true), Ok(2));
        assert_eq!(attempt(&dir, &without, true), Err(fresh));
        assert_eq!(attempt(&dir, text, true), Ok(2));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_constant_only_used_inside_the_proof_keeps_its_declared_type() {
        let dir = std::env::temp_dir().join(format!("pel-unit-constant-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let text = r#"define probe = T;
theorem any: !p:bool. T proof intro; taut qed
theorem answer: T proof apply any "probe" qed"#;
        let same = text.replace("probe = T", "probe = F");
        let changed = text.replace("probe = T", r"probe = (\p:bool. p)");
        let fresh = attempt(&dir, &changed, false).unwrap_err();
        assert_eq!(attempt(&dir, text, true), Ok(0));
        assert_eq!(attempt(&dir, &same, true), Ok(2));
        assert_eq!(attempt(&dir, &changed, true), Err(fresh));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_block_is_stored_once() {
        let own = Key::default();
        let body = vec![7; 100];
        let block = |uses| Block { uses, reads: vec![0], body: body.clone() };
        let blocks = [block(vec![Place::Fact([1; 16])]), block(vec![Place::Part(own, 0), Place::Part([2; 16], 5)])];
        let data = encode(&["n".into()], &[('d', "n".into(), [3; 16])], &blocks, &own);
        let key = short(&data);
        let (names, reads, back) = decode(&data, &key).unwrap();
        assert_eq!((names, reads.len()), (vec!["n".to_string()], 1));
        assert!(back[1].uses == [Place::Part(key, 0), Place::Part([2; 16], 5)]);
        assert!(back[0].uses == [Place::Fact([1; 16])] && back[0].body == body);
        for at in 0..data.len() {
            let mut bad = data.clone();
            bad[at] ^= 1;
            assert!(decode(&bad, &key).is_none());
            assert!(decode(&data[..at], &key).is_none());
            let _ = decode(&bad, &short(&bad));
        }
    }

    #[test]
    fn numbers_keep_their_value() {
        for n in [0, 1, 127, 128, 16383, 16384, u32::MAX as usize, usize::MAX] {
            let mut out = vec![];
            number(&mut out, n);
            assert_eq!(count(&mut out.as_slice()), Some(n));
        }
        assert_eq!(count(&mut [255u8; 12].as_slice()), None);
    }
}
