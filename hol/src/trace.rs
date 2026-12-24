mod pack;

use crate::term::{Fx, FxMap, Kind, Name, Term, Type};
use crate::thm::{events_from, Event, Step, Thm};
use crate::Res;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt::Write;
use std::fs::File;
use std::hash::{Hash, Hasher};
use std::io::{Read, Seek, SeekFrom, Write as _};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum Op {
    Var,
    Const,
    Bound,
    App,
    Lam,
    Refl,
    Trans,
    Comb,
    Abs,
    Beta,
    Assume,
    EqMp,
    Deduct,
    Sealed,
}

impl Op {
    fn text(&self) -> &'static str {
        match self {
            Self::Var => "v",
            Self::Const => "c",
            Self::Bound => "b",
            Self::App => "a",
            Self::Lam => "l",
            Self::Refl => "REFL",
            Self::Trans => "TRANS",
            Self::Comb => "COMB",
            Self::Abs => "ABS",
            Self::Beta => "BETA",
            Self::Assume => "ASSUME",
            Self::EqMp => "EQMP",
            Self::Deduct => "DEDUCT",
            Self::Sealed => "SEALED",
        }
    }
}

#[derive(Hash, PartialEq, Eq)]
enum Row {
    Unary(Op, usize),
    Binary(Op, usize, usize),
    Name(Op, Name, usize),
    Other(String),
}

fn argument(out: &mut String, value: usize) {
    out.push(' ');
    let mut digits = [b'0'; 3 * std::mem::size_of::<usize>()];
    let mut start = digits.len();
    let mut v = value;
    loop {
        start -= 1;
        digits[start] += (v % 10) as u8;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    out.push_str(std::str::from_utf8(&digits[start..]).unwrap());
}

#[derive(Hash, PartialEq, Eq)]
struct Indices(u64);

impl Indices {
    #[inline]
    fn packed(op: Op, a: usize, b: usize, binary: bool) -> Option<Self> {
        if (a | b) >= 1 << 29 || (op as u64) >= 32 {
            return None;
        }
        let key = ((op as u64) << 59) | (u64::from(binary) << 58)
            | ((a as u64) << 29) | (b as u64);
        Some(Self(key.wrapping_mul(0x9e3779b97f4a7c15).rotate_left(32)))
    }
}

#[derive(Default)]
struct Rows {
    indexed: FxMap<Indices, usize>,
    other: FxMap<Row, usize>,
    texts: FxMap<Box<str>, usize>,
}

impl Rows {
    fn clear(&mut self) {
        self.indexed.clear();
        self.other.clear();
        self.texts.clear();
    }

    fn len(&self) -> usize {
        self.indexed.len() + self.other.len() + self.texts.len()
    }

    fn text(&mut self, text: &str, out: &mut String) -> usize {
        if let Some(n) = self.texts.get(text) {
            return *n;
        }
        let n = self.len();
        out.push_str(text);
        out.push('\n');
        self.texts.insert(text.into(), n);
        n
    }
}

impl Row {
    fn indices(&self) -> Option<Indices> {
        match *self {
            Self::Unary(op, a) => Indices::packed(op, a, 0, false),
            Self::Binary(op, a, b) => Indices::packed(op, a, b, true),
            _ => None,
        }
    }

    fn intern(self, ids: &mut Rows, out: &mut String) -> usize {
        if let Row::Other(text) = &self {
            return ids.text(text, out);
        }
        let n = ids.len();
        if let Some(key) = self.indices() {
            *ids.indexed.entry(key).or_insert_with(|| self.emit(out, n))
        } else {
            *ids.other.entry(self).or_insert_with_key(|row| row.emit(out, n))
        }
    }

    fn emit(&self, out: &mut String, n: usize) -> usize {
        match self {
            Row::Unary(op, a) => {
                out.push_str(op.text());
                argument(out, *a);
            }
            Row::Binary(op, a, b) => {
                out.push_str(op.text());
                argument(out, *a);
                argument(out, *b);
            }
            Row::Name(op, name, ty) => {
                out.push_str(op.text());
                out.push(' ');
                out.push_str(name);
                argument(out, *ty);
            }
            Row::Other(text) => out.push_str(text),
        }
        out.push('\n');
        n
    }
}

#[derive(Default)]
struct Pointers(FxMap<usize, usize>);

impl Pointers {
    #[inline]
    fn index(t: *const ()) -> usize {
        (t as usize).wrapping_mul(0x9e3779b97f4a7c15_u64 as usize).rotate_right(usize::BITS / 2)
    }

    #[inline]
    fn get(&self, t: &*const ()) -> Option<&usize> {
        self.0.get(&Self::index(*t))
    }

    #[inline]
    fn insert(&mut self, t: *const (), value: usize) {
        self.0.insert(Self::index(t), value);
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn capacity(&self) -> usize {
        self.0.capacity()
    }
}

#[derive(Default)]
struct Variables {
    numbers: FxMap<Name, usize>,
    names: Vec<Name>,
}

impl Variables {
    fn number(&mut self, name: &str) -> usize {
        if let Some(n) = self.numbers.get(name) {
            return *n;
        }
        let (n, name) = (self.names.len(), Name::from(name));
        self.numbers.insert(name.clone(), n);
        self.names.push(name);
        n
    }

    fn short(&mut self, name: &str) -> Name {
        if name.contains('%') {
            format!("%{}", self.number(name)).into()
        } else {
            name.into()
        }
    }

    fn long<'a>(&'a self, short: &'a str) -> Option<&'a str> {
        match short.strip_prefix('%') {
            Some(n) => self.names.get(n.parse::<usize>().ok()?).map(|name| &**name),
            None => Some(short),
        }
    }
}

#[derive(Default)]
struct Writer {
    out: String,
    text: String,
    types: FxMap<Type, usize>,
    terms: Pointers,
    shapes: Rows,
    thms: Pointers,
    steps: Rows,
    uses: BTreeSet<usize>,
    reads: Vec<(char, Name)>,
    variables: Variables,
}

impl Writer {
    fn line(&mut self, text: &str) {
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn words(&mut self, words: &[&str], values: &[usize]) {
        for (i, w) in words.iter().enumerate() {
            if i > 0 {
                self.out.push(' ');
            }
            self.out.push_str(w);
        }
        for v in values {
            argument(&mut self.out, *v);
        }
        self.out.push('\n');
    }

    fn ty(&mut self, t: &Type) -> usize {
        if let Some(n) = self.types.get(t) {
            return *n;
        }
        match t {
            Type::Var(n) => {
                self.out.push_str("tv ");
                self.out.push_str(n);
            }
            Type::App(n, args) => {
                if !matches!(&**n, "bool" | "ind" | "fun") {
                    self.reads.push(('t', n.clone()));
                }
                let mut ids = [0usize; 4];
                let wide: Vec<usize>;
                let ids: &[usize] = if args.len() <= ids.len() {
                    for (slot, a) in ids.iter_mut().zip(args.iter()) {
                        *slot = self.ty(a);
                    }
                    &ids[..args.len()]
                } else {
                    wide = args.iter().map(|a| self.ty(a)).collect();
                    &wide
                };
                self.out.push_str("ta ");
                self.out.push_str(n);
                for id in ids {
                    argument(&mut self.out, *id);
                }
            }
        }
        self.out.push('\n');
        let n = self.types.len();
        self.types.insert(t.clone(), n);
        n
    }

    fn term(&mut self, t: &Term) -> usize {
        if let Some(n) = self.terms.get(&t.key()) {
            return *n;
        }
        let row = match t.kind() {
            Kind::Var(n) => Row::Name(Op::Var, self.variables.short(n), self.ty(t.ty())),
            Kind::Const(n) => {
                if !matches!(&**n, "=" | "@") {
                    self.reads.push(('c', n.clone()));
                }
                Row::Name(Op::Const, n.clone(), self.ty(t.ty()))
            }
            Kind::Bound(i) => Row::Binary(Op::Bound, *i as usize, self.ty(t.ty())),
            Kind::App(f, x) => Row::Binary(Op::App, self.term(f), self.term(x)),
            Kind::Abs(_, body) => Row::Binary(Op::Lam, self.ty(t.ty()), self.term(body)),
        };
        let n = row.intern(&mut self.shapes, &mut self.out);
        self.terms.insert(t.key(), n);
        n
    }

    fn reference(&mut self, op: &str, kind: char, name: &Name) -> usize {
        self.reads.push((kind, name.clone()));
        self.named(op, name)
    }

    fn named(&mut self, op: &str, name: &str) -> usize {
        let mut text = std::mem::take(&mut self.text);
        text.clear();
        text.push_str(op);
        text.push(' ');
        text.push_str(name);
        let n = self.steps.text(&text, &mut self.out);
        self.text = text;
        n
    }

    fn texted(&mut self, text: String) -> usize {
        let n = self.steps.text(&text, &mut self.out);
        self.text = text;
        n
    }

    fn thm(&mut self, t: &Thm) -> usize {
        if let Some(n) = self.thms.get(&t.key()) {
            return *n;
        }
        let row = match t.step() {
            Step::Refl(a) => Row::Unary(Op::Refl, self.term(a)),
            Step::Trans(a, b) => Row::Binary(Op::Trans, self.thm(a), self.thm(b)),
            Step::Comb(a, b) => Row::Binary(Op::Comb, self.thm(a), self.thm(b)),
            Step::Abs(x, a) => Row::Binary(Op::Abs, self.term(x), self.thm(a)),
            Step::Beta(a) => Row::Unary(Op::Beta, self.term(a)),
            Step::Assume(a) => Row::Unary(Op::Assume, self.term(a)),
            Step::EqMp(a, b) => Row::Binary(Op::EqMp, self.thm(a), self.thm(b)),
            Step::Deduct(a, b) => Row::Binary(Op::Deduct, self.thm(a), self.thm(b)),
            Step::InstType(map, a) => {
                let a = self.thm(a);
                let mut text = std::mem::take(&mut self.text);
                text.clear();
                text.push_str("INSTTYPE");
                argument(&mut text, a);
                for (n, t) in map {
                    text.push(' ');
                    text.push_str(n);
                    argument(&mut text, self.ty(t));
                }
                let n = self.texted(text);
                self.thms.insert(t.key(), n);
                return n;
            }
            Step::Inst(map, a) => {
                let a = self.thm(a);
                let mut text = std::mem::take(&mut self.text);
                text.clear();
                text.push_str("INST");
                argument(&mut text, a);
                for (x, t) in map {
                    argument(&mut text, self.term(x));
                    argument(&mut text, self.term(t));
                }
                let n = self.texted(text);
                self.thms.insert(t.key(), n);
                return n;
            }
            Step::Define(n) => {
                let n = self.reference("DEF", 'd', n);
                self.thms.insert(t.key(), n);
                return n;
            }
            Step::TypeAbsRep(n) => {
                let n = self.reference("ABSREP", 't', n);
                self.thms.insert(t.key(), n);
                return n;
            }
            Step::TypeRepAbs(n) => {
                let n = self.reference("REPABS", 't', n);
                self.thms.insert(t.key(), n);
                return n;
            }
            Step::Axiom(n) => {
                let n = self.named("AXIOM", n);
                self.thms.insert(t.key(), n);
                return n;
            }
            Step::Named(n) => {
                let n = self.reference("NAMED", 'f', n);
                self.thms.insert(t.key(), n);
                return n;
            }
            Step::Compute(code, t) => {
                let mut text = format!("COMPUTE {}", self.term(t));
                for list in [code.rules(), code.eqs()] {
                    let _ = write!(text, " {}", list.len());
                    for th in list {
                        let _ = write!(text, " {}", self.thm(th));
                    }
                }
                let _ = write!(text, " {}", code.ctors().len());
                for c in code.ctors() {
                    let _ = write!(text, " {}", self.term(c));
                }
                Row::Other(text)
            }
            Step::Sealed(id) => {
                self.uses.insert(*id);
                Row::Unary(Op::Sealed, *id)
            }
        };
        let n = row.intern(&mut self.steps, &mut self.out);
        self.thms.insert(t.key(), n);
        n
    }
}

struct Block {
    id: Option<usize>,
    start: u64,
    len: usize,
    uses: BTreeSet<usize>,
    reads: Vec<(char, Name)>,
}

const PENDING: usize = 64 << 10;

pub struct Export {
    pub bytes: u64,
    pub reads: BTreeSet<(char, String)>,
}

type Known = (BTreeSet<Name>, BTreeSet<Name>);

struct Recorder {
    path: PathBuf,
    file: File,
    end: u64,
    pending: Vec<u8>,
    flushed: u64,
    blocks: Vec<Block>,
    sealed: usize,
    events: usize,
    known: Known,
    scratch: Writer,
    places: Vec<usize>,
    placed: FxMap<(u64, Vec<usize>), usize>,
    variables: Variables,
}

pub struct Packed {
    pub body: Vec<u8>,
    pub uses: Vec<usize>,
    pub reads: BTreeSet<(char, Name)>,
}

enum Recording {
    Imports(Vec<(Thm, usize)>),
    Proof(Box<Recorder>),
}

thread_local! {
    static RECORDER: RefCell<Option<Recording>> = const { RefCell::new(None) };
}

pub fn prepare_imports() -> Res<()> {
    RECORDER.with_borrow_mut(|slot| {
        if slot.is_some() {
            return Err("a proof is already being recorded".into());
        }
        *slot = Some(Recording::Imports(vec![]));
        Ok(())
    })
}

fn failed(path: &Path) -> impl Fn(std::io::Error) -> String + '_ {
    move |e| format!("{}: {e}", path.display())
}

fn sealed(text: &str) -> (&str, &str) {
    let (body, last) = text.trim_end().rsplit_once('\n').unwrap_or_default();
    (body, last.rsplit(' ').next().unwrap_or_default())
}

fn mark(text: &str) -> u64 {
    let mut hash = Fx::default();
    sealed(text).hash(&mut hash);
    hash.finish()
}

impl Recorder {
    fn writer(&mut self) -> Writer {
        let mut w = std::mem::take(&mut self.scratch);
        w.variables = std::mem::take(&mut self.variables);
        w
    }

    fn begin(&mut self) -> Writer {
        let mut w = self.writer();
        w.line("begin");
        w
    }

    fn spill(&mut self) -> Res<()> {
        self.file.write_all(&self.pending).map_err(failed(&self.path))?;
        self.flushed += self.pending.len() as u64;
        self.pending.clear();
        Ok(())
    }

    fn block(&mut self, mut w: Writer, id: Option<usize>) -> Res<()> {
        self.variables = std::mem::take(&mut w.variables);
        if self.pending.len() + w.out.len() > PENDING {
            self.spill()?;
        }
        if w.out.len() > PENDING {
            self.file.write_all(w.out.as_bytes()).map_err(failed(&self.path))?;
            self.flushed += w.out.len() as u64;
        } else {
            self.pending.extend_from_slice(w.out.as_bytes());
        }
        if let Some(id) = id {
            self.places.resize(id + 1, usize::MAX);
            self.places[id] = self.blocks.len();
        }
        self.blocks.push(Block {
            id,
            start: self.end,
            len: w.out.len(),
            uses: std::mem::take(&mut w.uses),
            reads: std::mem::take(&mut w.reads),
        });
        self.end += w.out.len() as u64;
        if w.out.capacity() <= 256 << 10 && w.terms.capacity() + w.thms.capacity() <= 32768 {
            w.out.clear();
            w.types.clear();
            w.terms.clear();
            w.shapes.clear();
            w.thms.clear();
            w.steps.clear();
            self.scratch = w;
        }
        Ok(())
    }

    fn flush(&mut self, through: Option<usize>) -> Res<()> {
        let mut events = events_from(self.events);
        if let Some(end) = through {
            if end < self.events || end - self.events > events.len() {
                return Err("invalid import history".into());
            }
            events.truncate(end - self.events);
        }
        self.events += events.len();
        for e in events {
            let written = match &e {
                Event::Define(name, _) => self.known.0.contains(name),
                Event::TypeDef { name, .. } => self.known.1.contains(name),
            };
            if written {
                continue;
            }
            let mut w = self.begin();
            match e {
                Event::Define(name, t) => {
                    let t = w.term(&t);
                    w.words(&["define", &name], &[t]);
                }
                Event::TypeDef { name, abs, rep, witness } => {
                    let (t, concl) = (w.thm(&witness), w.term(witness.concl()));
                    w.words(&["deftype", &name, &abs, &rep], &[t, concl]);
                }
            }
            self.block(w, None)?;
        }
        Ok(())
    }

    fn seal(&mut self, t: &Thm, through: Option<usize>) -> Res<Thm> {
        self.flush(through)?;
        self.sealed += 1;
        let id = self.sealed;
        let mut w = self.begin();
        let n = w.thm(t);
        w.words(&["seal"], &[id, n]);
        self.block(w, Some(id))?;
        let saved = t.seal(id);
        if let Some(observer) = OBSERVER.get() {
            observer(t, &saved);
        }
        Ok(saved)
    }

    fn content(&mut self, at: usize) -> Res<String> {
        let (start, len) = (self.blocks[at].start, self.blocks[at].len);
        let mut bytes = vec![0; len];
        if start >= self.flushed {
            let from = (start - self.flushed) as usize;
            bytes.copy_from_slice(&self.pending[from..from + len]);
        } else {
            self.file.seek(SeekFrom::Start(start)).map_err(failed(&self.path))?;
            self.file.read_exact(&mut bytes).map_err(failed(&self.path))?;
            self.file.seek(SeekFrom::End(0)).map_err(failed(&self.path))?;
        }
        String::from_utf8(bytes).map_err(|e| e.to_string())
    }

    fn pack(&mut self, id: usize, outside: impl Fn(usize) -> bool) -> Res<Option<Packed>> {
        let mut inside = BTreeSet::from([id]);
        let mut todo = vec![id];
        let mut uses = BTreeSet::new();
        let mut reads = BTreeSet::new();
        while let Some(id) = todo.pop() {
            let Some(block) = self.places.get(id).and_then(|&at| self.blocks.get(at)) else {
                return Ok(None);
            };
            reads.extend(block.reads.iter().cloned());
            for &used in &block.uses {
                if outside(used) {
                    uses.insert(used);
                } else if inside.insert(used) {
                    todo.push(used);
                }
            }
        }
        let uses = uses.into_iter().collect::<Vec<_>>();
        let order = uses.iter().chain(&inside).enumerate().map(|(n, &id)| (id, n)).collect::<FxMap<_, _>>();
        let mut names = pack::Names::default();
        let mut blocks = vec![];
        for &id in &inside {
            let text = self.content(self.places[id])?;
            let mut own = vec![];
            let Some(body) = pack::pack(&text, &mut names, |name| self.variables.long(name), |id| {
                own.push(order[&id]);
                own.len() - 1
            }) else {
                return Ok(None);
            };
            pack::number(&mut blocks, own.len());
            own.into_iter().for_each(|n| pack::number(&mut blocks, n));
            pack::number(&mut blocks, body.len());
            blocks.extend(body);
        }
        let mut body = vec![];
        pack::number(&mut body, names.list.len());
        names.list.iter().for_each(|name| pack::text(&mut body, name));
        body.extend(blocks);
        Ok(Some(Packed { body, uses, reads }))
    }

    fn unpack(&mut self, body: &[u8], uses: &[usize], reads: &[(char, Name)]) -> Res<Option<usize>> {
        self.flush(None)?;
        let mut read = pack::Reader(body);
        let mut parse = || {
            let count = read.number()?;
            let names = (0..count).map_while(|_| read.text()).collect::<Vec<_>>();
            (names.len() == count).then_some(names)
        };
        let Some(names) = parse() else { return Ok(None) };
        let variables = names.iter().map(|name| self.variables.short(name)).collect::<Vec<_>>();
        let mut known = uses.to_vec();
        while !read.0.is_empty() {
            let mut parse = || {
                let count = read.number()?;
                let own = (0..count).map_while(|_| known.get(read.number()?).copied()).collect::<Vec<_>>();
                let size = read.number()?;
                (own.len() == count).then_some((own, read.bytes(size)?))
            };
            let Some((own, body)) = parse() else { return Ok(None) };
            let id = self.sealed + 1;
            let mut w = self.writer();
            let done = pack::unpack(body, &names, &variables, &own, id, &mut w.out);
            let key = (mark(&w.out), own);
            let found = self.placed.get(&key).filter(|_| !read.0.is_empty());
            let same = match found.copied() {
                Some(id) if sealed(&self.content(self.places[id])?) == sealed(&w.out) => Some(id),
                _ => None,
            };
            if done.is_none() || same.is_some() {
                known.extend(same);
                w.out.clear();
                self.variables = std::mem::take(&mut w.variables);
                self.scratch = w;
                if done.is_none() {
                    return Ok(None);
                }
                continue;
            }
            self.sealed = id;
            w.uses.extend(&key.1);
            if read.0.is_empty() {
                w.reads.extend(reads.iter().cloned());
            }
            self.block(w, Some(id))?;
            self.placed.insert(key, id);
            known.push(id);
        }
        Ok(known.last().copied().filter(|_| known.len() > uses.len()))
    }

    fn finish(mut self, out: &Path, results: &[(Name, Thm, bool)]) -> Res<Export> {
        self.flush(None)?;
        for (name, t, shown) in results {
            let mut w = self.begin();
            let (n, concl) = (w.thm(t), w.term(t.concl()));
            let kind = if *shown { "theorem" } else { "lemma" };
            w.words(&[kind, name], &[n, concl]);
            self.block(w, None)?;
        }
        let mut needed: BTreeSet<usize> = BTreeSet::new();
        let mut keep = Vec::<(u64, usize)>::new();
        let mut reads = BTreeSet::new();
        for b in std::mem::take(&mut self.blocks).into_iter().rev() {
            if b.id.is_none_or(|id| needed.contains(&id)) {
                needed.extend(b.uses);
                reads.extend(b.reads);
                if let Some((next, len)) = keep.last_mut() {
                    if b.start + b.len as u64 == *next && b.len + *len <= 256 << 10 {
                        *next = b.start;
                        *len += b.len;
                        continue;
                    }
                }
                keep.push((b.start, b.len));
            }
        }
        if needed.contains(&0) {
            return Err("a theorem was sealed before recording started".into());
        }
        let mut to = File::create(out).map_err(failed(out))?;
        to.write_all(b"pel-hol-4\n").map_err(failed(out))?;
        let mut size = 14;
        let mut bytes = vec![];
        for (start, len) in keep.into_iter().rev() {
            if start >= self.flushed {
                let at = (start - self.flushed) as usize;
                to.write_all(&self.pending[at..at + len]).map_err(failed(out))?;
            } else {
                if start + len as u64 > self.flushed {
                    self.spill()?;
                }
                bytes.resize(len, 0);
                self.file.seek(SeekFrom::Start(start)).map_err(failed(&self.path))?;
                self.file.read_exact(&mut bytes).map_err(failed(&self.path))?;
                to.write_all(&bytes).map_err(failed(out))?;
                self.file.seek(SeekFrom::End(0)).map_err(failed(&self.path))?;
            }
            size += len as u64;
        }
        to.write_all(b"end\n").map_err(failed(out))?;
        std::fs::remove_file(&self.path).map_err(failed(&self.path))?;
        Ok(Export { bytes: size, reads: reads.into_iter().map(|(kind, name)| (kind, name.to_string())).collect() })
    }
}

pub fn record(path: &Path, known: Known) -> Res<()> {
    let mut open = File::options();
    let file = open.read(true).write(true).create(true).truncate(true).open(path);
    let file = file.map_err(failed(path))?;
    let (path, blocks) = (path.to_path_buf(), vec![]);
    let mut recorder = Recorder { path, file, end: 0, pending: vec![], flushed: 0, blocks, sealed: 0, events: 0, known, scratch: Writer::default(), places: vec![], placed: FxMap::default(), variables: Variables::default() };
    RECORDER.with_borrow_mut(|slot| {
        if let Some(Recording::Imports(saved)) = slot.take() {
            for (th, end) in saved {
                recorder.seal(&th, Some(end))?;
            }
        }
        *slot = Some(Recording::Proof(Box::new(recorder)));
        Ok(())
    })
}

pub type Observer = fn(&Thm, &Thm);

thread_local! {
    static OBSERVER: std::cell::Cell<Option<Observer>> = const { std::cell::Cell::new(None) };
}

pub fn observe(next: Option<Observer>) -> Option<Observer> {
    OBSERVER.replace(next)
}

pub fn seal(t: &Thm) -> Res<Thm> {
    RECORDER.with(|r| match r.borrow_mut().as_mut() {
        Some(Recording::Proof(rec)) => rec.seal(t, None),
        Some(Recording::Imports(saved)) => {
            if saved.len() >= 256 {
                return Err("too many seals in import preparation".into());
            }
            saved.push((t.clone(), events_from(0).len()));
            Ok(t.seal(saved.len()))
        }
        None => Ok(t.seal(0)),
    })
}

pub fn pack(t: &Thm, outside: impl Fn(usize) -> bool) -> Res<Option<Packed>> {
    let Step::Sealed(id) = t.step() else { return Ok(None) };
    RECORDER.with(|r| match r.borrow_mut().as_mut() {
        Some(Recording::Proof(rec)) => rec.pack(*id, outside),
        _ => Ok(None),
    })
}

pub fn unpack(concl: &Term, body: &[u8], uses: &[usize], reads: &[(char, Name)]) -> Res<Option<Thm>> {
    let id = RECORDER.with(|r| match r.borrow_mut().as_mut() {
        Some(Recording::Proof(rec)) => rec.unpack(body, uses, reads),
        _ => Ok(None),
    })?;
    id.map(|id| Ok(Thm::named("a stored proof", concl)?.seal(id))).transpose()
}

pub fn external(name: &str, concl: &Term) -> Res<Thm> {
    match RECORDER.with(|r| r.borrow().is_some()) {
        true => Thm::named(name, concl),
        false => Err("another module can only be used while a proof is recorded".into()),
    }
}

pub fn finish(out: &Path, results: &[(Name, Thm, bool)]) -> Res<u64> {
    Ok(export(out, results)?.bytes)
}

pub fn export(out: &Path, results: &[(Name, Thm, bool)]) -> Res<Export> {
    let Some(Recording::Proof(recorder)) = RECORDER.with(|r| r.borrow_mut().take()) else {
        return Err("nothing was recorded".into());
    };
    recorder.finish(out, results)
}

pub fn own(result: &Thm, below: &[Thm]) -> usize {
    let mut seen: std::collections::HashSet<*const ()> = below.iter().map(|t| t.key()).collect();
    let mut todo = vec![result.clone()];
    let mut n = 0;
    while let Some(t) = todo.pop() {
        if !seen.insert(t.key()) {
            continue;
        }
        n += 1;
        match t.step() {
            Step::Trans(a, b) | Step::Comb(a, b) | Step::EqMp(a, b) | Step::Deduct(a, b) => {
                todo.push(a.clone());
                todo.push(b.clone());
            }
            Step::Abs(_, a) | Step::InstType(_, a) | Step::Inst(_, a) => todo.push(a.clone()),
            _ => {}
        }
    }
    n
}

pub fn new_bytes(result: &Thm) -> usize {
    thread_local! {
        static SEEN: std::cell::RefCell<Writer> = std::cell::RefCell::new(Writer::default());
    }
    SEEN.with(|w| {
        let mut w = w.borrow_mut();
        let before = w.out.len();
        w.thm(result);
        if std::env::var("PEL_SHOW").is_ok_and(|v| v.parse() == Ok(before)) || std::env::var("PEL_SHOW").is_ok_and(|v| v.parse::<usize>().is_ok_and(|n| n > before && n <= w.out.len())) {
            eprintln!("{}", &w.out[before..]);
        }
        w.out.len() - before
    })
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::thm::define;

    #[test]
    fn stored_blocks_are_compared_and_not_only_hashed() {
        let block = |name: &str, id: usize, theorem: usize| {
            format!("begin\nta num\nta bool\nta fun 0 1\nta fun 0 2\nc = 3\nta fun 0 0\nv u 4\nc BIT1 4\nc BIT0 4\nc 0 0\na 2 4\na 3 5\na 2 6\na 2 7\na 3 8\na 2 9\na 1 10\na 0 11\nv {name} 0\na 12 13\nASSUME 14\nseal {id} {theorem}\n")
        };
        let (one, two) = (block("v13", 7, 0), block("v98", 7, 0));
        let old = |text: &str| {
            let mut hash = Fx::default();
            sealed(text).0.hash(&mut hash);
            hash.finish()
        };
        assert_eq!(old(&one), old(&two));
        assert_ne!(sealed(&one), sealed(&two));
        assert_eq!(sealed(&one), sealed(&block("v13", 8, 0)));
        assert_ne!(sealed(&one), sealed(&block("v13", 7, 1)));
    }

    #[test]
    fn a_stored_proof_keeps_blocks_that_share_a_hash() -> Res<()> {
        let folder = std::env::temp_dir().join(format!("pel-blocks-{}", std::process::id()));
        let name = |n: &str| Term::var(n, Type::bool());
        record(&folder, Known::default())?;
        let (a, b) = (seal(&Thm::assume(&name("v13")?)?)?, seal(&Thm::assume(&name("v98")?)?)?);
        let both = seal(&Thm::deduct(&a, &b)?)?;
        let packed = pack(&both, |_| false)?.ok_or("nothing packed")?;
        record(&folder, Known::default())?;
        RECORDER.with_borrow_mut(|slot| {
            let Some(Recording::Proof(r)) = slot.as_mut() else { return Err("no recorder".to_string()) };
            r.unpack(&packed.body, &[], &[])?;
            let first = r.blocks.len();
            r.unpack(&packed.body, &[], &[])?;
            assert_eq!(r.blocks.len(), first + 1);
            let mut ids = r.placed.values().copied().collect::<Vec<_>>();
            ids.rotate_left(1);
            r.placed.values_mut().zip(ids).for_each(|(place, id)| *place = id);
            r.unpack(&packed.body, &[], &[])?;
            assert_eq!(r.blocks.len(), first + 1 + first);
            Ok(())
        })?;
        RECORDER.with(|slot| slot.take());
        std::fs::remove_file(&folder).map_err(|e| e.to_string())
    }

    #[test]
    fn packed_references_separate_opcodes_arity_and_wide_operands() {
        let mut rows = Rows::default();
        let mut text = String::new();
        let mut expected = String::new();
        let boundary = 1usize << 29;
        let values = [0, 1, 2, boundary - 2, boundary - 1, boundary, boundary + 1, usize::MAX];
        let ops = [
            Op::Var, Op::Const, Op::Bound, Op::App, Op::Lam, Op::Refl, Op::Trans,
            Op::Comb, Op::Abs, Op::Beta, Op::Assume, Op::EqMp, Op::Deduct, Op::Sealed,
        ];
        for round in 0..2 {
            let mut index = 0;
            for op in ops {
                for a in values {
                    for b in std::iter::once(None).chain(values.map(Some)) {
                        let row = b.map_or(Row::Unary(op, a), |b| Row::Binary(op, a, b));
                        assert_eq!(row.indices().is_some(), a < boundary && b.unwrap_or(0) < boundary);
                        if round == 0 {
                            row.emit(&mut expected, index);
                        }
                        assert_eq!(row.intern(&mut rows, &mut text), index);
                        index += 1;
                    }
                }
            }
            assert_eq!(rows.len(), index);
            assert_eq!(text, expected);
        }
    }

    #[test]
    fn pointer_indices_distinguish_aligned_allocations_and_reset() {
        let terms = vec![[0u64; 8]; 8192];
        let mut ids = Pointers::default();
        for pass in 0..2 {
            for (n, node) in terms.iter().enumerate() {
                let p = node.as_ptr().cast();
                assert_eq!(ids.get(&p), None);
                ids.insert(p, n + pass);
            }
            for (n, node) in terms.iter().enumerate().rev() {
                let p = node.as_ptr().cast();
                assert_eq!(ids.get(&p), Some(&(n + pass)));
            }
            ids.clear();
        }
    }

    #[test]
    fn numeric_rows_use_the_same_ids_as_text_and_wide_values() {
        let mut rows = Rows::default();
        let mut out = String::new();
        let max = usize::MAX;
        let limit = u32::MAX as usize;
        for _ in 0..2 {
            for (id, row) in [
                Row::Binary(Op::App, 0, 1),
                Row::Other("AXIOM choice".to_string()),
                Row::Unary(Op::Sealed, max),
                Row::Binary(Op::App, max, 1),
                Row::Name(Op::Const, "x".into(), 0),
                Row::Binary(Op::Lam, 0, 1),
                Row::Binary(Op::App, 0, max),
                Row::Unary(Op::Refl, 0),
                Row::Binary(Op::Comb, limit, limit),
            ].into_iter().enumerate() {
                assert_eq!(row.intern(&mut rows, &mut out), id);
            }
            assert_eq!(out, format!("a 0 1\nAXIOM choice\nSEALED {max}\na {max} 1\nc x 0\nl 0 1\na 0 {max}\nREFL 0\nCOMB {limit} {limit}\n"));
        }
        if let Some(wide) = limit.checked_add(1) {
            assert_eq!(Row::Binary(Op::App, wide, 1).intern(&mut rows, &mut out), 9);
            assert_eq!(Row::Binary(Op::App, 0, 1).intern(&mut rows, &mut out), 0);
        }
        rows.clear();
        out.clear();
        assert_eq!(Row::Name(Op::Const, "x".into(), 0).intern(&mut rows, &mut out), 0);
        assert_eq!(Row::Binary(Op::App, 0, 1).intern(&mut rows, &mut out), 1);
        assert_eq!(out, "c x 0\na 0 1\n");
    }

    thread_local! {
        static SEALS: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
    }

    fn seen(before: &Thm, saved: &Thm) {
        assert_eq!(before.statement(), saved.statement());
        let Step::Sealed(index) = saved.step() else { panic!("missing seal") };
        SEALS.with_borrow_mut(|ids| ids.push(*index));
    }

    fn recorded(late: bool, constants: &[&str], types: &[&str]) -> Res<Vec<u8>> {
        let names = |all: &[&str]| all.iter().map(|&n| Name::from(n)).collect::<BTreeSet<_>>();
        let known = (names(constants), names(types));
        let earlier = observe(Some(seen));
        let root = std::env::temp_dir().join(format!("pel-trace-{}-{:?}", std::process::id(), std::thread::current().id()));
        std::fs::create_dir(&root).map_err(failed(&root))?;
        let part = root.join("partial");
        let proof = root.join("complete");
        if late {
            prepare_imports()?;
            assert!(prepare_imports().is_err());
        } else {
            record(&part, known.clone())?;
        }
        let v = Term::var("p", Type::bool())?;
        let id = Term::abs(&v, &v)?;
        let a = seal(&Thm::refl(&id)?)?;
        let _ = define("during", &id)?;
        let b = seal(&Thm::trans(&a, &a)?)?;
        let _ = define("after", &id)?;
        if late {
            assert!(!part.exists());
            assert!(SEALS.with_borrow(|ids| ids.is_empty()));
            record(&part, known)?;
        }
        SEALS.with_borrow(|ids| assert_eq!(ids.as_slice(), &[1, 2]));
        assert!(prepare_imports().is_err());
        let c = seal(&Thm::trans(&a, &b)?)?;
        observe(earlier);
        SEALS.with_borrow(|ids| assert_eq!(ids.as_slice(), &[1, 2, 3]));
        finish(&proof, &[("result".into(), c, true)])?;
        assert!(!part.exists());
        let bytes = std::fs::read(&proof).map_err(failed(&proof))?;
        std::fs::remove_file(&proof).map_err(failed(&proof))?;
        std::fs::remove_dir(root).map_err(|e| e.to_string())?;
        Ok(bytes)
    }

    #[test]
    fn a_constant_may_share_its_name_with_a_known_type() {
        let run = |constants: &'static [&str], types: &'static [&str]| {
            std::thread::spawn(move || recorded(false, constants, types)).join().unwrap().unwrap()
        };
        assert_eq!(run(&[], &[]), run(&[], &["during"]));
        let left_out = String::from_utf8(run(&["during"], &[])).unwrap();
        assert!(!left_out.contains("define during "));
        assert!(left_out.contains("define after "));
    }

    #[test]
    fn deferred_seals_preserve_serial_dependencies_and_declarations() {
        let run = |late| std::thread::spawn(move || recorded(late, &[], &[])).join().unwrap().unwrap();
        let ordinary = run(false);
        assert_eq!(ordinary, run(true));
        let text = std::str::from_utf8(&ordinary).unwrap();
        let markers = ["seal 1 ", "define during ", "seal 2 ", "define after ", "seal 3 ", "theorem result "];
        let mut at = 0;
        for marker in markers {
            at += text[at..].find(marker).unwrap() + marker.len();
        }
    }

    #[test]
    fn sealed_blocks_reach_the_file_before_the_proof_ends() {
        let root = std::env::temp_dir().join(format!("pel-trace-stream-{}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        let part = root.join("partial");
        let proof = root.join("complete");
        record(&part, Default::default()).unwrap();
        let v = Term::var("p", Type::bool()).unwrap();
        let first = seal(&Thm::refl(&v).unwrap()).unwrap();
        let mut sizes = vec![];
        let mut last = first.clone();
        for i in 0..4096 {
            let v = Term::var(&format!("p{i}"), Type::bool()).unwrap();
            last = seal(&Thm::refl(&v).unwrap()).unwrap();
            sizes.push(std::fs::metadata(&part).unwrap().len());
            if sizes[sizes.len() - 1] > 0 {
                break;
            }
        }
        assert!(sizes[sizes.len() - 1] > 0 && sizes[sizes.len() - 1] <= 2 * PENDING as u64);
        let written = std::fs::read(&part).unwrap();
        assert!(written.ends_with(b"\n") && written.windows(6).any(|w| w == b"\nseal "));
        let joined = Thm::trans(&first, &first).unwrap();
        finish(&proof, &[("result".into(), joined, true), ("late".into(), last, true)]).unwrap();
        assert!(!part.exists());
        let bytes = std::fs::read(&proof).unwrap();
        assert!(bytes.starts_with(b"pel-hol-4\nbegin\n") && bytes.ends_with(b"\nend\n"));
        std::fs::remove_dir_all(root).unwrap();
    }

    fn written(name: &str, make: impl FnOnce() -> Res<Thm>) -> Res<String> {
        let root = std::env::temp_dir().join(format!("pel-trace-{name}-{}", std::process::id()));
        std::fs::create_dir(&root).map_err(failed(&root))?;
        record(&root.join("partial"), Default::default())?;
        let last = make()?;
        finish(&root.join("complete"), &[("result".into(), last, true)])?;
        let text = std::fs::read_to_string(root.join("complete")).map_err(failed(&root))?;
        std::fs::remove_dir_all(root).map_err(|e| e.to_string())?;
        Ok(text)
    }

    fn truth(name: &str) -> Term {
        Term::var(name, Type::bool()).unwrap()
    }

    fn variables(text: &str) -> Vec<&str> {
        let mut names = text.lines().filter_map(|l| l.strip_prefix("v ")?.split(' ').next()).collect::<Vec<_>>();
        names.dedup();
        names
    }

    #[test]
    fn inner_variables_get_numbers_that_start_again_in_each_file() {
        let made = |shift: usize| {
            written("numbers", || {
                let [x, y, z] = [7, 8, 7].map(|n| truth(&format!("x%{}", n + shift)));
                let first = seal(&Thm::assume(&x)?)?;
                let second = seal(&Thm::deduct(&Thm::assume(&y)?, &first)?)?;
                let third = seal(&Thm::deduct(&Thm::assume(&z)?, &second)?)?;
                Thm::deduct(&third, &Thm::refl(&truth("x"))?)
            })
            .unwrap()
        };
        let text = made(0);
        assert_eq!(text, made(1000));
        assert_eq!(variables(&text), ["%0", "%1", "%0", "x", "%0", "%1"]);
    }

    #[test]
    fn a_stored_piece_takes_the_numbers_of_the_new_file() {
        let inner = |name: &str| {
            let x = truth(name);
            let same = Term::abs(&x, &x).unwrap();
            Thm::abs(&x, &Thm::beta(&Term::app(&same, &x).unwrap()).unwrap()).unwrap()
        };
        let goal = inner("a%5");
        let mut packed = None;
        written("piece-from", || {
            seal(&inner("b%1"))?;
            let th = seal(&goal)?;
            packed = pack(&th, |_| false)?;
            Ok(th)
        })
        .unwrap();
        let packed = packed.unwrap();
        assert!(packed.body.windows(3).any(|w| w == b"a%5"));
        let text = written("piece-to", || {
            let first = seal(&inner("c%1"))?;
            let second = seal(&Thm::deduct(&first, &inner("d%2"))?)?;
            let th = unpack(goal.concl(), &packed.body, &[], &[])?.unwrap();
            seal(&Thm::deduct(&second, &th)?)
        })
        .unwrap();
        assert_eq!(variables(&text), ["%0", "%1", "%2"]);
    }

    #[test]
    fn a_preparation_cannot_export_a_verdict() {
        let v = Term::var("p", Type::bool()).unwrap();
        let th = Thm::refl(&v).unwrap();
        prepare_imports().unwrap();
        for _ in 0..256 {
            seal(&th).unwrap();
        }
        assert!(seal(&th).is_err());
        assert!(finish(Path::new(""), &[]).is_err());
        assert!(external("ignored", &v).is_err());
    }
}
