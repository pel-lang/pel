use crate::term::{FxMap, Kind, Name, Term, Type};
use crate::thm::{events_from, Event, Step, Thm};
use crate::Res;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt::Write;
use std::fs::File;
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
enum Indices {
    Unary(Op, u32),
    Binary(Op, u32, u32),
}

#[derive(Default)]
struct Rows {
    indexed: FxMap<Indices, usize>,
    other: FxMap<Row, usize>,
}

impl Rows {
    fn clear(&mut self) {
        self.indexed.clear();
        self.other.clear();
    }
}

impl Row {
    fn indices(&self) -> Option<Indices> {
        match *self {
            Self::Unary(op, a) => Some(Indices::Unary(op, a.try_into().ok()?)),
            Self::Binary(op, a, b) => Some(Indices::Binary(op, a.try_into().ok()?, b.try_into().ok()?)),
            _ => None,
        }
    }

    fn intern(self, ids: &mut Rows, out: &mut String) -> usize {
        let n = ids.indexed.len() + ids.other.len();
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
struct Writer {
    out: String,
    types: FxMap<Type, usize>,
    terms: FxMap<*const (), usize>,
    shapes: Rows,
    thms: FxMap<*const (), usize>,
    steps: Rows,
    uses: BTreeSet<usize>,
    reads: Vec<(char, Name)>,
}

impl Writer {
    fn line(&mut self, text: &str) {
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn ty(&mut self, t: &Type) -> usize {
        if let Some(n) = self.types.get(t) {
            return *n;
        }
        let text = match t {
            Type::Var(n) => format!("tv {n}"),
            Type::App(n, args) => {
                if !matches!(&**n, "bool" | "ind" | "fun") {
                    self.reads.push(('t', n.clone()));
                }
                let mut text = format!("ta {n}");
                for a in args.iter() {
                    let _ = write!(text, " {}", self.ty(a));
                }
                text
            }
        };
        self.line(&text);
        let n = self.types.len();
        self.types.insert(t.clone(), n);
        n
    }

    fn term(&mut self, t: &Term) -> usize {
        if let Some(n) = self.terms.get(&t.key()) {
            return *n;
        }
        let row = match t.kind() {
            Kind::Var(n) => Row::Name(Op::Var, n.clone(), self.ty(t.ty())),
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

    fn reference(&mut self, op: &str, kind: char, name: &Name) -> Row {
        self.reads.push((kind, name.clone()));
        Row::Other(format!("{op} {name}"))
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
                let mut text = format!("INSTTYPE {}", self.thm(a));
                for (n, t) in map {
                    let _ = write!(text, " {n} {}", self.ty(t));
                }
                Row::Other(text)
            }
            Step::Inst(map, a) => {
                let mut text = format!("INST {}", self.thm(a));
                for (x, t) in map {
                    let x = self.term(x);
                    let _ = write!(text, " {x} {}", self.term(t));
                }
                Row::Other(text)
            }
            Step::Define(n) => self.reference("DEF", 'd', n),
            Step::TypeAbsRep(n) => self.reference("ABSREP", 't', n),
            Step::TypeRepAbs(n) => self.reference("REPABS", 't', n),
            Step::Axiom(n) => Row::Other(format!("AXIOM {n}")),
            Step::Named(n) => self.reference("NAMED", 'f', n),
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

pub struct Export {
    pub bytes: u64,
    pub reads: BTreeSet<(char, String)>,
}

struct Recorder {
    path: PathBuf,
    file: File,
    end: u64,
    blocks: Vec<Block>,
    sealed: usize,
    events: usize,
    known: BTreeSet<Name>,
    scratch: Writer,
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

impl Recorder {
    fn begin(&mut self) -> Writer {
        let mut w = std::mem::take(&mut self.scratch);
        w.line("begin");
        w
    }

    fn block(&mut self, mut w: Writer, id: Option<usize>) -> Res<()> {
        self.file.write_all(w.out.as_bytes()).map_err(failed(&self.path))?;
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
            let (Event::Define(name, _) | Event::TypeDef { name, .. }) = &e;
            if self.known.contains(name) {
                continue;
            }
            let mut w = self.begin();
            match e {
                Event::Define(name, t) => {
                    let t = w.term(&t);
                    w.line(&format!("define {name} {t}"));
                }
                Event::TypeDef { name, abs, rep, witness } => {
                    let t = w.thm(&witness);
                    w.line(&format!("deftype {name} {abs} {rep} {t}"));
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
        w.line(&format!("seal {id} {n}"));
        self.block(w, Some(id))?;
        let saved = t.seal(id);
        if let Some(observer) = OBSERVER.get() {
            observer(t, &saved);
        }
        Ok(saved)
    }

    fn finish(mut self, out: &Path, results: &[(Name, Thm, bool)]) -> Res<Export> {
        self.flush(None)?;
        for (name, t, shown) in results {
            let mut w = self.begin();
            let (n, concl) = (w.thm(t), w.term(t.concl()));
            let kind = if *shown { "theorem" } else { "lemma" };
            w.line(&format!("{kind} {name} {n} {concl}"));
            self.block(w, None)?;
        }
        let mut needed: BTreeSet<usize> = BTreeSet::new();
        let mut keep = Vec::<(u64, usize)>::new();
        let mut reads = BTreeSet::new();
        for b in self.blocks.into_iter().rev() {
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
        to.write_all(b"pel-hol-3\n").map_err(failed(out))?;
        let mut size = 10;
        let mut bytes = vec![];
        for (start, len) in keep.into_iter().rev() {
            bytes.resize(len, 0);
            self.file.seek(SeekFrom::Start(start)).map_err(failed(&self.path))?;
            self.file.read_exact(&mut bytes).map_err(failed(&self.path))?;
            to.write_all(&bytes).map_err(failed(out))?;
            size += len as u64;
        }
        std::fs::remove_file(&self.path).map_err(failed(&self.path))?;
        Ok(Export { bytes: size, reads: reads.into_iter().map(|(kind, name)| (kind, name.to_string())).collect() })
    }
}

pub fn record(path: &Path, known: BTreeSet<Name>) -> Res<()> {
    let mut open = File::options();
    let file = open.read(true).write(true).create(true).truncate(true).open(path);
    let file = file.map_err(failed(path))?;
    let (path, blocks) = (path.to_path_buf(), vec![]);
    let mut recorder = Recorder { path, file, end: 0, blocks, sealed: 0, events: 0, known, scratch: Writer::default() };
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

    fn recorded(late: bool) -> Res<Vec<u8>> {
        let earlier = observe(Some(seen));
        let root = std::env::temp_dir().join(format!("pel-trace-{}-{late}", std::process::id()));
        std::fs::create_dir(&root).map_err(failed(&root))?;
        let part = root.join("partial");
        let proof = root.join("complete");
        if late {
            prepare_imports()?;
            assert!(prepare_imports().is_err());
        } else {
            record(&part, Default::default())?;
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
            record(&part, Default::default())?;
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
    fn deferred_seals_preserve_serial_dependencies_and_declarations() {
        let run = |late| std::thread::spawn(move || recorded(late)).join().unwrap().unwrap();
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
