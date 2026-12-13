use crate::term::{FxMap, Kind, Name, Term, Type};
use crate::thm::{events_from, Event, Step, Thm};
use crate::Res;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt::Write;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write as _};
use std::path::{Path, PathBuf};

#[derive(Hash, PartialEq, Eq)]
enum Row {
    Unary(&'static str, usize),
    Binary(&'static str, usize, usize),
    Name(&'static str, Name, usize),
    Other(String),
}

impl Row {
    fn intern(self, ids: &mut FxMap<Row, usize>, out: &mut String) -> usize {
        let n = ids.len();
        *ids.entry(self).or_insert_with_key(|row| {
            match row {
                Row::Unary(op, a) => writeln!(out, "{op} {a}"),
                Row::Binary(op, a, b) => writeln!(out, "{op} {a} {b}"),
                Row::Name(op, name, ty) => writeln!(out, "{op} {name} {ty}"),
                Row::Other(text) => writeln!(out, "{text}"),
            }.unwrap();
            n
        })
    }
}

#[derive(Default)]
struct Writer {
    out: String,
    types: FxMap<Type, usize>,
    terms: FxMap<*const (), usize>,
    shapes: FxMap<Row, usize>,
    thms: FxMap<*const (), usize>,
    steps: FxMap<Row, usize>,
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
            Kind::Var(n) => Row::Name("v", n.clone(), self.ty(t.ty())),
            Kind::Const(n) => {
                if !matches!(&**n, "=" | "@") {
                    self.reads.push(('c', n.clone()));
                }
                Row::Name("c", n.clone(), self.ty(t.ty()))
            }
            Kind::Bound(i) => Row::Binary("b", *i as usize, self.ty(t.ty())),
            Kind::App(f, x) => Row::Binary("a", self.term(f), self.term(x)),
            Kind::Abs(_, body) => Row::Binary("l", self.ty(t.ty()), self.term(body)),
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
            Step::Refl(a) => Row::Unary("REFL", self.term(a)),
            Step::Trans(a, b) => Row::Binary("TRANS", self.thm(a), self.thm(b)),
            Step::Comb(a, b) => Row::Binary("COMB", self.thm(a), self.thm(b)),
            Step::Abs(x, a) => Row::Binary("ABS", self.term(x), self.thm(a)),
            Step::Beta(a) => Row::Unary("BETA", self.term(a)),
            Step::Assume(a) => Row::Unary("ASSUME", self.term(a)),
            Step::EqMp(a, b) => Row::Binary("EQMP", self.thm(a), self.thm(b)),
            Step::Deduct(a, b) => Row::Binary("DEDUCT", self.thm(a), self.thm(b)),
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
                Row::Unary("SEALED", *id)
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
}

thread_local! {
    static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) };
}

fn failed(path: &Path) -> impl Fn(std::io::Error) -> String + '_ {
    move |e| format!("{}: {e}", path.display())
}

impl Recorder {
    fn block(&mut self, w: Writer, id: Option<usize>) -> Res<()> {
        let text = format!("begin\n{}", w.out);
        self.file.write_all(text.as_bytes()).map_err(failed(&self.path))?;
        self.blocks.push(Block { id, start: self.end, len: text.len(), uses: w.uses, reads: w.reads });
        self.end += text.len() as u64;
        Ok(())
    }

    fn flush(&mut self) -> Res<()> {
        let events = events_from(self.events);
        self.events += events.len();
        for e in events {
            let mut w = Writer::default();
            let (Event::Define(name, _) | Event::TypeDef { name, .. }) = &e;
            if self.known.contains(name) {
                continue;
            }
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

    fn seal(&mut self, t: &Thm) -> Res<Thm> {
        self.flush()?;
        self.sealed += 1;
        let id = self.sealed;
        let mut w = Writer::default();
        let n = w.thm(t);
        w.line(&format!("seal {id} {n}"));
        self.block(w, Some(id))?;
        Ok(t.seal(id))
    }

    fn finish(mut self, out: &Path, results: &[(Name, Thm, bool)]) -> Res<Export> {
        self.flush()?;
        for (name, t, shown) in results {
            let mut w = Writer::default();
            let (n, concl) = (w.thm(t), w.term(t.concl()));
            let kind = if *shown { "theorem" } else { "lemma" };
            w.line(&format!("{kind} {name} {n} {concl}"));
            self.block(w, None)?;
        }
        let mut needed: BTreeSet<usize> = BTreeSet::new();
        let mut keep = vec![];
        let mut reads = BTreeSet::new();
        for b in self.blocks.into_iter().rev() {
            if b.id.is_none_or(|id| needed.contains(&id)) {
                needed.extend(b.uses);
                reads.extend(b.reads);
                keep.push((b.start, b.len));
            }
        }
        if needed.contains(&0) {
            return Err("a theorem was sealed before recording started".into());
        }
        let mut to = File::create(out).map_err(failed(out))?;
        to.write_all(b"pel-hol-3\n").map_err(failed(out))?;
        let mut size = 10;
        for (start, len) in keep.into_iter().rev() {
            let mut bytes = vec![0; len];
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
    RECORDER.with(|r| {
        *r.borrow_mut() = Some(Recorder { path, file, end: 0, blocks, sealed: 0, events: 0, known })
    });
    Ok(())
}

pub fn seal(t: &Thm) -> Res<Thm> {
    RECORDER.with(|r| match r.borrow_mut().as_mut() {
        Some(rec) => rec.seal(t),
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
    let recorder = RECORDER.with(|r| r.borrow_mut().take()).ok_or("nothing was recorded")?;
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
