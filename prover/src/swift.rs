use crate::arith::binary_ready;
use pel_hol::term::{const_type, FxMap, Name, Term, Type};
use std::cell::RefCell;

const KEPT: usize = 1 << 17;
const PRIME: u64 = (1 << 61) - 1;
const BASES: [u64; 2] = [0x0f3c_96d1_5a77_e2b5, 0x15a4_e35b_9c02_d6e9];

#[derive(Clone, Copy, PartialEq)]
enum Tok<'a> {
    Word(&'a str),
    Sym(&'static str),
    End,
}

const SYMBOLS: [&str; 33] = [
    "<=>", "==>", "/\\", "\\/", "->", "<=", ">>", "!", "?", "\\", "@", "(", ")", "[", "]", "{", "}",
    ".", ",", ":", ";", "=", "<", "+", "*", "#", "~", "|", "-", "&", "^", "%", "$",
];

fn infix(op: &str) -> Option<(u32, bool, &'static str)> {
    Some(match op {
        "<=>" => (2, true, "="),
        "==>" => (4, true, "==>"),
        "\\/" => (6, true, "\\/"),
        "/\\" => (8, true, "/\\"),
        "=" => (12, true, "="),
        "<" => (12, true, "<"),
        "<=" => (12, true, "<="),
        "," => (14, true, ","),
        "+" => (16, false, "+"),
        "*" => (20, false, "*"),
        _ => return None,
    })
}

type Guesses = u64;

struct Open {
    name: String,
    general: Type,
    rest: Type,
    map: Vec<(Name, Type)>,
    loose: Vec<Guesses>,
    args: Vec<Term>,
}

enum Value {
    Known(Term, Guesses),
    Open(Box<Open>),
}

struct Entry {
    value: Term,
    names: Vec<(u32, u32)>,
    sure: bool,
}

#[derive(Default)]
struct Shelf {
    ids: FxMap<String, u32>,
    names: Vec<String>,
    kinds: Vec<Vec<(bool, Type)>>,
    groups: FxMap<[u64; 2], Entry>,
    types: FxMap<String, Type>,
}

thread_local! {
    static SHELF: RefCell<Shelf> = RefCell::default();
}

pub(crate) fn forget() {
    SHELF.with_borrow_mut(|shelf| *shelf = Shelf::default());
}

struct Bound {
    name: u32,
    kind: u32,
    var: Term,
    guess: Guesses,
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
    close: Vec<(u32, u32)>,
    next: usize,
    sums: Vec<([u64; 2], [u64; 2], u32)>,
    context: &'a [Term],
    shelf: &'a mut Shelf,
    outer: FxMap<u32, Option<(u32, Term, bool)>>,
    free: Vec<(u32, Term)>,
    bound: Vec<Bound>,
    settled: Guesses,
    guesses: u32,
    used: Vec<u32>,
    wishes: &'a mut Vec<Option<Type>>,
    wished: bool,
}

fn times(a: u64, b: u64) -> u64 {
    let wide = a as u128 * b as u128;
    let sum = (wide as u64 & PRIME) + (wide >> 61) as u64;
    if sum >= PRIME { sum - PRIME } else { sum }
}

fn plus(a: u64, b: u64) -> u64 {
    let sum = a + b;
    if sum >= PRIME { sum - PRIME } else { sum }
}

fn power(mut base: u64, mut n: usize) -> u64 {
    let mut out = 1;
    while n > 0 {
        if n & 1 == 1 {
            out = times(out, base);
        }
        base = times(base, base);
        n >>= 1;
    }
    out
}

struct Groups {
    close: Vec<(u32, u32)>,
    sums: Vec<([u64; 2], [u64; 2], u32)>,
}

fn groups(text: &str) -> Option<Groups> {
    let bytes = text.as_bytes();
    let (mut close, mut sums, mut open) = (vec![], vec![], vec![]);
    u32::try_from(bytes.len()).ok()?;
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'\'';
    let (mut now, mut count) = ([0; 2], 0);
    let mut last = b' ';
    let mut gap = false;
    let feed = |now: &mut [u64; 2], b: u8| {
        for (sum, base) in now.iter_mut().zip(BASES) {
            *sum = plus(times(*sum, base), u64::from(b) + 1);
        }
    };
    for (i, &b) in bytes.iter().enumerate() {
        if b.is_ascii_whitespace() {
            gap = true;
            continue;
        }
        if b == b'"' || !b.is_ascii() || (b == b'-' && bytes.get(i + 1) == Some(&b'-')) {
            return None;
        }
        if gap && word(last) && word(b) {
            feed(&mut now, b' ');
            count += 1;
        }
        gap = false;
        last = b;
        if b == b'(' {
            open.push(close.len());
            close.push((i as u32, 0));
            sums.push((now, now, count));
        }
        feed(&mut now, b);
        count += 1;
        if b == b')' {
            let row = open.pop()?;
            close[row].1 = i as u32;
            sums[row].1 = now;
            sums[row].2 = count - sums[row].2;
        }
    }
    open.is_empty().then_some(Groups { close, sums })
}

fn num() -> Option<Type> {
    const_type("0")
}

impl<'a> Reader<'a> {
    fn new(text: &'a str, context: &'a [Term], shelf: &'a mut Shelf, wishes: &'a mut Vec<Option<Type>>) -> Option<Self> {
        let Groups { close, sums } = groups(text)?;
        Some(Self {
            text,
            at: 0,
            close,
            next: 0,
            sums,
            context,
            shelf,
            outer: Default::default(),
            free: vec![],
            bound: vec![],
            settled: 0,
            guesses: 0,
            used: vec![],
            wishes,
            wished: false,
        })
    }

    fn skip(&mut self) {
        let bytes = self.text.as_bytes();
        while bytes.get(self.at).is_some_and(|b| b.is_ascii_whitespace()) {
            self.at += 1;
        }
    }

    fn peek(&mut self) -> Option<Tok<'a>> {
        self.skip();
        let rest = &self.text[self.at..];
        if rest.is_empty() {
            return Some(Tok::End);
        }
        let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'\'';
        let end = rest.bytes().position(|c| !word(c)).unwrap_or(rest.len());
        if end > 0 {
            return Some(Tok::Word(&rest[..end]));
        }
        SYMBOLS.iter().find(|s| rest.starts_with(**s)).map(|s| Tok::Sym(s))
    }

    fn pass(&mut self, tok: Tok) {
        self.at += match tok {
            Tok::Word(s) => s.len(),
            Tok::Sym(s) => s.len(),
            Tok::End => 0,
        };
    }

    fn eat(&mut self, s: &str) -> Option<bool> {
        let tok = self.peek()?;
        let hit = matches!(tok, Tok::Word(t) if t == s) || matches!(tok, Tok::Sym(t) if t == s);
        if hit {
            self.pass(tok);
        }
        Some(hit)
    }

    fn need(&mut self, s: &str) -> Option<()> {
        self.eat(s)?.then_some(())
    }

    fn word(&mut self) -> Option<&'a str> {
        let tok = self.peek()?;
        let Tok::Word(s) = tok else { return None };
        self.pass(tok);
        Some(s)
    }

    fn id(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.shelf.ids.get(name) {
            return id;
        }
        let id = self.shelf.names.len() as u32;
        self.shelf.ids.insert(name.into(), id);
        self.shelf.names.push(name.into());
        self.shelf.kinds.push(vec![]);
        id
    }

    fn kind(&mut self, id: u32, constant: bool, ty: &Type) -> u32 {
        let kinds = &mut self.shelf.kinds[id as usize];
        let found = kinds.iter().position(|(c, t)| *c == constant && t == ty);
        found.unwrap_or_else(|| {
            kinds.push((constant, ty.clone()));
            kinds.len() - 1
        }) as u32
    }

    fn outside(&mut self, id: u32) -> Option<(u32, Term, bool)> {
        if let Some(found) = self.outer.get(&id) {
            return found.clone();
        }
        let name = self.shelf.names[id as usize].clone();
        let var = self.context.iter().rev().find(|v| matches!(v.kind(), pel_hol::term::Kind::Var(m) if **m == *name));
        let found = match var {
            Some(var) => {
                let kind = self.kind(id, false, var.ty());
                Some((kind, Term::var(&name, var.ty().clone()).ok()?, false))
            }
            None => const_type(&name).and_then(|ty| {
                let kind = self.kind(id, true, &ty);
                let mut vars = Default::default();
                ty.vars(&mut vars);
                Some((kind, Term::constant(&name, ty).ok()?, !vars.is_empty()))
            }),
        };
        self.outer.insert(id, found.clone());
        found
    }

    fn resolved(&mut self, id: u32) -> Option<(u32, Term, bool, Guesses)> {
        if let Some(b) = self.bound.iter().rev().find(|b| b.name == id) {
            return Some((b.kind, b.var.clone(), false, b.guess & !self.settled));
        }
        if let Some((_, var)) = self.free.iter().find(|f| f.0 == id) {
            let var = var.clone();
            return Some((self.kind(id, false, var.ty()), var, false, 0));
        }
        self.outside(id).map(|(kind, term, open)| (kind, term, open, 0))
    }

    fn name(&mut self, name: &str) -> Option<Value> {
        let id = self.id(name);
        let (_, term, open, guess) = self.resolved(id)?;
        self.used.push(id);
        Some(match open {
            false => Value::Known(term, guess),
            true => Value::Open(Box::new(Open {
                name: name.into(),
                general: term.ty().clone(),
                rest: term.ty().clone(),
                map: vec![],
                loose: vec![],
                args: vec![],
            })),
        })
    }

    fn wish(&mut self, guess: Guesses, ty: &Type) {
        if guess.count_ones() != 1 {
            return;
        }
        let at = guess.trailing_zeros() as usize;
        let mut vars = Default::default();
        ty.vars(&mut vars);
        if !vars.is_empty() || self.wishes.get(at).is_some_and(Option::is_some) {
            return;
        }
        if self.wishes.len() <= at {
            self.wishes.resize(at + 1, None);
        }
        self.wishes[at] = Some(ty.clone());
        self.wished = true;
    }

    fn apply(&mut self, f: Value, x: Value) -> Option<Value> {
        match f {
            Value::Known(f, 0) => {
                let input = f.ty().dest_fun()?.0;
                let x = match x {
                    Value::Known(x, guess) => {
                        if guess != 0 && x.ty() != input {
                            self.wish(guess, input);
                            return None;
                        }
                        self.settled |= guess;
                        x
                    }
                    Value::Open(open) => open.fitted(input)?,
                };
                Some(Value::Known(Term::app(&f, &x).ok()?, 0))
            }
            Value::Known(..) => None,
            Value::Open(mut f) => {
                let (input, rest) = f.rest.dest_fun()?;
                let (input, rest) = (input.clone(), rest.clone());
                let (x, guess) = match x {
                    Value::Known(x, guess) => (x, guess),
                    Value::Open(open) => {
                        let input = input.subst(&f.map);
                        let mut vars = Default::default();
                        input.vars(&mut vars);
                        if !vars.is_empty() || f.loose.iter().any(|&g| g != 0) {
                            return None;
                        }
                        (open.fitted(&input)?, 0)
                    }
                };
                let before = f.map.len();
                match &input {
                    Type::Var(n) => match f.map.iter().position(|(m, _)| m == n) {
                        Some(at) if f.map[at].1 != *x.ty() => {
                            let old = f.loose[at] & !self.settled;
                            match (old, guess) {
                                (0, _) => self.wish(guess, &f.map[at].1),
                                (_, 0) => self.wish(old, x.ty()),
                                _ => {}
                            }
                            return None;
                        }
                        Some(at) => {
                            let old = f.loose[at] & !self.settled;
                            f.loose[at] = match old == 0 || guess == 0 {
                                true => {
                                    self.settled |= old | guess;
                                    0
                                }
                                false => old | guess,
                            };
                        }
                        None => {
                            f.map.push((n.clone(), x.ty().clone()));
                            f.loose.push(guess);
                        }
                    },
                    _ => {
                        let mut vars = Default::default();
                        input.vars(&mut vars);
                        if guess != 0 && !vars.is_empty() {
                            return None;
                        }
                        self.settled |= guess;
                        let used = f.map.iter().zip(&f.loose);
                        for ((n, _), &g) in used {
                            if vars.contains(n) {
                                self.settled |= g;
                            }
                        }
                        if !input.matches(x.ty(), &mut f.map) {
                            return None;
                        }
                        f.loose.resize(f.map.len(), 0);
                    }
                }
                debug_assert!(f.map.len() >= before);
                f.rest = rest;
                f.args.push(x);
                Some(Value::Open(f))
            }
        }
    }

    fn close(&mut self, value: Value) -> Option<Value> {
        let Value::Open(open) = value else { return Some(value) };
        let mut vars = Default::default();
        open.general.vars(&mut vars);
        if !vars.iter().all(|v| open.map.iter().any(|(n, _)| n == v)) {
            return Some(Value::Open(open));
        }
        let mut loose = 0;
        for ((n, _), &g) in open.map.iter().zip(&open.loose) {
            let g = g & !self.settled;
            let mut inside = Default::default();
            open.rest.vars(&mut inside);
            if g != 0 && inside.contains(n) {
                if !matches!(&open.rest, Type::Var(m) if m == n) {
                    return None;
                }
                loose |= g;
            }
        }
        Some(Value::Known(open.built()?, loose))
    }

    fn two(&mut self, op: &str, a: Value, b: Value) -> Option<Value> {
        let f = self.name(op)?;
        let f = self.apply(f, a)?;
        let f = self.apply(f, b)?;
        self.close(f)
    }

    fn truth(&mut self, value: Value) -> Option<Value> {
        match value {
            Value::Known(t, 0) if *t.ty() == Type::bool() => Some(Value::Known(t, 0)),
            _ => None,
        }
    }

    fn term(&mut self, min: u32) -> Option<Value> {
        let mut left = self.prefix()?;
        loop {
            let tok = self.peek()?;
            let Tok::Sym(op) = tok else { return Some(left) };
            let Some((prec, right, name)) = infix(op) else { return Some(left) };
            if prec < min {
                return Some(left);
            }
            self.pass(tok);
            let mut rhs = self.term(if right { prec } else { prec + 1 })?;
            if op == "<=>" {
                left = self.truth(left)?;
                rhs = self.truth(rhs)?;
            }
            left = self.two(name, left, rhs)?;
        }
    }

    fn typed(&mut self, end: usize) -> Option<Type> {
        self.skip();
        let text = &self.text[self.at..end];
        self.at = end;
        if let Some(ty) = self.shelf.types.get(text) {
            return Some(ty.clone());
        }
        let toks = crate::syntax::lex(text).ok()?;
        let mut parser = crate::syntax::Parser { toks: &toks, pos: 0 };
        let ty = parser.ty().ok()?;
        if parser.peek().is_some() {
            return None;
        }
        self.shelf.types.insert(text.into(), ty.clone());
        Some(ty)
    }

    fn end(&mut self) -> Option<usize> {
        while self.close.get(self.next).is_some_and(|c| (c.0 as usize) < self.at) {
            self.next += 1;
        }
        let row = self.close.get(self.next)?;
        (row.0 as usize == self.at).then_some(row.1 as usize)
    }

    fn binder(&mut self, sign: &'static str) -> Option<Value> {
        let first = self.bound.len();
        while !self.eat(".")? {
            self.skip();
            let (name, ty) = if self.text[self.at..].starts_with('(') {
                let end = self.end()?;
                self.at += 1;
                let name = self.word()?;
                self.need(":")?;
                let ty = self.typed(end)?;
                self.at = end + 1;
                (name, Some(ty))
            } else {
                let name = self.word()?;
                if self.eat(":")? {
                    return None;
                }
                (name, None)
            };
            let id = self.id(name);
            let guess = match ty {
                Some(_) => 0,
                None => {
                    self.guesses += 1;
                    1u64.checked_shl(self.guesses - 1)?
                }
            };
            let wish = || self.wishes.get(self.guesses.checked_sub(1)? as usize)?.clone();
            let ty = match guess {
                0 => ty?,
                _ => wish().or_else(num)?,
            };
            let kind = self.kind(id, false, &ty);
            let var = Term::var(name, ty).ok()?;
            self.bound.push(Bound { name: id, kind, var, guess });
        }
        let Value::Known(mut body, 0) = self.term(0)? else { return None };
        while self.bound.len() > first {
            let b = self.bound.pop()?;
            if b.guess & !self.settled != 0 {
                return None;
            }
            body = Term::abs(&b.var, &body).ok()?;
            if sign != "\\" {
                let f = self.name(sign)?;
                let f = self.apply(f, Value::Known(body, 0))?;
                let Value::Known(t, 0) = self.close(f)? else { return None };
                body = t;
            }
        }
        Some(Value::Known(body, 0))
    }

    fn prefix(&mut self) -> Option<Value> {
        let tok = self.peek()?;
        match tok {
            Tok::Sym(sign @ ("!" | "?" | "\\" | "@")) => {
                self.pass(tok);
                return self.binder(sign);
            }
            Tok::Sym("~") => {
                self.pass(tok);
                let x = self.term(10)?;
                let f = self.name("~")?;
                let f = self.apply(f, x)?;
                return self.close(f);
            }
            Tok::Word("if") => {
                self.pass(tok);
                let c = self.term(0)?;
                self.need("then")?;
                let a = self.term(0)?;
                self.need("else")?;
                let b = self.term(0)?;
                let f = self.name("COND")?;
                let f = self.apply(f, c)?;
                let f = self.apply(f, a)?;
                let f = self.apply(f, b)?;
                return self.close(f);
            }
            _ => {}
        }
        let mut f = self.atom()?;
        loop {
            match self.peek()? {
                Tok::Word("then" | "else" | "proof" | "qed" | "by") => break,
                Tok::Word(_) | Tok::Sym("(") => {
                    let x = self.atom()?;
                    f = self.apply(f, x)?;
                }
                _ => break,
            }
        }
        self.close(f)
    }

    fn numeral(&mut self, text: &str) -> Option<Value> {
        let mut n = text.parse::<u128>().ok()?;
        if !binary_ready() {
            return None;
        }
        let Value::Known(mut t, 0) = self.name("0")? else { return None };
        let mut bits = vec![];
        while n > 0 {
            bits.push(n % 2 == 1);
            n /= 2;
        }
        for bit in bits.into_iter().rev() {
            let Value::Known(f, 0) = self.name(if bit { "BIT1" } else { "BIT0" })? else { return None };
            t = Term::app(&f, &t).ok()?;
        }
        Some(Value::Known(t, 0))
    }

    fn atom(&mut self) -> Option<Value> {
        let tok = self.peek()?;
        match tok {
            Tok::Word(s) => {
                self.pass(tok);
                match s.parse::<u128>() {
                    Ok(_) => self.numeral(s),
                    Err(_) => self.name(s),
                }
            }
            Tok::Sym("(") => self.group(),
            _ => None,
        }
    }

    fn known(&mut self, key: &[u64; 2]) -> Option<Term> {
        let entry = self.shelf.groups.remove(key)?;
        let mut open = 0;
        for &(id, kind) in &entry.names {
            match self.resolved(id) {
                Some((now, _, _, guess)) if now == kind => open |= guess,
                _ => return None,
            }
        }
        if open != 0 && !entry.sure {
            return None;
        }
        self.settled |= open;
        self.used.extend(entry.names.iter().map(|n| n.0));
        let value = entry.value.clone();
        self.shelf.groups.insert(*key, entry);
        Some(value)
    }

    fn whole(&mut self, want: Option<&Type>) -> Option<Term> {
        let value = self.term(0)?;
        if self.peek()? != Tok::End {
            return None;
        }
        match value {
            Value::Known(t, 0) if want.is_none_or(|ty| ty == t.ty()) => Some(t),
            Value::Open(open) => open.fitted(want?),
            _ => None,
        }
    }

    fn alone(&mut self, want: Option<&Type>) -> Option<Term> {
        let name = self.text.trim_matches(|c: char| c == '(' || c == ')' || c == ' ');
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '\'';
        if !name.starts_with(|c: char| c.is_ascii_alphabetic()) || !name.chars().all(word) {
            return None;
        }
        let ty = want?;
        let id = self.id(name);
        if matches!(name, "if" | "then" | "else" | "proof" | "qed" | "by") || self.resolved(id).is_some() {
            return None;
        }
        self.used.push(id);
        Term::var(name, ty.clone()).ok()
    }

    fn group(&mut self) -> Option<Value> {
        let end = self.end()?;
        let row = self.next;
        let (a, b, size) = self.sums[row];
        let size = size as usize;
        let mut key = [0; 2];
        for i in 0..2 {
            let cut = times(a[i], power(BASES[i], size));
            key[i] = plus(b[i], PRIME - cut);
        }
        key[0] = key[0].wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ size as u64;
        if let Some(value) = self.known(&key) {
            self.at = end + 1;
            return Some(Value::Known(value, 0));
        }
        self.at += 1;
        let tok = self.peek()?;
        if let Tok::Sym(op) = tok {
            if let Some((_, _, name)) = infix(op) {
                self.pass(tok);
                self.need(")")?;
                return self.name(name);
            }
        }
        if let Tok::Word(name) = tok {
            let here = self.at;
            self.pass(tok);
            if self.peek()? == Tok::Sym(":") {
                let id = self.id(name);
                if self.resolved(id).is_none() {
                    self.at += 1;
                    let ty = self.typed(end)?;
                    let var = Term::var(name, ty).ok()?;
                    self.free.push((id, var));
                }
            }
            self.at = here;
        }
        let (mark, before) = (self.used.len(), self.settled);
        let mut value = self.term(0)?;
        if self.eat(":")? {
            let ty = self.typed(end)?;
            value = match value {
                Value::Known(t, guess) if *t.ty() == ty => {
                    self.settled |= guess;
                    Value::Known(t, 0)
                }
                Value::Open(open) => Value::Known(open.fitted(&ty)?, 0),
                _ => return None,
            };
        }
        if self.at != end && self.peek()? != Tok::Sym(")") {
            return None;
        }
        if self.at != end {
            return None;
        }
        self.at = end + 1;
        self.used[mark..].sort_unstable();
        let mut kept = mark;
        for i in mark..self.used.len() {
            if i == mark || self.used[i] != self.used[kept - 1] {
                self.used[kept] = self.used[i];
                kept += 1;
            }
        }
        self.used.truncate(kept);
        if let Value::Known(t, 0) = &value {
            let mut names = Vec::with_capacity(kept - mark);
            let mut sure = true;
            for i in mark..kept {
                let id = self.used[i];
                let Some((kind, ..)) = self.resolved(id) else { return Some(value) };
                let own = self.bound.iter().rev().find(|b| b.name == id).map_or(0, |b| b.guess);
                sure &= own & before == 0 && own & !self.settled == 0;
                names.push((id, kind));
            }
            if self.shelf.groups.len() < KEPT {
                self.shelf.groups.insert(key, Entry { value: t.clone(), names, sure });
            }
        }
        Some(value)
    }
}

impl Open {
    fn instance(&self) -> Option<Term> {
        Term::constant(&self.name, self.general.subst(&self.map)).ok()
    }

    fn built(&self) -> Option<Term> {
        let first = self.instance()?;
        self.args.iter().try_fold(first, |f, x| Term::app(&f, x).ok())
    }

    fn fitted(mut self: Box<Self>, ty: &Type) -> Option<Term> {
        if self.loose.iter().any(|&g| g != 0) || !self.rest.matches(ty, &mut self.map) {
            return None;
        }
        let mut vars = Default::default();
        self.general.vars(&mut vars);
        let all = vars.iter().all(|v| self.map.iter().any(|(n, _)| n == v));
        if all { self.built() } else { None }
    }
}

pub(crate) fn read(text: &str, context: &[Term], want: Option<&Type>, names: Option<&mut Vec<String>>) -> Option<Term> {
    SHELF.with_borrow_mut(|shelf| {
        if shelf.groups.len() >= KEPT {
            *shelf = Shelf::default();
        }
        let mut wishes = vec![];
        loop {
            let mut reader = Reader::new(text, context, shelf, &mut wishes)?;
            match reader.alone(want).or_else(|| reader.whole(want)) {
                Some(term) => {
                    if let Some(out) = names {
                        let mut used = std::mem::take(&mut reader.used);
                        used.sort_unstable();
                        used.dedup();
                        out.extend(used.into_iter().map(|id| reader.shelf.names[id as usize].clone()));
                    }
                    return Some(term);
                }
                None if reader.wished => {}
                None => return None,
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num;
    use crate::syntax::{show, slow_term};
    use crate::Res;

    #[test]
    fn both_readers_give_the_same_terms() -> Res<()> {
        let mut script = crate::script::Script::new()?;
        for text in [
            include_str!("../theories/bool.thy"),
            include_str!("../theories/num.thy"),
            include_str!("../theories/tree.thy"),
            include_str!("../theories/arith.thy"),
        ] {
            script.load(text)?;
        }
        let (num, truth) = (num(), Type::bool());
        let x = [Term::var("x", num.clone())?];
        let p = [Term::var("x", truth.clone())?];
        let mut quick = 0;
        for text in [
            "x + 1 = 1 + x",
            "(x + 1) * (x + 1) = (x + 1) * (1 + x)",
            "(x = x) /\\ (x = x)",
            "(\\x. x) x = x",
            "!x y. (x + y = y + x) ==> (x + y < 3 \\/ ~(x + y < 3))",
            "?f. f (f x) = f x",
            "!f:num -> num. (\\x. f (f x)) = (\\x. f x) ==> (?y x. f x = y)",
            "(if x = x then 1 else 2) = SUC 0",
            "(x",
            "x + ",
            "(x))",
            "missing (x = x)",
        ] {
            for _ in 0..2 {
                for context in [&[][..], &x, &p] {
                    for want in [None, Some(&truth), Some(&num)] {
                        let slow = slow_term(text, context, want, None);
                        if let Some(t) = read(text, context, want, None) {
                            let slow = slow.map_err(|e| format!("only the quick reader takes {text}: {e}"))?;
                            assert_eq!(t, slow, "{text}");
                            assert_eq!(show(&t), show(&slow));
                            quick += 1;
                        }
                    }
                }
            }
        }
        assert!(quick > 30, "{quick}");
        Ok(())
    }
}
