use super::*;
use pel_hol::term::table::Table;

enum Line<S> {
    App(usize, usize),
    Abs(S, usize, usize),
    Bound(usize),
    Text(S),
}

fn parse<'a, S: From<&'a str>>(line: &'a str) -> Res<Line<S>> {
    let mut fields = line.split(' ');
    let bad = || format!("bad line: {line}");
    let kind = fields.next();
    let mut field = || fields.next().filter(|w| !w.is_empty()).ok_or_else(bad);
    let num = |w: &str| w.parse::<usize>().map_err(|_| bad());
    let row = match kind {
        Some("a") => Line::App(num(field()?)?, num(field()?)?),
        Some("l") => Line::Abs(field()?.into(), num(field()?)?, num(field()?)?),
        Some("b") => Line::Bound(num(field()?)?),
        _ => return Ok(Line::Text(line.into())),
    };
    if fields.next().is_some() {
        return Err(bad());
    }
    Ok(row)
}

pub(super) struct Plan {
    rows: Vec<Line<Box<str>>>,
    terms: usize,
    binders: usize,
}

impl Plan {
    pub(super) fn parse(text: &str) -> Res<Self> {
        let mut terms = 0;
        let mut binders = 0;
        let rows = text
            .lines()
            .map(|line| {
                match line.as_bytes().first() {
                    Some(b'l') => {
                        terms += 1;
                        binders += 1;
                    }
                    Some(b'a' | b'b' | b'c' | b'v') => terms += 1,
                    _ => (),
                }
                parse(line)
            })
            .collect::<Res<_>>()?;
        Ok(Self {
            rows,
            terms,
            binders,
        })
    }

    pub(super) fn apply(&self, s: &mut Script) -> Res<()> {
        let mut build = Reader {
            nodes: Table::with_capacity(self.terms, self.binders),
            types: Vec::new(),
            scope: None,
            vocabulary: false,
        };
        for row in &self.rows {
            build.read(
                s,
                match row {
                    Line::App(f, x) => Line::App(*f, *x),
                    Line::Abs(name, t, n) => Line::Abs(name.as_ref(), *t, *n),
                    Line::Bound(id) => Line::Bound(*id),
                    Line::Text(t) => Line::Text(t.as_ref()),
                },
            )?;
        }
        Ok(())
    }
}

pub fn load(s: &mut Script, text: &str) -> Res<()> {
    let mut build = Reader::default();
    for line in text.lines() {
        build.read(s, parse(line)?)?;
    }
    Ok(())
}

#[derive(Default)]
pub struct Scope {
    allowed: BTreeSet<(char, String)>,
    hidden: BTreeSet<(char, String)>,
    visible: BTreeSet<(char, String)>,
    prefix: Option<usize>,
}

impl Scope {
    pub fn new(names: &str) -> Res<Self> {
        let mut scope = Self { prefix: Some(0), ..Self::default() };
        for symbol in names.split_whitespace() {
            let item = match symbol.split_once('.') {
                Some(("d", name)) => ('d', name.to_string()),
                Some(("f", name)) => ('f', name.to_string()),
                _ => return Err(format!("invalid proof input {symbol}")),
            };
            scope.allowed.insert(item);
        }
        Ok(scope)
    }

    pub fn load(&mut self, s: &mut Script, text: &str, vocabulary: bool) -> Res<()> {
        if vocabulary {
            self.prefix = None;
        }
        if let Some(n) = &mut self.prefix {
            self.visible.insert(('i', n.to_string()));
            *n += 1;
            return load(s, text);
        }
        let mut build = Reader { scope: Some(self), vocabulary, ..Reader::default() };
        for line in text.lines() {
            build.read(s, parse(line)?)?;
        }
        Ok(())
    }

    fn hide(&mut self, kind: char, name: &str, vocabulary: bool) -> bool {
        let key = (kind, name.to_owned());
        if vocabulary && !self.allowed.contains(&key) {
            if kind == 'd' {
                self.visible.insert(('c', name.to_owned()));
            }
            self.hidden.insert(key);
            true
        } else {
            self.visible.insert(key);
            false
        }
    }

    pub fn include(mut self, reads: &mut BTreeSet<(char, String)>) -> Res<()> {
        if let Some((_, name)) = self.hidden.intersection(reads).next() {
            return Err(format!("the proof depends on hidden {name}"));
        }
        reads.append(&mut self.visible);
        Ok(())
    }
}

#[derive(Default)]
struct Reader<'a, 's> {
    types: Vec<Type>,
    nodes: Table<'a>,
    scope: Option<&'s mut Scope>,
    vocabulary: bool,
}

impl<'a> Reader<'a, '_> {
    fn read(&mut self, s: &mut Script, row: Line<&'a str>) -> Res<()> {
        let Self { types, nodes, scope, vocabulary } = self;
        let line = match row {
            Line::App(f, x) => return nodes.app(f, x),
            Line::Abs(name, t, body) => {
                return nodes.abs(
                    name,
                    types.get(t).cloned().ok_or("bad abstraction type")?,
                    body,
                )
            }
            Line::Bound(id) => return nodes.bound(id),
            Line::Text(line) => line,
        };
        let rename = |hint: &str| fresh_name(hint).into();
        let mut words = line.split(' ');
        let bad = || format!("bad line: {line}");
        let mut field = || words.next().filter(|w| !w.is_empty()).ok_or_else(bad);
        let num = |w: &str| w.parse::<usize>().map_err(|_| bad());
        let ty = |w: &str| types.get(num(w)?).cloned().ok_or_else(bad);
        match field()? {
            "needs" | "reads" | "read" => return Ok(()),
            "tv" => types.push(Type::Var(field()?.into())),
            "ta" => {
                let name = field()?.into();
                let args = words.by_ref().map(ty).collect::<Res<Vec<_>>>()?;
                types.push(Type::App(name, args.into()));
            }
            "v" => nodes.leaf(Term::var(field()?, ty(field()?)?)?)?,
            "c" => nodes.leaf(Term::constant(field()?, ty(field()?)?)?)?,
            "define" => {
                let (name, n) = (field()?, num(field()?)?);
                if words.next().is_some() {
                    return Err(bad());
                }
                let hidden = scope.as_mut().is_some_and(|scope| scope.hide('d', name, *vocabulary));
                if const_type(name).is_none() {
                    let definition = define(name, &nodes.root(n, rename)?)?;
                    match hidden {
                        true => crate::replay::forget(name),
                        false => crate::replay::remember(&definition),
                    }
                }
            }
            "deftype" => {
                let (name, abs, rep) = (field()?, field()?, field()?);
                let n = num(field()?)?;
                if words.next().is_some() {
                    return Err(bad());
                }
                let t = nodes.root(n, rename)?;
                define_type(name, abs, rep, &external("witness", &t)?)?;
                if let Some(scope) = scope {
                    scope.visible.insert(('t', name.into()));
                }
            }
            "fact" => {
                let name = field()?;
                let simp = field()?.parse::<bool>().map_err(|_| bad())?;
                let n = num(field()?)?;
                if words.next().is_some() {
                    return Err(bad());
                }
                let th = external(name, &nodes.root(n, rename)?)?;
                if !scope.as_mut().is_some_and(|scope| scope.hide('f', name, *vocabulary)) {
                    s.admit(name, &th, simp)?;
                }
            }
            _ => return Err(bad()),
        }
        if words.next().is_some() {
            return Err(bad());
        }
        Ok(())
    }
}
