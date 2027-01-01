use super::*;
use pel_hol::term::table::Table;

#[derive(Clone)]
enum Line<S> {
    App(usize, usize),
    Abs(S, usize, usize),
    Bound(usize),
    Text(S),
    Deferred(std::sync::Arc<crate::simp::Deferred>),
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
    reserved: Option<crate::script::Reserved>,
    proofs: bool,
    pub(super) counter: Option<usize>,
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
            reserved: None,
            proofs: false,
            counter: None,
        })
    }

    pub(super) fn omits_facts(&self) -> bool {
        self.reserved.is_some()
    }

    pub(super) fn select(&self, reads: Option<&crate::tactic::Reads>, declarations: bool) -> Option<Self> {
        if self.omits_facts() {
            return None;
        }
        let mut names = BTreeSet::new();
        let mut ids = vec![None; self.terms];
        let mut n = self.terms;
        for row in self.rows.iter().rev() {
            if let Line::Text(line) = row {
                let (tag, text) = line.split_once(' ')?;
                match tag {
                    "define" | "deftype" if !declarations => continue,
                    "fact" | "define" | "deftype" => {
                        if tag == "fact" {
                            let (name, rest) = text.split_once(' ')?;
                            let simp = rest.split_once(' ')?.0.parse::<bool>().ok()?;
                            if !reads.is_some_and(|reads| reads.needs(name, simp)) {
                                names.insert(Box::<str>::from(name));
                                continue;
                            }
                        }
                        *ids.get_mut(text.rsplit_once(' ')?.1.parse::<usize>().ok()?)? = Some(0);
                        continue;
                    }
                    "v" | "c" => (),
                    "tv" | "ta" | "needs" | "reads" | "read" => continue,
                    _ => return None,
                }
            }
            n = n.checked_sub(1)?;
            if ids[n].is_some() {
                match row {
                    Line::App(left, right) => {
                        *ids.get_mut(*left)? = Some(0);
                        *ids.get_mut(*right)? = Some(0);
                    }
                    Line::Abs(_, _, body) => *ids.get_mut(*body)? = Some(0),
                    _ => (),
                }
            }
        }
        if n != 0 {
            return None;
        }
        let mut terms = 0;
        let mut binders = 0;
        let mut rows = Vec::new();
        for row in &self.rows {
            if let Line::Text(line) = row {
                let (tag, text) = line.split_once(' ')?;
                match tag {
                    "fact" if names.contains(text.split_once(' ')?.0) => {
                        let (name, rest) = text.split_once(' ')?;
                        if rest.starts_with("true ") {
                            if let Some(law) = reads.and_then(|r| r.delayed.get(name)) {
                                rows.push(Line::Deferred(law.clone()));
                            }
                        }
                        continue;
                    }
                    "define" | "deftype" if !declarations => continue,
                    "fact" | "define" | "deftype" => {
                        let (command, id) = line.rsplit_once(' ')?;
                        let root = ids.get(id.parse::<usize>().ok()?)?.as_ref()?;
                        rows.push(Line::Text(format!("{command} {root}").into()));
                        continue;
                    }
                    "tv" | "ta" => {
                        if declarations || reads.is_some() {
                            rows.push(row.clone());
                        }
                        continue;
                    }
                    "v" | "c" => (),
                    _ => continue,
                }
            }
            let id = ids.get_mut(n)?;
            n += 1;
            if id.is_some() {
                *id = Some(terms);
                terms += 1;
                rows.push(match row {
                    Line::App(a, b) => Line::App(ids[*a]?, ids[*b]?),
                    Line::Abs(name, ty, body) => {
                        binders += 1;
                        Line::Abs(name.clone(), *ty, ids[*body]?)
                    }
                    _ => row.clone(),
                });
            }
        }
        let reserved = (!names.is_empty()).then(|| std::sync::Arc::new(names));
        Some(Self {
            rows,
            terms,
            binders,
            reserved,
            proofs: reads.is_some(),
            counter: None,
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
                    Line::Deferred(law) => Line::Deferred(law.clone()),
                },
            )?;
        }
        if let Some(names) = &self.reserved {
            if self.proofs {
                s.ctx.thms.hide(names.clone());
            } else {
                s.reserved.push(names.clone());
            }
        }
        if let Some(end) = self.counter {
            let remaining = end
                .checked_sub(crate::derive::counter())
                .ok_or("changed import numbering")?;
            crate::derive::advance(remaining);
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
            Line::Deferred(law) => {
                s.ctx.defer(law);
                return Ok(());
            }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_declaration_roots_and_their_shared_operands_survive() -> Res<()> {
        let text = "ta bool\nta fun 0 0\nc T 0\nfact private false 0\nb 0\nl x 1 1\nc T 0\na 2 3\ndefine yes 4\na 2 0\nfact law true 5\ndefine again 4\n";
        let full = Plan::parse(text)?;
        let reduced = full.select(None, true).unwrap();
        assert_eq!((full.terms, reduced.terms, reduced.binders), (6, 4, 1));
        let mut s = Script::new()?;
        pel_hol::trace::prepare_imports()?;
        reduced.apply(&mut s)?;
        assert_eq!(const_type("yes"), Some(Type::bool()));
        assert_eq!(const_type("again"), Some(Type::bool()));
        for name in ["private", "law"] {
            assert!(!s.ctx.thms.contains_key(name));
            assert!(s.reserved.iter().any(|names| names.contains(name)));
        }
        assert!(s.load("theorem inferred: T proof apply private qed").is_err());
        Ok(())
    }
}
