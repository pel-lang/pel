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
struct Reader<'a> {
    types: Vec<Type>,
    nodes: Table<'a>,
}

impl<'a> Reader<'a> {
    fn read(&mut self, s: &mut Script, row: Line<&'a str>) -> Res<()> {
        let Self { types, nodes } = self;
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
                if const_type(name).is_none() {
                    crate::replay::remember(&define(name, &nodes.root(n, rename)?)?);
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
            }
            "fact" => {
                let name = field()?;
                let simp = field()?.parse::<bool>().map_err(|_| bad())?;
                let n = num(field()?)?;
                if words.next().is_some() {
                    return Err(bad());
                }
                let t = nodes.root(n, rename)?;
                s.admit(name, &external(name, &t)?, simp)?;
            }
            _ => return Err(bad()),
        }
        if words.next().is_some() {
            return Err(bad());
        }
        Ok(())
    }
}
