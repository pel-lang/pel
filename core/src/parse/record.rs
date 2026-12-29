use super::array::{owner, path};
use super::group::Output;
use super::{Definitions, Expr, Guard, Line, Parser, Stmt};
use crate::model::{Cmp, Part, Size, Unit, Width};
use std::ops::Range;
use std::sync::Arc;

pub(super) struct CallResults {
    pub values: Vec<Output>,
    views: Vec<Stmt>,
}

impl CallResults {
    pub fn bind(
        self,
        parser: &mut Parser<'_>,
        line: usize,
        out: &mut Vec<Line>,
    ) -> Result<Vec<Output>, String> {
        for view in self.views {
            parser.searches.expand(line, view, out)?;
        }
        Ok(self.values)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) enum Shape {
    Scalar(Width),
    Record(usize),
    Slice(Unit),
    Group(usize),
    View(usize),
}

#[derive(Clone, PartialEq)]
struct Field {
    name: String,
    shape: Shape,
    leaves: Range<usize>,
}

#[derive(Clone, PartialEq)]
struct Leaf {
    path: String,
    width: Width,
    offset: u64,
}

#[derive(Clone, PartialEq)]
pub(super) struct Record {
    name: String,
    fields: Vec<Field>,
    leaves: Vec<Leaf>,
    size: u64,
    align: u64,
    count: Option<u64>,
}

impl Record {
    pub(super) fn count_leaves(&self) -> usize {
        self.leaves.len()
    }

    pub(super) fn title(&self) -> &str {
        &self.name
    }

    pub(super) fn place(&self, name: &str) -> Result<(Range<usize>, Shape), String> {
        let field = self.fields.iter().find(|f| f.name == name);
        let field = field.ok_or_else(|| format!("'{}' has no field '{name}'", self.name))?;
        Ok((field.leaves.clone(), field.shape))
    }

    pub(super) fn width_of(&self, path: &str) -> Option<Width> {
        let leaf = self.leaves.iter().find(|l| l.path == path)?;
        Some(leaf.width)
    }
}

#[derive(Clone, PartialEq)]
pub(super) struct Form {
    pub loans: Vec<super::borrow::Loan>,
    pub name: String,
    pub params: Vec<Shape>,
    pub groups: Vec<(usize, usize)>,
    pub results: Vec<Shape>,
    pub tables: Vec<String>,
    pub writes: bool,
    pub effects: bool,
    pub outside: bool,
    pub fails: bool,
    pub crew: Option<usize>,
    pub access: Vec<bool>,
}

pub(super) fn form<'a>(forms: &'a Definitions<Form>, name: &str) -> Option<&'a Form> {
    forms.named(name)
}

pub(super) fn mentions(e: &Expr, names: &[String]) -> bool {
    match e {
        Expr::Name(name) => names.contains(name),
        Expr::Num(_) | Expr::Variant(..) | Expr::Length(_) => false,
        Expr::Predicate(c) => mentions(&c.0, names) || mentions(&c.2, names),
        Expr::At(_, a, _) | Expr::Matches(_, a, _) | Expr::Old(a) => mentions(a, names),
        Expr::Spec(_, all) | Expr::Record(_, all) | Expr::Lane(_, all) => {
            all.iter().any(|a| mentions(a, names))
        }
        Expr::Find(a, b)
        | Expr::Slice(_, a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => mentions(a, names) || mentions(b, names),
    }
}

impl Parser<'_> {
    pub(super) fn structure(&mut self) -> Result<(), String> {
        self.expect("struct")?;
        let name = self.ident()?;
        self.unused(&name)?;
        self.expect("{")?;
        let members = self.members()?;
        if members.iter().any(|m| m.borrows()) {
            return self.group_type(name, members);
        }
        let mut fields = Vec::<Field>::new();
        let mut leaves = Vec::new();
        let (mut size, mut align) = (0u64, 1);
        for member in members {
            let field = member.name;
            let shape = member.shape;
            let from = leaves.len();
            let (bytes, own) = match shape {
                Shape::Scalar(width) => {
                    let bytes = width.size().map_or(1, |s| s.bytes());
                    (bytes, bytes)
                }
                Shape::Record(k) => (self.records[k].size, self.records[k].align),
                Shape::Slice(_) | Shape::View(_) | Shape::Group(_) => {
                    return Err("a struct cannot hold a slice".into())
                }
            };
            let start = size.next_multiple_of(own);
            match shape {
                Shape::Record(k) => leaves.extend(self.records[k].leaves.iter().map(|leaf| Leaf {
                    path: path(&field, &leaf.path),
                    width: leaf.width,
                    offset: start + leaf.offset,
                })),
                Shape::Scalar(width) => leaves.push(Leaf {
                    path: field.clone(),
                    width,
                    offset: start,
                }),
                Shape::Slice(_) | Shape::View(_) | Shape::Group(_) => {}
            }
            size = start + bytes;
            align = align.max(own);
            fields.push(Field {
                name: field,
                shape,
                leaves: from..leaves.len(),
            });
        }
        if leaves.is_empty() || leaves.len() > 64 {
            return Err(format!("'{name}' needs one to 64 fields"));
        }
        self.records.push(Record {
            name,
            fields,
            leaves,
            size: size.next_multiple_of(align),
            align,
            count: None,
        });
        Ok(())
    }

    fn room(&self, shape: Shape) -> Result<(u64, u64), String> {
        Ok(match shape {
            Shape::Scalar(width) => {
                let bytes = width.size().map_or(1, |s| s.bytes());
                (bytes, bytes)
            }
            Shape::Record(k) => (self.records[k].size, self.records[k].align),
            Shape::Slice(_) | Shape::View(_) | Shape::Group(_) => {
                return Err("an array in registers cannot hold a slice".into())
            }
        })
    }

    fn kindred(&self, a: usize, b: usize) -> bool {
        let (a, b) = (&self.records[a], &self.records[b]);
        let same = a.count.is_some() && a.count == b.count;
        same && match (a.fields[0].shape, b.fields[0].shape) {
            (Shape::Record(a), Shape::Record(b)) => a == b || self.kindred(a, b),
            (Shape::Scalar(_), Shape::Scalar(_)) => true,
            _ => false,
        }
    }

    pub(super) fn array(&mut self, shape: Shape, count: u64) -> Result<usize, String> {
        let same = |r: &Record| r.count == Some(count) && r.fields[0].shape == shape;
        if let Some(k) = self.records.iter().position(same) {
            return Ok(k);
        }
        let (bytes, align) = self.room(shape)?;
        let own = self.parts("", shape);
        if count == 0 || own.len() as u64 * count > 64 {
            return Err("an array in registers holds 1 to 64 numbers".into());
        }
        let offsets = match shape {
            Shape::Record(k) => self.records[k].leaves.iter().map(|l| l.offset).collect(),
            _ => vec![0],
        };
        let (mut fields, mut leaves) = (Vec::new(), Vec::new());
        for at in 0..count {
            let from = leaves.len();
            for ((rest, width), offset) in own.iter().zip(&offsets) {
                let rest = rest.strip_prefix('.').unwrap_or(rest);
                let place = format!("[{at}]");
                leaves.push(Leaf {
                    path: match rest.is_empty() {
                        true => place,
                        false => path(&place, rest),
                    },
                    width: *width,
                    offset: at * bytes + offset,
                });
            }
            fields.push(Field {
                name: at.to_string(),
                shape,
                leaves: from..leaves.len(),
            });
        }
        let inner = match shape {
            Shape::Record(k) => self.records[k].name.clone(),
            _ => "numbers".into(),
        };
        self.records.push(Record {
            name: format!("[{inner}; {count}]"),
            fields,
            leaves,
            size: bytes * count,
            align,
            count: Some(count),
        });
        Ok(self.records.len() - 1)
    }

    pub(super) fn yielded(&self, name: &str, shape: Shape) -> Result<Vec<(String, Width)>, String> {
        let k = match shape {
            Shape::Scalar(Width::Byte | Width::Half | Width::Long)
            | Shape::Scalar(Width::Signed(Size::Byte | Size::Half | Size::Word)) => {
                return Err(format!("the numbers of a definition have no limit, so the result of '{name}' must be usize"));
            }
            Shape::Scalar(_) => return Ok(Vec::new()),
            Shape::Record(k) if self.nameable(k) => k,
            _ => {
                return Err(format!(
                    "'{name}' cannot return an array, a slice or a vector"
                ))
            }
        };
        let own = &self.records[k];
        for leaf in &own.leaves {
            if !matches!(leaf.width, Width::Word | Width::Bool | Width::Enum(_)) {
                return Err(format!("the numbers of a definition have no limit, so the struct '{}' that '{name}' returns needs usize for its field '{}'", own.name, leaf.path));
            }
        }
        let leaves = own.leaves.iter();
        Ok(leaves.map(|l| (l.path.clone(), l.width)).collect())
    }

    fn nameable(&self, k: usize) -> bool {
        let own = &self.records[k];
        own.count.is_none()
            && own.fields.iter().all(|f| match f.shape {
                Shape::Record(inner) => self.nameable(inner),
                _ => true,
            })
    }

    pub(super) fn record(&self, name: &str) -> Option<usize> {
        self.records.iter().position(|r| r.name == name)
    }

    pub(super) fn shape(&mut self) -> Result<Shape, String> {
        if self.group(self.token()).is_some() {
            return Err(format!(
                "borrowed struct '{}' is only for parameters, local bindings and private results",
                self.token()
            ));
        }
        if let Some(k) = self.record(self.token()) {
            self.pos += 1;
            return Ok(Shape::Record(k));
        }
        if self.token() == "[" {
            return self.typed_array();
        }
        self.scalar().map(Shape::Scalar)
    }

    pub(super) fn cells(&self) -> Arc<[Vec<(u64, String)>]> {
        let all = self.records.iter().map(|record| {
            let leaves = record.leaves.iter();
            leaves.map(|l| (l.offset, l.path.clone())).collect()
        });
        all.collect()
    }

    pub(super) fn stored(&self, record: usize) -> Result<Unit, String> {
        let own = &self.records[record];
        if own.leaves.iter().any(|l| l.width.size().is_none()) {
            return Err(format!(
                "a slice of '{}' needs numbers in all fields",
                own.name
            ));
        }
        Ok(Unit {
            stride: own.size,
            record: Some(record),
            signed: false,
        })
    }

    pub(super) fn parts(&self, name: &str, shape: Shape) -> Vec<(String, Width)> {
        match shape {
            Shape::Scalar(width) => vec![(name.into(), width)],
            Shape::Record(k) => {
                let leaves = self.records[k].leaves.iter();
                leaves.map(|l| (path(name, &l.path), l.width)).collect()
            }
            Shape::Slice(_) | Shape::View(_) | Shape::Group(_) => Vec::new(),
        }
    }

    pub(super) fn declare(&mut self, name: &str, shape: Shape) -> Result<(), String> {
        let wide = |s: Shape| matches!(s, Shape::Record(_) | Shape::View(_) | Shape::Group(_));
        if name == "result" && wide(shape)
            || self.known_table(name).is_some()
            || self.typed(name).is_some_and(|old| wide(old) || wide(shape))
        {
            return Err(format!("reserved or repeated binding '{name}'"));
        }
        self.apart(name)?;
        self.types.push((name.into(), shape));
        Ok(())
    }

    pub(super) fn apart(&self, name: &str) -> Result<(), String> {
        match self.constants.named(name).is_some() {
            true => Err(format!("'{name}' is a constant, choose another name")),
            false => Ok(()),
        }
    }

    pub(super) fn typed(&self, name: &str) -> Option<Shape> {
        let mut found = self.types.iter().rev();
        found.find(|(n, _)| n == name).map(|x| x.1)
    }

    pub(super) fn variable(&self, name: &str) -> Option<Expr> {
        let Some(Shape::Record(k)) = self.typed(name) else {
            return None;
        };
        let parts = self.parts(name, Shape::Record(k)).into_iter();
        Some(Expr::Record(k, parts.map(|p| Expr::Name(p.0)).collect()))
    }

    pub(super) fn element_of(&self, name: String, index: Expr) -> Expr {
        let Some(Shape::Slice(Unit {
            record: Some(k), ..
        })) = self.typed(&name)
        else {
            let signed = match self.typed(&name) {
                Some(Shape::Slice(unit)) if unit.signed => unit.part(Part::Element).ok(),
                _ => None,
            };
            let own = Expr::At(name, Box::new(index), Part::Element);
            return match signed {
                Some((_, size)) => Self::loaded(own, Width::Signed(size)),
                None => own,
            };
        };
        let leaves = self.records[k].leaves.iter().filter_map(|leaf| {
            let part = Part::Field(leaf.offset, leaf.width.size()?);
            let own = Expr::At(name.clone(), Box::new(index.clone()), part);
            Some(Self::loaded(own, leaf.width))
        });
        Expr::Record(k, leaves.collect())
    }

    pub(super) fn project(&mut self, mut value: Expr) -> Result<Expr, String> {
        while matches!(self.token(), "." | "[") {
            let Expr::Record(k, mut all) = value else {
                return Ok(value);
            };
            let name = match (self.records[k].count, self.token()) {
                (Some(count), "[") => self.place_of(count)?.to_string(),
                (Some(_), _) => {
                    return Err("choose an element of the array first, as in 'a[0]'".into())
                }
                (None, "[") => {
                    return Err(format!(
                        "'{}' is a struct and has no elements",
                        self.records[k].name
                    ))
                }
                (None, _) => {
                    self.pos += 1;
                    self.plain_name()?
                }
            };
            let own = &self.records[k];
            let field = own.fields.iter().find(|f| f.name == name);
            let field = field.ok_or_else(|| format!("'{}' has no field '{name}'", own.name))?;
            let lanes = own.leaves[field.leaves.clone()].first();
            let lanes = own.count.is_some()
                || lanes.is_some_and(|leaf| matches!(leaf.width, Width::Vector(_)));
            let mut found = all.drain(field.leaves.clone());
            value = match field.shape {
                Shape::Record(inner) => Expr::Record(inner, found.collect()),
                _ => found.next().ok_or("missing field")?,
            };
            if let (true, Expr::Name(name)) = (lanes, &value) {
                let name = name.clone();
                if self.eat("[") {
                    let index = self.expr(1)?;
                    self.expect("]")?;
                    return Ok(Expr::At(name, Box::new(index), Part::Element));
                }
            }
        }
        Ok(value)
    }

    pub(super) fn literal(&mut self, k: usize, depth: usize) -> Result<Expr, String> {
        self.expect("{")?;
        let mut found = vec![None; self.records[k].leaves.len()];
        while !self.eat("}") {
            if self.eat("..") {
                let spread = self.expr(depth + 1)?;
                self.plain_value(&spread)?;
                let Expr::Record(other, all) = spread else {
                    return Err("expected a struct after '..'".into());
                };
                if other != k {
                    return Err(format!("expected '{}' after '..'", self.records[k].name));
                }
                for (slot, value) in found.iter_mut().zip(all) {
                    slot.get_or_insert(value);
                }
                self.expect("}")?;
                break;
            }
            let start = self.pos;
            let name = self.plain_name()?;
            let (leaves, shape) = self.records[k].place(&name)?;
            if !self.eat(":") {
                self.pos = start;
            }
            let mark = self.mark();
            let value = self.value(depth + 1)?;
            for slot in &mut found {
                if let Some(own) = slot.take() {
                    *slot = Some(self.held(mark, own)?);
                }
            }
            self.plain_value(&value)?;
            self.expects(&value, shape)?;
            let widths = self.parts("", shape).into_iter().map(|p| p.1);
            let widths = widths.collect::<Vec<_>>();
            let values = self.spread(vec![value]);
            let values = self.fitted(values, &widths)?;
            for (slot, value) in found[leaves].iter_mut().zip(values) {
                if slot.replace(value).is_some() {
                    return Err(format!("repeated field '{name}'"));
                }
            }
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        let all = found.into_iter().collect::<Option<Vec<_>>>();
        let all = all.ok_or_else(|| format!("missing field in '{}'", self.records[k].name))?;
        Ok(Expr::Record(k, all))
    }

    fn title(&self, shape: Shape) -> String {
        match shape {
            Shape::Record(k) => format!("the struct '{}'", self.records[k].name),
            Shape::Slice(_) => "a slice".into(),
            Shape::Group(k) => format!("the borrowed struct '{}'", self.groups[k].name),
            Shape::View(_) => "a view".into(),
            Shape::Scalar(_) => "a scalar".into(),
        }
    }

    pub(super) fn expects(&self, value: &Expr, shape: Shape) -> Result<(), String> {
        let found = match value {
            Expr::Record(k, _) => Some(*k),
            _ => None,
        };
        let wanted = match shape {
            Shape::Record(k) => Some(k),
            _ => None,
        };
        let alike = matches!((found, wanted), (Some(a), Some(b)) if self.kindred(a, b));
        if found != wanted && !alike {
            let found = found.map_or(Shape::Scalar(Width::Word), Shape::Record);
            return Err(format!(
                "expected {}, found {}",
                self.title(shape),
                self.title(found)
            ));
        }
        Ok(())
    }

    pub(super) fn spread(&self, values: Vec<Expr>) -> Vec<Expr> {
        let mut out = Vec::new();
        for value in values {
            match value {
                Expr::Record(_, all) => out.extend(all),
                value => out.push(value),
            }
        }
        out
    }

    pub(super) fn given(&self, form: Option<&Form>, args: Vec<Expr>) -> Result<Vec<Expr>, String> {
        let wide = |e: &Expr| matches!(e, Expr::Record(..));
        match form {
            Some(form) if form.params.len() == args.len() => {
                for (arg, &shape) in args.iter().zip(&form.params) {
                    self.expects(arg, shape)?;
                }
            }
            Some(form) => {
                return Err(format!(
                    "'{}' takes {} arguments, found {}",
                    form.name,
                    form.params.len(),
                    args.len()
                ))
            }
            None if args.iter().any(wide) => {
                return Err("a struct argument needs a function in this file".into())
            }
            None => {}
        }
        let all = self.spread(args);
        self.handed(form, &all)?;
        match form {
            Some(form) => self.fitted(all, &self.widths(&form.params)),
            None => Ok(all),
        }
    }

    pub(super) fn result_parts(&self, shape: Shape) -> Vec<(String, Width)> {
        match shape {
            Shape::Slice(_) => vec![("start".into(), Width::Word), ("end".into(), Width::Word)],
            Shape::Group(k) => {
                let mut parts = Vec::new();
                for member in self.fields_of("", k) {
                    if let Shape::Slice(_) = member.shape {
                        for endpoint in ["start", "end"] {
                            parts.push((path(&member.name, endpoint), Width::Word));
                        }
                    } else {
                        parts.extend(self.parts(&member.name, member.shape));
                    }
                }
                parts
            }
            _ => self.parts("", shape),
        }
    }

    pub(super) fn answer(&mut self) -> Result<Expr, String> {
        let total = self.answers.iter();
        let total = total.map(|&s| self.shape_layout(s).words).sum::<usize>();
        let name = |k: usize| match total {
            1 => "result".into(),
            _ => format!("result.{k}"),
        };
        let (at, from, shape) = self.result_position()?;
        match shape {
            Shape::Slice(_) => self.borrowed_length(from),
            Shape::Record(k) => {
                let all = 0..self.records[k].leaves.len();
                let all = all.map(|i| Expr::Name(name(from + i))).collect();
                Ok(Expr::Record(k, all))
            }
            _ if at == 0 && self.answers.len() != 1 && from == 0 && total > 1 => {
                Ok(Expr::Name("result.0".into()))
            }
            _ => Ok(Expr::Name(name(from))),
        }
    }

    pub(super) fn matching(&self, line: usize, a: Expr, op: Cmp, b: Expr) -> Result<Guard, String> {
        let (Expr::Record(j, x), Expr::Record(k, y)) = (a, b) else {
            return Err("compare a struct with a struct".into());
        };
        if j != k || !matches!(op, Cmp::Eq | Cmp::Ne) {
            return Err("structs of one type support only equality and inequality".into());
        }
        let tests = x.into_iter().zip(y);
        let tests = tests.map(|(a, b)| Ok(Guard::Test(line, self.contrast(a, op, b)?)));
        let tests = tests.collect::<Result<Vec<_>, String>>()?.into_iter();
        let whole = tests.reduce(|a, b| match op {
            Cmp::Eq => Guard::And(Box::new(a), Box::new(b)),
            _ => Guard::Or(Box::new(a), Box::new(b)),
        });
        whole.ok_or_else(|| "expected a field".into())
    }

    pub(super) fn bound(
        &mut self,
        line: usize,
        name: &str,
        shape: Option<Shape>,
        value: Expr,
        mutable: bool,
        out: &mut Vec<Line>,
    ) -> Result<(), String> {
        if let Expr::Slice(base, ..) = &value {
            let Some(slice @ Shape::Slice(_)) = self.typed(base) else {
                return Err(format!("'{base}' is not a slice"));
            };
            if shape.is_some() {
                return Err(format!("bind a slice with 'let {name}'"));
            }
            self.declare(name, slice)?;
            return self
                .searches
                .expand(line, Stmt::Let(name.into(), value, mutable, None), out);
        }
        if let Some(shape) = shape {
            self.expects(&value, shape)?;
        }
        let shape = match (shape, &value) {
            (None, Expr::Record(k, _)) => Some(Shape::Record(*k)),
            (shape, _) => shape,
        };
        let own = self.shown(&value);
        self.declare(name, shape.unwrap_or(Shape::Scalar(own)))?;
        if self.transfer(name, &value)? {
            out.push(Line(line, Stmt::Let(name.into(), value, mutable, None)));
            return Ok(());
        }
        let Some(shape) = shape else {
            return self
                .searches
                .expand(line, Stmt::Let(name.into(), value, mutable, None), out);
        };
        let free = matches!(shape, Shape::Scalar(_));
        for ((part, width), value) in self
            .parts(name, shape)
            .into_iter()
            .zip(self.spread(vec![value]))
        {
            let value = self.received(value, width, free)?;
            let stmt = Stmt::Let(part, value, mutable, Some(width));
            self.searches.expand(line, stmt, out)?;
        }
        Ok(())
    }

    pub(super) fn widest(&self, e: &Expr) -> Size {
        let found = match e {
            _ if self.answers.is_empty() => None,
            Expr::Name(name) => match self.typed(name) {
                Some(Shape::Scalar(Width::Signed(_))) => None,
                Some(Shape::Scalar(width)) => width.size(),
                _ => self.field_width(name),
            },
            Expr::At(name, _, part) => match (part, self.typed(name)) {
                (_, Some(Shape::Slice(unit))) => unit.part(*part).ok().map(|p| p.1),
                _ => None,
            },
            _ => None,
        };
        found.unwrap_or(Size::Double)
    }

    fn field_width(&self, name: &str) -> Option<Size> {
        let (own, path) = owner(name)?;
        let Shape::Record(k) = self.typed(own)? else {
            return None;
        };
        let leaf = self.records[k].leaves.iter().find(|l| l.path == path)?;
        leaf.width
            .size()
            .filter(|_| !matches!(leaf.width, Width::Signed(_)))
    }

    pub(super) fn field(&self, name: &str) -> Option<Width> {
        if name == "result" || name.starts_with("result.") {
            let all = self.answers.iter().flat_map(|&s| self.result_parts(s));
            let at = name.strip_prefix("result.").map_or(Ok(0), str::parse);
            return all.map(|p| p.1).nth(at.ok()?);
        }
        let (own, path) = owner(name)?;
        let Shape::Record(k) = self.typed(own)? else {
            return None;
        };
        let mut all = self.records[k].leaves.iter();
        all.find(|l| l.path == path).map(|l| l.width)
    }

    pub(super) fn fitted(&self, all: Vec<Expr>, widths: &[Width]) -> Result<Vec<Expr>, String> {
        let known = |k: usize| widths.get(k).copied();
        all.into_iter()
            .enumerate()
            .map(|(k, x)| match known(k) {
                Some(width) => self.received(x, width, false),
                None => Ok(x),
            })
            .collect()
    }

    pub(super) fn widths(&self, shapes: &[Shape]) -> Vec<Width> {
        let all = shapes.iter().flat_map(|&s| match s {
            Shape::Slice(_) => vec![("".to_string(), Width::Bool)],
            s => self.parts("", s),
        });
        all.map(|p| p.1).collect()
    }

    pub(super) fn hidden(&mut self) -> String {
        self.fresh += 1;
        format!("#{}", self.fresh)
    }

    pub(super) fn settled(
        &mut self,
        line: usize,
        value: Expr,
        out: &mut Vec<Line>,
    ) -> Result<Expr, String> {
        if matches!(value, Expr::Name(_) | Expr::Num(_) | Expr::Variant(..)) {
            return Ok(value);
        }
        let signed = self.shown(&value) != Width::Word;
        let name = self.hidden();
        self.searches
            .expand(line, Stmt::Let(name.clone(), value, false, None), out)?;
        Ok(Self::known_sign(Expr::Name(name), signed))
    }

    pub(super) fn assign(
        &mut self,
        line: usize,
        place: Expr,
        value: Expr,
        out: &mut Vec<Line>,
    ) -> Result<(), String> {
        let shape = match &place {
            Expr::Record(k, _) => Shape::Record(*k),
            _ => Shape::Scalar(Width::Word),
        };
        self.plain_value(&value)?;
        self.expects(&value, shape)?;
        let places = self.spread(vec![place]);
        let mut values = self.spread(vec![value]);
        if places.len() > 1 {
            let names = places.iter().filter_map(|p| match p {
                Expr::Name(name) => Some(name.clone()),
                _ => None,
            });
            let names = names.collect::<Vec<_>>();
            for (at, value) in values.iter_mut().enumerate() {
                let own = std::mem::replace(value, Expr::Num(0));
                *value = match (&own, names.get(..at)) {
                    (Expr::Name(_), Some(set)) if mentions(&own, set) => {
                        let name = self.hidden();
                        out.push(Line(line, Stmt::Let(name.clone(), own, false, None)));
                        Expr::Name(name)
                    }
                    (_, Some(set)) if !mentions(&own, set) => own,
                    _ => self.settled(line, own, out)?,
                };
            }
        }
        for (place, value) in places.into_iter().zip(values) {
            let (place, width) = self.place(place);
            let value = match &place {
                Expr::Name(own) if matches!(&value, Expr::Name(name) if name == own) => value,
                Expr::Name(_) => self.received(value, width, false)?,
                _ => self.packed(value, width)?,
            };
            let stmt = match place {
                Expr::Name(name) if matches!(&value, Expr::Name(own) if *own == name) => continue,
                Expr::Name(name) => Stmt::Set(name, value),
                Expr::At(name, index, part) => Stmt::Write(name, *index, value, part),
                _ => return Err("expected a place to assign".into()),
            };
            self.searches.expand(line, stmt, out)?;
        }
        Ok(())
    }

    pub(super) fn called(
        &mut self,
        line: usize,
        function: String,
        args: Vec<Expr>,
        out: &mut Vec<Line>,
    ) -> Result<Vec<Output>, String> {
        self.unpack_call(line, function, args, None, out)?
            .bind(self, line, out)
    }

    pub(super) fn unpack_call(
        &mut self,
        line: usize,
        function: String,
        mut args: Vec<Expr>,
        error: Option<(String, bool)>,
        out: &mut Vec<Line>,
    ) -> Result<CallResults, String> {
        let (mut results, loans) = match form(&self.functions, &function) {
            Some(form) => (form.results.clone(), form.loans.clone()),
            None => (vec![Shape::Scalar(Width::Word)], Vec::new()),
        };
        if error.is_some() && results.pop() != Some(Shape::Scalar(Width::Word)) {
            return Err("expected a final error result".into());
        }
        self.flush(out);
        let mut all = Vec::new();
        let mut names = Vec::new();
        let mut views = Vec::new();
        for (index, outer) in results.into_iter().enumerate() {
            let count = self.shape_layout(outer).fields;
            let mut fields = Vec::with_capacity(count);
            for i in 0..count {
                let shape = self.result_field(outer, i);
                if let Shape::Slice(_) = shape {
                    let loan = loans
                        .iter()
                        .find(|v| v.slot == names.len())
                        .ok_or("missing source of a returned slice")?;
                    let lent = self.lend(loan, line, &mut args, out)?;
                    fields.push(lent.value);
                    names.extend(lent.names);
                    views.push(lent.bind);
                    continue;
                }
                let name = self.hidden();
                self.track_return(&function, index, &name);
                let own = self.parts(&name, shape).into_iter().map(|p| p.0);
                let own = own.collect::<Vec<_>>();
                fields.push(match shape {
                    Shape::Record(k) => {
                        let own = own.iter().cloned().zip(self.parts("", shape));
                        let own = own.map(|(n, (_, width))| {
                            Self::known_sign(Expr::Name(n), matches!(width, Width::Signed(_)))
                        });
                        Expr::Record(k, own.collect())
                    }
                    Shape::Scalar(Width::Signed(_)) => Self::known_sign(Expr::Name(name), true),
                    _ => Expr::Name(name),
                });
                names.extend(own.into_iter().map(|n| (n, false)));
            }
            all.push(match outer {
                Shape::Group(k) => Output::Group(k, fields),
                _ => Output::Single(fields.pop().ok_or("missing result")?),
            });
        }
        if let Some((flag, mutable)) = error {
            self.declare(&flag, Shape::Scalar(Width::Word))?;
            names.push((flag, mutable));
        }
        let stmt = match names.as_slice() {
            [(name, _)] => Stmt::BindCall(name.clone(), function, args, false),
            _ => Stmt::Unpack(names, function, args),
        };
        self.searches.expand(line, stmt, out)?;
        Ok(CallResults { values: all, views })
    }
}
