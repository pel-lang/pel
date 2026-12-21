use super::{fold, Check, Expr, ExprKind, Item, Parser, Res, Stmt, StmtKind, Type};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
struct Field {
    name: String,
    ty: String,
    offset: u64,
    bytes: u64,
    elements: Option<u64>,
    tag: Option<u8>,
}

impl Field {
    fn stride(&self) -> u64 {
        self.bytes / self.elements.unwrap_or(1)
    }

    fn signed(&self) -> Option<(&'static str, &'static str)> {
        match self.ty.as_str() {
            "i8" => Some(("i8", "u8")),
            "i16" | "i16be" | "i16le" => Some(("i16", "u16")),
            "i32" | "i32be" | "i32le" => Some(("i32", "u32")),
            _ => None,
        }
    }

    fn big_endian(&self) -> bool {
        self.ty.ends_with("be")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Layout {
    name: String,
    packed: bool,
    align: u64,
    size: u64,
    fields: Vec<Field>,
    discriminator: Option<String>,
}

pub(super) type Layouts = BTreeMap<String, Layout>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    Read,
    Write,
    Updated,
    Init,
    Initialized,
}

#[derive(Clone)]
pub(super) struct Access {
    action: Action,
    layout: String,
    field: Field,
    axes: Axes,
    tags: Vec<Tag>,
    size: u64,
    align: u64,
    temporary: String,
}

pub(super) fn width(ty: &str) -> Option<u64> {
    Some(match ty {
        "u8" | "i8" => 1,
        "u16" | "u16le" | "u16be" | "i16" | "i16le" | "i16be" => 2,
        "u32" | "u32le" | "u32be" | "i32" | "i32le" | "i32be" => 4,
        "u64" | "u64le" | "u64be" | "usize" => 8,
        _ => return None,
    })
}

pub(super) fn integer_member(ty: &str, name: &str) -> Option<i128> {
    crate::lower::limit(ty)?;
    let bytes = width(ty)?;
    match name {
        "size" | "align" => Some(bytes.into()),
        "max" => Some((1i128 << (8 * bytes)) - 1),
        _ => None,
    }
}

fn align_up(value: u64, alignment: u64) -> Option<u64> {
    let mask = alignment - 1;
    value.checked_add(mask).map(|v| v & !mask)
}

type Axes = Vec<(u64, u64)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Tag {
    pub offset: u64,
    pub depth: usize,
    pub value: u8,
}

struct Selection {
    field: Field,
    axes: Axes,
    tags: Vec<Tag>,
    discriminator: bool,
}

fn resolve(layouts: &Layouts, name: &str, path: &str, scalar: bool) -> Res<Selection> {
    let mut owner = layouts
        .get(name)
        .ok_or_else(|| format!("unknown layout {name}"))?;
    let mut offset = 0u64;
    let mut axes = vec![];
    let mut tags = vec![];
    let mut parts = path.split('.').peekable();
    while let Some(key) = parts.next() {
        let field = owner
            .fields
            .iter()
            .find(|f| f.name == key)
            .ok_or_else(|| format!("no field {name}.{path}"))?;
        if let Some(value) = field.tag {
            tags.push(Tag {
                offset,
                depth: axes.len(),
                value,
            });
        }
        offset = offset
            .checked_add(field.offset)
            .ok_or("field offset exceeds the address space")?;
        if let Some(count) = field.elements {
            axes.push((count, field.stride()));
        }
        let nested = layouts.get(&field.ty);
        if parts.peek().is_none() {
            if scalar && nested.is_some() {
                return Err(format!("{name}.{path} needs a scalar field"));
            }
            let leaf = Field {
                offset,
                name: path.to_owned(),
                ..field.clone()
            };
            return Ok(Selection {
                field: leaf,
                axes,
                tags,
                discriminator: owner.discriminator.as_deref() == Some(key),
            });
        }
        owner = nested.ok_or_else(|| format!("{}.{} is a scalar field", owner.name, key))?;
    }
    Err(format!("empty field in {name}"))
}

pub(crate) struct FieldBytes {
    pub size: u64,
    pub align: u64,
    pub offset: u64,
    pub width: u64,
    pub axes: Axes,
    pub tags: Vec<Tag>,
}

pub(crate) fn field_bytes(name: &str, path: &str) -> Res<FieldBytes> {
    super::LAYOUTS.with_borrow(|layouts| {
        let Selection {
            field, axes, tags, ..
        } = resolve(layouts, name, path, true)?;
        Ok(FieldBytes {
            size: layouts[name].size,
            align: layouts[name].align,
            offset: field.offset,
            width: field.stride(),
            axes,
            tags,
        })
    })
}

impl Parser {
    fn layout_number(&mut self, what: &str) -> Res<u64> {
        let e = self.expr()?;
        fold(&e)
            .and_then(|v| u64::try_from(v).ok())
            .filter(|n| *n > 0)
            .ok_or_else(|| {
                format!(
                    "line {}: {what} needs a positive constant that fits in usize",
                    e.line
                )
            })
    }

    pub(super) fn layout(&mut self) -> Res<()> {
        let line = self.line();
        self.need("layout")?;
        let packed = self.eat("packed");
        let name = self.name()?;
        if width(&name).is_some()
            || ["f64", "bool", "nat", "int", "i32"].contains(&name.as_str())
            || self.structs.iter().any(|(n, _)| n == &name)
        {
            return Err(format!("line {line}: {name} is already a type"));
        }
        let requested = if self.eat("align") {
            self.need("(")?;
            let n = self.layout_number("alignment")?;
            self.need(")")?;
            if !n.is_power_of_two() || packed {
                return Err(format!(
                    "line {line}: alignment needs a power of two on an unpacked layout"
                ));
            }
            Some(n)
        } else {
            None
        };
        let mut used = BTreeSet::new();
        let discriminator = if self.eat("tagged") {
            self.need("(")?;
            let key = self.name()?;
            self.need(")")?;
            used.insert(key.clone());
            Some(key)
        } else {
            None
        };
        self.need("{")?;
        let mut tags = BTreeSet::new();
        let mut align = 1;
        let mut end = 0;
        let mut fields = self.list("}", |p| {
            let line = p.line();
            let member = p.name()?;
            if !used.insert(member.clone()) {
                return Err(format!("line {line}: duplicate field {name}.{member}"));
            }
            p.need(":")?;
            let array = p.eat("[");
            let ty = p.name()?;
            let (stride, natural) = match width(&ty) {
                Some(n) => (n, n),
                None => {
                    if ty == name {
                        return Err(format!("line {line}: recursive layout {name}"));
                    }
                    let nested = p.layouts.get(&ty).ok_or_else(|| {
                        format!("line {line}: unsupported field type {ty} in layout {name}")
                    })?;
                    (nested.size, nested.align)
                }
            };
            let elements = if array {
                p.need(";")?;
                let n = p.layout_number("field length")?;
                p.need("]")?;
                Some(n)
            } else {
                None
            };
            let a = if packed { 1 } else { natural };
            align = align.max(a);
            let overflow =
                || format!("line {line}: the size of {name}.{member} exceeds the address space");
            let tag = if discriminator.is_some() {
                p.need("=")?;
                let value = fold(&p.expr()?)
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(|| {
                        format!("line {line}: tag of {name}.{member} needs a byte constant")
                    })?;
                if !tags.insert(value) {
                    return Err(format!("line {line}: duplicate tag {value} in {name}"));
                }
                Some(value)
            } else {
                None
            };
            let offset = if tag.is_some() {
                0
            } else {
                align_up(end, a).ok_or_else(overflow)?
            };
            let bytes = stride
                .checked_mul(elements.unwrap_or(1))
                .ok_or_else(overflow)?;
            end = end.max(offset.checked_add(bytes).ok_or_else(overflow)?);
            Ok(Field {
                name: member,
                ty,
                offset,
                bytes,
                elements,
                tag,
            })
        })?;
        if fields.is_empty() {
            return Err(format!("line {line}: empty layout {name}"));
        }
        if let Some(key) = &discriminator {
            for f in &mut fields {
                f.offset = align;
            }
            end = end.checked_add(align).ok_or_else(|| {
                format!("line {line}: tagged layout {name} exceeds the address space")
            })?;
            fields.insert(
                0,
                Field {
                    name: key.clone(),
                    ty: "u8".into(),
                    offset: 0,
                    bytes: 1,
                    elements: None,
                    tag: None,
                },
            );
        }
        if let Some(n) = requested {
            if n < align {
                return Err(format!(
                    "line {line}: layout {name} needs at least {align}-byte alignment"
                ));
            }
            align = n;
        }
        let size = align_up(end, align).ok_or_else(|| {
            format!("line {line}: the size of {name} including padding exceeds the address space")
        })?;
        let layout = Layout {
            name: name.clone(),
            packed,
            align,
            size,
            fields,
            discriminator,
        };
        if self
            .layouts
            .get(&name)
            .is_some_and(|prior| prior != &layout)
        {
            return Err(format!(
                "line {line}: incompatible declarations of layout {name}"
            ));
        }
        if !self.declared_layouts.insert(name.clone()) {
            return Err(format!("line {line}: duplicate layout {name}"));
        }
        self.layouts.insert(name, layout);
        Ok(())
    }

    pub(super) fn layout_member(&mut self, line: u32, name: String) -> Res<ExprKind> {
        let op = self.name()?;
        self.need("(")?;
        if !self.layouts.contains_key(&name) {
            let value = integer_member(&name, &op)
                .ok_or_else(|| format!("line {line}: scalar {name} has no layout member {op}"))?;
            self.need(")")?;
            return Ok(ExprKind::Num(value));
        }
        if op == "size" || op == "align" {
            self.need(")")?;
            let layout = &self.layouts[&name];
            return Ok(ExprKind::Num(if op == "size" {
                layout.size
            } else {
                layout.align
            } as i128));
        }
        if matches!(op.as_str(), "view" | "bytes") {
            self.record_views = true;
            let part = self.expr()?;
            self.need(")")?;
            if !matches!(part.kind, ExprKind::Part(..)) {
                return Err(format!("line {line}: {name}::{op} needs a borrowed range"));
            }
            return Ok(ExprKind::Call(format!("#{op}:{name}"), vec![part]));
        }
        let indexed = matches!(op.as_str(), "get" | "set" | "select");
        let action = match op.as_str() {
            "read" | "get" => Some(Action::Read),
            "write" | "set" => Some(Action::Write),
            "init" | "select" => Some(Action::Init),
            "initialized" => Some(Action::Initialized),
            "updated" => Some(Action::Updated),
            "offset" | "width" | "count" | "stride" | "tag" => None,
            _ => return Err(format!("line {line}: unknown operation {name}::{op}")),
        };
        let mut args = vec![];
        if action.is_some() {
            args.push(self.expr()?);
            self.need(",")?;
            args.push(self.expr()?);
            self.need(",")?;
        }
        let mut path = self.name()?;
        while self.eat(".") {
            path.push('.');
            path.push_str(&self.name()?);
        }
        let Selection {
            field,
            axes,
            tags,
            discriminator,
        } = resolve(&self.layouts, &name, &path, action.is_some())
            .map_err(|e| format!("line {line}: {e}"))?;
        let Some(action) = action else {
            self.need(")")?;
            let value = match op.as_str() {
                "tag" => u64::from(
                    field
                        .tag
                        .ok_or_else(|| format!("line {line}: {name}.{path} is not a variant"))?,
                ),
                "offset" => field.offset,
                "width" => field.bytes,
                "count" => field.elements.unwrap_or(1),
                _ => field.stride(),
            };
            return Ok(ExprKind::Num(value as i128));
        };
        if action != Action::Read && discriminator {
            return Err(format!(
                "line {line}: use init to change the tag of {name}.{path}"
            ));
        }
        if matches!(action, Action::Init | Action::Initialized)
            && (field.tag.is_none() || field.elements.is_some())
        {
            return Err(format!(
                "line {line}: {name}::{op} requires a scalar variant"
            ));
        }
        for _ in &axes {
            if !self.eat(",") {
                return Err(format!(
                    "line {line}: array field {name}.{} needs an index",
                    field.name
                ));
            }
            args.push(self.expr()?);
        }
        if action != Action::Read {
            self.need(",")?;
            args.push(self.expr()?);
        }
        self.need(")")?;
        let temporary = self.allocation_local("field", true);
        let operation = if indexed { "#record" } else { "#layout" };
        let tag = format!("{operation}{}", self.accesses.len());
        let layout = &self.layouts[&name];
        self.accesses.insert(
            tag.clone(),
            Access {
                action,
                layout: name,
                field,
                axes,
                tags,
                size: layout.size,
                align: layout.align,
                temporary,
            },
        );
        Ok(ExprKind::Call(tag, args))
    }
}

pub fn describe(source: &str) -> Res<String> {
    let mut p = Parser::new(source)?;
    p.layouts.clear();
    while *p.peek() != super::Tok::End {
        if p.at("const") {
            p.constant()?;
        } else {
            p.layout()?;
        }
    }
    if p.layouts.is_empty() {
        return Err("no layouts in this file".into());
    }
    Ok(catalog(&p.layouts))
}

pub(super) fn catalog(layouts: &Layouts) -> String {
    let mut tagged = false;
    let mut rows = vec![];
    for r in layouts.values() {
        let mut fields = vec![];
        for f in &r.fields {
            let count = f
                .elements
                .map_or_else(|| "null".to_owned(), |n| n.to_string());
            let order = if layouts.contains_key(&f.ty) {
                "layout"
            } else if f.stride() == 1 {
                "byte"
            } else if f.big_endian() {
                "big"
            } else {
                "little"
            };
            let tag = f.tag.map(|v| format!(r#","tag":{v}"#)).unwrap_or_default();
            fields.push(format!(
                r#"{{"name":{:?},"type":{:?},"offset":{},"bytes":{},"stride":{},"count":{},"order":{:?}{tag}}}"#,
                f.name, f.ty, f.offset, f.bytes, f.stride(), count, order
            ));
        }
        tagged |= r.discriminator.is_some();
        let key = r
            .discriminator
            .as_ref()
            .map(|k| format!(r#","discriminator":{k:?}"#))
            .unwrap_or_default();
        rows.push(format!(
            r#"{{"name":{:?},"size":{},"align":{},"packed":{},"fields":[{}]{key}}}"#,
            r.name,
            r.size,
            r.align,
            r.packed,
            fields.join(",")
        ));
    }
    let version = if tagged { 2 } else { 1 };
    format!(
        r#"{{"schema":"pel-layout-{version}","layouts":[{}]}}"#,
        rows.join(",")
    )
}

fn num(line: u32, n: u64) -> Expr {
    Expr {
        line,
        kind: ExprKind::Num(n.into()),
    }
}

fn bin(op: &'static str, a: Expr, b: Expr) -> Expr {
    Expr {
        line: a.line,
        kind: ExprKind::Bin(op, Box::new(a), Box::new(b)),
    }
}

fn cast(e: Expr, ty: &str) -> Expr {
    Expr {
        line: e.line,
        kind: ExprKind::Cast(Box::new(e), ty.into()),
    }
}

fn plus(a: Expr, b: u64) -> Expr {
    let line = a.line;
    if b == 0 {
        a
    } else if let ExprKind::Num(n) = a.kind {
        match n.checked_add(b.into()) {
            Some(n) => Expr {
                line,
                kind: ExprKind::Num(n),
            },
            None => bin("+", a, num(line, b)),
        }
    } else {
        bin("+", a, num(line, b))
    }
}

fn stable(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Var(_) | ExprKind::Num(_) => true,
        ExprKind::Len(x) => matches!(x.kind, ExprKind::Var(_)),
        ExprKind::Cast(x, _) => stable(x),
        ExprKind::Bin(_, a, b) => stable(a) && stable(b),
        _ => false,
    }
}

#[derive(Default)]
struct Obligations {
    facts: Vec<(Expr, String)>,
    mutable_tag: bool,
    call: bool,
}

impl Access {
    fn guards(&self, args: &[Expr], mutable: bool, checks: &mut Obligations) -> Res<()> {
        let at = &args[1];
        let line = at.line;
        let issue = |what: &str| format!("{what} of {}.{}", self.layout, self.field.name);
        if !stable(at) {
            return Err(format!("line {line}: the offset of a layout access must be a scalar expression without calls or loads"));
        }
        if self.align > 1 {
            let aligned = bin(
                "==",
                bin("%", at.clone(), num(line, self.align)),
                num(line, 0),
            );
            checks.facts.push((aligned, issue("alignment")));
        }
        let length = Expr {
            line,
            kind: ExprKind::Len(Box::new(args[0].clone())),
        };
        checks.facts.push((
            bin("<=", plus(at.clone(), self.size), length),
            issue("record bounds"),
        ));
        for (&(count, _), i) in self.axes.iter().zip(&args[2..]) {
            if !stable(i) {
                return Err(format!(
                    "line {line}: a field index must be a scalar expression without calls or loads"
                ));
            }
            checks
                .facts
                .push((bin("<", i.clone(), num(line, count)), issue("array bounds")));
        }
        let n = self.tags.len() - usize::from(self.action == Action::Init);
        checks.mutable_tag |= mutable && n > 0;
        for tag in &self.tags[..n] {
            let pos = self.position(args, tag.depth, tag.offset);
            let load = Expr {
                line,
                kind: ExprKind::Index(Box::new(args[0].clone()), Box::new(pos)),
            };
            checks.facts.push((
                bin("==", cast(load, "usize"), num(line, tag.value.into())),
                issue("active tag"),
            ));
        }
        Ok(())
    }

    fn address(&self, args: &[Expr]) -> Expr {
        self.position(args, self.axes.len(), self.field.offset)
    }

    fn position(&self, args: &[Expr], depth: usize, offset: u64) -> Expr {
        let mut pos = args[1].clone();
        let line = pos.line;
        for (&(_, stride), arg) in self.axes[..depth].iter().zip(&args[2..]) {
            let mut index = arg.clone();
            if stride != 1 {
                index = bin("*", index, num(line, stride));
            }
            pos = if matches!(pos.kind, ExprKind::Num(0)) {
                index
            } else {
                bin("+", pos, index)
            };
        }
        plus(pos, offset)
    }

    fn read(&self, args: &[Expr]) -> Expr {
        let pos = self.address(args);
        let line = pos.line;
        let stride = self.field.stride();
        let byte = |digit: u64| {
            let i = if self.field.big_endian() {
                digit
            } else {
                stride - 1 - digit
            };
            let idx = plus(pos.clone(), i);
            let load = Expr {
                line,
                kind: ExprKind::Index(Box::new(args[0].clone()), Box::new(idx)),
            };
            cast(load, "usize")
        };
        let value = (1..stride).fold(byte(0), |n, i| {
            bin("+", bin("*", n, num(line, 256)), byte(i))
        });
        match self.field.signed() {
            Some((signed, _)) => cast(value, signed),
            None => value,
        }
    }

    fn bytes(&self, args: &[Expr], value: Expr) -> Vec<(Expr, Expr)> {
        let pos = self.address(args);
        let line = pos.line;
        let stride = self.field.stride();
        let value = match self.field.signed() {
            Some((_, unsigned)) => cast(cast(value, unsigned), "usize"),
            None => value,
        };
        let mut bytes: Vec<_> = (0..stride)
            .map(|i| {
                let digit = if self.field.big_endian() {
                    stride - 1 - i
                } else {
                    i
                };
                let shift = 8 * digit;
                let part = match shift {
                    0 => value.clone(),
                    n => bin("/", value.clone(), num(line, 1u64 << n)),
                };
                (plus(pos.clone(), i), cast(part, "u8"))
            })
            .collect();
        if matches!(self.action, Action::Init | Action::Initialized) {
            let tag = self.tags.last().unwrap();
            bytes.push((
                self.position(args, tag.depth, tag.offset),
                cast(num(line, tag.value.into()), "u8"),
            ));
        }
        bytes
    }

    fn updated(&self, args: &[Expr]) -> Expr {
        let value = args.last().unwrap().clone();
        let line = value.line;
        self.bytes(args, value)
            .into_iter()
            .fold(args[0].clone(), |s, (i, x)| Expr {
                line,
                kind: ExprKind::Call("#put".into(), vec![s, i, x]),
            })
    }
}

#[derive(Clone)]
struct Env<'a> {
    refs: &'a BTreeMap<String, Access>,
    signed: &'a std::cell::Cell<bool>,
    bytes: BTreeMap<String, bool>,
    records: records::Scope<'a>,
}

impl<'a> Env<'a> {
    fn new(refs: &'a BTreeMap<String, Access>, params: &[(String, Type)], signed: &'a std::cell::Cell<bool>, layouts: Option<&'a Layouts>) -> Self {
        let mut bytes = BTreeMap::new();
        for (name, ty) in params {
            if let Type::Slice(write, elem, _) = ty {
                if elem == "u8" {
                    bytes.insert(name.clone(), *write);
                }
            }
        }
        Self { refs, bytes, signed, records: records::Scope::new(layouts) }
    }

    fn receiver(&self, e: &Expr, code: bool, write: bool) -> Res<String> {
        let name = match &e.kind {
            ExprKind::Var(x) => Some(x),
            ExprKind::Old(x) if !code => Some(x),
            ExprKind::Call(k, args) if !code && k == "#put" && args.len() == 3 => {
                return self.receiver(&args[0], false, false)
            }
            _ => None,
        };
        let Some(name) = name.filter(|n| self.bytes.contains_key(*n)) else {
            return Err(format!(
                "line {}: a layout needs a byte slice or byte array",
                e.line
            ));
        };
        if write && !self.bytes[name] {
            return Err(format!(
                "line {}: cannot write a layout through read-only {name}",
                e.line
            ));
        }
        Ok(name.clone())
    }

    fn spec(&self, e: &mut Expr) -> Res<()> {
        self.expr(e, false, &mut Obligations::default())
    }

    fn expr(&self, e: &mut Expr, code: bool, guards: &mut Obligations) -> Res<()> {
        use ExprKind::*;
        let mut visit = |arg: &mut Expr| self.expr(arg, code, guards);
        match &mut e.kind {
            Var(n) | Old(n) => self.records.raw(e.line, n)?,
            Num(_) | Bool(_) => (),
            Len(x) => {
                if let Some(width) = self.records.width(x) {
                    *e = bin("/", e.clone(), num(e.line, width));
                } else {
                    visit(x)?;
                }
            }
            Not(x) | Neg(x) | Cast(x, _) => visit(x)?,
            Part(n, x, y, _) => {
                self.records.raw(e.line, n)?;
                visit(x)?;
                visit(y)?;
            }
            Index(x, y) | Bin(_, x, y) => {
                visit(x)?;
                visit(y)?;
            }
            If(a, b, c) | Quant(_, _, a, b, c) => {
                visit(a)?;
                visit(b)?;
                visit(c)?;
            }
            Match(x, arms) => {
                visit(x)?;
                for (_, arg) in arms {
                    visit(arg)?;
                }
            }
            Make(_, _, args) => {
                for arg in args {
                    visit(arg)?;
                }
            }
            Call(tag, args) => {
                self.arguments(tag, args, code, guards)?;
                let Some(access) = self.refs.get(tag) else {
                    guards.call |= code;
                    return Ok(());
                };
                if access.field.signed().is_some() {
                    self.signed.set(true);
                }
                let name = self.receiver(&args[0], code, false)?;
                if code {
                    access.guards(args, self.bytes[&name], guards)?;
                }
                *e = match access.action {
                    Action::Read => access.read(args),
                    Action::Updated | Action::Initialized if !code => access.updated(args),
                    Action::Updated | Action::Initialized => {
                        return Err(format!(
                            "line {}: updated is a specification expression",
                            e.line
                        ))
                    }
                    Action::Write | Action::Init => {
                        return Err(format!("line {}: write must be a statement", e.line))
                    }
                };
            }
        }
        Ok(())
    }

    fn bind(&mut self, name: &str, element: Option<bool>) {
        self.records.forget(name);
        if let Some(write) = element {
            self.bytes.insert(name.into(), write);
        } else {
            self.bytes.remove(name);
        }
    }

    fn block(&self, body: &mut Vec<Stmt>, checks: &mut Vec<(u32, Check)>) -> Res<()> {
        use StmtKind::*;
        let mut env = self.clone();
        for mut stmt in std::mem::take(body) {
            let line = stmt.line;
            let mut guards = Obligations::default();
            let mut stores = None;
            match &mut stmt.kind {
                Let(_, name, ty, expr) => env.binding(name, ty, expr, &mut guards)?,
                Array(name, _, wide) => env.bind(name, (!*wide).then_some(true)),
                Assign(_, e) | Return(e) => env.expr(e, true, &mut guards)?,
                Assert(e) => env.spec(e)?,
                ReturnUnit | Break => (),
                Store(name, i, e) => {
                    env.records.raw(line, name)?;
                    env.expr(i, true, &mut guards)?;
                    env.expr(e, true, &mut guards)?;
                }
                If(c, left, right) => {
                    env.expr(c, true, &mut guards)?;
                    env.block(left, checks)?;
                    env.block(right, checks)?;
                }
                While(c, invs, m, b) => {
                    env.expr(c, true, &mut guards)?;
                    for inv in invs {
                        env.spec(inv)?;
                    }
                    env.spec(m)?;
                    env.block(b, checks)?;
                }
                Match(e, arms) => {
                    env.expr(e, true, &mut guards)?;
                    for (pat, b) in arms {
                        let mut inner = env.clone();
                        for name in &pat.binds {
                            inner.bind(name, None);
                        }
                        inner.block(b, checks)?;
                    }
                }
                Call(tag, args) => {
                    env.arguments(tag, args, true, &mut guards)?;
                    if let Some(access) = self.refs.get(tag) {
                        if !matches!(access.action, Action::Write | Action::Init) {
                            return Err(format!("line {line}: layout expression has no effect"));
                        }
                        let name = env.receiver(&args[0], true, true)?;
                        access.guards(args, true, &mut guards)?;
                        let temp = access.temporary.clone();
                        let value = Expr {
                            line,
                            kind: ExprKind::Var(temp.clone()),
                        };
                        let bytes = access.bytes(args, value.clone());
                        let source = args.pop().ok_or("layout: missing value")?;
                        let ty = match access.field.signed() {
                            Some((ty, _)) => {
                                self.signed.set(true);
                                ty
                            }
                            None => "usize",
                        };
                        let init = Stmt {
                            line,
                            kind: Let(false, temp, Some(ty.into()), source),
                        };
                        let mut range = None;
                        if ty == "usize" && access.field.stride() < 8 {
                            let bound = 1u64 << (8 * access.field.stride());
                            range = Some((
                                bin("<", value, num(line, bound)),
                                format!("value range of {}.{}", access.layout, access.field.name),
                            ));
                        }
                        stores = Some((init, range, name, bytes));
                    }
                }
            }
            if guards.mutable_tag && guards.call {
                return Err(format!("line {line}: use a separate statement for calls and access to a mutable variant"));
            }
            for (fact, why) in guards.facts {
                checks.push((fact.line, Check::Layout(why)));
                if let While(_, invariants, _, _) = &mut stmt.kind {
                    invariants.push(fact);
                } else {
                    body.push(Stmt {
                        line: fact.line,
                        kind: Assert(fact),
                    });
                }
            }
            if let Some((init, range, name, bytes)) = stores {
                body.push(init);
                if let Some((fact, why)) = range {
                    checks.push((fact.line, Check::Layout(why)));
                    body.push(Stmt {
                        line,
                        kind: Assert(fact),
                    });
                }
                for (i, x) in bytes {
                    body.push(Stmt {
                        line,
                        kind: Store(name.clone(), i, x),
                    });
                }
            } else {
                body.push(stmt);
            }
        }
        Ok(())
    }
}

#[path = "record_views.rs"]
mod records;
pub(super) use records::borrow_binding;

pub(super) fn lower(items: &mut [Item], references: &BTreeMap<String, Access>, layouts: Option<&Layouts>) -> Res<BTreeSet<usize>> {
    let mut users = BTreeSet::new();
    if references.is_empty() && layouts.is_none() {
        return Ok(users);
    }
    for (i, item) in items.iter_mut().enumerate() {
        let signed = std::cell::Cell::new(false);
        match item {
            Item::Fn(f) => {
                let env = Env::new(references, &f.params, &signed, layouts);
                for e in f
                    .requires
                    .iter_mut()
                    .chain(&mut f.ensures)
                    .chain(&mut f.measure)
                    .chain(&mut f.within)
                {
                    env.spec(e)?;
                }
                for (_, e) in &mut f.free {
                    if let Some(e) = e {
                        env.spec(e)?;
                    }
                }
                if let Some((a, b)) = &mut f.reads {
                    env.spec(a)?;
                    env.spec(b)?;
                }
                if let Some(body) = &mut f.body {
                    env.block(body, &mut f.checks)?;
                }
            }
            Item::Spec(s) => {
                let env = Env::new(references, &s.params, &signed, layouts);
                env.spec(&mut s.body)?;
                if let Some(e) = &mut s.measure {
                    env.spec(e)?;
                }
            }
            _ => {}
        }
        if signed.get() {
            users.insert(i);
        }
    }
    Ok(users)
}

#[cfg(test)]
#[path = "layout_tests.rs"]
mod tests;
