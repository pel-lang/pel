use super::record::Shape;
use super::{Condition, Expr, Function, Line, Op, Parser, Stmt};
use crate::model::{Cmp, Part, Size, Unit};

#[derive(Clone, PartialEq)]
struct Field {
    name: String,
    offset: u64,
    size: Size,
    big: bool,
    block: bool,
}

#[derive(Clone, PartialEq)]
pub(super) struct Layout {
    name: String,
    unit: Unit,
    fields: Vec<Field>,
    size: u64,
}

#[derive(Clone, PartialEq)]
pub(super) struct View {
    layout: usize,
    slice: String,
}

fn moved(place: &Expr, offset: u64) -> Expr {
    match place {
        x if offset == 0 => x.clone(),
        Expr::Num(n) => Expr::Num(n.saturating_add(offset)),
        x => Expr::Plus(Box::new(x.clone()), Box::new(Expr::Num(offset))),
    }
}

fn turned(value: Expr, size: Size) -> Expr {
    let shift = 64 - 8 * size.bytes();
    if let Expr::Num(n) = value {
        return Expr::Num(n.swap_bytes() >> shift);
    }
    let whole = Expr::Binary(Op::Swap, Box::new(value), Box::new(Expr::Num(0)));
    match shift {
        0 => whole,
        n => Expr::Binary(Op::Shr, Box::new(whole), Box::new(Expr::Num(n))),
    }
}

pub(super) fn big(place: Expr) -> (Expr, Option<Size>) {
    let inner = match &place {
        Expr::Binary(Op::Shr, whole, _) => whole,
        whole => whole,
    };
    match inner {
        Expr::Binary(Op::Swap, read, _) => match &**read {
            Expr::At(_, _, Part::Named(_, size)) => ((**read).clone(), Some(*size)),
            _ => (place, None),
        },
        _ => (place, None),
    }
}

impl Parser<'_> {
    pub(super) fn reversed(
        &mut self,
        line: usize,
        value: Expr,
        size: Size,
        out: &mut Vec<Line>,
    ) -> Result<Expr, String> {
        if let Expr::Record(..) = value {
            return Err("expected a scalar, found a struct".into());
        }
        let value = self.settled(line, value, out)?;
        if let Ok(limit) = u64::try_from(size.limit() - 1) {
            let fits = Condition(value.clone(), Cmp::Le, Expr::Num(limit));
            self.searches.expand(line, Stmt::Assert(fits), out)?;
        }
        Ok(turned(value, size))
    }

    pub(super) fn unused(&self, name: &str) -> Result<(), String> {
        let known = self.record(name).is_some()
            || self.group(name).is_some()
            || self.enumeration(name).is_ok()
            || self.layouts.iter().any(|l| l.name == name);
        match known {
            true => Err(format!("duplicate type '{name}'")),
            false => Ok(()),
        }
    }

    pub(super) fn layout(&mut self) -> Result<(), String> {
        let name = self.ident()?;
        self.unused(&name)?;
        let unit = match self.eat(":") {
            true => self.unit()?,
            false => Unit::BYTE,
        };
        if unit.record.is_some() {
            return Err("a layout names bytes or numbers".into());
        }
        self.expect("{")?;
        let mut fields = Vec::<Field>::new();
        let mut end = 0u64;
        while !self.eat("}") {
            let field = self.ident()?;
            if matches!(field.as_str(), "at" | "SIZE") {
                return Err(format!("a field of a layout cannot be named '{field}'"));
            }
            if fields.iter().any(|f| f.name == field) {
                return Err(format!("duplicate field '{field}'"));
            }
            let (size, room, block) = match unit {
                Unit::BYTE => self.part_of_bytes()?,
                unit => self.part_of_cells(unit)?,
            };
            let big = unit == Unit::BYTE && self.tokens[self.pos - 1].1.ends_with("be");
            if self.eat("at") {
                let start = self.fixed()?;
                if let Some(last) = fields.last().filter(|_| start < end) {
                    return Err(format!(
                        "'{name}.{field}' at {start} overlaps '{name}.{}', which ends at {end}",
                        last.name
                    ));
                }
                end = start;
            }
            fields.push(Field {
                name: field,
                offset: end,
                size,
                big,
                block,
            });
            end = end
                .checked_add(room)
                .filter(|&n| n < 1 << 32)
                .ok_or_else(|| format!("'{name}' is too large"))?;
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        if fields.is_empty() {
            return Err(format!("'{name}' has no field"));
        }
        self.layouts.push(Layout {
            name,
            unit,
            fields,
            size: end,
        });
        Ok(())
    }

    fn part_of_bytes(&mut self) -> Result<(Size, u64, bool), String> {
        self.expect(":")?;
        let size = match self.token() {
            "u8" => Size::Byte,
            "u16" | "u16be" => Size::Half,
            "u32" | "u32be" => Size::Word,
            "u64" | "u64be" => Size::Double,
            "[" => return Ok((Size::Byte, self.many()?, true)),
            other => {
                return Err(format!(
                    "a field of a layout cannot have the type '{other}'"
                ))
            }
        };
        self.pos += 1;
        Ok((size, size.bytes(), false))
    }

    fn part_of_cells(&mut self, unit: Unit) -> Result<(Size, u64, bool), String> {
        let size = unit.part(Part::Element)?.1;
        match self.eat(":") {
            true => Ok((size, self.many()?, true)),
            false => Ok((size, 1, false)),
        }
    }

    fn many(&mut self) -> Result<u64, String> {
        self.expect("[")?;
        let count = self.fixed()?;
        self.expect("]")?;
        match count {
            0 => Err("a field of a layout cannot be empty".into()),
            n => Ok(n),
        }
    }

    fn laid(&self, name: &str) -> Option<usize> {
        self.layouts.iter().position(|l| l.name == name)
    }

    pub(super) fn views(&mut self) -> bool {
        if self.laid(self.token()).is_none() || !self.follows("::") {
            return false;
        }
        self.pos += 2;
        let whole = self.token() == "at" && self.whole();
        self.pos -= 2;
        whole
    }

    fn view(&mut self, layout: usize, depth: usize) -> Result<(View, Expr), String> {
        self.expect("(")?;
        let slice = self.place_name()?;
        let own = &self.layouts[layout];
        if self.typed(&slice) != Some(Shape::Slice(own.unit)) {
            let kind = match own.unit.stride {
                1 => "bytes".into(),
                n => format!("u{}", 8 * n),
            };
            return Err(format!(
                "'{}::at' needs a slice of {kind}, found '{slice}'",
                own.name
            ));
        }
        let place = match self.eat(",") {
            true => self.expr(depth + 1)?,
            false => Expr::Num(0),
        };
        if let Expr::Record(..) = place {
            return Err("the place of a view is a number".into());
        }
        self.expect(")")?;
        Ok((View { layout, slice }, place))
    }

    pub(super) fn placed(&mut self, own: &str) -> Result<Expr, String> {
        let name = self.ident()?;
        let layout = self.laid(&name).ok_or("expected a layout")?;
        self.pos += 2;
        let (view, place) = self.view(layout, 0)?;
        self.declare(own, Shape::View(self.views.len()))?;
        self.views.push(view);
        Ok(place)
    }

    fn part(&mut self, view: &View, place: &Expr) -> Result<Expr, String> {
        if !self.eat(".") {
            let own = &self.layouts[view.layout].name;
            return Err(format!("name a field of '{own}'"));
        }
        let name = self.ident()?;
        let layout = &self.layouts[view.layout];
        let field = layout.fields.iter().find(|f| f.name == name);
        let field = field.ok_or_else(|| format!("'{}' has no field '{name}'", layout.name))?;
        if field.block {
            let own = &layout.name;
            return Err(format!(
                "'{own}.{name}' has several parts, its place is '{own}::{name}'"
            ));
        }
        let index = Box::new(moved(place, field.offset));
        let label = format!("{}.{name}", layout.name);
        let (size, big) = (field.size, field.big);
        let known = self.fields.iter().position(|f| *f == label);
        let known = known.unwrap_or_else(|| {
            self.fields.push(label);
            self.fields.len() - 1
        });
        let read = Expr::At(view.slice.clone(), index, Part::Named(known, size));
        Ok(match big {
            true => turned(read, size),
            false => read,
        })
    }

    pub(super) fn seen(&mut self, name: &str, depth: usize) -> Result<Option<Expr>, String> {
        if let Some(Shape::View(k)) = self.typed(name) {
            let view = self.views[k].clone();
            return self.part(&view, &Expr::Name(name.into())).map(Some);
        }
        let Some(k) = self.laid(name).filter(|_| self.token() == "::") else {
            return Ok(None);
        };
        self.pos += 1;
        let name = self.ident()?;
        if name == "at" {
            let (view, place) = self.view(k, depth)?;
            return self.part(&view, &place).map(Some);
        }
        let own = &self.layouts[k];
        let field = own.fields.iter().find(|f| f.name == name);
        let offset = match name.as_str() {
            "SIZE" => Some(own.size),
            _ => field.map(|f| f.offset),
        };
        let offset = offset.ok_or_else(|| format!("'{}' has no field '{name}'", own.name))?;
        Ok(Some(Expr::Num(offset)))
    }

    pub(super) fn label(&self, last: &mut Function, helpers: &mut [Function]) {
        let all = std::sync::Arc::<[String]>::from(&self.fields[..]);
        let cells = self.cells();
        for f in helpers.iter_mut().chain([last]) {
            f.fields = all.clone();
            f.cells = cells.clone();
        }
    }
}
