use super::array::path;
use super::{head, Access, Expr, Line, Parser, Shape, Signature, Stmt, Unit};

#[derive(Clone)]
pub(super) struct Member {
    pub name: String,
    pub shape: Shape,
    write: bool,
}

impl Member {
    pub fn borrows(&self) -> bool {
        matches!(self.shape, Shape::Group(_) | Shape::Slice(_))
    }
}

pub(super) struct Group {
    pub name: String,
    members: Vec<Member>,
    depth: usize,
    leaves: usize,
}

impl Parser<'_> {
    pub(super) fn group(&self, name: &str) -> Option<usize> {
        self.groups.iter().position(|g| g.name == name)
    }

    pub(super) fn members(&mut self) -> Result<Vec<Member>, String> {
        let mut members = Vec::<Member>::new();
        while !self.eat("}") {
            let name = self.ident()?;
            if members.iter().any(|m| m.name == name) {
                return Err(format!("duplicate field '{name}'"));
            }
            self.expect(":")?;
            let mut write = false;
            let shape = if self.eat("&") {
                write = self.eat("mut");
                Shape::Slice(self.element()?)
            } else if let Some(k) = self.group(self.token()) {
                self.pos += 1;
                Shape::Group(k)
            } else {
                self.shape()?
            };
            members.push(Member { name, shape, write });
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        Ok(members)
    }

    pub(super) fn group_type(&mut self, name: String, members: Vec<Member>) -> Result<(), String> {
        let mut depth = 1;
        let mut leaves = 0;
        for member in &members {
            leaves += match member.shape {
                Shape::Group(k) => {
                    depth = depth.max(self.groups[k].depth + 1);
                    self.groups[k].leaves
                }
                Shape::Record(k) => self.records[k].count_leaves(),
                _ => 1,
            };
        }
        if depth > 32 || leaves > 64 {
            return Err(format!(
                "too many fields or levels in borrowed struct '{name}'"
            ));
        }
        self.groups.push(Group {
            name,
            members,
            depth,
            leaves,
        });
        Ok(())
    }

    fn fields_of(&self, root: &str, index: usize) -> Vec<Member> {
        let mut bindings = Vec::new();
        for member in &self.groups[index].members {
            let name = path(root, &member.name);
            if let Shape::Group(k) = member.shape {
                bindings.extend(self.fields_of(&name, k));
            } else {
                bindings.push(Member {
                    name,
                    ..member.clone()
                });
            }
        }
        bindings
    }

    fn declare_group(&mut self, name: &str, index: usize) -> Result<(), String> {
        self.declare(name, Shape::Group(index))?;
        for i in 0..self.groups[index].members.len() {
            let member = &self.groups[index].members[i];
            if let Shape::Group(k) = member.shape {
                self.declare_group(&path(name, &member.name), k)?;
            }
        }
        Ok(())
    }

    pub(super) fn group_parameter(
        &mut self,
        name: &str,
        index: usize,
        signature: &mut Signature,
        params: &mut Vec<Shape>,
        access: &mut Vec<bool>,
    ) -> Result<(), String> {
        self.declare_group(name, index)?;
        let mut passed = Vec::new();
        for field in self.fields_of(name, index) {
            self.declare(&field.name, field.shape)?;
            params.push(field.shape);
            access.push(field.write);
            if let Shape::Slice(unit) = field.shape {
                let mode = if field.write {
                    Access::Write
                } else {
                    Access::Read
                };
                passed.push((field.name.clone(), "slice"));
                signature.add_buffer(field.name, mode, unit);
            } else {
                let parts = self.parts(&field.name, field.shape);
                passed.extend(head::kinds(parts.clone()));
                for (name, width) in parts {
                    signature.add_scalar(name, width);
                }
            }
        }
        self.noted(|head| head.passed.push(passed));
        Ok(())
    }

    fn qualified_name(&mut self) -> Result<String, String> {
        let mut name = self.ident()?;
        while let Some(Shape::Group(k)) = self.typed(&name) {
            if !self.eat(".") {
                break;
            }
            let chosen = self.ident()?;
            let group = &self.groups[k];
            if !group.members.iter().any(|m| m.name == chosen) {
                return Err(format!("'{}' has no field '{chosen}'", group.name));
            }
            name = path(&name, &chosen);
        }
        Ok(name)
    }

    pub(super) fn place_name(&mut self) -> Result<String, String> {
        let name = self.qualified_name()?;
        if let Some(Shape::Group(k)) = self.typed(&name) {
            return Err(format!(
                "pass '{name}' as '{}' or select a field",
                self.groups[k].name
            ));
        }
        Ok(name)
    }

    pub(super) fn bind_group(
        &mut self,
        line: usize,
        name: &str,
        index: usize,
        out: &mut Vec<Line>,
    ) -> Result<(), String> {
        let values = self.group_value(index)?;
        self.flush(out);
        self.declare_group(name, index)?;
        let fields = self.fields_of(name, index);
        if values.len() != fields.len() {
            return Err(format!("incomplete borrowed struct '{name}'"));
        }
        for (field, value) in fields.into_iter().zip(values) {
            let Shape::Slice(unit) = field.shape else {
                self.bound(line, &field.name, Some(field.shape), value, false, out)?;
                continue;
            };
            let view = match value {
                Expr::Name(n) => {
                    Expr::Slice(n.clone(), Box::new(Expr::Num(0)), Box::new(Expr::Length(n)))
                }
                other => other,
            };
            let Expr::Slice(base, ..) = &view else {
                return Err(format!("'{}' needs a slice", field.name));
            };
            let kind = self.typed(base).or_else(|| {
                self.known_table(base)
                    .map(|t| Shape::Slice(Unit::of(t.size)))
            });
            if kind != Some(Shape::Slice(unit)) {
                return Err(format!("wrong element type for '{}'", field.name));
            }
            self.declare(&field.name, field.shape)?;
            let stmt = Stmt::Let(field.name, view, field.write, None);
            self.searches.expand(line, stmt, out)?;
        }
        Ok(())
    }

    fn group_value(&mut self, k: usize) -> Result<Vec<Expr>, String> {
        let name = self.qualified_name()?;
        if self.typed(&name) == Some(Shape::Group(k)) {
            return Ok(self
                .fields_of(&name, k)
                .into_iter()
                .map(|f| self.variable(&f.name).unwrap_or(Expr::Name(f.name)))
                .collect());
        }
        let group = &self.groups[k];
        if group.name != name || !self.eat("{") {
            return Err(format!(
                "expected borrowed struct '{}', found '{name}'",
                self.groups[k].name
            ));
        }
        let mut indices = Vec::new();
        let mut values = Vec::new();
        while !self.eat("}") {
            let field = self.ident()?;
            let group = &self.groups[k];
            let Some(i) = group.members.iter().position(|m| m.name == field) else {
                return Err(format!("'{}' has no field '{field}'", group.name));
            };
            if indices.contains(&i) {
                return Err(format!("repeated field '{field}'"));
            }
            let shape = group.members[i].shape;
            if !self.eat(":") {
                self.pos -= 1;
            }
            let mark = self.mark();
            let next = self.argument(Some(shape))?;
            values = self.all_held(mark, values)?;
            indices.extend(std::iter::repeat_n(i, next.len()));
            values.extend(next);
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        let group = &self.groups[k];
        if let Some((_, field)) = group
            .members
            .iter()
            .enumerate()
            .find(|(i, _)| !indices.contains(i))
        {
            return Err(format!(
                "missing field '{}' in '{}'",
                field.name, group.name
            ));
        }
        let mut ordered: Vec<_> = indices.into_iter().zip(values).collect();
        ordered.sort_by_key(|(index, _)| *index);
        Ok(ordered.into_iter().map(|(_, value)| value).collect())
    }

    fn offered_group(&mut self) -> Result<Option<usize>, String> {
        if self.follows("{") {
            return Ok(self.group(self.token()));
        }
        if !matches!(self.typed(self.token()), Some(Shape::Group(_))) {
            return Ok(None);
        }
        let start = self.pos;
        let name = self.qualified_name()?;
        self.pos = start;
        Ok(match self.typed(&name) {
            Some(Shape::Group(k)) => Some(k),
            _ => None,
        })
    }

    pub(super) fn linked_argument(
        &mut self,
        name: &str,
        signature: &Signature,
        at: usize,
    ) -> Result<Vec<Expr>, String> {
        let Some(k) = self.offered_group()? else {
            return self.argument(None);
        };
        let buffers = signature.real().map(|b| {
            (
                b.region.0,
                b.name.as_str(),
                Shape::Slice(b.unit),
                b.access == Access::Write,
            )
        });
        let scalars = signature
            .scalars
            .iter()
            .map(|s| (s.slot, s.name.as_str(), Shape::Scalar(s.width), false));
        let mut params: Vec<_> = buffers.chain(scalars).collect();
        params.sort_by_key(|p| p.0);
        let mismatch = || {
            format!(
                "borrowed struct '{}' does not match the declared fields of '{name}'",
                self.groups[k].name
            )
        };
        let (root, _) = params
            .get(at)
            .and_then(|p| p.1.split_once('.'))
            .ok_or_else(mismatch)?;
        let fields = self.fields_of(root, k);
        let mut leaves = Vec::new();
        for field in &fields {
            if field.borrows() {
                leaves.push((field.name.clone(), field.shape, field.write));
            } else {
                for (path, width) in self.parts(&field.name, field.shape) {
                    leaves.push((path, Shape::Scalar(width), false));
                }
            }
        }
        let prefix = format!("{root}.");
        let expected = params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.1.starts_with(&prefix))
            .map(|(i, p)| (i, p.1, p.2, p.3));
        let offered = leaves
            .iter()
            .enumerate()
            .map(|(i, p)| (at + i, p.0.as_str(), p.1, p.2));
        if !expected.eq(offered) {
            return Err(mismatch());
        }
        let values = self.group_value(k)?;
        for (value, field) in values.iter().zip(&fields) {
            self.expects(value, field.shape)?;
        }
        self.argument_modes(name, &values)?;
        let shapes: Vec<_> = fields.iter().map(|f| f.shape).collect();
        self.fitted(self.spread(values), &self.widths(&shapes))
    }

    pub(super) fn argument(&mut self, shape: Option<Shape>) -> Result<Vec<Expr>, String> {
        if let Some(Shape::Group(k)) = shape {
            return self.group_value(k);
        }
        let bytes = matches!(shape, Some(Shape::Slice(Unit::BYTE)));
        let value = if bytes && self.token().starts_with("b\"") {
            self.quoted()?
        } else {
            self.value(0)?
        };
        Ok(vec![value])
    }
}
