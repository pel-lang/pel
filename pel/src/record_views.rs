use super::*;

fn cast(tag: &str) -> Option<(&str, bool)> {
    tag.strip_prefix("#view:")
        .map(|n| (n, true))
        .or_else(|| tag.strip_prefix("#bytes:").map(|n| (n, false)))
}

pub(crate) fn borrow_binding(
    mutable: bool,
    ty: Option<String>,
    value: Expr,
) -> Res<(Option<String>, Expr)> {
    match value.kind {
        ExprKind::Call(tag, mut args) if cast(&tag).is_some() => {
            if mutable || ty.is_some() {
                return Err(format!(
                    "line {}: a record view needs a plain let binding",
                    value.line
                ));
            }
            Ok((Some(tag), args.pop().unwrap()))
        }
        _ => Ok((ty, value)),
    }
}

#[derive(Clone, Default)]
pub(super) struct Scope<'a> {
    layouts: Option<&'a Layouts>,
    offsets: BTreeMap<String, Expr>,
    shapes: BTreeMap<String, &'a Layout>,
}

impl<'a> Scope<'a> {
    pub(super) fn new(layouts: Option<&'a Layouts>) -> Self {
        Self {
            layouts,
            ..Self::default()
        }
    }

    pub(super) fn forget(&mut self, name: &str) {
        self.offsets.remove(name);
        self.shapes.remove(name);
    }

    pub(super) fn raw(&self, line: u32, name: &str) -> Res<()> {
        if let Some(layout) = self.shapes.get(name) {
            return Err(format!(
                "line {line}: use {}::bytes to borrow bytes of {name}",
                layout.name
            ));
        }
        Ok(())
    }

    pub(super) fn width(&self, value: &Expr) -> Option<u64> {
        let ExprKind::Var(name) = &value.kind else {
            return None;
        };
        self.shapes.get(name).map(|r| r.size)
    }

    fn require(&self, line: u32, name: &str, layout: &str) -> Res<()> {
        if self.shapes.get(name).is_none_or(|l| l.name != layout) {
            return Err(format!("line {line}: {name} is not a view of {layout}"));
        }
        Ok(())
    }
}

fn scale(expr: &mut Expr, width: u64) {
    if width != 1 {
        *expr = bin("*", expr.clone(), num(expr.line, width));
    }
}

fn multiple(guards: &mut Obligations, value: Expr, width: u64, label: String) {
    if width > 1 {
        let line = value.line;
        guards.facts.push((
            bin("==", bin("%", value, num(line, width)), num(line, 0)),
            label,
        ));
    }
}

impl Env<'_> {
    pub(super) fn arguments(
        &self,
        tag: &str,
        args: &mut [Expr],
        code: bool,
        guards: &mut Obligations,
    ) -> Res<()> {
        if let Some((layout, _)) = cast(tag) {
            return Err(format!("bind the borrowed range of {layout} with let"));
        }
        if tag.starts_with("#record") {
            let access = &self.refs[tag];
            let line = args[0].line;
            let ExprKind::Var(name) = &args[0].kind else {
                return Err(format!("line {line}: use a named record view"));
            };
            self.records.require(line, name, &access.layout)?;
            for e in &mut args[1..] {
                self.expr(e, code, guards)?;
            }
            scale(&mut args[1], access.size);
        } else {
            for arg in args {
                self.expr(arg, code, guards)?;
            }
        }
        Ok(())
    }

    pub(super) fn binding(
        &mut self,
        name: &str,
        ty: &mut Option<String>,
        expr: &mut Expr,
        guards: &mut Obligations,
    ) -> Res<()> {
        let conversion = ty.as_deref().and_then(cast);
        let line = expr.line;
        let ExprKind::Part(parent, lo, hi, write) = &mut expr.kind else {
            if conversion.is_some() {
                return Err(format!("line {line}: a record view needs a borrowed range"));
            }
            self.expr(expr, true, guards)?;
            self.bind(name, None);
            return Ok(());
        };
        self.expr(lo, true, guards)?;
        self.expr(hi, true, guards)?;
        let storage = self.bytes.get(parent).map(|m| *m && *write);
        let mut shape = None;
        if let Some((layout, forward)) = conversion {
            let layout = &self.records.layouts.unwrap()[layout];
            if storage.is_none() {
                return Err(format!("line {line}: a record view needs byte storage"));
            }
            if forward {
                self.records.raw(line, parent)?;
                shape = Some(layout);
            } else {
                self.records.require(line, parent, &layout.name)?;
                scale(lo, layout.size);
                scale(hi, layout.size);
            }
            *ty = None;
        } else {
            self.records.raw(line, parent)?;
        }
        let offset = if self.records.layouts.is_some() && storage.is_some() {
            let start = match self.records.offsets.get(parent) {
                Some(base) => bin("+", base.clone(), (**lo).clone()),
                None => (**lo).clone(),
            };
            if let Some(layout) = shape {
                multiple(
                    guards,
                    start.clone(),
                    layout.align,
                    format!("alignment of {} view", layout.name),
                );
                let len = bin("-", (**hi).clone(), (**lo).clone());
                multiple(
                    guards,
                    len,
                    layout.size,
                    format!("whole records of {}", layout.name),
                );
            }
            Some(start)
        } else {
            None
        };
        self.bind(name, storage);
        if let Some(start) = offset {
            self.records.offsets.insert(name.to_owned(), start);
        }
        if let Some(layout) = shape {
            self.records.shapes.insert(name.to_owned(), layout);
        }
        Ok(())
    }
}
