use super::*;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Field {
    offset: u64,
    size: Size,
}

impl Field {
    fn text(self) -> String {
        let at = if self.offset == 0 {
            "pos".into()
        } else {
            format!("pos + {}", self.offset)
        };
        match self.size {
            Size::Byte => format!("input[{at}]"),
            size => format!("input.read_u{}_le({at})", size.bytes() * 8),
        }
    }
}

#[derive(Default, PartialEq)]
struct Span {
    constant: u64,
    fields: Vec<Field>,
}

#[derive(Clone, PartialEq)]
struct Check {
    text: String,
    covers: u64,
}

struct Plan {
    header: u64,
    span: Span,
    alternatives: Vec<Vec<Check>>,
}

fn offset(rel: &Relation, x: &Expr) -> Result<u64, String> {
    match x {
        Expr::Name(name) if *name == rel.begin => Ok(0),
        Expr::Plus(x, y) => match (&**x, &**y) {
            (x, Expr::Num(delta)) | (Expr::Num(delta), x) => offset(rel, x)?
                .checked_add(*delta)
                .ok_or_else(|| "record offset exceeds a machine word".into()),
            _ => Err("expected a fixed offset from the start of the record".into()),
        },
        _ => Err("expected a field relative to the start of the record".into()),
    }
}

fn field(rel: &Relation, x: &Expr, header: &mut u64) -> Result<Field, String> {
    let Expr::At(name, index, part) = x else {
        return Err("expected a constant or a fixed record field".into());
    };
    if name != &rel.slice {
        return Err("unknown input slice".into());
    }
    let (_, size) = Unit::BYTE.part(*part)?;
    let offset = offset(rel, index)?;
    let end = offset
        .checked_add(size.bytes())
        .ok_or("record field exceeds a machine word")?;
    *header = (*header).max(end);
    Ok(Field { offset, size })
}

impl Span {
    fn collect(
        &mut self,
        rel: &Relation,
        x: &Expr,
        header: &mut u64,
        origin: &mut bool,
    ) -> Result<(), String> {
        match x {
            Expr::Plus(a, b) => {
                self.collect(rel, a, header, origin)?;
                self.collect(rel, b, header, origin)?;
            }
            Expr::Name(name) if name == &rel.begin && !*origin => *origin = true,
            Expr::Num(n) => {
                self.constant = self
                    .constant
                    .checked_add(*n)
                    .ok_or("record size exceeds a machine word")?
            }
            _ => self.fields.push(field(rel, x, header)?),
        }
        Ok(())
    }

    fn parse(rel: &Relation, x: &Expr, header: &mut u64) -> Result<Self, String> {
        let mut span = Self::default();
        let mut origin = false;
        span.collect(rel, x, header, &mut origin)?;
        if !origin {
            return Err("record end must be the start plus a size".into());
        }
        if span.constant == 0 && span.fields.is_empty() {
            return Err("record size must permit progress".into());
        }
        span.fields.sort();
        Ok(span)
    }
}

fn predicate(rel: &Relation, x: &Expr, header: &mut u64) -> Result<String, String> {
    match x {
        Expr::Num(n) => Ok(n.to_string()),
        Expr::Length(name) if *name == rel.slice => Ok("input.len()".into()),
        Expr::Name(name) if *name == rel.begin => Ok("pos".into()),
        _ => Ok(field(rel, x, header)?.text()),
    }
}

fn comparison(op: Cmp) -> &'static str {
    match op {
        Cmp::Eq => "==",
        Cmp::Ne => "!=",
        Cmp::Le => "<=",
        Cmp::Lt => "<",
        Cmp::Ge => ">=",
        Cmp::Gt => ">",
    }
}

impl Plan {
    fn row(rel: &Relation, row: Vec<(&Condition, bool)>) -> Result<Self, String> {
        let mut header = 1;
        let mut span = None;
        let mut tests = Vec::new();
        for (Condition(a, op, b), positive) in row {
            let op = if positive { *op } else { op.invert() };
            if let Some(tag) = rel.literal(a, op, b)? {
                let at = offset(rel, tag.offset)?;
                let end = at
                    .checked_add(tag.bytes.len() as u64)
                    .ok_or("record pattern exceeds a machine word")?;
                header = header.max(end);
                let index = if at == 0 {
                    "pos".into()
                } else {
                    format!("pos + {at}")
                };
                let bytes = tag.bytes.escape_ascii();
                let op = if tag.equal { "" } else { "!" };
                tests.push(Check {
                    text: format!(r#"{op}input.matches_at({index}, b"{bytes}")"#),
                    covers: if tag.equal && at == 0 { end } else { 0 },
                });
                continue;
            }
            let end = |x: &Expr| matches!(x, Expr::Name(n) if n == &rel.end);
            if op == Cmp::Eq && (end(a) || end(b)) {
                if span.is_some() {
                    return Err("expected a single record end per alternative".into());
                }
                span = Some(Span::parse(rel, if end(a) { b } else { a }, &mut header)?);
            } else {
                let x = predicate(rel, a, &mut header)?;
                let y = predicate(rel, b, &mut header)?;
                tests.push(Check {
                    text: format!("{x} {} {y}", comparison(op)),
                    covers: 0,
                });
            }
        }
        let span = span.ok_or("expected an equation for the record end in every alternative")?;
        Ok(Self {
            header,
            span,
            alternatives: vec![tests],
        })
    }

    fn guards(&self) -> Vec<String> {
        let mut tests = Vec::new();
        let minimum = self.header.max(self.span.constant);
        let mut covered = 1;
        let mut paths = self.alternatives.clone();
        for test in &self.alternatives[0] {
            if paths.iter().all(|path| path.contains(test)) {
                if test.covers > covered {
                    covered = test.covers;
                    tests.insert(0, test.text.clone());
                } else {
                    tests.push(test.text.clone());
                }
                for path in &mut paths {
                    path.retain(|item| item != test);
                }
            }
        }
        if minimum > covered {
            tests.insert(0, format!("remaining >= {minimum}"));
        }
        if !paths.iter().any(Vec::is_empty) {
            let either = paths
                .iter()
                .map(|v| {
                    v.iter()
                        .map(|t| t.text.as_str())
                        .collect::<Vec<_>>()
                        .join(" && ")
                })
                .collect::<Vec<_>>()
                .join(" || ");
            tests.push(format!("({either})"));
        }
        tests
    }

    fn emit(&self, out: &mut String) {
        let mut tests = self.guards();
        let mut maximum = u128::from(self.span.constant);
        let mut terms = Vec::new();
        if maximum > 0 {
            terms.push(self.span.constant.to_string());
        }
        for (i, field) in self.span.fields.iter().enumerate() {
            let fits = maximum <= u128::from(u64::MAX);
            maximum += field.size.limit() - 1;
            let next = field.text();
            if maximum > u128::from(u64::MAX) {
                let prior = terms.join(" + ");
                if i > 0 && fits {
                    tests.push(format!("{prior} <= remaining"));
                }
                tests.push(format!("{next} <= remaining - ({prior})"));
            }
            terms.push(next);
        }
        let size = terms.join(" + ");
        if self.span.constant < self.header {
            tests.push(format!("{size} >= {}", self.header));
        }
        if !self.span.fields.is_empty() && maximum <= u128::from(u64::MAX) {
            tests.push(format!("{size} <= remaining"));
        }
        if tests.is_empty() {
            tests.push("remaining >= 1".into());
        }
        writeln!(out, "        if {} {{", tests.join(" && ")).unwrap();
        writeln!(
            out,
            "            pos = pos + ({size});\n            continue;\n        }}"
        )
        .unwrap();
    }
}

pub fn scanner(src: &str) -> Result<String, String> {
    Rule::parse(src)?;
    let rel = relation(src)?;
    let mut plans: Vec<Plan> = Vec::new();
    for row in alternatives(&rel.guard, true)? {
        let next = Plan::row(&rel, row)?;
        if let Some(plan) = plans
            .iter_mut()
            .find(|p| p.header == next.header && p.span == next.span)
        {
            plan.alternatives.extend(next.alternatives);
        } else {
            plans.push(next);
        }
    }
    plans.sort_by_key(|plan| (plan.span.fields.len(), plan.header));
    let mut out = String::from("fn scan(input: &[u8]) -> usize\n    ensures result <= input.len()\n{\n    let mut pos = 0;\n    while pos < input.len() {\n        let remaining = input.len() - pos;\n");
    for plan in plans {
        plan.emit(&mut out);
    }
    out.push_str("        return pos;\n    }\n    return pos;\n}\n");
    crate::parse::parse(&out)?;
    Ok(out)
}
