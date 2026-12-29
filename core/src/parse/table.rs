use super::record::{form, Form, Shape};
use super::{
    constant, literal, Body, Claim, Condition, Expr, Function, Guard, Kind, Line, Parser, Spec,
    Stmt,
};
use crate::model::{Cmp, Part, Region, Size, Unit, Width};
use std::collections::BTreeSet;
use std::sync::Arc;

pub(super) const TEXT_LIMIT: usize = 65536;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub name: String,
    pub spec: usize,
    pub size: Size,
    pub count: u64,
}

impl Table {
    fn given(&self) -> (usize, Claim) {
        let i = || Expr::Name("#i".into());
        let count = Expr::Num(self.count);
        let read = Expr::At(self.name.clone(), Box::new(i()), Part::Element);
        let goal = Condition(read, Cmp::Eq, Expr::Spec(self.spec, vec![i()]));
        let claim = Claim {
            range: Some(("#i".to_string(), Expr::Num(0), count)),
            guards: Vec::new(),
            goal,
        };
        (1, claim)
    }
}

fn tree(values: &[u64], from: u64, line: usize) -> Body {
    let Some(&first) = values.first() else {
        return Body::Leaf(Expr::Name("i".into()));
    };
    if values.iter().all(|v| *v == first) {
        return Body::Leaf(Expr::Num(first));
    }
    let half = values.len() / 2;
    let split = from + half as u64;
    let test = Condition(Expr::Name("i".into()), Cmp::Lt, Expr::Num(split));
    Body::If(
        Guard::Test(line, test),
        Box::new(tree(&values[..half], from, line)),
        Box::new(tree(&values[half..], split, line)),
    )
}

pub(super) fn text_offset(texts: &[u8], bytes: &[u8]) -> Option<usize> {
    match bytes.len() {
        0 => Some(0),
        n => texts.windows(n).position(|w| w == bytes),
    }
}

pub(super) fn include(texts: &mut Vec<u8>, bytes: &[u8]) {
    if text_offset(texts, bytes).is_none() {
        texts.extend_from_slice(bytes);
    }
}

fn text_body(bytes: &[u8], line: usize) -> Body {
    let values = bytes.iter().map(|b| u64::from(*b)).collect::<Vec<_>>();
    tree(&values, 0, line)
}

type Use<'a> = dyn FnMut(&str, Option<(&Expr, &Expr)>) + 'a;

fn visit(e: &Expr, out: &mut Use<'_>) {
    match e {
        Expr::Name(name) => {
            out(name, None);
        }
        Expr::Num(_) | Expr::Variant(..) | Expr::Length(_) => {}
        Expr::Predicate(c) => [&c.0, &c.2].into_iter().for_each(|x| visit(x, out)),
        Expr::At(name, x, _) | Expr::Matches(name, x, _) => {
            out(name, None);
            visit(x, out);
        }
        Expr::Old(x) => visit(x, out),
        Expr::Spec(_, all) | Expr::Record(_, all) | Expr::Lane(_, all) => {
            all.iter().for_each(|x| visit(x, out))
        }
        Expr::Slice(name, a, b) => {
            out(name, Some((a, b)));
            visit(a, out);
            visit(b, out);
        }
        Expr::Find(a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => {
            visit(a, out);
            visit(b, out);
        }
    }
}

fn tests(guard: &Guard, forms: &super::Definitions<Form>, out: &mut Use<'_>) {
    match guard {
        Guard::Test(_, c) => {
            visit(&c.0, out);
            visit(&c.2, out);
        }
        Guard::And(a, b) | Guard::Or(a, b) => {
            tests(a, forms, out);
            tests(b, forms, out);
        }
        Guard::Not(a) => tests(a, forms, out),
        Guard::Do(lines, a) => {
            references(lines, forms, out);
            tests(a, forms, out);
        }
    }
}

fn references(lines: &[Line], forms: &super::Definitions<Form>, out: &mut Use<'_>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Let(_, x, ..) | Stmt::Set(_, x) | Stmt::Return(x) => visit(x, out),
            Stmt::Write(name, i, x, _) => {
                out(name, None);
                visit(i, out);
                visit(x, out);
            }
            Stmt::Give(all) => all.iter().for_each(|x| visit(x, out)),
            Stmt::Call(name, all)
            | Stmt::BindCall(_, name, all, _)
            | Stmt::Unpack(_, name, all) => {
                let hidden = form(forms, name).into_iter().flat_map(|f| &f.tables);
                hidden.for_each(|name| out(name, None));
                all.iter().for_each(|x| visit(x, out));
            }
            Stmt::For(_, a, b, body) => {
                visit(a, out);
                visit(b, out);
                references(body, forms, out);
            }
            Stmt::Loop(body) => references(body, forms, out),
            Stmt::While(super::Pace::Test(c) | super::Pace::Rank(c), body) => {
                visit(&c.0, out);
                visit(&c.2, out);
                references(body, forms, out);
            }
            Stmt::If(guard, yes, no) => {
                tests(guard, forms, out);
                references(yes, forms, out);
                references(no, forms, out);
            }
            Stmt::Inline(inline) => {
                references(&inline.head, forms, out);
                for window in &inline.windows {
                    visit(&window.part, out);
                }
                references(&inline.body, forms, out);
            }
            Stmt::Snapshot(..)
            | Stmt::Assert(_)
            | Stmt::State(_)
            | Stmt::Invariant(_)
            | Stmt::Per(_)
            | Stmt::Level(_)
            | Stmt::Apply(..)
            | Stmt::Continue
            | Stmt::Break => {}
        }
    }
}

fn names(lines: &[Line], forms: &super::Definitions<Form>, out: &mut BTreeSet<String>) {
    references(lines, forms, &mut |name, _| {
        out.insert(name.to_string());
    });
}

pub(crate) fn used_slices(line: &Line, out: &mut BTreeSet<String>) {
    let empty = super::Definitions::new(|f: &Form| &f.name);
    names(std::slice::from_ref(line), &empty, out);
}

impl Function {
    pub(crate) fn reads_changed_text(&self, name: &str, old: &[u8], fresh: &[u8]) -> bool {
        let same = |span: Option<(&Expr, &Expr)>| {
            let Some((Expr::Num(from), Expr::Num(end))) = span else {
                return false;
            };
            let (Ok(from), Ok(end)) = (usize::try_from(*from), usize::try_from(*end)) else {
                return false;
            };
            old.get(from..end)
                .is_some_and(|bytes| fresh.get(from..end) == Some(bytes))
        };
        let empty = super::Definitions::new(|f: &Form| &f.name);
        let mut changed = false;
        references(&self.body, &empty, &mut |table, span| {
            changed |= table == name && !same(span);
        });
        changed
    }

    fn outside(&self) -> Vec<Self> {
        let calls = self.helpers.iter().filter(|f| f.system.is_some());
        calls.cloned().collect()
    }

    pub fn bare(&self) -> Self {
        let hidden = |name: &str| self.tables.iter().any(|t| t.name == name);
        let mut signature = self.signature.clone();
        signature.buffers.retain(|b| !hidden(&b.name));
        Self {
            line: self.line,
            enums: self.enums.clone(),
            specs: self.specs.clone(),
            lemmas: self.lemmas.clone(),
            result: self.result,
            others: self.others.clone(),
            effects: self.effects,
            inline: self.inline,
            system: None,
            team: None,
            pages: Vec::new(),
            decreases: None,
            locals: Vec::new(),
            name: self.name.clone(),
            signature,
            requires: self.requires[self.tables.len()..].to_vec(),
            example: self.example.clone(),
            ensures: self.ensures.clone(),
            releases: self.releases.clone(),
            body: Vec::new(),
            helpers: self.outside(),
            tables: Vec::new(),
            fields: self.fields.clone(),
            cells: self.cells.clone(),
            interface: self.interface.clone(),
            reduction: self.reduction.clone(),
        }
    }

    pub fn table(&self, region: Region) -> Option<&Table> {
        let buffer = self.signature.buffers.iter().find(|b| b.region == region)?;
        self.tables.iter().find(|t| t.name == buffer.name)
    }

    pub(super) fn furnish(&mut self, all: &[Table], forms: &super::Definitions<Form>) {
        let mut found = BTreeSet::new();
        names(&self.body, forms, &mut found);
        found.extend(self.signature.beside.all.iter().map(|x| x.1.clone()));
        self.tables = all
            .iter()
            .filter(|t| found.contains(&t.name))
            .cloned()
            .collect();
        if self.tables.is_empty() {
            return;
        }
        for (k, table) in all.iter().enumerate() {
            if found.contains(&table.name) {
                let unit = Unit::of(table.size);
                self.signature
                    .add_table(k, table.name.clone(), unit, table.count);
            }
        }
        self.requires
            .splice(0..0, self.tables.iter().map(Table::given));
    }

    pub(super) fn replace_texts(&mut self, bytes: Arc<[u8]>) -> Option<()> {
        let (slot, old) = self
            .specs
            .iter()
            .enumerate()
            .find(|(_, s)| s.texts.is_some())?;
        let count = bytes.len() as u64;
        let spec = Arc::new(Spec {
            body: text_body(&bytes, old.line),
            texts: Some(bytes),
            name: old.name.clone(),
            line: old.line,
            params: old.params.clone(),
            result: old.result,
            fields: old.fields.clone(),
            rules: old.rules.clone(),
            fine: old.fine,
        });
        let update = |f: &mut Self| {
            if let Some(own) = f.specs.get_mut(slot) {
                if own.name != spec.name || own.texts.is_none() {
                    return None;
                }
                *own = spec.clone();
            }
            if let Some(k) = f.tables.iter().position(|t| t.name == spec.name) {
                let buffer = f
                    .signature
                    .buffers
                    .iter_mut()
                    .find(|b| b.table() && b.name == spec.name)?;
                if f.tables[k].spec != slot
                    || buffer.fixed != Some(f.tables[k].count)
                    || f.requires.get(k)? != &f.tables[k].given()
                {
                    return None;
                }
                f.tables[k].count = count;
                buffer.fixed = Some(count);
                *f.requires.get_mut(k)? = f.tables[k].given();
            }
            Some(())
        };
        self.helpers.iter_mut().try_for_each(update)?;
        update(self)
    }
}

impl Parser<'_> {
    pub(super) fn known_table(&self, name: &str) -> Option<&Table> {
        self.tables.iter().find(|t| t.name == name)
    }

    pub(super) fn lookup(&mut self, name: String, depth: usize) -> Result<Expr, String> {
        let table = self.known_table(&name).ok_or("missing table")?.clone();
        if self.texts.as_ref().is_some_and(|t| t.0 == name) {
            self.tokens.untracked_table();
        }
        if self.eat(".") {
            for token in ["len", "(", ")"] {
                self.expect(token)?;
            }
            return Ok(Expr::Num(table.count));
        }
        if self.token() != "[" {
            if self.ghost {
                return Err(format!("read '{name}' by index in a specification"));
            }
            return Ok(Expr::Name(name));
        }
        self.expect("[")?;
        let mut index = self.expr(depth + 1)?;
        if table.count == 0 && self.token() != ".." {
            return Err(format!("empty table '{name}' has no elements"));
        }
        if self.ghost {
            self.expect("]")?;
            return Ok(Expr::Spec(table.spec, vec![index]));
        }
        if self.eat("..") {
            let mark = self.mark();
            let end = match self.token() {
                "]" => Expr::Num(table.count),
                _ => self.expr(depth + 1)?,
            };
            index = self.held(mark, index)?;
            self.expect("]")?;
            return Ok(Expr::Slice(name, Box::new(index), Box::new(end)));
        }
        self.expect("]")?;
        Ok(Expr::At(name, Box::new(index), Part::Element))
    }

    pub(super) fn ghostly<T>(
        &mut self,
        inner: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String> {
        let before = std::mem::replace(&mut self.ghost, true);
        let found = inner(self);
        self.ghost = before;
        found
    }

    pub(super) fn constant_table(&mut self, name: String) -> Result<(), String> {
        self.user_definition(&name)?;
        let line = self.line();
        self.expect("[")?;
        let size = self.scalar()?.size().ok_or("a table holds numbers")?;
        self.expect(";")?;
        let count = self.fixed()?;
        self.expect("]")?;
        self.expect("=")?;
        if count > 65536 {
            return Err("a table holds at most 65536 values".into());
        }
        let (index, body) = if self.token() == "[" && self.follows("for") {
            self.pos += 1;
            self.expect("for")?;
            self.types.clear();
            self.answers.clear();
            let (index, lo, hi) = self.ghostly(Self::range)?;
            if constant::value(&lo)? != 0 || constant::value(&hi)? != count {
                return Err(format!("the values of '{name}' need the range 0..{count}"));
            }
            self.expect(":")?;
            let value = self.ghostly(|p| p.contents(Shape::Scalar(Width::Word), 0))?;
            self.expect("]")?;
            (index, value)
        } else {
            let values = self.listed(count)?;
            if values.len() as u64 != count {
                return Err(format!(
                    "'{name}' needs {count} values, found {}",
                    values.len()
                ));
            }
            ("i".to_string(), tree(&values, 0, line))
        };
        self.expect(";")?;
        if self.constants.named(&name).is_some()
            || self.known(&name).is_some()
            || self.known_table(&name).is_some()
        {
            return Err(format!("duplicate constant '{name}'"));
        }
        self.enlist(name, size, count, (index, body), line, None);
        Ok(())
    }

    fn enlist(
        &mut self,
        name: String,
        size: Size,
        count: u64,
        (index, body): (String, Body),
        line: usize,
        texts: Option<Arc<[u8]>>,
    ) {
        self.tables.push(Table {
            name: name.clone(),
            spec: self.specs.len(),
            size,
            count,
        });
        self.specs.push(Arc::new(Spec {
            name,
            params: vec![(index, Kind::Scalar(Width::Word))],
            result: Width::Word,
            fields: Vec::new(),
            body,
            rules: Vec::new(),
            fine: false,
            texts,
            line,
        }));
    }

    pub(super) fn quoted(&mut self) -> Result<Expr, String> {
        self.pooled().inspect_err(|_| self.tokens.untracked_table())
    }

    fn pooled(&mut self) -> Result<Expr, String> {
        if self.texts.is_none() {
            self.texts = Some(self.gather()?);
        }
        let (name, texts) = self.texts.as_ref().ok_or("missing table")?;
        let bytes = literal::decode(self.token())?;
        let from = text_offset(texts, &bytes).ok_or("missing byte string in the table")?;
        self.tokens.quoted_at(self.pos, from, &bytes);
        let place = |n: usize| Box::new(Expr::Num(n as u64));
        let part = Expr::Slice(name.clone(), place(from), place(from + bytes.len()));
        self.pos += 1;
        Ok(part)
    }

    fn passed_text(&self, at: usize) -> bool {
        let mut open = 0;
        for k in (0..at).rev() {
            match self.tokens.punctuation(k) {
                ")" | "]" | "}" => open += 1,
                "(" if open == 0 => return k > 1 && self.tokens.punctuation(k - 2) != ".",
                "(" | "[" | "{" if open > 0 => open -= 1,
                "{" if k > 0 && self.group(self.tokens[k - 1].1).is_some() => return true,
                "[" | "{" | ";" => return false,
                _ => {}
            }
        }
        false
    }

    fn gather(&mut self) -> Result<(String, Vec<u8>), String> {
        let mut texts = Vec::new();
        for at in self.pos..self.tokens.len() {
            if self.tokens.quoted(at) && self.passed_text(at) {
                let bytes = self.tokens.text_item(at)?;
                include(&mut texts, &bytes);
            }
        }
        if texts.len() > TEXT_LIMIT {
            return Err("the byte strings in calls hold more than 65536 bytes".into());
        }
        let mut names = (1..).map(|n| format!("texts_{n}"));
        let free = |name: &String| self.tokens.text_name_free(name);
        let name = names.find(free).ok_or("no name is free")?;
        let line = self.line();
        let body = ("i".to_string(), text_body(&texts, line));
        self.enlist(
            name.clone(),
            Size::Byte,
            texts.len() as u64,
            body,
            line,
            Some(Arc::from(texts.as_slice())),
        );
        Ok((name, texts))
    }

    fn listed(&mut self, count: u64) -> Result<Vec<u64>, String> {
        if self.token().starts_with("b\"") {
            let bytes = literal::decode(self.token())?;
            self.pos += 1;
            return Ok(bytes.into_iter().map(u64::from).collect());
        }
        self.expect("[")?;
        let mut out = Vec::new();
        while !self.eat("]") {
            let n = self.fixed()?;
            if out.is_empty() && self.eat(";") {
                if self.fixed()? != count {
                    return Err(format!("repeat the value {count} times"));
                }
                self.expect("]")?;
                return Ok(vec![n; count as usize]);
            }
            out.push(n);
            if !self.eat(",") {
                self.expect("]")?;
                break;
            }
        }
        Ok(out)
    }
}
