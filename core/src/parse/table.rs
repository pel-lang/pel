use super::record::{form, Form, Shape};
use super::{
    constant, literal, Body, Claim, Condition, Expr, Function, Guard, Kind, Line, Parser, Spec,
    Stmt,
};
use crate::model::{Cmp, Part, Region, Size, Unit, Width};
use std::collections::BTreeSet;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct Table {
    pub name: String,
    pub spec: usize,
    pub size: Size,
    pub count: u64,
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

fn text_offset(texts: &[u8], bytes: &[u8]) -> Option<usize> {
    match bytes.len() {
        0 => Some(0),
        n => texts.windows(n).position(|w| w == bytes),
    }
}

fn visit(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Name(name) => {
            out.insert(name.clone());
        }
        Expr::Num(_) | Expr::Variant(..) | Expr::Length(_) => {}
        Expr::Predicate(c) => [&c.0, &c.2].into_iter().for_each(|x| visit(x, out)),
        Expr::At(name, x, _) | Expr::Matches(name, x, _) => {
            out.insert(name.clone());
            visit(x, out);
        }
        Expr::Old(x) => visit(x, out),
        Expr::Spec(_, all) | Expr::Record(_, all) | Expr::Lane(_, all) => {
            all.iter().for_each(|x| visit(x, out))
        }
        Expr::Slice(name, a, b) => {
            out.insert(name.clone());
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

fn tests(guard: &Guard, forms: &super::Definitions<Form>, out: &mut BTreeSet<String>) {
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
            names(lines, forms, out);
            tests(a, forms, out);
        }
    }
}

fn names(lines: &[Line], forms: &super::Definitions<Form>, out: &mut BTreeSet<String>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Let(_, x, ..) | Stmt::Set(_, x) | Stmt::Return(x) => visit(x, out),
            Stmt::Write(name, i, x, _) => {
                out.insert(name.clone());
                visit(i, out);
                visit(x, out);
            }
            Stmt::Give(all) => all.iter().for_each(|x| visit(x, out)),
            Stmt::Call(name, all)
            | Stmt::BindCall(_, name, all, _)
            | Stmt::Unpack(_, name, all) => {
                let hidden = form(forms, name).into_iter().flat_map(|f| &f.tables);
                out.extend(hidden.cloned());
                all.iter().for_each(|x| visit(x, out));
            }
            Stmt::For(_, a, b, body) => {
                visit(a, out);
                visit(b, out);
                names(body, forms, out);
            }
            Stmt::Loop(body) => names(body, forms, out),
            Stmt::While(c, body) => {
                visit(&c.0, out);
                visit(&c.2, out);
                names(body, forms, out);
            }
            Stmt::If(guard, yes, no) => {
                tests(guard, forms, out);
                names(yes, forms, out);
                names(no, forms, out);
            }
            Stmt::Inline(inline) => {
                names(&inline.head, forms, out);
                for window in &inline.windows {
                    visit(&window.part, out);
                }
                names(&inline.body, forms, out);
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

pub(crate) fn used_slices(line: &Line, out: &mut BTreeSet<String>) {
    let empty = super::Definitions::new(|f: &Form| &f.name);
    names(std::slice::from_ref(line), &empty, out);
}

impl Function {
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
        let mut given = Vec::new();
        for table in &self.tables {
            let i = || Expr::Name("#i".into());
            let count = Expr::Num(table.count);
            let read = Expr::At(table.name.clone(), Box::new(i()), Part::Element);
            let goal = Condition(read, Cmp::Eq, Expr::Spec(table.spec, vec![i()]));
            let claim = Claim {
                range: Some(("#i".to_string(), Expr::Num(0), count)),
                guards: Vec::new(),
                goal,
            };
            given.push((1, claim));
        }
        self.requires.splice(0..0, given);
    }
}

impl Parser<'_> {
    pub(super) fn known_table(&self, name: &str) -> Option<&Table> {
        self.tables.iter().find(|t| t.name == name)
    }

    pub(super) fn lookup(&mut self, name: String, depth: usize) -> Result<Expr, String> {
        let table = self.known_table(&name).ok_or("missing table")?.clone();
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
        self.enlist(name, size, count, (index, body), line);
        Ok(())
    }

    fn enlist(
        &mut self,
        name: String,
        size: Size,
        count: u64,
        (index, body): (String, Body),
        line: usize,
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
            line,
        }));
    }

    pub(super) fn quoted(&mut self) -> Result<Expr, String> {
        if self.texts.is_none() {
            self.texts = Some(self.gather()?);
        }
        let (name, texts) = self.texts.as_ref().ok_or("missing table")?;
        let bytes = literal::decode(self.token())?;
        let from = text_offset(texts, &bytes).ok_or("missing byte string in the table")?;
        let place = |n: usize| Box::new(Expr::Num(n as u64));
        let part = Expr::Slice(name.clone(), place(from), place(from + bytes.len()));
        self.pos += 1;
        Ok(part)
    }

    fn passed_text(&self, at: usize) -> bool {
        let mut open = 0;
        for k in (0..at).rev() {
            match self.tokens[k].1 {
                ")" | "]" | "}" => open += 1,
                "(" if open == 0 => return k > 1 && self.tokens[k - 2].1 != ".",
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
            let token = self.tokens[at].1;
            if token.starts_with("b\"") && self.passed_text(at) {
                let bytes = literal::decode(token)?;
                if text_offset(&texts, &bytes).is_none() {
                    texts.extend(bytes);
                }
            }
        }
        if texts.len() > 65536 {
            return Err("the byte strings in calls hold more than 65536 bytes".into());
        }
        let mut names = (1..).map(|n| format!("texts_{n}"));
        let free = |name: &String| self.tokens.iter().all(|t| t.1 != name);
        let name = names.find(free).ok_or("no name is free")?;
        let line = self.line();
        let values = texts.iter().map(|b| u64::from(*b)).collect::<Vec<_>>();
        let body = ("i".to_string(), tree(&values, 0, line));
        self.enlist(name.clone(), Size::Byte, values.len() as u64, body, line);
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
