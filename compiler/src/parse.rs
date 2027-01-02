pub(crate) mod callable;
mod paths;
mod signature;
pub(crate) use paths::qualifier;
use paths::Path;

use crate::lex::{tokens, Token};
use crate::tree::*;
use crate::values::{self, Definition};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

type Checked<T> = Result<T, String>;

struct Parser<'a> {
    ts: Vec<Token<'a>>,
    i: usize,
    parameters: Vec<(String, Type)>,
    signatures: signature::Signatures<'a>,
    operations: Vec<String>,
    uses: Vec<Application>,
    depth: usize,
    records: Vec<(String, bool)>,
    seal: Option<usize>,
    function_id: usize,
    output: Option<Type>,
    identities: Vec<Record>,
    values: callable::Values,
    brands: Vec<(String, usize)>,
    references: Option<Vec<(Path<'a>, Use)>>,
    bindings: BTreeSet<String>,
    locals: Vec<String>,
    constants: Arc<values::Scope>,
    constant_ends: BTreeMap<usize, usize>,
    receiver: bool,
}

fn is_name(text: &str) -> bool {
    text.as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && !crate::lex::keyword(text)
}

pub fn parse(text: &str) -> Checked<Program> {
    implementing(text, &[])
}

fn selected(policy: &str) -> Checked<Function> {
    let (mut f, frame) = interface(policy)?;
    f.public = true;
    f.specification = Specification::Selected {
        text: policy.to_owned(),
        frame: frame.map(Box::new),
    };
    Ok(f)
}

pub(crate) fn implementing(text: &str, declarations_in: &[&str]) -> Checked<Program> {
    let mut claims = BTreeMap::new();
    for &policy in declarations_in {
        let f = selected(policy)?;
        let name = f.name.clone();
        if claims.insert(name.clone(), f).is_some() {
            return Err(format!("repeated contract '{name}'"));
        }
    }
    let ts = tokens(text)?;
    let mut records = Vec::new();
    for row in ts
        .windows(3)
        .filter(|w| matches!(w[0].text, "struct" | "enum"))
    {
        let name = row[1].text;
        if !name.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
            || matches!(name, "T" | "Buffer")
            || records.iter().any(|(n, _): &(String, bool)| n == name)
        {
            return Err(format!(
                "line {}: invalid or repeated record name '{name}'",
                row[1].line
            ));
        }
        records.push((name.to_string(), row[2].text == "["));
    }
    let mut parser = Parser::new(ts, records);
    parser.prepare_scope()?;
    let program = declarations(&mut parser, &mut claims)?;
    if let Some(name) = claims.keys().next() {
        return Err(format!("missing implementation for '{name}'"));
    }
    Ok(program)
}

pub fn complete_file(text: &str) -> Checked<()> {
    let mut depth = 0;
    let mut started = false;
    let mut needs_semicolon = false;
    for token in tokens(text)? {
        if token.text.is_empty() {
            break;
        }
        if !started
            && !matches!(
                token.text,
                "pub"
                    | "fn"
                    | "impl"
                    | "extern"
                    | "unsafe"
                    | "type"
                    | "struct"
                    | "enum"
                    | "zero"
                    | "affine"
                    | "seal"
                    | "const"
            )
        {
            return Err(format!(
                "line {}: expected a file of complete declarations",
                token.line
            ));
        }
        if !started {
            needs_semicolon = matches!(token.text, "const" | "extern" | "unsafe" | "type");
        }
        started = true;
        match token.text {
            ";" if depth == 0 && needs_semicolon => started = false,
            "{" => depth += 1,
            "}" if depth > 0 => {
                depth -= 1;
                started = depth > 0;
            }
            "}" => return Err(format!("line {}: unmatched closing brace", token.line)),
            _ => {}
        }
    }
    if started {
        return Err("incomplete declaration across files".into());
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Role {
    Record,
    Signature,
    Function,
    Constant,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Use {
    Item(Role),
    Operation,
    Shorthand,
}

impl Use {
    pub(crate) fn role(self) -> Option<Role> {
        match self {
            Self::Item(role) => Some(role),
            Self::Shorthand => Some(Role::Constant),
            Self::Operation => None,
        }
    }
}

#[derive(Debug)]
pub(crate) struct Reference {
    pub at: usize,
    pub label: usize,
    pub end: usize,
    pub name: String,
    pub usage: Use,
}

pub(crate) fn references(
    text: &str,
    bindings: &BTreeMap<String, Arc<str>>,
) -> Checked<(Vec<Reference>, BTreeSet<String>)> {
    let mut claims = BTreeMap::new();
    for (name, policy) in bindings {
        let f = selected(policy)?;
        if f.name != *name {
            return Err(format!("expected contract for '{name}', got '{}'", f.name));
        }
        claims.insert(name.clone(), f);
    }
    let mut parser = Parser::new(tokens(text)?, Vec::new());
    parser.references = Some(Vec::new());
    declarations(&mut parser, &mut claims)?;
    let mut refs = parser
        .references
        .unwrap()
        .into_iter()
        .map(|(path, usage)| path.site(text, usage))
        .collect::<Vec<_>>();
    refs.sort_unstable_by_key(|r| r.at);
    Ok((refs, parser.bindings))
}

fn declarations(
    parser: &mut Parser<'_>,
    claims: &mut BTreeMap<String, Function>,
) -> Checked<Program> {
    let mut program = Program {
        constants: parser.constants.clone(),
        lift_targets: BTreeMap::new(),
        uses: Vec::new(),
        records: vec![],
        functions: vec![],
    };
    let mut seals = 0;
    while !parser.at("") {
        if parser.at("type") {
            if parser.seal.is_some() {
                return Err(parser.error("named signatures require module scope"));
            }
            parser.signature_declaration(None)?;
        } else if parser.at("const") {
            if parser.seal.is_some() {
                return Err(parser.error("constants require module scope"));
            }
            if parser.references.is_some() {
                parser.constant()?;
            } else {
                parser.i = *parser
                    .constant_ends
                    .get(&parser.i)
                    .ok_or_else(|| parser.error("misplaced constant"))?;
            }
        } else if parser.at("impl") {
            parser.function_id = program.functions.len();
            program.functions.push(parser.implementation(claims)?);
        } else if parser.eat("seal") {
            if parser.seal.is_some() {
                return Err(parser.error("seal blocks cannot nest"));
            }
            parser.expect("{")?;
            parser.seal = Some(seals);
            seals += 1;
        } else if parser.seal.is_some() && parser.eat("}") {
            parser.seal = None;
        } else if parser.at("struct")
            || parser.at("enum")
            || parser.at("zero")
            || parser.at("affine")
        {
            let affine = parser.eat("affine");
            let zero = !affine && parser.eat("zero");
            if !affine && parser.eat("enum") {
                program.records.push(parser.sum(zero)?);
            } else {
                if zero && parser.seal.is_none() {
                    return Err(parser.error("zero applies to sealed records or enums"));
                }
                parser.expect("struct")?;
                program.records.push(parser.record(zero, affine)?);
            }
        } else {
            let private = parser.eat("private");
            if private && parser.seal.is_none() {
                return Err(parser.error("private functions need a seal"));
            }
            let generative = parser.eat("generative");
            if generative && parser.seal.is_none() {
                return Err(parser.error("generative functions need a seal"));
            }
            parser.function_id = program.functions.len();
            let mut f = parser.function()?;
            if generative && matches!(f.specification, Specification::Host { .. }) {
                return Err(parser.error("a host function cannot generate a brand"));
            }
            if private && f.public {
                return Err(parser.error("private functions cannot be public"));
            }
            f.private = private;
            f.generative = generative;
            program.functions.push(f);
        }
    }
    if parser.seal.is_some() {
        return Err(parser.error("unterminated seal"));
    }
    for f in &program.functions {
        if parser.signatures.starts.contains_key(f.name.as_str()) {
            return Err(format!(
                "line {}: conflicting signature name '{}'",
                f.line, f.name
            ));
        }
    }
    parser.complete_values(&mut program)?;
    program.records.append(&mut parser.identities);
    program.uses = std::mem::take(&mut parser.uses);
    Ok(program)
}

pub(crate) fn single(
    text: &str,
    first: usize,
    records: &[(String, bool)],
    constants: &Arc<values::Scope>,
    contract: Option<&str>,
) -> Checked<(Function, Vec<Application>)> {
    let mut ts = tokens(text)?;
    for t in &mut ts {
        t.line += first - 1;
    }
    let mut parser = Parser::new(ts, records.to_vec());
    parser.constants = constants.clone();
    let f = if let Some(policy) = contract {
        let f = selected(policy)?;
        parser.implementation(&mut BTreeMap::from([(f.name.clone(), f)]))?
    } else {
        parser.function()?
    };
    if !parser.identities.is_empty() || parser.values.needs_selection() {
        return Err(parser.error("fresh identities require complete selection"));
    }
    if !parser.at("") {
        return Err(parser.error("expected one function"));
    }
    Ok((f, parser.uses))
}

pub(crate) fn interface(text: &str) -> Checked<(Function, Option<Expr>)> {
    let mut p = Parser::new(tokens(text)?, vec![]);
    p.receiver = true;
    let mut f = p.header(true, None)?;
    if f.public || f.arity != 0 || !f.operations.is_empty() {
        return Err(p.error("expected a single concrete receiver declaration"));
    }
    let frame = if p.eat("changes") {
        if !f.ensures.is_empty() {
            return Err(p.error("expected changes before ensures"));
        }
        let value = p.expr(0)?;
        p.expect("ensures")?;
        loop {
            f.ensures.push(p.expr(0)?);
            if !p.eat(",") {
                break;
            }
        }
        Some(value)
    } else {
        None
    };
    if f.ensures.is_empty() {
        return Err(p.error("expected an explicit result relation"));
    }
    p.expect(";")?;
    if !p.at("") {
        return Err(p.error("expected a single declaration"));
    }
    Ok((f, frame))
}

impl<'a> Parser<'a> {
    fn new(ts: Vec<Token<'a>>, records: Vec<(String, bool)>) -> Self {
        Self {
            ts,
            records,
            i: 0,
            parameters: Vec::new(),
            signatures: signature::Signatures::default(),
            operations: Vec::new(),
            uses: Vec::new(),
            depth: 0,
            seal: None,
            function_id: 0,
            output: None,
            identities: Vec::new(),
            values: callable::Values::default(),
            brands: Vec::new(),
            references: None,
            bindings: BTreeSet::new(),
            locals: Vec::new(),
            constants: Arc::default(),
            constant_ends: BTreeMap::new(),
            receiver: false,
        }
    }

    fn here(&self) -> Token<'a> {
        self.ts[self.i]
    }
    fn at(&self, word: &str) -> bool {
        self.here().text == word
    }
    fn eat(&mut self, word: &str) -> bool {
        if !self.at(word) {
            return false;
        }
        self.i += 1;
        true
    }
    fn error(&self, msg: impl std::fmt::Display) -> String {
        let Token { line, text } = self.here();
        format!("line {line}: {msg} near '{text}'")
    }
    fn expect(&mut self, word: &str) -> Checked<()> {
        if self.eat(word) {
            Ok(())
        } else {
            Err(self.error(format!("expected '{word}'")))
        }
    }
    fn name(&mut self) -> Checked<String> {
        Ok(self.identifier()?.text.to_owned())
    }
    fn pattern(&mut self) -> Checked<String> {
        if self.eat("_") {
            Ok("_".into())
        } else {
            self.name()
        }
    }
    fn scoped_name(&mut self) -> Checked<String> {
        if self.eat("_") {
            Ok(format!("$ignored{}", self.locals.len()))
        } else {
            self.name()
        }
    }
    fn identifier(&mut self) -> Checked<Token<'a>> {
        let token = self.here();
        if token.text == "_" {
            return Err(self.error("'_' discards a value and cannot be used as a name"));
        }
        if is_name(token.text) {
            self.i += 1;
            Ok(token)
        } else {
            Err(self.error("expected a name"))
        }
    }
    fn distinct_type(&self, name: &str) -> bool {
        name.as_bytes()[0].is_ascii_uppercase()
            && name != "Buffer"
            && !self.records.iter().any(|(n, _)| n == name)
            && !self.signatures.starts.contains_key(name)
            && !self.parameters.iter().any(|(n, _)| n == name)
            && !self.brands.iter().any(|(n, _)| n == name)
    }

    fn result(&mut self, operations: &mut [Operation]) -> Checked<(ResultType, Effects)> {
        let result = if !self.receiver && !self.at("->") {
            ResultType::Void
        } else {
            self.expect("->")?;
            self.explicit_result()?
        };
        let mut effects = Effects::Pure;
        if self.eat("with") {
            loop {
                let token = self.here();
                if self.eat("alloc") {
                    effects = effects.max(Effects::Alloc);
                } else if self.eat("io") {
                    effects = Effects::Io;
                } else if let Some(op) = operations.iter_mut().find(|op| op.name == token.text) {
                    self.reference(token);
                    op.propagates = true;
                    self.i += 1;
                } else if operations.is_empty() {
                    return Err(self.error("expected a fixed effect 'alloc' or 'io'"));
                } else {
                    return Err(
                        self.error("expected 'alloc', 'io' or a static operation parameter")
                    );
                }
                if !self.eat("+") {
                    break;
                }
                if operations.is_empty() {
                    return Err(self.error("expected a single fixed effect"));
                }
            }
        }
        Ok((result, effects))
    }

    fn explicit_result(&mut self) -> Checked<ResultType> {
        Ok(if self.eat("(") {
            if !self.receiver && self.eat(")") {
                return Ok(ResultType::Void);
            }
            let callable = self.at_signature() || self.open_type();
            let ty = self.ty()?;
            if callable && self.eat(")") {
                ResultType::Value(ty)
            } else {
                self.expect(",")?;
                self.expect("error")?;
                self.expect(")")?;
                ResultType::Fallible(ty)
            }
        } else if self.eat("error") {
            ResultType::Status
        } else {
            ResultType::Value(self.ty()?)
        })
    }

    fn reference(&mut self, site: impl Into<Path<'a>>) {
        if let Some(refs) = &mut self.references {
            let path = site.into();
            let local =
                path.module.is_none() && self.operations.iter().any(|name| name == path.name.text);
            refs.push((
                path,
                if local {
                    Use::Operation
                } else {
                    Use::Item(Role::Function)
                },
            ));
        }
    }

    fn prepare_scope(&mut self) -> Checked<()> {
        let mut definitions = Vec::new();
        let mut depth = 0usize;
        while !self.at("") {
            match self.here().text {
                "type"
                    if depth == 0
                        && (self.i == 0 || matches!(self.ts[self.i - 1].text, ";" | "}")) =>
                {
                    let name = self.ts[self.i + 1].text;
                    if matches!(name, "" | "T") || !self.distinct_type(name) {
                        return Err(
                            self.error(format!("invalid or repeated signature name '{name}'"))
                        );
                    }
                    self.signatures.starts.insert(name, self.i);
                }
                "const" if depth == 0 => {
                    let start = self.i;
                    let definition = self.constant()?;
                    self.constant_ends.insert(start, self.i);
                    definitions.push(definition);
                    continue;
                }
                "{" => depth += 1,
                "}" => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.i += 1;
        }
        self.i = 0;
        if !definitions.is_empty() {
            self.constants = Arc::new(values::resolve(&definitions)?);
        }
        Ok(())
    }

    fn constant(&mut self) -> Checked<Definition> {
        let line = self.here().line;
        self.expect("const")?;
        let name = self.name()?;
        if !values::valid_name(&name) || self.records.iter().any(|(n, _)| n == &name) {
            return Err(self.error(format!("reserved or conflicting constant '{name}'")));
        }
        self.expect(":")?;
        let ty = if let Some(unit) = self.primitive() {
            unit.value_type()
        } else if self.eat("&") && self.eat("[") && self.eat("u8") && self.eat("]") {
            Type::View(Unit::BYTE, false)
        } else {
            return Err(self.error("expected an integer, boolean or &[u8] constant type"));
        };
        self.expect("=")?;
        let rhs = self.expr(0)?;
        self.expect(";")?;
        Ok(Definition {
            line,
            name,
            ty,
            rhs,
        })
    }

    fn local(&mut self, name: &str) {
        if name == "_" {
            return;
        }
        if self.references.is_some() {
            self.bindings.insert(name.into());
        }
        self.locals.push(name.into());
    }

    fn value(&mut self, path: Path<'a>, name: String, usage: Use) -> Kind {
        if !matches!(name.as_str(), "result" | "error") && !self.locals.contains(&name) {
            if let Some(refs) = &mut self.references {
                refs.push((path, usage));
            }
            if let Some(value) = self.constants.get(&name) {
                return value.kind();
            }
        }
        Kind::Name(name)
    }

    fn binders(&mut self, function: bool) -> Checked<Vec<Operation>> {
        self.parameters.clear();
        self.operations.clear();
        let mut ops = vec![];
        if !self.eat("[") {
            return Ok(ops);
        }
        loop {
            let token = self.here();
            let name = self.name()?;
            if function && self.eat(":") {
                if matches!(name.as_str(), "alloc" | "io") {
                    return Err(self.error(format!(
                        "'{name}' names an effect and cannot name an operation parameter"
                    )));
                }
                if crate::specialize::reserved(&name)
                    || self.operations.contains(&name)
                    || self.parameters.iter().any(|(n, _)| n == &name)
                {
                    return Err(self.error("expected a distinct operation parameter"));
                }
                self.operations.push(name.clone());
                self.reference(token);
                let scoped = self.eat("scoped");
                let (inputs, result, effects) = self.signature()?;
                ops.push(Operation {
                    scoped,
                    propagates: false,
                    name,
                    inputs,
                    result,
                    effects,
                });
            } else {
                if !ops.is_empty() || !self.distinct_type(&name) {
                    return Err(self.error("expected a distinct type parameter before operations"));
                }
                let ty = Type::Number(Unit::param(self.parameters.len()));
                self.parameters.push((name, ty));
            }
            if !self.eat(",") {
                break;
            }
        }
        self.expect("]")?;
        Ok(ops)
    }

    fn arguments(&mut self) -> Checked<Vec<Type>> {
        self.expect("[")?;
        self.depth += 1;
        if self.depth > 96 {
            return Err(self.error("type expression too deep"));
        }
        let mut args = vec![self.ty()?];
        while self.eat(",") {
            args.push(self.ty()?);
        }
        self.expect("]")?;
        self.depth -= 1;
        Ok(args)
    }

    fn call_arguments(&mut self) -> Checked<Arguments> {
        if !self.at("[") {
            return Ok(Arguments::default());
        }
        let mut depth = 0;
        for i in self.i..self.ts.len() {
            match self.ts[i].text {
                "[" => depth += 1,
                "]" => {
                    depth -= 1;
                    if depth == 0 {
                        if self.ts.get(i + 1).is_some_and(|t| t.text == "(") {
                            return self.supplied();
                        }
                        break;
                    }
                }
                "" | ";" => break,
                _ => {}
            }
        }
        Ok(Arguments::default())
    }

    fn selection(&mut self) -> Checked<Selection> {
        let path = self.path()?;
        let name = path.spelling();
        self.reference(path);
        let arguments = if self.at("[") {
            self.supplied()?
        } else {
            Arguments::default()
        };
        Ok(Selection { name, arguments })
    }

    fn supplied(&mut self) -> Checked<Arguments> {
        self.expect("[")?;
        self.depth += 1;
        if self.depth > 96 {
            return Err(self.error("generic arguments too deep"));
        }
        let mut args = Arguments::default();
        loop {
            if self.at("fn") && self.ts[self.i + 1].text != "(" {
                self.i += 1;
                args.operations.push(self.selection()?);
            } else {
                if !args.operations.is_empty() {
                    return Err(self.error("expected a function argument after 'fn'"));
                }
                args.types.push(self.ty()?);
            }
            if !self.eat(",") {
                break;
            }
        }
        self.expect("]")?;
        self.depth -= 1;
        Ok(args)
    }

    fn open_type(&self) -> bool {
        self.references.is_some()
            && self.ts[self.member()]
                .text
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_uppercase)
            && !self.at("Buffer")
            && !self.parameters.iter().any(|(s, _)| self.at(s))
            && !self.brands.iter().any(|(s, _)| self.at(s))
    }

    fn literal(&self) -> bool {
        if self.references.is_none() {
            return self.records.iter().any(|(n, _)| self.at(n));
        }
        if !self.open_type() {
            return false;
        }
        let mut depth = 0;
        let start = self.member();
        for (offset, t) in self.ts[start + 1..].iter().enumerate() {
            match t.text {
                "[" => depth += 1,
                "]" if depth > 0 => depth -= 1,
                "::" if depth == 0 => return true,
                "{" if depth == 0 => {
                    return matches!(&self.ts[start + 2 + offset..], [field, next, ..]
                        if is_name(field.text) && matches!(next.text, ":" | "," | "}"))
                }
                _ if depth == 0 => break,
                _ => {}
            }
        }
        false
    }
    fn unresolved_type(&mut self, role: Role) -> Checked<usize> {
        let path = self.path()?;
        self.references
            .as_mut()
            .unwrap()
            .push((path, Use::Item(role)));
        let arguments = if self.at("[") {
            self.arguments()?
        } else {
            Vec::new()
        };
        let id = self.uses.len();
        self.uses.push(Application {
            record: 0,
            arguments,
        });
        Ok(id)
    }
    fn application(&mut self, id: usize) -> Checked<usize> {
        let arguments = if self.records[id].1 {
            self.arguments()?
        } else {
            Vec::new()
        };
        let handle = self.uses.len();
        self.uses.push(Application {
            record: id,
            arguments,
        });
        Ok(handle)
    }

    fn primitive(&mut self) -> Option<Unit> {
        let u = match self.here().text {
            "bool" => Unit::BOOL,
            "usize" | "u64" => Unit::WORD,
            "u32" => Unit::INT,
            "u16" => Unit::HALF,
            "u8" => Unit::BYTE,
            "i64" => Unit::I64,
            "i32" => Unit::I32,
            "i16" => Unit::I16,
            "i8" => Unit::I8,
            _ => return None,
        };
        self.i += 1;
        Some(u)
    }

    fn at_signature(&self) -> bool {
        self.at("fn") || self.signatures.starts.contains_key(self.here().text)
    }

    fn parameter(&mut self) -> Option<Type> {
        let (_, ty) = self.parameters.iter().find(|(name, _)| self.at(name))?;
        self.i += 1;
        Some(*ty)
    }

    fn unit(&mut self) -> Checked<Unit> {
        if self.at_signature() {
            self.function_type()?.element()
        } else if let Some(unit) = self.primitive() {
            Ok(unit)
        } else if let Some(ty) = self.parameter() {
            ty.element()
        } else if let Some((_, id)) = self.brands.iter().find(|(name, _)| self.at(name)) {
            self.i += 1;
            Ok(Unit::row(*id))
        } else if self.open_type() {
            Ok(Unit::row(self.unresolved_type(Role::Record)?))
        } else if let Some(id) = self.records.iter().position(|(name, _)| self.at(name)) {
            self.i += 1;
            Ok(Unit::row(self.application(id)?))
        } else {
            Err(self.error("expected an element type"))
        }
    }
    fn bracket(&mut self) -> Checked<Unit> {
        self.expect("[")?;
        self.depth += 1;
        if self.depth > 96 {
            return Err(self.error("type expression too deep"));
        }
        let unit = if self.eat("Buffer") {
            self.bracket()?.buffer()?
        } else {
            self.unit()?
        };
        self.depth -= 1;
        self.expect("]")?;
        Ok(unit)
    }
    fn record(&mut self, zero: bool, affine: bool) -> Checked<Record> {
        let name = self.name()?;
        self.binders(false)?;
        self.expect("{")?;
        let mut fields = Vec::<(String, Type)>::new();
        while !self.at("}") {
            let field = self.name()?;
            if fields.iter().any(|(n, _)| *n == field) {
                return Err(self.error("duplicate field"));
            }
            self.expect(":")?;
            let ty = self.ty()?;
            fields.push((field, ty));
            if !self.eat(",") {
                break;
            }
        }
        if fields.is_empty() {
            return Err(self.error("an empty record has no representation"));
        }
        self.expect("}")?;
        Ok(Record {
            spelling: None,
            name,
            affine,
            cases: Vec::new(),
            fields,
            arity: self.parameters.len(),
            representation: self.seal.map_or(Representation::Open, |scope| {
                Representation::Sealed { scope, zero }
            }),
        })
    }

    fn sum(&mut self, zero: bool) -> Checked<Record> {
        let name = self.name()?;
        self.binders(false)?;
        self.expect("{")?;
        let mut fields = vec![("$tag".into(), Type::Number(Unit::BYTE))];
        let mut cases = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        while !self.at("}") {
            let alternative = self.name()?;
            if !seen.insert(alternative.clone()) {
                return Err(self.error(format!("repeated variant '{alternative}'")));
            }
            let field = if self.eat("(") {
                if zero && cases.is_empty() {
                    return Err(self.error("a zero enum needs a first variant without a payload"));
                }
                let ty = self.ty()?;
                self.expect(")")?;
                fields.push((["$", &alternative].concat(), ty));
                Some(fields.len() - 1)
            } else {
                None
            };
            cases.push((alternative, field));
            if !self.eat(",") {
                break;
            }
        }
        if cases.is_empty() || cases.len() > 65536 {
            return Err(self.error("an enum needs between 1 and 65536 variants"));
        }
        if cases.len() > 256 {
            fields[0].1 = Type::Number(Unit::HALF);
        }
        self.expect("}")?;
        Ok(Record {
            spelling: None,
            name,
            affine: false,
            fields,
            cases,
            arity: self.parameters.len(),
            representation: Representation::Sum {
                scope: self.seal,
                zero,
            },
        })
    }

    fn record_type(&mut self, mode: Mode, expected: Option<Type>) -> Checked<Type> {
        if let Some(ty) = self.parameter() {
            return ty.borrow(mode);
        }
        if self.open_type() {
            return Ok(Type::Record(self.unresolved_type(Role::Record)?, mode));
        }
        let name = self.name()?;
        let id = self
            .records
            .iter()
            .position(|(n, _)| *n == name)
            .ok_or_else(|| self.error(format!("unknown record '{name}'")))?;
        if self.records[id].1 && !self.at("[") {
            if let Some(Type::Record(handle, Mode::Owned)) = expected {
                if self.uses.get(handle).is_some_and(|app| app.record == id) {
                    return Ok(Type::Record(handle, Mode::Owned));
                }
            }
            return Err(self.error(format!("specify type arguments for '{name}'")));
        }
        Ok(Type::Record(self.application(id)?, mode))
    }

    fn ty(&mut self) -> Checked<Type> {
        if self.at_signature() {
            self.function_type()
        } else if let Some(ty) = self.parameter() {
            Ok(ty)
        } else if self.eat("&") {
            let edit = self.eat("mut");
            if edit && self.eat("Buffer") {
                return Ok(Type::Edit(self.bracket()?));
            }
            if !self.at("[") {
                let mode = if edit { Mode::Unique } else { Mode::Shared };
                if let Some(unit) = self.primitive() {
                    return Ok(Type::ScalarRef(unit, mode));
                }
                return self.record_type(mode, None);
            }
            Ok(Type::View(self.bracket()?, edit))
        } else if self.eat("Buffer") {
            Ok(Type::Buffer(self.bracket()?))
        } else if self.eat("bool") {
            Ok(Type::Bool)
        } else if self.records.iter().any(|(n, _)| self.at(n)) {
            self.record_type(Mode::Owned, None)
        } else {
            Ok(Type::Number(self.unit()?))
        }
    }
    fn implementation(&mut self, claims: &mut BTreeMap<String, Function>) -> Checked<Function> {
        let line = self.here().line;
        self.expect("impl")?;
        let name = self.name()?;
        let mut f = claims
            .remove(&name)
            .ok_or_else(|| self.error(format!("no unused contract for '{name}'")))?;
        self.parameters.clear();
        self.operations.clear();
        self.locals.clear();
        for (p, _) in &f.inputs {
            self.local(p);
        }
        f.line = line;
        f.seal = self.seal;
        self.output = f.result.value();
        f.body = self.block()?;
        self.locals.clear();
        Ok(f)
    }

    fn function(&mut self) -> Checked<Function> {
        let host = if self.eat("unsafe") {
            self.expect("extern")?;
            if self.eat("\"C\"") {
                Some(ForeignAbi::C)
            } else if self.eat("\"posix\"") {
                Some(ForeignAbi::Posix)
            } else {
                return Err(self.error("expected a native calling convention, \"C\" or \"posix\""));
            }
        } else if self.eat("extern") {
            Some(ForeignAbi::Adapter)
        } else {
            None
        };
        let first = self.i;
        let mut f = self.header(false, host)?;
        if let Specification::Host { abi, args, .. } = f.specification {
            self.expect(";")?;
            if f.public
                || f.generic()
                || f.cleanup.is_some()
                || !f.requires.is_empty()
                || !f.ensures.is_empty()
            {
                return Err(self
                    .error("expected a concrete host signature without contracts or a finalizer"));
            }
            let word = Type::Number(Unit::WORD);
            if abi == ForeignAbi::Adapter {
                if f.effects != Effects::Io
                    || f.result.value().is_some_and(|t| t != word)
                    || f.inputs
                        .iter()
                        .any(|(_, t)| *t != word && !matches!(t, Type::View(Unit::BYTE, _)))
                {
                    return Err(self.error("host functions need with io, word or byte-slice inputs, and a word, error, (usize, error) or no result"));
                }
            } else {
                self.native_signature(&f, abi, args)?;
            }
        } else {
            self.output = f.result.value();
            f.body = self.block()?;
        }
        if f.inputs.iter().any(|(name, _)| name == "_") {
            let used = self.ts[first..self.i]
                .iter()
                .map(|t| t.text)
                .collect::<BTreeSet<_>>();
            for (i, (name, _)) in f.inputs.iter_mut().enumerate() {
                if name == "_" {
                    *name = format!("unused{i}");
                    while used.contains(name.as_str()) {
                        name.push('_');
                    }
                }
            }
        }
        self.locals.clear();
        Ok(f)
    }

    fn link_name(&mut self) -> Checked<String> {
        let text = self.here().text;
        let Some(name) = text.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            return Err(self.error("expected a quoted native symbol"));
        };
        let mut bytes = name.bytes();
        if !bytes
            .next()
            .is_some_and(|b| b == b'_' || b.is_ascii_alphabetic())
            || !bytes.all(|b| b == b'_' || b.is_ascii_alphanumeric())
        {
            return Err(self.error("expected a C identifier for the native symbol"));
        }
        if name == "main" || name.starts_with("pel_") {
            return Err(self.error("reserved native symbol"));
        }
        self.i += 1;
        Ok(name.to_owned())
    }

    fn native_signature(&self, f: &Function, abi: ForeignAbi, args: ForeignArgs) -> Checked<()> {
        let integer = |t| matches!(t, Type::Number(Unit::WORD | Unit::INT));
        if f.effects != Effects::Io {
            return Err(self.error("native calls require with io"));
        }
        if f.name == "main" || f.name.starts_with("pel_") {
            return Err(self.error("reserved native symbol"));
        }
        let mut words = 0;
        for (i, &(_, t)) in f.inputs.iter().enumerate() {
            if !integer(t) && !matches!(t, Type::View(Unit::BYTE, _)) {
                return Err(self.error("native arguments must be u32, usize or byte slices"));
            }
            words += args.words(i, t);
        }
        if words > 8 {
            return Err(self.error("a native call can use at most eight argument registers"));
        }
        match (abi, f.result) {
            (ForeignAbi::C, ResultType::Void) => Ok(()),
            (ForeignAbi::C, ResultType::Value(t)) if integer(t) => Ok(()),
            (ForeignAbi::Posix, ResultType::Fallible(t)) if integer(t) => Ok(()),
            (ForeignAbi::Posix, ResultType::Status) => Ok(()),
            (ForeignAbi::C, _) => Err(self.error("C calls return u32 or usize or have no result")),
            _ => Err(self.error("posix calls return error, (u32, error) or (usize, error)")),
        }
    }

    fn header(&mut self, interface: bool, host: Option<ForeignAbi>) -> Checked<Function> {
        let line = self.here().line;
        let public = self.eat("pub");
        self.expect("fn")?;
        let name = self.name()?;
        self.locals.clear();
        let mut operations = self.binders(true)?;
        self.expect("(")?;
        let mut inputs = Vec::new();
        let mut args = ForeignArgs::default();
        while !self.at(")") {
            if self.eat("...") {
                if host.and_then(ForeignAbi::native).is_none()
                    || args.variadic.is_some()
                    || !(1..8).contains(&inputs.len())
                {
                    return Err(
                        self.error("expected a single variadic tail after fixed native arguments")
                    );
                }
                args.variadic = Some(inputs.len() as u8);
            }
            let name = if interface {
                self.name()?
            } else {
                self.pattern()?
            };
            self.expect(":")?;
            self.local(&name);
            let pointer = self.eat("ptr");
            let ty = self.ty()?;
            if pointer {
                if host.and_then(ForeignAbi::native).is_none()
                    || !matches!(ty, Type::View(Unit::BYTE, _))
                {
                    return Err(self.error("ptr requires a byte slice in a native declaration"));
                }
                if inputs.len() >= 8 {
                    return Err(
                        self.error("a native call can use at most eight argument registers")
                    );
                }
                args.pointers |= 1 << inputs.len();
            }
            inputs.push((name, ty));
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        let (result, effects) = self.result(&mut operations)?;
        let cleanup = if !interface && self.eat("finally") {
            Some(self.selection()?)
        } else {
            None
        };
        let stack = if interface && self.eat("stack") {
            let size = self
                .here()
                .text
                .parse::<u64>()
                .map_err(|_| self.error("expected a stack bound"))?;
            self.i += 1;
            Some(size)
        } else {
            None
        };
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        while self.at("requires") || self.at("ensures") {
            let items = if self.eat("requires") {
                &mut requires
            } else {
                self.expect("ensures")?;
                &mut ensures
            };
            loop {
                items.push(self.expr(0)?);
                if !self.eat(",") {
                    break;
                }
            }
        }
        let specification = if let Some(abi) = host {
            let symbol = if abi == ForeignAbi::Adapter {
                format!("pel_host_{name}")
            } else if self.eat("=") {
                self.link_name()?
            } else {
                name.clone()
            };
            Specification::Host { abi, args, symbol }
        } else {
            Specification::Inline
        };
        Ok(Function {
            line,
            name,
            seal: self.seal,
            generative: false,
            private: false,
            public,
            stack,
            specification,
            arity: self.parameters.len(),
            operations,
            cleanup,
            inputs,
            result,
            effects,
            requires,
            ensures,
            body: vec![],
        })
    }
    fn block(&mut self) -> Checked<Vec<Stmt>> {
        let brands = self.brands.len();
        let locals = self.locals.len();
        self.depth += 1;
        if self.depth > 96 {
            return Err(self.error("nesting too deep"));
        }
        self.expect("{")?;
        let mut out = Vec::new();
        while !self.eat("}") {
            out.push(self.statement()?);
        }
        self.brands.truncate(brands);
        self.locals.truncate(locals);
        self.depth -= 1;
        Ok(out)
    }

    fn initializer(&mut self, name: &str, annotation: Option<Type>) -> Checked<(Expr, bool)> {
        self.expect("=")?;
        let introduces = self.eat("brand");
        let init = if introduces {
            self.branded()?
        } else {
            self.expression(0, annotation)?
        };
        self.local(name);
        Ok((init, introduces))
    }

    fn let_statement(&mut self) -> Checked<Action> {
        let line = self.here().line;
        let mutable = self.eat("mut");
        let name = self.pattern()?;
        if name != "_" && self.eat("(") {
            if mutable {
                return Err(self.error("put 'mut' before the payload name"));
            }
            let case = name;
            let mutable = self.eat("mut");
            let name = self.pattern()?;
            self.expect(")")?;
            self.expect("=")?;
            let borrow = self.eat("&");
            let init = self.expr(0)?;
            self.expect("else")?;
            let fallback = self.block()?;
            if name != "_" {
                self.local(&name);
            }
            return Ok(Action::LetElse(LetElse {
                case,
                name,
                mutable,
                borrow,
                init,
                fallback,
            }));
        }
        let annotation = if self.eat(":") {
            Some(self.ty()?)
        } else {
            None
        };
        let (init, introduces) = self.initializer(&name, annotation)?;
        let discard = name == "_";
        let kind = Action::Let {
            name,
            mutable,
            annotation,
            init,
            introduces,
        };
        if discard {
            Ok(Action::Block(vec![Stmt { line, kind }]))
        } else {
            Ok(kind)
        }
    }

    fn branded(&mut self) -> Checked<Expr> {
        let name = self.name()?;
        if !self.distinct_type(&name) {
            return Err(self.error("expected a fresh type name"));
        }
        self.expect("in")?;
        let id = self.uses.len();
        let index = self.identities.len();
        self.identities.push(Record {
            spelling: None,
            affine: false,
            cases: Vec::new(),
            name: format!("brand{index}_{name}"),
            arity: 0,
            fields: vec![],
            representation: Representation::Brand {
                owner: Some(self.function_id),
            },
        });
        self.uses.push(Application {
            record: self.records.len() + index,
            arguments: vec![],
        });
        self.brands.push((name, id));
        let mut x = self.expr(0)?;
        let Kind::Call(_, types, _, _) = &mut x.kind else {
            return Err(self.error("brand needs a generative call"));
        };
        types.types.insert(0, Type::Record(id, Mode::Owned));
        Ok(x)
    }

    fn statement(&mut self) -> Checked<Stmt> {
        let line = self.here().line;
        let kind = if self.at("{") {
            Action::Block(self.block()?)
        } else if self.eat("if") {
            let test = self.expr(0)?;
            let yes = self.block()?;
            let no = if !self.eat("else") {
                Vec::new()
            } else if self.at("if") {
                self.depth += 1;
                if self.depth > 96 {
                    return Err(self.error("nesting too deep"));
                }
                let stmt = self.statement()?;
                self.depth -= 1;
                vec![stmt]
            } else {
                self.block()?
            };
            Action::Branch(test, yes, no)
        } else if self.eat("match") {
            let style = if self.eat("try") {
                Subject::Attempt
            } else if self.eat("&") {
                Subject::Borrow
            } else {
                Subject::Value
            };
            let subject = self.expr(0)?;
            self.expect("{")?;
            let mut arms = Vec::new();
            while !self.at("}") {
                let line = self.here().line;
                let name = self.name()?;
                let mut partial = None;
                let binding = if self.eat("(") {
                    let mutable = self.eat("mut");
                    let mut field = (self.pattern()?, mutable);
                    if self.eat(",") {
                        if style != Subject::Attempt || name != "error" {
                            return Err(self.error("only a match try error arm can bind a pair"));
                        }
                        partial = Some(field);
                        let mutable = self.eat("mut");
                        field = (self.pattern()?, mutable);
                    }
                    self.expect(")")?;
                    Some(field)
                } else {
                    None
                };
                let mark = self.locals.len();
                for (id, _) in partial.iter().chain(&binding) {
                    self.local(id);
                }
                let body = self.block()?;
                self.locals.truncate(mark);
                arms.push(Arm {
                    line,
                    name,
                    partial,
                    binding,
                    body,
                });
                self.eat(",");
            }
            self.expect("}")?;
            Action::Match(style, subject, arms)
        } else if self.eat("while") {
            Action::While(self.expr(0)?, self.block()?)
        } else if self.eat("for") {
            let id = self.scoped_name()?;
            self.expect("in")?;
            let lo = self.expr(0)?;
            self.expect("..")?;
            let hi = self.expr(0)?;
            let mark = self.locals.len();
            self.local(&id);
            let body = self.block()?;
            self.locals.truncate(mark);
            Action::For(id, lo, hi, body)
        } else {
            let action = if self.eat("return") {
                let result = if self.at(";") {
                    vec![]
                } else if self.eat("(") {
                    let first = self.expression(0, self.output)?;
                    if self.eat(",") {
                        let mut parts = vec![first, self.expr(0)?];
                        while self.eat(",") {
                            parts.push(self.expr(0)?);
                        }
                        self.expect(")")?;
                        parts
                    } else {
                        self.expect(")")?;
                        vec![self.continuation(first, 0)?]
                    }
                } else {
                    vec![self.expression(0, self.output)?]
                };
                Action::Return(result)
            } else if self.eat("fail") {
                Action::Fail(self.expr(0)?)
            } else if self.eat("using") {
                let name = self.scoped_name()?;
                let (init, introduces) = self.initializer(&name, None)?;
                Action::Using(name, init, introduces)
            } else if self.eat("let") {
                self.let_statement()?
            } else if self.eat("break") {
                Action::Break
            } else if self.eat("continue") {
                Action::Continue
            } else {
                let target = self.expr(0)?;
                if self.eat("=") {
                    Action::Put(target, self.expr(0)?)
                } else {
                    Action::Do(target)
                }
            };
            self.expect(";")?;
            action
        };
        Ok(Stmt { line, kind })
    }
    fn binary(&self) -> Option<(u8, Binary)> {
        use Binary::*;
        Some(match self.here().text {
            "||" => (1, Or),
            "&&" => (2, And),
            "==" => (3, Eq),
            "!=" => (3, Ne),
            "<" => (3, Lt),
            ">" => (3, Gt),
            "<=" => (3, Le),
            ">=" => (3, Ge),
            "|" => (4, Bor),
            "^" => (5, Xor),
            "&" => (6, Band),
            "<<" => (7, Shl),
            ">>" => (7, Shr),
            "+" => (8, Add),
            "-" => (8, Sub),
            "*" => (9, Mul),
            "/" => (9, Div),
            "%" => (9, Mod),
            _ => return None,
        })
    }
    fn expr(&mut self, floor: u8) -> Checked<Expr> {
        self.expression(floor, None)
    }
    fn expression(&mut self, floor: u8, expected: Option<Type>) -> Checked<Expr> {
        self.depth += 1;
        if self.depth > 96 {
            return Err(self.error("expression too deep"));
        }
        let Token { line, text } = self.here();
        let kind = if self.eat("(") {
            let node = self.expression(0, expected)?;
            self.expect(")")?;
            node.kind
        } else if text.starts_with('"') {
            if self.receiver {
                return Err(self.error("byte literals are unsupported in receiver declarations"));
            }
            let bytes = crate::lex::literal(self.here())?;
            self.i += 1;
            Kind::Bytes(bytes)
        } else if self.literal() {
            let ty = self.record_type(Mode::Owned, expected)?;
            if self.eat("::") {
                let case = self.name()?;
                let value = if self.eat("(") {
                    let value = self.expr(0)?;
                    self.expect(")")?;
                    Some(Box::new(value))
                } else {
                    None
                };
                Kind::Variant(ty, case, value)
            } else {
                self.expect("{")?;
                let mut fields = Vec::new();
                while !self.at("}") {
                    let token = self.identifier()?;
                    let value = if self.eat(":") {
                        self.expr(0)?
                    } else if self.at(",") || self.at("}") {
                        Expr {
                            line: token.line,
                            kind: self.value(token.into(), token.text.to_owned(), Use::Shorthand),
                        }
                    } else {
                        return Err(self.error("expected ':', ',' or '}' after a field name"));
                    };
                    fields.push((token.text.to_owned(), value));
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect("}")?;
                Kind::Record(ty, fields)
            }
        } else if self.eat("forall") {
            let var = self.name()?;
            self.expect("in")?;
            let lo = Box::new(self.expr(0)?);
            self.expect("..")?;
            let hi = Box::new(self.expr(0)?);
            self.expect(":")?;
            let mark = self.locals.len();
            self.local(&var);
            let body = self.expr(0)?;
            self.locals.truncate(mark);
            Kind::Forall(var, lo, hi, Box::new(body))
        } else if self.eat("fn") {
            self.function_value()?
        } else if self.eat("!") {
            Kind::Not(Box::new(self.expr(11)?))
        } else if self.eat("-") {
            let arg = self.expr(11)?;
            match arg.kind {
                Kind::Number(n, Unit::WORD, NumberSource::Literal) if n <= 1 << 63 => {
                    Kind::Number(n.wrapping_neg(), Unit::I64, NumberSource::Literal)
                }
                Kind::Number(_, Unit::WORD, NumberSource::Literal) => {
                    return Err(self.error("negative literal is outside i64"))
                }
                _ => Kind::Neg(Box::new(arg)),
            }
        } else if self.eat("true") || self.eat("false") {
            Kind::Truth(text == "true")
        } else if text.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            let n = if !self.receiver && (text.starts_with("0x") || text.starts_with("0X")) {
                u64::from_str_radix(&text[2..], 16)
            } else {
                text.parse()
            }
            .map_err(|_| self.error("invalid unsigned integer"))?;
            self.i += 1;
            Kind::Number(n, Unit::WORD, NumberSource::Literal)
        } else {
            let direct = self.at("::");
            let path = self.path()?;
            let id = path.spelling();
            let local = !direct && self.locals.contains(&id);
            let arg = if local {
                Arguments::default()
            } else {
                self.call_arguments()?
            };
            if !local && self.eat("(") {
                if !matches!(
                    id.as_str(),
                    "old"
                        | "take"
                        | "move"
                        | "allocate"
                        | "local_array"
                        | "needs_drop"
                        | "le_view"
                        | "resize"
                        | "parallel"
                        | "drop"
                        | "read"
                        | "write"
                ) {
                    self.reference(path);
                }
                self.apply(id, arg, Vec::new())?
            } else if direct {
                return Err(self.error("expected a direct call"));
            } else {
                self.value(path, id, Use::Item(Role::Constant))
            }
        };
        let left = self.continuation(Expr { line, kind }, floor)?;
        self.depth -= 1;
        Ok(left)
    }

    fn apply(&mut self, name: String, types: Arguments, mut args: Vec<Expr>) -> Checked<Kind> {
        while !self.at(")") {
            args.push(self.expr(0)?);
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        Ok(Kind::Call(name, types, args, self.eat("?")))
    }

    fn continuation(&mut self, mut left: Expr, floor: u8) -> Checked<Expr> {
        let line = left.line;
        let mut terms = 0usize;
        loop {
            terms += 1;
            if terms > 128 {
                return Err(self.error("expression too long"));
            }
            let kind = if self.eat("(") {
                if self.receiver {
                    return Err(self.error("function values are internal to Pel applications"));
                }
                self.apply(callable::INVOKE.into(), Arguments::default(), vec![left])?
            } else if self.eat(".") {
                let field = self.name()?;
                if field == "len" && self.eat("(") {
                    self.expect(")")?;
                    Kind::Length(Box::new(left))
                } else if let Some(op) = ZeroCount::named(&field).filter(|_| self.at("(")) {
                    self.expect("(")?;
                    self.expect(")")?;
                    Kind::Zeros(op, Box::new(left))
                } else if let Some(op) = WordOp::named(&field).filter(|_| self.at("(")) {
                    self.expect("(")?;
                    let arg = self.expr(0)?;
                    self.expect(")")?;
                    Kind::Binary(Binary::Word(op), Box::new(left), Box::new(arg))
                } else {
                    Kind::Field(Box::new(left), field)
                }
            } else if self.eat("[") {
                let first = if self.at("..") {
                    None
                } else {
                    Some(Box::new(self.expr(0)?))
                };
                let kind = if self.eat("..") {
                    let end = if self.at("]") {
                        None
                    } else {
                        Some(Box::new(self.expr(0)?))
                    };
                    Kind::Range(Box::new(left), first, end)
                } else {
                    let encoding = if self.eat(":") {
                        let order = if self.eat("be") {
                            Endian::Big
                        } else {
                            self.expect("le")?;
                            Endian::Little
                        };
                        let unit = self.unit()?;
                        Some(ByteField { order, unit })
                    } else {
                        None
                    };
                    Kind::Index(Box::new(left), first.ok_or("missing index")?, encoding)
                };
                self.expect("]")?;
                kind
            } else if floor <= 10 && self.eat("as") {
                let to = self.unit()?;
                if !to.integer() {
                    return Err(self.error("expected an integer type after 'as'"));
                }
                Kind::Cast(to, Box::new(left))
            } else if floor == 0 && self.eat("==>") {
                let negated = Expr {
                    line,
                    kind: Kind::Not(Box::new(left)),
                };
                Kind::Binary(Binary::Or, Box::new(negated), Box::new(self.expr(0)?))
            } else if let Some((prec, op)) = self.binary().filter(|&(n, _)| n >= floor) {
                self.i += 1;
                Kind::Binary(op, Box::new(left), Box::new(self.expr(prec + 1)?))
            } else {
                break;
            };
            left = Expr { line, kind };
        }
        Ok(left)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_field_and_index_expressions() {
        let fs=parse("fn get[T](s: &[T], i: usize) -> T requires i < s.len() ensures result == s[i] { return s[i]; }").unwrap();
        assert_eq!(fs.functions[0].requires.len(), 1);
        assert_eq!(fs.functions[0].ensures.len(), 1);
        assert!(parse("fn incomplete(x: &) -> error { return 0; }").is_err());
    }
}
