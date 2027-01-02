mod exact;
mod ordered;
pub(crate) use exact::{covered, Coverage};
pub use ordered::{ordered_entry, ordered_guide, OrderedGuide};

use crate::ir::{Graph, Module, Signature, StaticData, WORD};
use crate::tree::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

type Result<T> = std::result::Result<T, String>;

#[derive(Debug)]
pub struct Contract {
    result: ResultType,
    pub names: Vec<String>,
    pub pre: Vec<Term>,
    pub post: Vec<Term>,
    pub selected: Option<Selected>,
}

#[derive(Debug)]
pub struct Selected {
    pub text: String,
    pub stack: Option<u64>,
    pub(crate) frame: Option<Frame>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Term {
    pub ty: Type,
    pub line: usize,
    pub node: Node,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node {
    Literal(u64),
    Input(usize),
    Result,
    Error,
    Bound(usize),
    Length(Box<Term>),
    Index(Box<Term>, Box<Term>),
    Packed(Box<Term>, Box<Term>, Endian, usize),
    Old(Box<Term>),
    Not(Box<Term>),
    Zeros(ZeroCount, Box<Term>),
    Binary(Binary, Box<Term>, Box<Term>),
    Signed(Binary, Box<Term>, Box<Term>),
    Cast(Box<Term>),
    Complement(Box<Term>),
    Forall(String, Box<Term>, Box<Term>, Box<Term>),
}

struct Scope<'a> {
    args: BTreeMap<String, usize>,
    hidden: BTreeSet<usize>,
    elements: BTreeSet<usize>,
    inputs: &'a [Type],
    result: ResultType,
    names: Vec<&'a str>,
    post: bool,
    expanded: usize,
}

fn validate_terms(
    f: &Function,
    names: Vec<String>,
    inputs: &[Type],
    result: ResultType,
    hidden: BTreeSet<usize>,
    elements: BTreeSet<usize>,
) -> Result<Contract> {
    let mut scope = Scope {
        hidden,
        elements,
        args: names
            .iter()
            .cloned()
            .enumerate()
            .map(|(i, n)| (n, i))
            .collect(),
        inputs,
        result,
        names: Vec::new(),
        post: false,
        expanded: 0,
    };
    if scope.args.len() != names.len() {
        return Err(format!("line {}: repeated parameter", f.line));
    }
    if scope.args.contains_key("result") || scope.args.contains_key("error") {
        return Err(format!("line {}: reserved result name", f.line));
    }
    let pre = scope.clauses(&f.requires)?;
    scope.post = true;
    let post = scope.clauses(&f.ensures)?;
    Ok(Contract {
        result,
        names,
        pre,
        post,
        selected: None,
    })
}

pub fn validate(f: &Function, sig: &Signature, records: &[Record]) -> Result<Contract> {
    let mut names = Vec::new();
    let mut hidden = BTreeSet::new();
    let mut elements = BTreeSet::new();
    for ((name, _), layout) in f.inputs.iter().zip(&sig.parameters) {
        let mut opaque = BTreeSet::new();
        if !f.requires.is_empty() || !f.ensures.is_empty() {
            for (path, ty) in &layout.groups {
                if matches!(ty, Type::Record(id, _) if !records[*id].representation.visible(f.seal))
                {
                    opaque.insert(path.as_str());
                }
            }
        }
        for leaf in &layout.leaves {
            if !opaque.is_empty()
                && leaf
                    .path
                    .match_indices('.')
                    .any(|(i, _)| opaque.contains(&leaf.path[..i]))
            {
                hidden.insert(names.len());
            }
            if leaf.element {
                elements.insert(names.len());
            }
            names.push(format!("{name}{}", leaf.path));
        }
    }
    let mut contract = validate_terms(f, names, &sig.inputs, sig.result, hidden, elements)?;
    if let Specification::Selected { text, frame } = &f.specification {
        boundary(f)?;
        let effect = frame
            .as_ref()
            .map(|x| checked_frame(&contract, &sig.inputs, sig.result, x))
            .transpose()?;
        if let Some(change) = &effect {
            if writable(f) != [change.place] {
                return Err("declare a single prefix change on the only writable slice".into());
            }
        }
        contract.selected = Some(Selected {
            text: text.clone(),
            stack: f.stack,
            frame: effect,
        });
    }
    Ok(contract)
}

fn boundary(f: &Function) -> Result<()> {
    if f.result != ResultType::Value(WORD)
        || f.effects != Effects::Pure
        || !f
            .inputs
            .iter()
            .all(|(_, ty)| matches!(ty, Type::View(unit, _) if unit.unsigned()) || *ty == WORD)
    {
        return Err(
            "external operations require slices, word arguments and one word result".into(),
        );
    }
    Ok(())
}

fn writable(f: &Function) -> Vec<usize> {
    f.inputs
        .iter()
        .enumerate()
        .filter_map(|(i, (_, ty))| matches!(ty, Type::View(_, true)).then_some(i))
        .collect()
}

pub(crate) fn import(text: &str) -> Result<Function> {
    let (mut f, frame) = crate::parse::interface(text)?;
    boundary(&f)?;
    match (writable(&f).as_slice(), frame) {
        ([], None) => {}
        ([dest], Some(expr)) => {
            let (_, effect) = declaration(&f, &expr)?;
            if effect.place != *dest {
                return Err("change target differs from writable argument".into());
            }
        }
        _ => return Err("declare a prefix frame for the single writable slice".into()),
    }
    f.specification = Specification::Imported(text.to_owned());
    Ok(f)
}

#[derive(Debug)]
pub(crate) struct Frame {
    pub place: usize,
    pub hi: Term,
}

pub(crate) fn policy(f: &Function, inputs: &[Type], result: ResultType) -> Result<Contract> {
    let names = f.inputs.iter().map(|(n, _)| n.clone()).collect();
    validate_terms(f, names, inputs, result, BTreeSet::new(), BTreeSet::new())
}

pub(crate) fn declaration(f: &Function, frame: &Expr) -> Result<(Contract, Frame)> {
    let inputs: Vec<_> = f.inputs.iter().map(|(_, ty)| *ty).collect();
    let contract = policy(f, &inputs, f.result)?;
    let effect = checked_frame(&contract, &inputs, f.result, frame)?;
    Ok((contract, effect))
}

fn checked_frame(
    contract: &Contract,
    inputs: &[Type],
    result: ResultType,
    frame: &Expr,
) -> Result<Frame> {
    let mut scope = Scope {
        hidden: BTreeSet::new(),
        elements: BTreeSet::new(),
        args: contract
            .names
            .iter()
            .cloned()
            .enumerate()
            .map(|(i, n)| (n, i))
            .collect(),
        inputs,
        result,
        names: Vec::new(),
        post: false,
        expanded: 0,
    };
    let Kind::Range(root, Some(lo), Some(hi)) = &frame.kind else {
        return Err("expected an explicit output range".into());
    };
    let target = scope.term(root, false)?;
    let Node::Input(place) = target.node else {
        return Err("expected an output slice".into());
    };
    let hi = scope.term(hi, false)?;
    if !matches!(target.ty, Type::View(_, true))
        || !hi.ty.number()
        || hi.ty.signed()
        || !matches!(lo.kind, Kind::Number(0, Unit::WORD, _))
    {
        return Err("expected a prefix of a writable slice".into());
    }
    Ok(Frame { place, hi })
}

impl<'a> Scope<'a> {
    fn clauses(&mut self, xs: &'a [Expr]) -> Result<Vec<Term>> {
        xs.iter()
            .map(|x| {
                let t = self.term(x, false)?;
                if t.ty != Type::Bool {
                    return Err(format!("line {}: contract must be a proposition", x.line));
                }
                Ok(t)
            })
            .collect()
    }
    fn input(&mut self, i: usize, line: usize) -> Result<(Type, Node)> {
        if self.hidden.contains(&i) {
            return Err(format!(
                "line {line}: a contract cannot inspect a sealed field"
            ));
        }
        let ty = match self.inputs[i] {
            Type::Edit(u) | Type::Buffer(u) => Type::View(u, false),
            ty => ty,
        };
        if !self.elements.contains(&i) {
            return Ok((ty, Node::Input(i)));
        }
        let Type::View(unit, _) = ty else {
            return Err(format!("line {line}: expected an indexed loan"));
        };
        if !unit.value_type().scalar() {
            return Err(format!(
                "line {line}: only scalar element loans are supported in contracts"
            ));
        }
        let view = Term {
            ty,
            line,
            node: Node::Input(i),
        };
        let zero = Term {
            ty: WORD,
            line,
            node: Node::Literal(0),
        };
        self.expanded += 2;
        Ok((
            unit.value_type(),
            Node::Index(Box::new(view), Box::new(zero)),
        ))
    }
    fn term(&mut self, x: &'a Expr, entry: bool) -> Result<Term> {
        let error = |m: &str| format!("line {}: {m}", x.line);
        let start = self.expanded;
        self.expanded += 1;
        let (ty, node) = match &x.kind {
            Kind::Bytes(_) => return Err(error("static byte views are unsupported in contracts")),
            Kind::Number(n, unit, _) => (Type::Number(*unit), Node::Literal(*n)),
            Kind::Truth(p) => (Type::Bool, Node::Literal(u64::from(*p))),
            Kind::Name(n) if n == "result" && self.post && !entry => (
                self.result
                    .value()
                    .ok_or_else(|| error("function has no value result"))?,
                Node::Result,
            ),
            Kind::Name(n) if n == "error" && self.post && !entry && self.result.fails() => {
                (WORD, Node::Error)
            }
            Kind::Name(_) | Kind::Field(..) => {
                let n = x.path().ok_or_else(|| error("expected a named field"))?;
                if let Some(&i) = self.args.get(n.as_str()) {
                    self.input(i, x.line)?
                } else if let Some(i) = self.names.iter().position(|p| *p == n) {
                    (WORD, Node::Bound(i))
                } else {
                    return Err(error(&format!("unknown contract name '{n}'")));
                }
            }
            Kind::Length(child) => {
                let v = self.term(child, entry)?;
                if !matches!(v.ty, Type::View(..)) {
                    return Err(error("length needs a slice"));
                }
                (WORD, Node::Length(Box::new(v)))
            }
            Kind::Index(child, index, field) => {
                let v = self.term(child, entry)?;
                let i = self.term(index, entry)?;
                let Type::View(u, _) = v.ty else {
                    return Err(error("index needs a slice"));
                };
                if !i.ty.number() || i.ty.signed() {
                    return Err(error("contract index needs an unsigned integer"));
                }
                if !u.value_type().scalar() {
                    return Err(error(
                        "record projections are not yet supported in contracts",
                    ));
                }
                if let Some(field) = field {
                    if u != Unit::BYTE || !field.unit.integer() {
                        return Err(error("byte access needs a byte slice and an integer"));
                    }
                    let words = field.unit.width();
                    self.expanded = start + (self.expanded - start + 8) * words;
                    if self.expanded > 131072 {
                        return Err(error("expanded contract is too large"));
                    }
                    return Ok(Term::integer(v, i, *field, x.line));
                }
                (u.value_type(), Node::Index(Box::new(v), Box::new(i)))
            }
            Kind::Zeros(op, child) => {
                let word = self.term(child, entry)?;
                if !word.ty.number() {
                    return Err(error(&format!("{} needs an unsigned integer", op.name())));
                }
                (WORD, Node::Zeros(*op, Box::new(word)))
            }
            Kind::Not(child) => {
                let a = self.term(child, entry)?;
                if a.ty == Type::Bool {
                    (Type::Bool, Node::Not(Box::new(a)))
                } else if a.ty.number() {
                    let ty = if a.ty.signed() {
                        Type::Number(Unit::I64)
                    } else {
                        WORD
                    };
                    (ty, Node::Complement(Box::new(a)))
                } else {
                    return Err(error("negation needs a proposition or an integer"));
                }
            }
            Kind::Neg(child) => {
                let a = self.term(child, entry)?;
                if !a.ty.signed() {
                    return Err(error("unary minus needs a signed integer"));
                }
                let ty = Type::Number(Unit::I64);
                let zero = Term {
                    ty,
                    node: Node::Literal(0),
                    line: x.line,
                };
                (ty, Node::Signed(Binary::Sub, Box::new(zero), Box::new(a)))
            }
            Kind::Cast(unit, child) => {
                let a = self.term(child, entry)?;
                if !a.ty.number() {
                    return Err(error("integer cast needs an integer operand"));
                }
                (Type::Number(*unit), Node::Cast(Box::new(a)))
            }
            Kind::Binary(op, l, r) => {
                use Binary::*;
                let a = self.term(l, entry)?;
                let b = self.term(r, entry)?;
                let unit = match (a.ty, b.ty) {
                    (Type::Number(left), Type::Number(right)) => {
                        crate::values::operand_unit(*op, (l, left), (r, right))
                    }
                    _ => None,
                };
                let nums = unit.is_some();
                let bools = a.ty == Type::Bool && b.ty == Type::Bool;
                let ty = match op {
                    Eq | Ne if nums || bools => Type::Bool,
                    Lt | Le | Gt | Ge if nums => Type::Bool,
                    And | Or if bools => Type::Bool,
                    Word(_) | Add | Sub | Mul | Div | Mod | Shl | Shr | Band | Bor | Xor
                        if nums =>
                    {
                        Type::Number(unit.unwrap())
                    }
                    _ => return Err(error("ill-typed contract operands")),
                };
                let node = if unit == Some(Unit::I64) {
                    Node::Signed
                } else {
                    Node::Binary
                };
                (ty, node(*op, Box::new(a), Box::new(b)))
            }
            Kind::Call(name, types, args, false)
                if types.is_empty() && name == "old" && args.len() == 1 && self.post && !entry =>
            {
                let a = self.term(&args[0], true)?;
                if !a.ty.scalar() {
                    return Err(error("snapshot a scalar or indexed value"));
                }
                (a.ty, Node::Old(Box::new(a)))
            }
            Kind::Forall(var, l, h, body) if !entry => {
                if matches!(var.as_str(), "result" | "error")
                    || self.args.contains_key(var.as_str())
                    || self.names.contains(&var.as_str())
                {
                    return Err(error("quantified name is already in scope"));
                }
                let a = self.term(l, entry)?;
                let b = self.term(h, entry)?;
                self.names.push(var);
                let body = self.term(body, entry)?;
                self.names.pop();
                if !a.ty.number()
                    || !b.ty.number()
                    || a.ty.signed()
                    || b.ty.signed()
                    || body.ty != Type::Bool
                {
                    return Err(error("expected unsigned bounds and a proposition"));
                }
                (
                    Type::Bool,
                    Node::Forall(var.clone(), Box::new(a), Box::new(b), Box::new(body)),
                )
            }
            _ => return Err(error("unsupported or effectful expression in contract")),
        };
        Ok(Term {
            ty,
            line: x.line,
            node,
        })
    }
}

pub(crate) fn same(a: &Term, b: &Term) -> bool {
    if a.ty != b.ty {
        return false;
    }
    match (&a.node, &b.node) {
        (Node::Literal(i), Node::Literal(j)) => i == j,
        (Node::Input(i), Node::Input(j)) => i == j,
        (Node::Length(a), Node::Length(b)) => same(a, b),
        (Node::Zeros(op, x), Node::Zeros(other, y)) => op == other && same(x, y),
        (Node::Index(v, i), Node::Index(w, j)) => same(v, w) && same(i, j),
        (Node::Packed(a, i, order, width), Node::Packed(b, j, other, size)) => {
            order == other && width == size && same(a, b) && same(i, j)
        }
        (Node::Cast(x), Node::Cast(y)) | (Node::Complement(x), Node::Complement(y)) => same(x, y),
        (Node::Signed(op, x, y), Node::Signed(other, u, v))
        | (Node::Binary(op, x, y), Node::Binary(other, u, v)) => {
            op == other && same(x, u) && same(y, v)
        }
        _ => false,
    }
}

pub(crate) fn forward_offset(index: &Term) -> Option<&Term> {
    let Node::Binary(Binary::Add, a, b) = &index.node else {
        return None;
    };
    let offset = match (&a.node, &b.node) {
        (Node::Bound(0), _) => b,
        (_, Node::Bound(0)) => a,
        _ => return None,
    };
    match &offset.node {
        Node::Input(_) if offset.ty.number() => Some(offset),
        Node::Literal(_) | Node::Length(_) => Some(offset),
        _ => None,
    }
}

fn complementary(a: &Term, b: &Term) -> bool {
    use Binary::*;
    match (&a.node, &b.node) {
        (Node::Not(v), _) => same(v, b),
        (_, Node::Not(v)) => same(a, v),
        (Node::Binary(x, l, r), Node::Binary(y, u, v)) => {
            let (direct, reversed) = match x {
                Eq => (Ne, Ne),
                Ne => (Eq, Eq),
                Lt => (Ge, Le),
                Le => (Gt, Lt),
                Gt => (Le, Ge),
                Ge => (Lt, Gt),
                _ => return false,
            };
            *y == direct && same(l, u) && same(r, v) || *y == reversed && same(l, v) && same(r, u)
        }
        _ => false,
    }
}

fn consequences(term: &Term, contract: &Contract) -> Vec<String> {
    let implication = |test: &Term, clause: &Term| {
        format!(
            "{} ==> {}",
            test.display(contract),
            clause.display(contract)
        )
    };
    if let Node::Binary(Binary::Or, a, b) = &term.node {
        if let Node::Not(test) = &a.node {
            if !matches!(test.node, Node::Forall(..)) {
                return vec![implication(test, b)];
            }
        }
        if let (Node::Binary(Binary::And, x, yes), Node::Binary(Binary::And, y, no)) =
            (&a.node, &b.node)
        {
            if complementary(x, y) {
                return vec![implication(x, yes), implication(y, no)];
            }
        }
    }
    vec![term.display(contract)]
}

fn operation(op: Binary) -> (&'static str, u8) {
    use Binary::*;
    match op {
        Or => ("||", 1),
        And => ("&&", 2),
        Eq => ("==", 3),
        Ne => ("!=", 3),
        Lt => ("<", 3),
        Le => ("<=", 3),
        Gt => (">", 3),
        Ge => (">=", 3),
        Bor => ("|", 4),
        Xor => ("^", 5),
        Band => ("&", 6),
        Shl => ("<<", 7),
        Shr => (">>", 7),
        Add => ("+", 8),
        Sub => ("-", 8),
        Mul => ("*", 9),
        Div => ("/", 9),
        Mod => ("%", 9),
        Word(method) => (method.name(), 11),
    }
}

impl Term {
    fn integer(input: Term, index: Term, field: ByteField, line: usize) -> Term {
        let width = field.unit.width();
        let word = |node| Term {
            ty: WORD,
            line,
            node,
        };
        let n = |x: usize| word(Node::Literal(x as u64));
        let pair = |op, a, b| word(Node::Binary(op, Box::new(a), Box::new(b)));
        let mut result = (0..width)
            .map(|i| {
                let at = if i == 0 {
                    index.clone()
                } else {
                    pair(Binary::Add, index.clone(), n(i))
                };
                let byte = Term {
                    ty: Type::Number(Unit::BYTE),
                    line,
                    node: Node::Index(Box::new(input.clone()), Box::new(at)),
                };
                let shift = match field.order {
                    Endian::Little => i,
                    Endian::Big => width - i - 1,
                } * 8;
                if shift == 0 {
                    byte
                } else {
                    pair(Binary::Shl, byte, n(shift))
                }
            })
            .reduce(|a, b| pair(Binary::Bor, a, b))
            .unwrap();
        if field.unit.signed() {
            Term {
                ty: Type::Number(field.unit),
                node: Node::Cast(Box::new(result)),
                line,
            }
        } else {
            result.ty = Type::Number(field.unit);
            result
        }
    }

    fn render<'a>(&'a self, g: &Contract, bindings: &mut Vec<&'a str>, floor: u8) -> String {
        match &self.node {
            Node::Literal(n) if self.ty == Type::Bool => (*n != 0).to_string(),
            Node::Literal(n) if self.ty.signed() => {
                let value = *n as i64;
                if value < 0 && floor > 10 {
                    format!("({value})")
                } else {
                    value.to_string()
                }
            }
            Node::Literal(n) => n.to_string(),
            Node::Input(i) if self.ty.signed() && self.ty != Type::Number(Unit::I64) => {
                format!("({} as {})", g.names[*i], integer_name(self.ty))
            }
            Node::Input(i) => g.names[*i].clone(),
            Node::Bound(i) => bindings[*i].into(),
            Node::Error if matches!(g.result, ResultType::Fallible(_)) => "result.1".into(),
            Node::Result if matches!(g.result, ResultType::Fallible(_)) => "result.0".into(),
            Node::Result | Node::Error => "result".into(),
            Node::Index(v, i) => format!(
                "{}[{}]",
                v.render(g, bindings, 11),
                i.render(g, bindings, 0)
            ),
            Node::Packed(v, i, order, width) => {
                let endian = if *order == Endian::Little { "le" } else { "be" };
                format!(
                    "{}[{}: {endian} u{}]",
                    v.render(g, bindings, 11),
                    i.render(g, bindings, 0),
                    8 * width
                )
            }
            Node::Length(v) => format!("{}.len()", v.render(g, bindings, 11)),
            Node::Zeros(op, v) => format!("{}.{}()", v.render(g, bindings, 11), op.name()),
            Node::Not(v) => format!("!{}", v.render(g, bindings, 10)),
            Node::Old(v) => format!("old({})", v.render(g, bindings, 0)),
            Node::Cast(value) => format!(
                "({} as {})",
                value.render(g, bindings, 11),
                integer_name(self.ty)
            ),
            Node::Complement(value) => format!("(!({}))", value.render(g, bindings, 0)),
            Node::Signed(Binary::Sub, l, r) if matches!(l.node, Node::Literal(0)) => {
                let text = format!("-({})", r.render(g, bindings, 0));
                if floor > 10 {
                    format!("({text})")
                } else {
                    text
                }
            }
            Node::Signed(op, l, r) | Node::Binary(op, l, r) => {
                let (name, prec) = operation(*op);
                let receiver = l.render(g, bindings, prec);
                let text = match op {
                    Binary::Word(_) => format!("{receiver}.{name}({})", r.render(g, bindings, 0)),
                    _ => format!("{receiver} {name} {}", r.render(g, bindings, prec + 1)),
                };
                if prec < floor {
                    format!("({text})")
                } else {
                    text
                }
            }
            Node::Forall(n, lo, hi, test) => {
                let l = lo.render(g, bindings, 0);
                let h = hi.render(g, bindings, 0);
                bindings.push(n.as_str());
                let body = test.render(g, bindings, 0);
                bindings.pop();
                let text = format!("forall {n} in {l}..{h}: {body}");
                if floor > 0 {
                    format!("({text})")
                } else {
                    text
                }
            }
        }
    }
    pub(crate) fn at(&self, g: &Contract, var: &str) -> String {
        self.render(g, &mut vec![var], 0)
    }
    pub fn display(&self, g: &Contract) -> String {
        self.render(g, &mut Vec::new(), 0)
    }
}

fn integer_name(ty: Type) -> String {
    let Type::Number(u) = ty else { unreachable!() };
    format!("{}{}", if u.signed() { "i" } else { "u" }, u.width() * 8)
}

pub(crate) fn page_type(t: Type) -> Result<String> {
    match t {
        Type::Number(Unit::WORD) => Ok("usize".into()),
        Type::Number(_) => Ok(integer_name(t)),
        Type::View(u, _) if !u.integer() => Err("element needs a layout-aware receiver".into()),
        Type::View(u, w) => Ok(format!(
            "&{}[{}]",
            if w { "mut " } else { "" },
            integer_name(Type::Number(u))
        )),
        _ => Err("type outside the independent page subset".into()),
    }
}

fn input_type(public: bool, name: &str, ty: Type, pre: &mut Vec<String>) -> Result<String> {
    match ty {
        Type::Number(u) if !public && u.unsigned() && u != Unit::WORD => {
            pre.push(format!("{name} <= {}", ty.maximum()));
            page_type(WORD)
        }
        Type::Number(u) if u.signed() && u != Unit::I64 => page_type(Type::Number(Unit::INT)),
        _ => page_type(ty),
    }
}

fn write_clauses(decl: &mut String, kind: &str, terms: impl Iterator<Item = String>) {
    let mut column = 0;
    for (i, text) in terms.enumerate() {
        let head = if i == 0 {
            format!("\n    {kind} ")
        } else if column + text.len() + 2 > 75 || text.starts_with("forall ") {
            ",\n        ".into()
        } else {
            ", ".into()
        };
        if let Some((_, rest)) = head.split_once('\n') {
            column = rest.len();
        } else {
            column += head.len();
        }
        write!(decl, "{head}{text}").unwrap();
        column += text.len();
    }
}

pub fn page(g: &Graph, stack: u64) -> Result<String> {
    render_page(g, g.symbol(), stack, false, &[])
}

pub fn exact_result(g: &Graph, stack: u64) -> Result<String> {
    render_page(g, g.symbol(), stack, true, &[])
}

pub fn program_page(m: &Module, id: usize, stack: u64) -> Result<String> {
    let g = m.graphs.get(id).ok_or("unknown function")?;
    if g.sig.public && exact::predicate::eligible(g) {
        return exact::predicate::derive(m, g, g.symbol(), crate::calling::Abi::Fields, stack, &[])
            .map_err(str::to_owned);
    }
    render_page(g, g.symbol(), stack, true, &m.graphs)
}

fn local_symbol(g: &Graph, symbol: &str, exact: bool) -> bool {
    let label = if exact {
        g.retained_entry()
    } else {
        g.local_entry()
    };
    label.as_deref() == Some(symbol)
}

pub fn entry(m: &Module, id: usize, symbol: &str, exact: bool) -> Result<String> {
    entry_with_abi(m, id, symbol, exact, crate::calling::Abi::Fields)
}

pub fn entry_with_abi(
    m: &Module,
    id: usize,
    symbol: &str,
    exact: bool,
    abi: crate::calling::Abi,
) -> Result<String> {
    entry_proposal(m, id, symbol, exact, abi, &[])
}

pub fn entry_proposal(
    m: &Module,
    id: usize,
    symbol: &str,
    exact: bool,
    abi: crate::calling::Abi,
    fixed: &[String],
) -> Result<String> {
    let g = m.graphs.get(id).ok_or("unknown function")?;
    let worker = g.sig.public && g.contract.selected.is_none() && symbol == g.body_symbol();
    if symbol != g.symbol() && !worker && !local_symbol(g, symbol, exact) {
        return Err("unexpected contract symbol".into());
    }
    if !fixed.is_empty() {
        if !exact || !exact::predicate::eligible(g) {
            return Err("--specialize needs a predicate with unsigned inputs".into());
        }
        return exact::predicate::derive(m, g, symbol, abi, 0, fixed).map_err(str::to_owned);
    }
    if exact && g.record_signature() {
        return exact::boundary::derive(m, g, symbol, abi).map_err(str::to_owned);
    }
    if exact && exact::predicate::eligible(g) {
        return exact::predicate::derive(m, g, symbol, abi, 0, &[]).map_err(str::to_owned);
    }
    render_page(g, symbol, 0, exact, &m.graphs)
}

pub fn chain(m: &Module, first: usize, second: usize) -> Result<String> {
    let a = m.graphs.get(first).ok_or("unknown first stage")?;
    let b = m.graphs.get(second).ok_or("unknown second stage")?;
    if a.contract.selected.is_some() || b.contract.selected.is_some() {
        return Err("a selected declaration cannot be strengthened".into());
    }
    let extra = exact::chain(a, b)?;
    let data = a.contract.names.first().ok_or("missing slice name")?;
    let mut name = String::from("output");
    while m.find(&name).is_some() || &name == data {
        name.push('_');
    }
    let mut decl = format!(
        "{}\nfn {name}({data}: &mut [u8]) -> usize\n    stack 0",
        extra.definition
    );
    write_clauses(&mut decl, "ensures", extra.clauses.into_iter());
    decl.push_str(";\n");
    Ok(decl)
}

fn render_page(
    g: &Graph,
    symbol: &str,
    stack: u64,
    exact: bool,
    functions: &[Graph],
) -> Result<String> {
    if exact && g.contract.selected.is_some() {
        return Err("a selected declaration cannot be strengthened".into());
    }
    let extra = if exact && matches!(g.data, StaticData::Local(_)) {
        exact::classifier::derive(g, symbol, functions)
            .ok_or("exact result with static byte storage needs 1 to 48 literal comparisons with a common length (1, 2, 4 or 8 bytes), one mask and constant usize results")?
    } else {
        let extra = if exact {
            exact::clauses(g, functions)?
        } else {
            exact::Derived::default()
        };
        g.require_plain_image()?;
        extra
    };
    if let Some(claim) = &g.contract.selected {
        if claim.stack != Some(stack) {
            return Err("cannot override a selected stack condition".into());
        }
        return Ok(claim.text.clone());
    }
    if g.sig.effects != Effects::Pure
        || !g.sig.public && !local_symbol(g, symbol, exact)
        || (g.contract.post.is_empty() && extra.clauses.is_empty())
    {
        return Err("expected a pure operation with a postcondition".into());
    }
    let result = match g.sig.result {
        ResultType::Value(Type::Bool) if exact => "bool".into(),
        ResultType::Value(ty) => page_type(ty)?,
        ResultType::Fallible(Type::Number(u)) if g.signed_signature() => {
            format!("({}, error)", page_type(Type::Number(u))?)
        }
        ResultType::Fallible(WORD) if g.word_signature() => "(usize, error)".into(),
        ResultType::Status if g.exact_signature(exact) => "error".into(),
        _ => return Err("unsupported public result".into()),
    };
    let mut pre = Vec::new();
    let args = g
        .sig
        .inputs
        .iter()
        .enumerate()
        .map(|(i, &ty)| {
            let name = &g.places[i].name;
            let ty = input_type(g.sig.public, name, ty, &mut pre)?;
            Ok(format!("{name}: {ty}"))
        })
        .collect::<Result<Vec<_>>>()?;
    let mut decl = format!(
        "{}fn {symbol}({}) -> {result}\n    stack {stack}",
        extra.definition,
        args.join(", ")
    );
    pre.extend(g.contract.pre.iter().map(|term| term.display(&g.contract)));
    let mut post: Vec<_> = g
        .contract
        .post
        .iter()
        .flat_map(|term| consequences(term, &g.contract))
        .collect();
    for goal in extra.clauses {
        if !post.contains(&goal) {
            post.push(goal);
        }
    }
    write_clauses(&mut decl, "requires", pre.into_iter());
    write_clauses(&mut decl, "ensures", post.into_iter());
    decl.push_str(";\n");
    Ok(decl)
}
