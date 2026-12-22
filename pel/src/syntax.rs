use crate::Res;

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Id(String),
    Num(i128),
    Sym(&'static str),
    Life(String),
    Str(String),
    End,
}

const SYMBOLS: [&str; 38] = [
    "<==>", "==>", "<<", ">>", "^", "&&", "||", "==", "!=", "<=", ">=", "->", "=>", "::", "..", "(", ")", "{", "}",
    "[", "]", "<", ">", "+", "-", "*", "/", "%", "!", "=", ",", ";", ":", "&", ".", "|", "_", "?",
];

const KEYWORDS: [&str; 29] = [
    "import", "pub", "fn", "spec", "proof", "trust", "enum", "let", "mut", "if", "else", "while", "invariant",
    "decreases", "requires", "ensures", "return", "assert", "match", "forall", "exists", "in",
    "as", "true", "false", "old", "bool", "break", "choose",
];

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    Name(String, Option<String>),
    Slice(bool, String, Option<String>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub line: u32,
    pub kind: ExprKind,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Num(i128),
    Bool(bool),
    Var(String),
    Old(String),
    Len(Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Bin(&'static str, Box<Expr>, Box<Expr>),
    Cast(Box<Expr>, String),
    Part(String, Box<Expr>, Box<Expr>, bool),
    Call(String, Vec<Expr>),
    Make(String, String, Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<(Pattern, Expr)>),
    Quant(bool, String, Box<Expr>, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Pattern {
    pub of: String,
    pub variant: String,
    pub binds: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Stmt {
    pub line: u32,
    pub kind: StmtKind,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StmtKind<B = Stmt> {
    Let(bool, String, Option<String>, Expr),
    Assign(String, Expr),
    Store(String, Expr, Expr),
    If(Expr, Vec<B>, Vec<B>),
    While(Expr, Vec<Expr>, Expr, Vec<B>),
    Match(Expr, Vec<(Pattern, Vec<B>)>),
    Return(Expr),
    ReturnUnit,
    Assert(Expr),
    Call(String, Vec<Expr>),
    Break,
    Array(String, usize, bool),
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumDef {
    pub line: u32,
    pub name: String,
    pub life: Option<String>,
    pub variants: Vec<(String, Vec<Type>)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeDef {
    pub line: u32,
    pub name: String,
    pub params: Vec<String>,
    pub variants: Vec<(String, Vec<String>)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SpecDef {
    pub line: u32,
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub result: String,
    pub measure: Option<Expr>,
    pub body: Expr,
    pub opaque: bool,
    pub tparams: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Check {
    Signed(&'static str),
    SignedFit(&'static str),
    Bounds(String),
    Separate(String, String),
    Layout(String),
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct CallRef {
    pub line: u32,
    pub function: String,
    pub index: usize,
    pub position: usize,
    pub argument: String,
    pub write: bool,
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Passing {
    Value,
    Slice(bool),
}

impl CallRef {
    pub(crate) fn check(&self, expected: Passing) -> Res<()> {
        if expected == Passing::Slice(self.write) {
            return Ok(());
        }
        let (kind, prefix) = match expected {
            Passing::Value => ("a value", ""),
            Passing::Slice(false) => ("&", "&"),
            Passing::Slice(true) => ("&mut", "&mut "),
        };
        Err(format!("line {}: {} takes argument {} as {kind}; write {prefix}{}", self.line, self.function, self.position, self.argument))
    }
}

pub(crate) fn written_ref(refs: &[CallRef], f: &str, index: usize, line: u32, x: &str) -> Option<bool> {
    refs.iter().filter(|r| r.line == line && r.function == f && r.index == index && r.argument == x)
        .map(|r| r.write).reduce(|a, b| a || b)
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnDef {
    pub line: u32,
    pub name: String,
    pub public: bool,
    pub ghost: bool,
    pub trusted: bool,
    pub given: Option<String>,
    pub door: Option<(String, Option<String>)>,
    pub conv: Option<String>,
    pub params: Vec<(String, Type)>,
    pub result: Option<(String, Type)>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub measure: Option<Expr>,
    pub within: Option<Expr>,
    pub reads: Option<(Expr, Expr)>,
    pub writes: bool,
    pub diverges: bool,
    pub unbounded: bool,
    pub sys: bool,
    pub stderr: bool,
    pub views: Vec<(String, u8, String)>,
    pub nonnull: Vec<String>,
    pub orders: Vec<(String, String)>,
    pub(crate) throughout: Vec<crate::observation::Watch>,
    pub uses: Vec<String>,
    pub proof_scope: Option<Vec<String>>,
    pub stack: Option<usize>,
    pub body: Option<Vec<Stmt>>,
    pub names: Vec<(String, usize)>,
    pub checks: Vec<(u32, Check)>,
    pub(crate) storage_paths: Vec<(String, String)>,
    pub(crate) call_refs: Vec<CallRef>,
    pub(crate) signed_abi: Option<crate::signed::Signature>,
    pub free: Vec<(String, Option<Expr>)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    Import(u32, String, String),
    Enum(EnumDef),
    Type(TypeDef),
    Spec(SpecDef),
    Fn(FnDef),
}

pub(crate) fn given_files(src: &str) -> Vec<String> {
    let Ok(tokens) = lex(src) else { return vec![] };
    tokens.windows(2).filter_map(|pair| {
        let Tok::Str(path) = &pair[1].0 else { return None };
        match &pair[0].0 {
            Tok::Sym("=") => Some(path.clone()),
            Tok::Id(s) if s == "by" || s == "with" => Some(path.clone()),
            _ => None,
        }
    }).collect()
}

fn lex(src: &str) -> Res<Vec<(Tok, u32)>> {
    let mut out = vec![];
    for (n, text) in src.lines().enumerate() {
        let line = n as u32 + 1;
        let mut rest = text;
        loop {
            rest = rest.trim_start();
            if rest.is_empty() || rest.starts_with("//") {
                break;
            }
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
            let end = rest.find(|c| !word(c)).unwrap_or(rest.len());
            if end > 0 && rest[..end] != *"_" {
                let text = &rest[..end];
                if text.starts_with("pel__record_") || text.starts_with("pel__field_") || text.starts_with("pel__view_") {
                    return Err(format!("line {line}: {text} is reserved for owner records"));
                }
                if text.starts_with("pel__origin_") || own::internal(text) {
                    return Err(format!("line {line}: {text} is reserved for ownership"));
                }
                let digits = |t: &str| t.len() - t.trim_start_matches(|c: char| c.is_ascii_digit()).len();
                let after = &rest[end..];
                if text.bytes().all(|c| c.is_ascii_digit()) && after.starts_with('.') && digits(&after[1..]) > 0 {
                    let mut len = end + 1 + digits(&after[1..]);
                    let tail = &rest[len..];
                    if tail.starts_with('e') {
                        let sign = usize::from(tail[1..].starts_with('-'));
                        let more = digits(&tail[1 + sign..]);
                        if more > 0 {
                            len += 1 + sign + more;
                        }
                    }
                    let value: f64 = rest[..len].parse().map_err(|_| format!("line {line}: bad number {}", &rest[..len]))?;
                    out.push((Tok::Num(value.to_bits() as i128), line));
                    out.push((Tok::Id("as".into()), line));
                    out.push((Tok::Id("f64".into()), line));
                    rest = &rest[len..];
                    continue;
                }
                out.push(if text.starts_with(|c: char| c.is_ascii_digit()) {
                    let clean = text.replace('_', "");
                    let value = match clean.strip_prefix("0x") {
                        Some(hex) => i128::from_str_radix(hex, 16),
                        None => clean.parse(),
                    };
                    (Tok::Num(value.map_err(|_| format!("line {line}: bad number {text}"))?), line)
                } else {
                    (Tok::Id(text.into()), line)
                });
                rest = &rest[end..];
            } else if let Some(tail) = rest.strip_prefix('"') {
                let mut escaped = false;
                let end = tail.char_indices().find(|(_, c)| {
                    let done = *c == '"' && !escaped;
                    escaped = *c == '\\' && !escaped;
                    done
                }).map(|(i, _)| i);
                let Some(end) = end else {
                    return Err(format!("line {line}: unterminated string"));
                };
                out.push((Tok::Str(tail[..end].into()), line));
                rest = &tail[end + 1..];
            } else if let Some(tail) = rest.strip_prefix('\'') {
                let end = tail.find(|c| !word(c)).unwrap_or(tail.len());
                out.push((Tok::Life(tail[..end].into()), line));
                rest = &tail[end..];
            } else if let Some(s) = SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
                out.push((Tok::Sym(s), line));
                rest = &rest[s.len()..];
            } else {
                return Err(format!("line {line}: unexpected input: {rest}"));
            }
        }
    }
    let last = out.last().map_or(1, |t| t.1);
    out.push((Tok::End, last));
    Ok(out)
}

thread_local! {
    static TPARAMS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(vec![]) };
    static OWNER: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
    static LABELS: std::cell::RefCell<Labels> = std::cell::RefCell::new(Default::default());
}

type Labels = std::collections::HashMap<(String, &'static str, u32, usize), String>;

pub fn label(f: &str, kind: &'static str, line: u32, index: usize) -> Option<String> {
    LABELS.with(|l| l.borrow().get(&(f.to_string(), kind, line, index)).cloned())
}

fn set_label(kind: &'static str, line: u32, index: usize, name: String) {
    let f = OWNER.with(|o| o.borrow().clone());
    LABELS.with(|l| l.borrow_mut().insert((f, kind, line, index), name));
}

thread_local! {
    static NESTED: std::cell::RefCell<Vec<(String, String)>> = const { std::cell::RefCell::new(vec![]) };
}

fn nested(e: &Expr, names: &[(String, String)]) -> Expr {
    if names.is_empty() {
        return e.clone();
    }
    let swap = |v: &str| -> Option<String> {
        names.iter().find_map(|(x, path)| match v.strip_prefix(x.as_str()) {
            Some("") => Some(path.clone()),
            Some(rest) if rest.starts_with('.') => Some(format!("{path}{rest}")),
            _ => None,
        })
    };
    crate::lower::rebuild(e, &|x| match &x.kind {
        ExprKind::Var(v) => swap(v).map(|n| Expr { line: x.line, kind: ExprKind::Var(n) }),
        ExprKind::Old(v) => swap(v).map(|n| Expr { line: x.line, kind: ExprKind::Old(n) }),
        _ => None,
    })
}

#[path = "arena.rs"]
mod arena;
#[path = "descriptor.rs"]
pub(crate) mod descriptor;
#[path = "initialized.rs"]
mod initialized;
#[path = "layout.rs"]
mod layout;
#[path = "loan.rs"]
pub(crate) mod loan;
#[path = "origins.rs"]
mod origins;
#[path = "iteration.rs"]
mod iteration;
#[path = "own.rs"]
pub(crate) mod own;
pub use layout::describe as describe_layouts;
pub(crate) use layout::field_bytes;
#[path = "instance.rs"]
pub(crate) mod instance;
#[path = "inputs.rs"]
pub(crate) mod inputs;

type Tokens = std::sync::Arc<Vec<(Tok, u32)>>;

#[derive(Default)]
pub(crate) struct TokenCache {
    files: std::collections::HashMap<String, Tokens>,
    bytes: usize,
}

thread_local! {
    static TOKEN_CACHE: std::cell::RefCell<Option<TokenCache>> = const { std::cell::RefCell::new(None) };
}

impl TokenCache {
    pub(crate) fn scoped<T>(&mut self, f: impl FnOnce() -> T) -> T {
        let saved = TOKEN_CACHE.replace(Some(std::mem::take(self)));
        let result = f();
        *self = TOKEN_CACHE.replace(saved).unwrap_or_default();
        result
    }

    fn remember(&mut self, text: &str, tokens: &Tokens) {
        const LIMIT: usize = 16 << 20;
        let mut cost = text.len() + std::mem::size_of::<(Tok, u32)>() * tokens.capacity();
        for (token, _) in tokens.iter() {
            if let Tok::Id(s) | Tok::Life(s) | Tok::Str(s) = token {
                cost += s.capacity();
            }
        }
        if cost > LIMIT {
            return;
        }
        if self.bytes + cost > LIMIT || self.files.len() >= 1024 {
            self.files.clear();
            self.bytes = 0;
        }
        self.bytes += cost;
        self.files.insert(text.to_string(), tokens.clone());
    }
}

fn tokens(src: &str) -> Res<Tokens> {
    TOKEN_CACHE.with_borrow_mut(|slot| {
        if let Some(found) = slot.as_ref().and_then(|cache| cache.files.get(src)) {
            return Ok(found.clone());
        }
        let tokens = std::sync::Arc::new(lex(src)?);
        if let Some(cache) = slot.as_mut() {
            cache.remember(src, &tokens);
        }
        Ok(tokens)
    })
}

struct Parser {
    origins: origins::Parents,
    instance: instance::Instance,
    layouts: layout::Layouts,
    record_views: bool,
    declared_layouts: std::collections::BTreeSet<String>,
    accesses: std::collections::BTreeMap<String, layout::Access>,
    toks: Tokens,
    pos: usize,
    imports: Vec<String>,
    structs: crate::flat::Structs,
    consts: Vec<(String, i128)>,
    owned: Vec<(String, String, u32, bool)>,
    owner_result: Option<(String, String, u32)>,
    value_result: Option<String>,
    call_refs: Vec<CallRef>,
    record_arguments: std::collections::BTreeMap<String, usize>,
}

pub struct Hint {
    pub line: u32,
    pub index: usize,
    pub invariants: Vec<Expr>,
    pub measure: Option<Expr>,
}

#[derive(Clone, Debug)]
pub enum Step {
    Use(String, Vec<Expr>),
    Open(String, Vec<Expr>, Vec<Expr>),
    Case(Expr),
    Take(String, String),
    Witness(Vec<Expr>),
}

#[derive(Clone, Debug)]
pub struct Steps {
    pub line: u32,
    pub at: u32,
    pub steps: Vec<Step>,
}

pub fn steps(src: &str) -> Res<Vec<Steps>> {
    let mut p = Parser::new(src)?;
    let mut out = vec![];
    while *p.peek() != Tok::End {
        let line = p.line();
        p.need("at")?;
        let Tok::Num(at) = p.next() else { return Err(format!("line {line}: expected a line number after at")) };
        let mut entry = Steps { line, at: at as u32, steps: vec![] };
        loop {
            let line = p.line();
            let args = |p: &mut Parser| -> Res<Vec<Expr>> {
                p.need("(")?;
                let mut list = vec![];
                while !p.at(")") {
                    list.push(p.expr()?);
                    if !p.eat(",") {
                        break;
                    }
                }
                p.need(")")?;
                Ok(list)
            };
            if p.eat("use") {
                let kind = match p.next() {
                    Tok::Id(k) => k,
                    _ => return Err(format!("line {line}: after use, write the label of a fact, or requires, invariant, assert or ensures")),
                };
                let mut tag = kind;
                while let Tok::Num(n) = p.peek().clone() {
                    p.next();
                    tag += &format!(" {n}");
                }
                if let Tok::Id(n) = p.peek().clone() {
                    p.next();
                    tag += &format!(" {n}");
                }
                entry.steps.push(Step::Use(tag, args(&mut p)?));
            } else if p.eat("open") {
                let name = p.name()?;
                let list = args(&mut p)?;
                let inner = if p.eat("with") { args(&mut p)? } else { vec![] };
                entry.steps.push(Step::Open(name, list, inner));
            } else if p.eat("case") {
                entry.steps.push(Step::Case(p.expr()?));
            } else if p.eat("witness") {
                entry.steps.push(Step::Witness(args(&mut p)?));
            } else if p.eat("take") {
                let name = p.name()?;
                p.need("from")?;
                let mut tag = match p.next() {
                    Tok::Id(k) => k,
                    _ => return Err(format!("line {line}: after from, write the label of a fact, or requires, invariant, assert or ensures")),
                };
                while let Tok::Num(n) = p.peek().clone() {
                    p.next();
                    tag += &format!(" {n}");
                }
                if let Tok::Id(n) = p.peek().clone() {
                    if !["use", "open", "case", "take", "witness", "at"].contains(&n.as_str()) {
                        p.next();
                        tag += &format!(" {n}");
                    }
                }
                entry.steps.push(Step::Take(name, tag));
            } else {
                break;
            }
            p.eat(";");
        }
        if entry.steps.is_empty() {
            return Err(format!("line {line}: expected use, open, case, take or witness"));
        }
        out.push(entry);
    }
    Ok(out)
}

pub fn missing(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Num(-1))
}

pub fn hints(src: &str) -> Res<Vec<Hint>> {
    let mut p = Parser::new(src)?;
    let mut out = vec![];
    while *p.peek() != Tok::End {
        let line = p.line();
        p.need("loop")?;
        let Tok::Num(index) = p.next() else { return Err(format!("line {line}: expected a loop number")) };
        let mut hint = Hint { line, index: index as usize, invariants: vec![], measure: None };
        loop {
            if p.eat("invariant") {
                hint.invariants.extend(p.clauses()?);
            } else if p.eat("decreases") {
                hint.measure = Some(p.expr()?);
                p.eat(",");
            } else {
                break;
            }
        }
        out.push(hint);
    }
    Ok(out)
}

pub fn changed(body: &[Stmt], deep: bool, out: &mut Vec<(String, Option<Expr>, bool)>) {
    for s in body {
        match &s.kind {
            StmtKind::Assign(x, e) => out.push((x.clone(), Some(e.clone()), deep)),
            StmtKind::Let(_, x, _, _) | StmtKind::Array(x, _, _) => out.push((x.clone(), None, deep)),
            StmtKind::If(_, a, b) => {
                changed(a, deep, out);
                changed(b, deep, out);
            }
            StmtKind::While(_, _, _, b) => changed(b, true, out),
            StmtKind::Match(_, arms) => arms.iter().for_each(|(_, b)| changed(b, deep, out)),
            _ => {}
        }
    }
}

fn steady(e: &Expr, moved: &[(String, Option<Expr>, bool)]) -> bool {
    let fixed = |x: &String| moved.iter().all(|m| &m.0 != x);
    match &e.kind {
        ExprKind::Num(_) => true,
        ExprKind::Var(x) => fixed(x),
        ExprKind::Len(a) => matches!(&a.kind, ExprKind::Var(x) if fixed(x)),
        ExprKind::Bin("+" | "-", a, b) => steady(a, moved) && steady(b, moved),
        _ => false,
    }
}

pub(crate) fn bounds(cond: &Expr, body: &[Stmt]) -> Vec<Expr> {
    let mut moved = vec![];
    changed(body, false, &mut moved);
    let mut out = vec![];
    let mut todo = vec![cond];
    while let Some(c) = todo.pop() {
        match &c.kind {
            ExprKind::Bin("&&", a, b) => todo.extend([&**a, &**b]),
            ExprKind::Bin("<", a, b) => {
                let ExprKind::Var(i) = &a.kind else { continue };
                let steps: Vec<_> = moved.iter().filter(|m| &m.0 == i).collect();
                let by_one = |e: &Expr| match &e.kind {
                    ExprKind::Bin("+", x, y) => matches!(&x.kind, ExprKind::Var(v) if v == i) && matches!(y.kind, ExprKind::Num(1)),
                    _ => false,
                };
                let once = steps.len() == 1 && !steps[0].2 && steps[0].1.as_ref().is_some_and(by_one);
                if once && steady(b, &moved) {
                    out.push(Expr { line: c.line, kind: ExprKind::Bin("<=", a.clone(), b.clone()) });
                }
            }
            _ => {}
        }
    }
    out
}

fn stride(e: &Expr, body: &[Stmt], op: &str) -> Option<i128> {
    let mut all = vec![];
    crate::alias::names(e, &mut all);
    let mut moved = vec![];
    changed(body, false, &mut moved);
    let mut total = 0;
    for v in all.iter().filter(|v| moved.iter().any(|m| &m.0 == *v)) {
        let once = moved.iter().filter(|m| &m.0 == v).count() == 1;
        let step = body.iter().find_map(|s| match &s.kind {
            StmtKind::Assign(x, Expr { kind: ExprKind::Bin(o, a, b), .. }) if x == v && *o == op => match (&a.kind, &b.kind) {
                (ExprKind::Var(y), ExprKind::Num(c)) if y == v && *c > 0 => Some(*c),
                _ => None,
            },
            _ => None,
        });
        total += step.filter(|_| once)?;
    }
    Some(total)
}

fn slack(m: Expr, cond: &Expr, body: &[Stmt]) -> Expr {
    let (up, down) = match &cond.kind {
        ExprKind::Bin("<" | "<=", a, b) => (a, b),
        ExprKind::Bin(">" | ">=", a, b) => (b, a),
        _ => return m,
    };
    let k = match (stride(up, body, "+"), stride(down, body, "-")) {
        (Some(x), Some(y)) if x + y > 1 => x + y - 1,
        _ => return m,
    };
    let ExprKind::Bin("-", hi, lo) = m.kind else { return m };
    let line = cond.line;
    let more = Expr { line, kind: ExprKind::Bin("+", hi, Box::new(Expr { line, kind: ExprKind::Num(k) })) };
    Expr { line, kind: ExprKind::Bin("-", Box::new(more), lo) }
}

pub(crate) fn cast_modulus(ty: &str) -> Option<i128> {
    match ty {
        "u8" => Some(1 << 8),
        "u16" => Some(1 << 16),
        "u32" => Some(1 << 32),
        _ => None,
    }
}

fn countdown(cond: &Expr) -> Option<Expr> {
    let line = cond.line;
    let bare = |e: &Expr| match &e.kind {
        ExprKind::Cast(x, t) if cast_modulus(t).is_none() => (**x).clone(),
        _ => e.clone(),
    };
    let bin = |op: &'static str, a: &Expr, b: &Expr| Expr { line, kind: ExprKind::Bin(op, Box::new(bare(a)), Box::new(bare(b))) };
    let one = Expr { line, kind: ExprKind::Num(1) };
    match &cond.kind {
        ExprKind::Bin("<", a, b) => Some(bin("-", b, a)),
        ExprKind::Bin(">", a, b) => Some(bin("-", a, b)),
        ExprKind::Bin("<=", a, b) => Some(bin("-", &bin("+", b, &one), a)),
        ExprKind::Bin(">=", a, b) => Some(bin("-", &bin("+", a, &one), b)),
        ExprKind::Bin("!=", a, b) if matches!(b.kind, ExprKind::Num(0)) => Some((**a).clone()),
        ExprKind::Bin("&&", a, b) => countdown(a).or_else(|| countdown(b)),
        _ => None,
    }
}

fn fill(body: &mut [Stmt], hints: &[Hint], count: &mut usize, used: &mut Vec<usize>, open: bool) -> Res<()> {
    for s in body {
        match &mut s.kind {
            StmtKind::While(cond, invariants, measure, inner) => {
                *count += 1;
                for h in hints.iter().filter(|h| h.index == *count) {
                    used.push(h.index);
                    invariants.extend(h.invariants.iter().cloned());
                    if let Some(m) = &h.measure {
                        if !missing(measure) {
                            return Err(format!("line {}: loop {} already has decreases", h.line, h.index));
                        }
                        *measure = m.clone();
                    }
                }
                let own = |i: &Expr, v: &Expr| matches!((&i.kind, &v.kind), (ExprKind::Bin("<=", a, _), ExprKind::Bin("<=", b, _)) if matches!((&a.kind, &b.kind), (ExprKind::Var(x), ExprKind::Var(y)) if x == y));
                for g in bounds(cond, inner) {
                    if invariants.iter().all(|i| !own(i, &g)) {
                        invariants.push(g);
                    }
                }
                if missing(measure) {
                    match countdown(cond) {
                        Some(m) => *measure = slack(m, cond, inner),
                        None if open => *measure = Expr { line: s.line, kind: ExprKind::Num(0) },
                        None => return Err(format!("line {}: loop {} needs decreases, in the code or in the hints; a loop that runs while it reads or writes needs `may not return` in the contract of its function", s.line, count)),
                    }
                }
                fill(inner, hints, count, used, open)?;
            }
            StmtKind::If(_, a, b) => {
                fill(a, hints, count, used, open)?;
                fill(b, hints, count, used, open)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn plain(e: &Expr, hard: &mut bool) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Var(_) => true,
        ExprKind::Len(x) => plain(x, hard),
        ExprKind::Index(x, i) => plain(x, hard) && plain(i, hard),
        ExprKind::Bin(op, a, b) => {
            if ["*", "<<"].contains(op) && !matches!((&a.kind, &b.kind), (ExprKind::Num(_), ExprKind::Num(_))) {
                *hard = true;
            }
            ["+", "-", "*", "<<", "/", "%"].contains(op) && plain(a, hard) && plain(b, hard)
        }
        _ => false,
    }
}

fn bounded(body: &mut Vec<Stmt>) {
    let mut at = 0;
    while at < body.len() {
        let line = body[at].line;
        let value = match &mut body[at].kind {
            StmtKind::If(_, a, b) => {
                bounded(a);
                bounded(b);
                None
            }
            StmtKind::While(_, _, _, b) => {
                bounded(b);
                None
            }
            StmtKind::Match(_, arms) => {
                for (_, b) in arms.iter_mut() {
                    bounded(b);
                }
                None
            }
            StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) | StmtKind::Return(e) => Some(e.clone()),
            StmtKind::Store(x, i, _) => {
                let mut hard = false;
                if !matches!(i.kind, ExprKind::Num(_) | ExprKind::Var(_)) && plain(i, &mut hard) {
                    let len = Expr { line, kind: ExprKind::Len(Box::new(Expr { line, kind: ExprKind::Var(x.clone()) })) };
                    let inside = Expr { line, kind: ExprKind::Bin("<", Box::new(i.clone()), Box::new(len)) };
                    body.insert(at, Stmt { line, kind: StmtKind::Assert(inside) });
                    at += 1;
                }
                None
            }
            _ => None,
        };
        if let Some(e) = value {
            let mut hard = false;
            if matches!(e.kind, ExprKind::Bin("+" | "*" | "<<", ..)) && plain(&e, &mut hard) && hard {
                let limit = Expr { line, kind: ExprKind::Num(1 << 64) };
                let fits = Expr { line, kind: ExprKind::Bin("<", Box::new(e), Box::new(limit)) };
                body.insert(at, Stmt { line, kind: StmtKind::Assert(fits) });
                at += 1;
            }
        }
        at += 1;
    }
}

pub fn with_hints(items: &mut [Item], hints: &[Hint]) -> Res<()> {
    let mut count = 0;
    let mut used = vec![];
    for item in items.iter_mut() {
        if let Item::Fn(f) = item {
            if let Some(body) = &mut f.body {
                if std::env::var("PEL_SAFE_ASSERTS").is_ok() && !f.ghost {
                    bounded(body);
                }
                if !f.ghost {
                    crate::flow::hoisted(body);
                }
                fill(body, hints, &mut count, &mut used, f.diverges)?;
                crate::flow::measures(body);
                crate::carry::fixed(&f.params);
                crate::carry::standing(body, &[]);
                crate::carry::frame(body, &[], false, &mut vec![]);
                crate::carry::ranges(body, &mut vec![]);
            }
        }
    }
    match hints.iter().find(|h| !used.contains(&h.index)) {
        Some(h) => Err(format!("line {}: there is no loop {}", h.line, h.index)),
        None => Ok(()),
    }
}

thread_local! {
    static LAYOUTS: std::cell::RefCell<layout::Layouts> = const { std::cell::RefCell::new(layout::Layouts::new()) };
    static VIEWS: std::cell::RefCell<origins::Views> = const { std::cell::RefCell::new(origins::Views::new()) };
    static SHARED: std::cell::RefCell<crate::flat::Structs> = const { std::cell::RefCell::new(vec![]) };
    static CONSTS: std::cell::RefCell<Vec<(String, i128)>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn reset_shared() {
    crate::tags::reset();
    crate::flat::reset();
    LAYOUTS.with(|t| t.borrow_mut().clear());
    SHARED.with(|t| t.borrow_mut().clear());
    VIEWS.with_borrow_mut(origins::Views::clear);
    loan::reset();
    CONSTS.with(|t| t.borrow_mut().clear());
}

pub(crate) struct Declarations {
    views: origins::Views,
    constants: Vec<(String, i128)>,
    types: Vec<TypeDef>,
    specs: crate::poly::Signatures,
    labels: Labels,
}

impl Declarations {
    pub(crate) fn capture(files: &[(String, String, Vec<Item>)]) -> Self {
        let labels = LABELS.with_borrow(|all| {
            if all.is_empty() {
                return Labels::new();
            }
            let names: std::collections::HashSet<_> = files.iter().flat_map(|f| &f.2).filter_map(|i| match i {
                Item::Fn(f) if f.ghost => Some(&f.name),
                _ => None,
            }).collect();
            all.iter().filter(|(key, _)| names.contains(&key.0)).map(|(k, v)| (k.clone(), v.clone())).collect()
        });
        Self {
            views: VIEWS.with_borrow(Clone::clone),
            constants: CONSTS.with_borrow(Clone::clone),
            types: crate::spectype::declared(),
            specs: crate::poly::signatures(),
            labels,
        }
    }

    pub(crate) fn install(&self, files: &[(String, String, Vec<Item>)]) {
        VIEWS.with_borrow_mut(|v| v.clone_from(&self.views));
        CONSTS.with_borrow_mut(|c| c.clone_from(&self.constants));
        LABELS.with_borrow_mut(|l| l.clone_from(&self.labels));
        crate::spectype::restore(&self.types);
        crate::poly::restore(&self.specs);
        for (_, _, items) in files {
            crate::floats::note(items);
        }
    }
}

fn share(src: &str) -> Res<()> {
    let mut p = Parser::new(src)?;
    p.consts = CONSTS.with(|c| c.borrow().clone());
    p.structs = SHARED.with(|t| t.borrow().clone());
    let mut views = VIEWS.with_borrow(Clone::clone);
    crate::poly::lenient(|| {
        let mut seen = vec![];
        while *p.peek() != Tok::End {
            if p.at("layout") {
                p.layout()?;
            } else if p.at("struct") {
                p.record()?;
            } else if p.at("const") {
                p.constant()?;
            } else if p.eat("view") {
                p.view(&mut views)?;
            } else {
                seen.push(p.item()?);
            }
        }
        crate::signed::note(&seen)?;
        crate::floats::note(&seen);
        Ok::<(), String>(())
    })?;
    VIEWS.with_borrow_mut(|v| *v = views);
    LAYOUTS.with(|t| *t.borrow_mut() = p.layouts);
    CONSTS.with(|t| *t.borrow_mut() = p.consts);
    SHARED.with(|t| *t.borrow_mut() = p.structs);
    Ok(())
}

pub(crate) fn share_files(mut pending: Vec<(&str, &str)>) -> Res<()> {
    while !pending.is_empty() {
        let mut first = None;
        let before = pending.len();
        pending.retain(|(path, text)| match share(text) {
            Ok(()) => false,
            Err(e) => {
                first.get_or_insert_with(|| format!("{path}: {e}"));
                true
            }
        });
        if before == pending.len() {
            return Err(first.unwrap());
        }
    }
    Ok(())
}

fn fold(e: &Expr) -> Option<i128> {
    match &e.kind {
        ExprKind::Num(n) => Some(*n),
        ExprKind::Bin(op, a, b) => {
            let (a, b) = (fold(a)?, fold(b)?);
            match *op {
                "+" => a.checked_add(b),
                "-" => a.checked_sub(b).filter(|v| *v >= 0),
                "*" => a.checked_mul(b),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn shared_layouts() -> String {
    LAYOUTS.with(|t| layout::catalog(&t.borrow()))
}

pub(crate) fn declares_interface(src: &str) -> bool {
    lex(src).is_ok_and(|tokens| tokens.windows(2).any(|pair| {
        matches!(pair, [(Tok::Id(a), _), (Tok::Id(b), _)] if a == "trust" && b == "fn")
    }))
}

pub(crate) fn uses_reader(src: &str) -> bool {
    uses_method(src, "read")
}

pub(crate) fn uses_method(src: &str, method: &str) -> bool {
    lex(src).is_ok_and(|tokens| tokens.windows(3).any(|part| {
        matches!(part, [(Tok::Sym("."), _), (Tok::Id(m), _), (Tok::Sym("("), _)] if m == method)
    }))
}

pub(crate) fn split_units(src: &str) -> Res<Vec<(String, String)>> {
    const STARTS: [&str; 8] = ["pub", "fn", "spec", "proof", "trust", "enum", "import", "view"];
    let toks = lex(src)?;
    let mut depth = 0usize;
    let mut items: Vec<(u32, Option<String>, bool)> = vec![];
    let mut last = 0u32;
    let mut i = 0;
    while i < toks.len() {
        let (tok, line) = &toks[i];
        match tok {
            Tok::Sym("(") | Tok::Sym("[") | Tok::Sym("{") => depth += 1,
            Tok::Sym(")") | Tok::Sym("]") | Tok::Sym("}") => depth = depth.saturating_sub(1),
            Tok::Id(word) if depth == 0 && STARTS.contains(&word.as_str()) => {
                let mut j = i;
                while matches!(&toks[j].0, Tok::Id(w) if w != "fn" && STARTS.contains(&w.as_str())) && j + 1 < toks.len() {
                    j += 1;
                }
                let plain = toks[i..j].iter().all(|t| matches!(&t.0, Tok::Id(w) if w == "pub"));
                let name = match (&toks[j].0, toks.get(j + 1).map(|t| &t.0)) {
                    (Tok::Id(f), Some(Tok::Id(name))) if f == "fn" && plain => Some(name.clone()),
                    _ => None,
                };
                if *line == last && !items.is_empty() {
                    return Err(format!("line {line}: start each item on its own line"));
                }
                items.push((*line, name, j > i));
                i = j;
            }
            _ => {}
        }
        last = toks[i].1;
        i += 1;
    }
    let count = items.iter().filter(|item| item.1.is_some()).count();
    if count < 2 {
        return Ok(vec![]);
    }
    let lines: Vec<&str> = src.split('\n').collect();
    let mut out = vec![];
    for (at, (start, name, open)) in items.iter().enumerate() {
        let Some(name) = name else { continue };
        let mut text = String::new();
        for (n, line) in lines.iter().enumerate() {
            let n = n as u32 + 1;
            let owner = items.iter().rposition(|item| item.0 <= n);
            let hidden = owner.is_some_and(|o| o != at && items[o].1.is_some());
            if !hidden && n == *start && !open {
                text.push_str(&line.replacen("fn ", "pub fn ", 1));
            } else if !hidden {
                text.push_str(line);
            }
            if n as usize != lines.len() {
                text.push('\n');
            }
        }
        if out.iter().any(|(other, _): &(String, String)| other == name) {
            return Err(format!("the function {name} is defined twice"));
        }
        out.push((name.clone(), text));
    }
    Ok(out)
}

fn quiet_loops(body: &mut [Stmt], kept: &[Expr], shape: &dyn Fn(&Expr) -> String) {
    for s in body {
        match &mut s.kind {
            StmtKind::If(_, a, b) => {
                quiet_loops(a, kept, shape);
                quiet_loops(b, kept, shape);
            }
            StmtKind::Match(_, arms) => {
                for arm in arms {
                    quiet_loops(&mut arm.1, kept, shape);
                }
            }
            StmtKind::While(_, invariants, _, inner) => {
                let written: Vec<String> = invariants.iter().map(shape).collect();
                for e in kept {
                    if !written.contains(&shape(e)) {
                        let mut e = e.clone();
                        e.line = s.line;
                        invariants.push(e);
                    }
                }
                quiet_loops(inner, kept, shape);
            }
            _ => {}
        }
    }
}

pub fn parse(src: &str) -> Res<Vec<Item>> {
    parse_as(src, "")
}

#[cfg(test)]
pub(crate) fn lits(src: &str) -> Res<Vec<Item>> {
    let mut p = Parser::new(src)?;
    let mut items = vec![];
    while *p.peek() != Tok::End {
        items.push(p.item()?);
    }
    Ok(items)
}

pub(crate) fn parse_as(src: &str, name: &str) -> Res<Vec<Item>> {
    let shared = SHARED.with(|s| s.borrow().clone());
    let consts = CONSTS.with(|c| c.borrow().clone());
    let mut p = Parser::new(src)?;
    p.structs = shared;
    p.consts = consts;
    p.instance = instance::Instance::new(name);
    let mut items = vec![];
    let mut spans = vec![];
    let mut views = origins::Views::new();
    while *p.peek() != Tok::End {
        if p.at("layout") {
            p.layout()?;
        } else if p.at("struct") {
            p.record()?;
        } else if p.at("const") {
            p.constant()?;
        } else if p.eat("view") {
            if items.iter().any(|i| matches!(i, Item::Fn(f) if !f.ghost && f.body.is_some())) {
                return Err(format!("line {}: declare views before executable bodies", p.line()));
            }
            p.view(&mut views)?;
        } else {
            let start = p.pos;
            items.push(p.item()?);
            spans.push(start..p.pos);
        }
    }
    crate::lower::byte_literals(&mut items)?;
    crate::lower::outcome_slots(&mut items);
    loan::calls(&mut items)?;
    VIEWS.with_borrow(|shared| {
        if views.is_empty() {
            return origins::lower(&mut items, shared);
        }
        for (id, view) in shared {
            if views.insert(id.clone(), view.clone()).is_some_and(|other| &other != view || !name.is_empty()) {
                return Err(format!("duplicate view {id}"));
            }
        }
        origins::lower(&mut items, &views)
    })?;
    let arrays = p.record_views.then(|| initialized::collect(&items));
    let signed_fields = layout::lower(&mut items, &p.accesses, p.record_views.then_some(&p.layouts))?;
    let mut items = crate::floats::erase(items)?;
    crate::hoist::run(&mut items);
    crate::signed::lower(&mut items, |i, is_signed| {
        let toks = &p.toks[spans[i].clone()];
        signed_fields.contains(&i) || toks.iter().enumerate().any(|(j, (tok, _))| match tok {
            Tok::Id(t) if matches!(t.as_str(), "i8" | "i16" | "i32") => true,
            Tok::Id(t) if matches!(toks.get(j + 1), Some((Tok::Sym("("), _))) => is_signed(t),
            _ => false,
        })
    })?;
    crate::flow::desugar(&mut items)?;
    let items = crate::alias::lower(items)?;
    if let Some(plans) = arrays {
        initialized::check(&items, &plans)?;
    }
    crate::value::keep(&items, &p.structs);
    crate::flat::flatten(crate::flat::unit(crate::tags::lower(items)?), &p.structs)
}

impl Parser {
    fn new(src: &str) -> Res<Self> {
        Ok(Self {
            origins: VIEWS.with_borrow(origins::Parents::shared),
            instance: Default::default(), toks: tokens(src)?, pos: 0,
            layouts: LAYOUTS.with(|t| t.borrow().clone()),
            record_views: false, declared_layouts: Default::default(), accesses: Default::default(),
            imports: vec![], structs: vec![], consts: vec![], owned: vec![], owner_result: None, value_result: None,
            call_refs: vec![], record_arguments: Default::default(),
        })
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos].0
    }

    fn line(&self) -> u32 {
        self.toks[self.pos].1
    }

    fn next(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn fail<T>(&self, want: &str) -> Res<T> {
        let found = match self.peek() {
            Tok::Id(s) => s.clone(),
            Tok::Num(n) => n.to_string(),
            Tok::Sym(s) => s.to_string(),
            Tok::Str(s) => format!("\"{s}\""),
            Tok::Life(s) => format!("'{s}"),
            Tok::End => "end of file".into(),
        };
        Err(format!("line {}: expected {want}, found {found}", self.line()))
    }

    fn eat(&mut self, text: &str) -> bool {
        let hit = match self.peek() {
            Tok::Id(s) => s == text,
            Tok::Sym(s) => *s == text,
            _ => false,
        };
        if hit {
            self.next();
        }
        hit
    }

    fn at(&self, text: &str) -> bool {
        match self.peek() {
            Tok::Id(s) => s == text,
            Tok::Sym(s) => *s == text,
            _ => false,
        }
    }

    fn need(&mut self, text: &str) -> Res<()> {
        if self.eat(text) {
            Ok(())
        } else {
            self.fail(text)
        }
    }

    fn name(&mut self) -> Res<String> {
        match self.peek() {
            Tok::Id(s) if !KEYWORDS.contains(&s.as_str()) => {
                let s = s.clone();
                self.next();
                Ok(s)
            }
            _ => self.fail("a name"),
        }
    }

    fn path(&mut self) -> Res<String> {
        let name = self.name()?;
        if self.imports.contains(&name) && self.eat("::") {
            return Ok(format!("{name}.{}", self.name()?));
        }
        Ok(name)
    }

    fn scalar(&mut self) -> Res<String> {
        if self.eat("bool") {
            return Ok("bool".into());
        }
        let line = self.line();
        match self.path()?.as_str() {
            "nat" => Ok("int".into()),
            "int" => Err(format!("line {line}: spec numbers are natural numbers (0, 1, 2, ...); write nat, not int")),
            name => Ok(self.instance.resolve(name).unwrap_or_else(|| name.into())),
        }
    }

    fn list<T>(&mut self, close: &str, mut item: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut out = vec![];
        while !self.eat(close) {
            out.push(item(self)?);
            if !self.eat(",") {
                self.need(close)?;
                break;
            }
        }
        Ok(out)
    }

    fn life(&mut self) -> Option<String> {
        let Tok::Life(s) = self.peek() else { return None };
        let s = s.clone();
        self.next();
        Some(s)
    }

    fn life_arg(&mut self) -> Res<Option<String>> {
        if !self.eat("<") {
            return Ok(None);
        }
        let Some(life) = self.life() else { return self.fail("a lifetime") };
        self.need(">")?;
        Ok(Some(life))
    }

    fn record(&mut self) -> Res<()> {
        let line = self.line();
        self.need("struct")?;
        let name = self.name()?;
        if self.layouts.contains_key(&name) {
            return Err(format!("line {line}: {name} is already a layout"));
        }
        self.life_arg()?;
        self.need("{")?;
        let fields = self.list("}", Self::record_field)?;
        if fields.iter().any(|(_, t)| matches!(t, Type::Name(n, _) if matches!(n.as_str(), "i8" | "i16" | "i32"))) {
            return Err(format!("line {line}: use a layout for signed fields"));
        }
        self.coded(line, fields.iter().map(|f| &f.1), &format!("a field of the struct {name}"))?;
        if self.structs.iter().any(|d| d.0 == name && d.1 == fields) {
            return Ok(());
        }
        if fields.is_empty() || self.structs.iter().any(|d| d.0 == name) {
            return Err(format!("line {line}: the struct {name} is empty or declared twice"));
        }
        for (i, (f, _)) in fields.iter().enumerate() {
            if fields[..i].iter().any(|(g, _)| g == f) {
                return Err(format!("line {line}: the field {f} appears twice"));
            }
        }
        if matches!(name.as_str(), "PelArenaU8" | "PelArenaU64") {
            return Err(format!("line {line}: {name} is reserved for arena parameters"));
        }
        self.structs.push((name, fields));
        Ok(())
    }

    fn constant(&mut self) -> Res<()> {
        let line = self.line();
        self.need("const")?;
        let name = self.name()?;
        self.need(":")?;
        if matches!(self.scalar()?.as_str(), "i8" | "i16" | "i32") {
            return Err(format!("line {line}: use a typed let binding for a signed constant"));
        }
        self.need("=")?;
        let e = self.expr()?;
        self.need(";")?;
        let Some(value) = fold(&e) else {
            return Err(format!("line {line}: the constant {name} needs a value made of numbers, other constants, and + - *"));
        };
        match self.consts.iter().find(|c| c.0 == name) {
            Some(c) if c.1 == value => {}
            Some(_) => return Err(format!("line {line}: the constant {name} is declared twice")),
            None => self.consts.push((name, value)),
        }
        Ok(())
    }

    fn dotted(&mut self) -> Res<String> {
        let mut name = self.name()?;
        while self.eat(".") {
            name = format!("{name}.{}", self.name()?);
        }
        Ok(name)
    }

    fn fresh(&mut self) -> Res<String> {
        let line = self.line();
        let name = self.name()?;
        if self.consts.iter().any(|c| c.0 == name) {
            return Err(format!("line {line}: {name} is already the name of a constant"));
        }
        Ok(name)
    }

    fn param(&mut self) -> Res<(String, Type)> {
        let name = self.fresh()?;
        self.need(":")?;
        Ok((name, self.full_type()?))
    }

    fn ahead(&self, skip: usize, words: &[&str]) -> bool {
        words.iter().enumerate().all(|(i, w)| match self.toks.get(self.pos + skip + i).map(|t| &t.0) {
            Some(Tok::Id(s)) => s == w,
            Some(Tok::Sym(s)) => s == w,
            _ => false,
        })
    }

    fn fn_param(&mut self) -> Res<(String, Type)> {
        if matches!(self.peek(), Tok::Id(_)) && self.ahead(1, &[":", "&", "mut", "arena", "["]) {
            let name = self.fresh()?;
            for s in [":", "&", "mut", "arena", "["] {
                self.need(s)?;
            }
            let elem = self.scalar()?;
            self.need("]")?;
            if !matches!(elem.as_str(), "u8" | "u64") {
                return self.fail("an arena of u8 or u64 elements");
            }
            return Ok((name, Type::Name(format!("#arena {elem}"), None)));
        }
        let taken = matches!(self.peek(), Tok::Id(_)) && self.ahead(1, &[":", "own", "["]);
        if !taken && (!matches!(self.peek(), Tok::Id(_)) || !self.ahead(1, &[":", "&", "mut", "own", "["])) {
            return self.param();
        }
        let line = self.line();
        let name = self.fresh()?;
        let words: &[&str] = if taken { &[":", "own", "["] } else { &[":", "&", "mut", "own", "["] };
        for w in words {
            self.need(w)?;
        }
        let elem = self.scalar()?;
        self.need("]")?;
        if !["u8", "u64"].contains(&elem.as_str()) {
            return Err(format!("line {line}: unsupported owner element {elem}, expected u8 or u64"));
        }
        self.owned.push((name.clone(), elem.clone(), line, taken));
        Ok((name, Type::Slice(true, elem, None)))
    }

    fn owned(&self, x: &str) -> bool {
        self.owned.iter().any(|o| o.0 == x)
    }

    fn full_type(&mut self) -> Res<Type> {
        if self.at("fn") {
            return Ok(Type::Name(self.fn_type()?, None));
        }
        if !self.eat("&") {
            let name = self.scalar()?;
            if self.generic_next() || TPARAMS.with(|t| t.borrow().contains(&name)) {
                return Ok(Type::Name(self.generic(name)?, None));
            }
            return Ok(Type::Name(name, self.life_arg()?));
        }
        let life = self.life();
        let unique = self.eat("mut");
        if !self.at("[") {
            let line = self.line();
            let name = self.scalar()?;
            if !self.structs.iter().any(|d| d.0 == name) {
                return Err(format!("line {line}: a reference needs a slice or a struct, and {name} is not a struct"));
            }
            self.life_arg()?;
            return Ok(Type::Slice(unique, format!("&{name}"), life));
        }
        self.need("[")?;
        let elem = self.scalar()?;
        if matches!(elem.as_str(), "i8" | "i16" | "i32") {
            return self.fail("a supported slice element type (signed integers require scalar or layout access)");
        }
        self.need("]")?;
        if self.structs.iter().any(|d| d.0 == elem) {
            return Ok(Type::Slice(unique, format!("[{elem}]"), life));
        }
        Ok(Type::Slice(unique, elem, life))
    }

    fn tag(&mut self) -> Option<String> {
        match (self.peek().clone(), self.toks.get(self.pos + 1).map(|t| &t.0)) {
            (Tok::Id(n), Some(Tok::Sym(":"))) if !KEYWORDS.contains(&n.as_str()) => {
                self.next();
                self.next();
                Some(n)
            }
            _ => None,
        }
    }

    fn named(&mut self, kind: &'static str, line: u32, from: usize) -> Res<Vec<Expr>> {
        let mut out = vec![];
        loop {
            if let Some(n) = self.tag() {
                set_label(kind, line, from + out.len() + 1, n);
            }
            out.push(self.expr()?);
            let more = self.eat(",");
            let done = ["{", ";", "=", "requires", "ensures", "invariant", "decreases", "loop", "within", "reads", "writes", "waits", "throughout", "nonnull", "may", "free", "using"];
            if !more || done.iter().any(|d| self.at(d)) {
                return Ok(out);
            }
        }
    }

    fn clauses(&mut self) -> Res<Vec<Expr>> {
        let mut out = vec![];
        loop {
            out.push(self.expr()?);
            let more = self.eat(",");
            let done = ["{", ";", "=", "requires", "ensures", "invariant", "decreases", "loop", "within", "reads", "writes", "waits", "throughout", "nonnull", "may", "free", "using"];
            if !more || done.iter().any(|d| self.at(d)) {
                return Ok(out);
            }
        }
    }

    fn item(&mut self) -> Res<Item> {
        self.call_refs.clear();
        let line = self.line();
        if self.eat("import") {
            let name = self.name()?;
            let Tok::Str(hash) = self.next() else {
                return Err(format!("line {line}: import needs an interface hash in quotes"));
            };
            self.need(";")?;
            self.imports.push(name.clone());
            return Ok(Item::Import(line, name, hash));
        }
        if self.eat("enum") {
            let name = self.name()?;
            if self.layouts.contains_key(&name) {
                return Err(format!("line {line}: {name} is already a layout"));
            }
            let life = self.life_arg()?;
            self.need("{")?;
            let variants = self.list("}", |p| {
                let name = p.name()?;
                let fields = if p.eat("(") { p.list(")", Self::full_type)? } else { vec![] };
                Ok((name, fields))
            })?;
            if variants.iter().flat_map(|v| &v.1).any(|t| matches!(t, Type::Name(n, _) if matches!(n.as_str(), "i8" | "i16" | "i32"))) {
                return Err(format!("line {line}: use a layout for signed fields"));
            }
            self.coded(line, variants.iter().flat_map(|v| v.1.iter()), &format!("a value of the enum {name}"))?;
            let def = EnumDef { line, name, life, variants };
            let made = crate::tags::declare(&def)?;
            match self.structs.iter().find(|d| d.0 == made.0) {
                Some(d) if d.1 == made.1 => {}
                Some(_) => return Err(format!("line {line}: the name {} is declared twice", made.0)),
                None => self.structs.push(made),
            }
            return Ok(Item::Enum(def));
        }
        let opaque = self.eat("opaque");
        if opaque && !self.at("spec") {
            return self.fail("spec after opaque");
        }
        if self.eat("spec") {
            if !opaque && self.eat("type") {
                let name = self.name()?;
                if ["nat", "int", "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32"].contains(&name.as_str()) || self.layouts.contains_key(&name) || self.structs.iter().any(|d| d.0 == name) {
                    return Err(format!("line {line}: the name {name} is already a type, so it cannot name a spec type"));
                }
                let params = self.type_params()?;
                self.need("{")?;
                let variants = self.list("}", |p| {
                    let name = p.name()?;
                    let fields = if p.eat("(") { p.list(")", Self::field)? } else { vec![] };
                    Ok((name, fields))
                })?;
                TPARAMS.with(|t| t.borrow_mut().clear());
                let params: Vec<String> = params.iter().map(|p| format!("'{p}")).collect();
                let whole = format!("{name}<{}>", params.join(","));
                let variants = variants
                    .into_iter()
                    .map(|(v, fields)| (v, fields.into_iter().map(|f| if f == whole && !params.is_empty() { name.clone() } else { f }).collect()))
                    .collect();
                let def = TypeDef { line, name, params, variants };
                crate::poly::type_item(&def)?;
                crate::spectype::declare(&def);
                return Ok(Item::Type(def));
            }
            self.need("fn")?;
            let name = self.name()?;
            let tparams = self.type_params()?;
            self.need("(")?;
            let params = self.list(")", Self::param)?;
            self.need("->")?;
            let result = self.field()?;
            let measure = if self.eat("decreases") { Some(self.expr()?) } else { None };
            self.eat(",");
            self.need("{")?;
            let body = self.expr()?;
            self.need("}")?;
            TPARAMS.with(|t| t.borrow_mut().clear());
            return Ok(Item::Spec(crate::poly::spec_item(SpecDef { line, name, params, result, measure, body, opaque, tparams })?));
        }
        let public = self.eat("pub");
        let trusted = self.eat("trust");
        let ghost = self.eat("proof");
        self.need("fn")?;
        let name = self.name()?;
        TPARAMS.with(|t| t.borrow_mut().clear());
        let name = if ghost && self.generic_next() {
            self.type_params()?;
            name
        } else {
            self.executable(line, name)?
        };
        OWNER.with(|o| *o.borrow_mut() = name.clone());
        LABELS.with_borrow_mut(|all| all.retain(|(f, _, _, _), _| f != &name));
        self.need("(")?;
        self.owned.clear();
        let mut params = self.list(")", Self::fn_param)?;
        if ghost && !self.owned.is_empty() {
            return Err(format!("line {line}: a proof fn cannot take an owner"));
        }
        let mut result = None;
        self.owner_result = None;
        let mut fallible = false;
        let mut unit = false;
        if self.eat("->") {
            self.need("(")?;
            let at = self.line();
            let name = self.name()?;
            self.need(":")?;
            if self.ahead(0, &["Result", "<", "own"]) {
                if ghost {
                    return Err(format!("line {line}: a proof fn cannot return an owner"));
                }
                self.next();
                self.need("<")?;
                self.need("own")?;
                let of = self.name()?;
                self.need(",")?;
                self.need("usize")?;
                self.need(">")?;
                if !self.owned.iter().any(|(owner, _, _, taken)| *taken && owner == &of) {
                    return Err(format!("line {line}: a Result needs the owner {of} by value"));
                }
                self.owner_result = Some((name, of, at));
                fallible = true;
            } else if self.ahead(0, &["Result", "<", "&"]) {
                if ghost || trusted || !self.owned.is_empty() {
                    return Err(format!("line {line}: a Result with a slice needs an executable function without an owner parameter"));
                }
                self.next();
                self.need("<")?;
                let ty = self.full_type()?;
                self.need(",")?;
                self.need("usize")?;
                self.need(">")?;
                self.value_result = Some(name.clone());
                result = Some((name, ty));
            } else if self.ahead(0, &["Result", "<"]) {
                if ghost || trusted || !self.owned.is_empty() {
                    return Err(format!("line {line}: a scalar Result needs an executable function without an owner parameter"));
                }
                self.next();
                self.need("<")?;
                let ty = if self.eat("(") {
                    self.need(")")?;
                    unit = true;
                    "u8".to_string()
                } else {
                    self.scalar()?
                };
                if crate::lower::limit(&ty).is_none() {
                    return Err(format!("line {line}: a Result payload must be an unsigned integer"));
                }
                self.need(",")?;
                self.need("usize")?;
                self.need(">")?;
                self.value_result = Some(name.clone());
                result = Some((name, Type::Name(ty, None)));
            } else if self.at("own") && matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Id(_))) {
                self.next();
                let of = self.name()?;
                if ghost {
                    return Err(format!("line {line}: a proof fn cannot return an owner"));
                }
                self.owner_result = Some((name, of, at));
            } else {
                result = Some((name, self.full_type()?));
            }
            self.need(")")?;
        }
        let (mut requires, mut ensures, mut measure) = (vec![], vec![], None);
        let mut throughout = vec![];
        let mut names = vec![];
        let mut within = None;
        let mut reads = None;
        let mut writes = false;
        let mut diverges = false;
        let mut unbounded = false;
        let mut sys = false;
        let mut stderr = false;
        let mut stdout_named = false;
        let mut stdin_named = false;
        let mut views: Vec<(String, u8, String)> = vec![];
        let mut nonnull = Vec::new();
        let mut free = vec![];
        let mut proof_scope = None;
        loop {
            if self.eat("using") {
                if ghost || trusted || !public || proof_scope.is_some() {
                    return Err(format!("line {line}: a compiled public function can have one using clause"));
                }
                self.need("(")?;
                let scope = self.list(")", Self::name)?;
                for (i, name) in scope.iter().enumerate() {
                    if scope[..i].contains(name) {
                        return Err(format!("line {line}: repeated proof input {name}"));
                    }
                }
                proof_scope = Some(scope);
            } else if self.eat("requires") {
                loop {
                    let label = match (self.peek().clone(), self.toks.get(self.pos + 1).map(|t| &t.0)) {
                        (Tok::Id(n), Some(Tok::Sym(":"))) if ghost && !KEYWORDS.contains(&n.as_str()) => Some(n),
                        _ => None,
                    };
                    if let Some(n) = label {
                        self.next();
                        self.next();
                        set_label("requires", 0, requires.len() + 1, n.clone());
                        names.push((n, requires.len()));
                    } else if let Some(n) = self.tag() {
                        set_label("requires", 0, requires.len() + 1, n);
                    }
                    requires.push(self.expr()?);
                    let more = self.eat(",");
                    let done = ["{", ";", "=", "requires", "ensures", "invariant", "decreases", "loop", "within", "reads", "writes", "waits", "throughout", "nonnull", "may", "free", "using"];
                    if !more || done.iter().any(|d| self.at(d)) {
                        break;
                    }
                }
            } else if self.eat("ensures") {
                let more = self.named("ensures", 0, ensures.len())?;
                ensures.extend(more);
            } else if self.eat("throughout") {
                let predicate = self.name()?;
                self.need("(")?;
                let a = self.name()?;
                self.need(",")?;
                let b = self.name()?;
                self.need(")")?;
                self.eat(",");
                throughout.push((predicate, a, b));
            } else if self.eat("decreases") {
                measure = Some(self.expr()?);
                self.eat(",");
            } else if ghost && self.at("by") {
                self.next();
                self.need("induction")?;
                self.need("(")?;
                measure = Some(self.expr()?);
                self.need(")")?;
                self.eat(",");
            } else if self.at("may") {
                self.next();
                self.need("not")?;
                self.need("return")?;
                self.eat(",");
                diverges = true;
            } else if self.at("views") {
                self.next();
                let off = if self.eat("reads") {
                    3
                } else if self.eat("writes") {
                    4
                } else if self.eat("opens") {
                    5
                } else if self.eat("closes") {
                    6
                } else if self.eat("stats") {
                    7
                } else if self.eat("truncates") {
                    8
                } else {
                    return self.fail("`reads`, `writes`, `opens`, `closes`, `stats` or `truncates`, like `views opens as names`");
                };
                self.need("as")?;
                let name = self.name()?;
                views.push((name, off, "#all".to_string()));
                sys = true;
                unbounded = true;
                writes = true;
                self.eat(",");
            } else if self.eat("nonnull") {
                let parameter = self.name()?;
                if ghost || nonnull.contains(&parameter) {
                    return self.fail("one nonnull clause per slice of an executable function");
                }
                nonnull.push(parameter);
                self.eat(",");
            } else if self.eat("waits") {
                self.need("as")?;
                views.push((self.name()?, 9, "0".to_string()));
                sys = true;
                unbounded = true;
                writes = true;
                self.eat(",");
            } else if self.at("writes") {
                self.next();
                if self.eat("stderr") {
                    sys = true;
                    stderr = true;
                    unbounded = true;
                } else if self.at("file") || self.at("any") {
                    views.push(self.file_view(4)?);
                    sys = true;
                    unbounded = true;
                } else {
                    stdout_named = true;
                }
                self.eat(",");
                writes = true;
            } else if (self.at("opens") || self.at("closes") || self.at("stats") || self.at("truncates")) && matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Id(w)) if w == "file" || w == "any") {
                let off = if self.at("opens") { 5 } else if self.at("closes") { 6 } else if self.at("stats") { 7 } else { 8 };
                self.next();
                views.push(self.file_view(off)?);
                self.eat(",");
                sys = true;
                unbounded = true;
                writes = true;
            } else if self.at("reads") && !matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Id(w)) if w == "at") {
                self.next();
                if self.at("file") || self.at("any") {
                    views.push(self.file_view(3)?);
                    sys = true;
                } else {
                    stdin_named = true;
                }
                self.eat(",");
                unbounded = true;
                writes = true;
            } else if self.at("reads") {
                self.next();
                stdin_named = true;
                self.need("at")?;
                self.need("most")?;
                let times = self.expr()?;
                if !self.eat("time") && !self.eat("times") {
                    return self.fail("`time` or `times`, like `reads at most 1 time, at most buf.len() bytes`");
                }
                self.need(",")?;
                self.need("at")?;
                self.need("most")?;
                let bytes = self.expr()?;
                self.need("bytes")?;
                self.eat(",");
                reads = Some((times, bytes));
            } else if self.at("free") && matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Id(_))) {
                self.next();
                loop {
                    let name = self.name()?;
                    let from = match self.eat("[") {
                        true => {
                            let e = self.expr()?;
                            self.need("..")?;
                            self.need("]")?;
                            Some(e)
                        }
                        false => None,
                    };
                    free.push((name, from));
                    if !self.eat(",") || !matches!(self.peek(), Tok::Id(n) if !["requires", "ensures", "within", "reads", "writes", "waits", "throughout", "nonnull", "may", "free", "decreases", "using"].contains(&n.as_str())) {
                        break;
                    }
                }
            } else if self.at("within") {
                self.next();
                within = Some(self.expr()?);
                if !self.at("steps") {
                    return self.fail("`steps` after the bound, like `within 6 * s.len() + 8 steps`");
                }
                self.next();
                self.eat(",");
            } else {
                break;
            }
        }
        if let (true, Some(name)) = (unit, &self.value_result) {
            let of = |op: &str| Expr { line, kind: ExprKind::Call(op.into(), vec![Expr { line, kind: ExprKind::Var(name.clone()) }]) };
            let zero = Expr { line, kind: ExprKind::Bin("==", Box::new(of("#payload")), Box::new(Expr { line, kind: ExprKind::Num(0) })) };
            ensures.push(Expr { line, kind: ExprKind::Bin("==>", Box::new(of("#success")), Box::new(zero)) });
        }
        let attempt = self.value_result.is_some() && matches!(result, Some((_, Type::Slice(..))));
        let mut returned = None;
        if attempt {
            if ghost || self.at("=") || (trusted && !self.at(";")) || !free.is_empty() {
                return Err(format!("line {line}: return a slice from a compiled function with a complete frame"));
            }
            returned = loan::signature(line, &mut params, &mut result, &mut requires, &mut ensures, true)?;
        }
        if fallible {
            own::outcome(line, &self.owner_result.as_ref().unwrap().0, own::STATUS, &mut params, &mut requires, &mut ensures)?;
        } else if let Some(name) = &self.value_result {
            if self.at("=") || params.iter().any(|(param, _)| param == name) {
                return Err(format!("line {line}: a scalar Result needs a separate result name and a function body"));
            }
            own::outcome(line, name, own::VALUE_STATUS, &mut params, &mut requires, &mut ensures)?;
        }
        if attempt {
            let at = params.len();
            params.swap(at - 1, at - 2);
        } else if matches!(result, Some((_, Type::Slice(..)))) {
            if ghost || !self.owned.is_empty() || self.at("=") || (trusted && !self.at(";")) || !free.is_empty() {
                return Err(format!("line {line}: return a slice from a compiled function with a complete frame"));
            }
            returned = loan::signature(line, &mut params, &mut result, &mut requires, &mut ensures, false)?;
        }
        let records = descriptor::Records::expand(line, &self.structs, &mut params, &result, &mut requires, &mut ensures)?;
        let allocated = match &self.owner_result {
            Some((b, a, at)) if records.arena(a).is_some() => {
                records.result(*at, a, b, &params, &mut result, &requires, &mut ensures)?;
                Some(own::Owned::Allocated(a.clone()))
            }
            _ => None,
        };
        if !records.values.is_empty() {
            if ghost || trusted || !self.owned.is_empty() || (self.owner_result.is_some() && allocated.is_none()) || !free.is_empty() {
                return Err(format!("line {line}: an owner record needs an executable function with a complete frame"));
            }
            for field in records.values.iter().flat_map(|r| &r.fields).filter(|f| !f.arena()) {
                if let Some(store) = &field.storage {
                    free.push((store.clone(), Some(field.word(line, 1, false))));
                }
            }
            for expr in measure.iter_mut().chain(within.iter_mut()) {
                *expr = records.contract(expr)?;
            }
        }
        let storage_paths = records.values.iter().flat_map(|r| &r.fields)
            .filter_map(|f| f.storage.as_ref().map(|s| (s.clone(), f.path.clone()))).collect();
        let lent = if allocated.is_some() {
            allocated
        } else {
            own::expand(own::Declared { owners: &self.owned, result: self.owner_result.as_ref() }, own::Signature {
                params: &mut params,
                result: &mut result,
                requires: &mut requires,
                ensures: &mut ensures,
                free: &mut free,
            })?
        };
        if proof_scope.is_some() && self.at("=") {
            return Err(format!("line {line}: using needs a compiled body"));
        }
        let mut given = None;
        let mut door = None;
        let mut conv = None;
        let mut uses = vec![];
        let mut stack = None;
        let mut body = if trusted && self.at(";") {
            self.need(";")?;
            None
        } else if self.eat("=") {
            let Tok::Str(file) = self.next() else {
                return self.fail("the name of a proof file, like \"copy.thy\"");
            };
            if self.at("by") {
                self.next();
                let Tok::Str(proof) = self.next() else {
                    return self.fail("the name of a proof file after `by`, like \"copy.proof\"");
                };
                let mut lemmas = None;
                if self.at("with") {
                    self.next();
                    let Tok::Str(more) = self.next() else {
                        return self.fail("the name of a file of lemmas after `with`, like \"copy.lemmas\"");
                    };
                    lemmas = Some(more);
                }
                door = Some((proof, lemmas));
            }
            if self.at("conv") {
                self.next();
                let Tok::Str(name) = self.next() else {
                    return self.fail("the name of a convention after `conv`, like \"g_conv\"");
                };
                conv = Some(name);
            }
            if self.at("calls") {
                self.next();
                loop {
                    uses.push(self.name()?);
                    if !self.eat(",") {
                        break;
                    }
                }
                if self.at("stack") {
                    self.next();
                    let Tok::Num(n) = self.next() else {
                        return self.fail("the bytes of stack the function takes, like `stack 96`");
                    };
                    stack = Some(usize::try_from(n).map_err(|_| format!("line {line}: bad stack size {n}"))?);
                }
            }
            self.need(";")?;
            given = Some(file);
            Some(vec![Stmt { line, kind: StmtKind::Return(Expr { line, kind: ExprKind::Num(0) }) }])
        } else {
            self.record_arguments = records.values.iter().map(|r| {
                (r.name.clone(), r.fields.iter().filter(|field| field.storage.is_some()).count())
            }).collect();
            let mut body = self.block()?;
            self.record_arguments.clear();
            if let Some(returned) = returned {
                body = returned.lower(body)?;
            }
            Some(arena::lower(body, &params, lent.as_ref(), line, records, &self.origins, result.as_ref(), crate::tags::OutcomeNames::in_scope(&self.structs))?)
        };
        self.owned.clear();
        self.owner_result = None;
        self.value_result = None;
        TPARAMS.with(|t| t.borrow_mut().clear());
        self.instance.leave();
        if sys && !ghost {
            let mut quiet: Vec<&str> = vec![];
            if !stdout_named {
                quiet.extend(["write.count() == 0", "write.len() == 0"]);
            }
            if !stdin_named {
                quiet.extend(["read.count() == 0", "read.len() == 0"]);
            }
            let shape = |e: &Expr| -> String {
                let text = format!("{e:?}");
                let mut out = String::new();
                let mut rest = text.as_str();
                while let Some(at) = rest.find("line: ") {
                    out.push_str(&rest[..at]);
                    rest = rest[at + 6..].trim_start_matches(|c: char| c.is_ascii_digit());
                }
                out + rest
            };
            let written: Vec<String> = ensures.iter().map(&shape).collect();
            let mut kept = vec![];
            for text in quiet {
                let mut e = Parser::new(text)?.expr()?;
                e.line = line;
                if !written.contains(&shape(&e)) {
                    ensures.push(e.clone());
                }
                kept.push(e);
            }
            if let Some(body) = body.as_mut().filter(|_| given.is_none()) {
                quiet_loops(body, &kept, &shape);
            }
        }
        let mut orders: Vec<(String, String)> = vec![];
        for e in &ensures {
            crate::value::walk(e, &mut |x| {
                if let ExprKind::Var(v) = &x.kind {
                    if let Some((a, rest)) = v.split_once(".before(") {
                        let pair = (a.to_string(), rest.trim_end_matches(')').to_string());
                        if !orders.contains(&pair) {
                            orders.push(pair);
                        }
                    }
                }
                true
            });
        }
        if !throughout.is_empty() && (!sys || ghost || !diverges) {
            return self.fail("throughout on an executable function that observes files and may not return");
        }
        let throughout = crate::observation::watches(line, &views, throughout)?;
        crate::poly::fn_item(FnDef {
            line,
            name,
            public,
            ghost,
            trusted: trusted && body.is_some(),
            given,
            door,
            conv,
            params,
            result,
            requires,
            ensures,
            measure,
            within,
            reads: reads.or_else(|| writes.then(|| (Expr { line, kind: ExprKind::Num(0) }, Expr { line, kind: ExprKind::Num(0) }))),
            writes,
            diverges,
            unbounded,
            sys,
            stderr,
            views,
            orders,
            throughout,
            nonnull,
            uses,
            proof_scope,
            stack,
            body,
            names,
            checks: vec![],
            storage_paths,
            call_refs: std::mem::take(&mut self.call_refs),
            signed_abi: None,
            free,
        })
        .map(Item::Fn)
    }

    fn block(&mut self) -> Res<Vec<arena::Source>> {
        self.need("{")?;
        let mut out = vec![];
        while !self.eat("}") {
            if self.ahead(0, &["for", "("]) && self.ahead(5, &[")", "in"]) {
                self.iterate(&mut out)?;
            } else if self.at("under") && matches!(self.toks.get(self.pos + 1), Some((Tok::Id(_), _))) {
                self.next();
                let label = self.name()?;
                self.need("{")?;
                if self.at("}") {
                    return self.fail("under needs an assertion or a proof call");
                }
                while !self.eat("}") {
                    let line = self.line();
                    let (target, args) = match self.stmt_kind()? {
                        StmtKind::Assert(e) => ("#assert".into(), vec![e]),
                        StmtKind::Call(name, args) if !name.starts_with('#') => (name, args),
                        _ => return self.fail("under accepts only assertions and calls of proof or spec functions"),
                    };
                    let mark = StmtKind::Call(format!("#under:{label}:{target}"), args);
                    out.push(arena::Source::Code(line, mark));
                }
            } else {
                out.push(self.stmt()?);
            }
        }
        Ok(out)
    }

    fn coded<'a>(&self, line: u32, mut types: impl Iterator<Item = &'a Type>, what: &str) -> Res<()> {
        match types.find_map(|t| crate::spectype::named(t)) {
            Some(t) => Err(format!("line {line}: the spec type {t} cannot be the type of {what}; a spec type has no place in memory")),
            None => Ok(()),
        }
    }

    fn generic_next(&self) -> bool {
        self.at("<") && !matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Life(_)))
    }

    fn generic(&mut self, name: String) -> Res<String> {
        if TPARAMS.with(|t| t.borrow().contains(&name)) {
            return Ok(format!("'{name}"));
        }
        if !self.eat("<") {
            return Ok(name);
        }
        let mut args = vec![];
        loop {
            args.push(self.field()?);
            if self.eat(",") {
                continue;
            }
            if self.at(">>") {
                std::sync::Arc::make_mut(&mut self.toks)[self.pos].0 = Tok::Sym(">");
                break;
            }
            self.need(">")?;
            break;
        }
        Ok(format!("{name}<{}>", args.join(",")))
    }

    fn fn_type(&mut self) -> Res<String> {
        self.need("fn")?;
        self.need("(")?;
        let args = self.list(")", Self::field)?;
        self.need("->")?;
        let result = self.field()?;
        Ok(format!("fn({})->{result}", args.join(",")))
    }

    fn type_names(&mut self) -> Res<Vec<String>> {
        let line = self.line();
        let names = if self.eat("<") { self.list(">", Self::name)? } else { vec![] };
        for (i, n) in names.iter().enumerate() {
            if !n.starts_with(|c: char| c.is_ascii_uppercase()) || names[..i].contains(n) {
                return Err(format!("line {line}: a type parameter is a name that starts with a capital letter, given once, and {n} is not"));
            }
        }
        Ok(names)
    }

    fn type_params(&mut self) -> Res<Vec<String>> {
        let names = self.type_names()?;
        TPARAMS.with(|t| *t.borrow_mut() = names.clone());
        Ok(names)
    }

    fn field(&mut self) -> Res<String> {
        let line = self.line();
        if self.at("&") {
            return Err(format!("line {line}: a slice as a value is written [u8], without &"));
        }
        if self.at("fn") {
            return self.fn_type();
        }
        if !self.eat("[") {
            let name = self.scalar()?;
            return self.generic(name);
        }
        let elem = self.scalar()?;
        self.need("]")?;
        match elem == "u8" || elem == "u64" {
            true => Ok(format!("[{elem}]")),
            false => Err(format!("line {line}: a slice as a value is [u8] or [u64], not [{elem}]")),
        }
    }

    fn pattern(&mut self) -> Res<Pattern> {
        let mut variant = self.path()?;
        let mut of = String::new();
        if self.eat("::") {
            of = std::mem::replace(&mut variant, self.name()?);
        }
        let binds = if self.eat("(") {
            self.list(")", |p| {
                if p.eat("_") {
                    return Ok("_".into());
                }
                if p.eat("(") {
                    p.need(")")?;
                    return Ok("_".into());
                }
                let name = p.name()?;
                if !p.at("{") || !p.structs.iter().any(|d| d.0 == name) {
                    return Ok(name);
                }
                p.next();
                let fresh = format!("pel__s{}", NESTED.with(|n| n.borrow().len()) + p.pos);
                let fields = p.list("}", |q| {
                    if q.eat("..") {
                        return Ok(None);
                    }
                    let f = q.name()?;
                    let to = if q.eat(":") { q.name()? } else { f.clone() };
                    Ok(Some((to, f)))
                })?;
                for (to, f) in fields.into_iter().flatten() {
                    NESTED.with(|n| n.borrow_mut().push((to, format!("{fresh}.{f}"))));
                }
                Ok(fresh)
            })?
        } else {
            vec![]
        };
        self.need("=>")?;
        Ok(Pattern { of, variant, binds })
    }

    fn branches(&mut self) -> Res<(Vec<arena::Source>, Vec<arena::Source>)> {
        let yes = self.block()?;
        let no = match self.eat("else") {
            false => vec![],
            true if self.at("if") => vec![self.stmt()?],
            true => self.block()?,
        };
        Ok((yes, no))
    }

    fn stmt(&mut self) -> Res<arena::Source> {
        if let Some(op) = self.resource()? {
            return Ok(op);
        }
        let start = self.line();
        if self.eat("let") {
            let mutable = self.eat("mut");
            let name = if self.eat("_") { format!("pel__unused{}", self.pos) } else { self.fresh()? };
            if self.eat(":") && self.eat("[") {
                let line = self.line();
                let elem = self.scalar()?;
                self.need(";")?;
                let size = self.expr()?;
                self.need("]")?;
                self.need(";")?;
                if self.structs.iter().any(|d| d.0 == elem) {
                    return match size.kind {
                        ExprKind::Num(n) if n > 0 && n <= 500 => {
                            crate::flat::array(line, &name, &elem, n as usize);
                            Ok(StmtKind::Array(name, n as usize, true))
                        }
                        _ => self.fail("an array of structs with a fixed size"),
                    }.map(|kind| arena::Source::Code(start, kind));
                }
                crate::flat::array(line, &name, "", 0);
                return match (elem.as_str(), &size.kind) {
                    ("u8", ExprKind::Num(n)) if *n > 0 && *n <= 4000 => Ok(StmtKind::Array(name, *n as usize, false)),
                    ("u64", ExprKind::Num(n)) if *n > 0 && *n <= 500 => Ok(StmtKind::Array(name, *n as usize, true)),
                    _ => self.fail("a u8 or u64 array with a fixed size"),
                }.map(|kind| arena::Source::Code(start, kind));
            }
            let ty = if self.at("=") { None } else { Some(self.scalar()?) };
            self.need("=")?;
            let e = self.expr()?;
            if self.eat("?") {
                self.need(";")?;
                if mutable || ty.is_some() || !matches!(e.kind, ExprKind::Call(..)) {
                    return Err(format!("line {start}: use let owner = call(move value)?;"));
                }
                return Ok(arena::Source::Propagate(start, name, e));
            }
            self.need(";")?;
            let (ty, e) = layout::borrow_binding(mutable, ty, e)?;
            return Ok(arena::Source::Code(start, StmtKind::Let(mutable, name, ty, e)));
        }
        if self.bare_try() {
            let name = format!("pel__unused{}", self.pos);
            let e = self.expr()?;
            self.need("?")?;
            self.need(";")?;
            return Ok(arena::Source::Propagate(start, name, e));
        }
        Ok(arena::Source::Code(start, self.stmt_kind()?))
    }

    fn bare_try(&self) -> bool {
        if !matches!(self.peek(), Tok::Id(s) if !KEYWORDS.contains(&s.as_str())) {
            return false;
        }
        let mut depth = 0usize;
        for (i, (tok, _)) in self.toks[self.pos..].iter().enumerate() {
            match tok {
                Tok::Sym("(") | Tok::Sym("[") => depth += 1,
                Tok::Sym(")") | Tok::Sym("]") => depth = depth.saturating_sub(1),
                Tok::Sym("{") | Tok::Sym("}") | Tok::Sym("=") => return false,
                Tok::Sym(";") if depth == 0 => return i > 0 && matches!(self.toks[self.pos + i - 1].0, Tok::Sym("?")),
                _ => {}
            }
        }
        false
    }

    fn stmt_kind(&mut self) -> Res<StmtKind<arena::Source>> {
        if self.eat("if") {
            if self.eat("let") {
                let line = self.line();
                let variant = self.name()?;
                let other = match variant.as_str() {
                    "Ok" => "Err",
                    "Err" => "Ok",
                    _ => return Err(format!("line {line}: if let takes Ok(name) or Err(name)")),
                };
                self.need("(")?;
                let bind = if self.eat("_") {
                    "_".to_string()
                } else if self.eat("(") {
                    self.need(")")?;
                    "_".to_string()
                } else {
                    self.name()?
                };
                self.need(")")?;
                self.need("=")?;
                let e = self.expr()?;
                let (yes, no) = self.branches()?;
                let arm = |variant: &str, bind: String| Pattern { of: String::new(), variant: variant.into(), binds: vec![bind] };
                return Ok(StmtKind::Match(e, vec![(arm(&variant, bind), yes), (arm(other, "_".into()), no)]));
            }
            let c = self.expr()?;
            let (yes, no) = self.branches()?;
            return Ok(StmtKind::If(c, yes, no));
        }
        if self.eat("while") {
            let at = self.toks[self.pos - 1].1;
            let c = self.expr()?;
            let mut invs = vec![];
            while self.eat("invariant") {
                let guard = match (self.toks.get(self.pos), self.toks.get(self.pos + 1)) {
                    (Some((Tok::Id(w), _)), Some((Tok::Id(b), _))) if b == "break" && w == "unless" => Some("#unless_break"),
                    (Some((Tok::Id(w), _)), Some((Tok::Id(b), _))) if b == "break" && w == "on" => Some("#on_break"),
                    _ => None,
                };
                if guard.is_some() {
                    self.pos += 2;
                }
                let more = self.named("invariant", at, invs.len())?;
                invs.extend(more.into_iter().map(|e| match guard {
                    Some(name) => Expr { line: e.line, kind: ExprKind::Call(name.to_string(), vec![e]) },
                    None => e,
                }));
            }
            let line = self.line();
            let m = match self.eat("decreases") {
                true => {
                    let m = self.expr()?;
                    self.eat(",");
                    m
                }
                false => Expr { line, kind: ExprKind::Num(-1) },
            };
            return Ok(StmtKind::While(c, invs, m, self.block()?));
        }
        if self.eat("match") {
            let e = self.expr()?;
            self.need("{")?;
            let mut arms = vec![];
            while !self.eat("}") {
                NESTED.with(|n| n.borrow_mut().clear());
                let line = self.line();
                let pat = self.pattern()?;
                let names = NESTED.with(|n| std::mem::take(&mut *n.borrow_mut()));
                let mut body: Vec<_> = names
                    .iter()
                    .map(|(x, path)| arena::Source::Code(line, StmtKind::Let(false, x.clone(), None, Expr { line, kind: ExprKind::Var(path.clone()) })))
                    .collect();
                body.extend(self.block()?);
                arms.push((pat, body));
                self.eat(",");
            }
            return Ok(StmtKind::Match(e, arms));
        }
        if self.eat("return") {
            if self.eat(";") {
                return Ok(StmtKind::ReturnUnit);
            }
            let e = self.expr()?;
            self.need(";")?;
            return Ok(StmtKind::Return(e));
        }
        if self.eat("break") {
            self.need(";")?;
            return Ok(StmtKind::Break);
        }
        if let Some(kind) = self.flow()? {
            return Ok(kind);
        }
        if self.at("choose") {
            let line = self.line();
            let e = self.expr()?;
            self.need(";")?;
            let ExprKind::Quant(_, x, mark, _, _) = &e.kind else { return Err(format!("line {line}: expected choose x: T: fact")) };
            let ExprKind::Call(ty, _) = &mark.kind else { return Err(format!("line {line}: expected choose x: T: fact")) };
            return Ok(StmtKind::Let(false, x.clone(), Some(ty[4..].to_string()), e.clone()));
        }
        if self.eat("assert") {
            let at = self.toks[self.pos - 1].1;
            if let Some(n) = self.tag() {
                set_label("assert", at, 0, n);
            }
            let e = self.expr()?;
            self.need(";")?;
            return Ok(StmtKind::Assert(e));
        }
        let e = self.expr()?;
        let op = self.compound();
        if op.is_some() {
            self.next();
        }
        if self.eat("=") {
            let mut value = self.expr()?;
            if let Some(op) = op {
                value = Expr { line: e.line, kind: ExprKind::Bin(op, Box::new(e.clone()), Box::new(value)) };
            }
            self.need(";")?;
            return match e.kind {
                ExprKind::Var(x) => Ok(StmtKind::Assign(x, value)),
                ExprKind::Index(a, i) => match a.kind {
                    ExprKind::Var(a) => Ok(StmtKind::Store(a, *i, value)),
                    _ => Err(format!("line {}: bad assignment target", e.line)),
                },
                _ => Err(format!("line {}: bad assignment target", e.line)),
            };
        }
        if self.at("}") {
            self.fail("; (write return explicitly)")?;
        }
        self.need(";")?;
        match e.kind {
            ExprKind::Call(f, args) => Ok(StmtKind::Call(f, args)),
            _ => Err(format!("line {}: expression has no effect", e.line)),
        }
    }

    pub fn expr(&mut self) -> Res<Expr> {
        let line = self.line();
        let universal = self.at("forall");
        let pick = self.at("choose");
        if universal || pick || self.at("exists") {
            self.next();
            let x = self.name()?;
            if pick || self.eat(":") {
                if pick {
                    self.need(":")?;
                }
                let ty = self.field()?;
                self.need(":")?;
                let body = self.expr()?;
                let mark = Expr { line, kind: ExprKind::Call(format!("#ty:{ty}"), vec![]) };
                let kind = ExprKind::Quant(universal, x, Box::new(mark), Box::new(Expr { line, kind: ExprKind::Num(pick as i128) }), Box::new(body));
                return Ok(Expr { line, kind });
            }
            self.need("in")?;
            let lo = self.binary(3)?;
            self.need("..")?;
            let hi = self.binary(3)?;
            self.need(":")?;
            let body = self.expr()?;
            let kind = ExprKind::Quant(universal, x, Box::new(lo), Box::new(hi), Box::new(body));
            return Ok(Expr { line, kind });
        }
        let left = self.binary(0)?;
        for op in ["<==>", "==>"] {
            if self.at(op) {
                self.next();
                let right = self.expr()?;
                return Ok(Expr { line, kind: ExprKind::Bin(op, Box::new(left), Box::new(right)) });
            }
        }
        Ok(left)
    }

    fn bounds(&mut self, whole: Expr) -> Res<(Expr, Expr)> {
        let line = self.line();
        let lo = if self.at("..") { Expr { line, kind: ExprKind::Num(0) } } else { self.binary(3)? };
        self.need("..")?;
        let hi = if self.at("]") { Expr { line, kind: ExprKind::Len(Box::new(whole)) } } else { self.binary(3)? };
        self.need("]")?;
        Ok((lo, hi))
    }

    fn compound(&self) -> Option<&'static str> {
        const OPS: [&str; 10] = ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"];
        let op = OPS.into_iter().find(|op| self.at(op))?;
        matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Sym("="))).then_some(op)
    }

    fn binary(&mut self, level: usize) -> Res<Expr> {
        const LEVELS: [&[&str]; 9] = [
            &["||"],
            &["&&"],
            &["==", "!=", "<=", ">=", "<", ">"],
            &["|"],
            &["^"],
            &["&"],
            &["<<", ">>"],
            &["+", "-"],
            &["*", "/", "%"],
        ];
        if level == LEVELS.len() {
            return self.cast();
        }
        let line = self.line();
        let mut left = self.binary(level + 1)?;
        loop {
            if self.compound().is_some() {
                return Ok(left);
            }
            let Some(op) = LEVELS[level].iter().find(|op| self.at(op)) else { return Ok(left) };
            self.next();
            let quantified = level < 2 && (self.at("forall") || self.at("exists"));
            let right = if quantified { self.expr()? } else { self.binary(level + 1)? };
            left = Expr { line, kind: ExprKind::Bin(op, Box::new(left), Box::new(right)) };
            if level == 2 {
                if LEVELS[2].iter().any(|op| self.at(op)) {
                    return Err(format!("line {line}: comparisons cannot be chained"));
                }
                return Ok(left);
            }
        }
    }

    fn method(&self, name: &str) -> bool {
        matches!(self.peek(), Tok::Id(n) if n == name) && matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Sym("(")))
    }

    fn cast(&mut self) -> Res<Expr> {
        let line = self.line();
        let mut e = self.unary()?;
        while self.eat("as") {
            e = Expr { line, kind: ExprKind::Cast(Box::new(e), self.scalar()?) };
        }
        Ok(e)
    }

    fn unary(&mut self) -> Res<Expr> {
        let line = self.line();
        if self.eat("!") {
            return Ok(Expr { line, kind: ExprKind::Not(Box::new(self.unary()?)) });
        }
        if self.eat("-") {
            return Ok(Expr { line, kind: ExprKind::Neg(Box::new(self.unary()?)) });
        }
        if self.eat("*") {
            return self.unary();
        }
        let mut e = self.primary()?;
        loop {
            if self.eat("[") {
                let from = self.pos;
                if self.at("..") || self.binary(3).is_ok_and(|_| self.at("..")) {
                    self.pos = from;
                    let (lo, hi) = self.bounds(e.clone())?;
                    e = Expr { line, kind: ExprKind::Call("#sub".into(), vec![e, lo, hi]) };
                    continue;
                }
                self.pos = from;
                let i = self.expr()?;
                self.need("]")?;
                e = Expr { line, kind: ExprKind::Index(Box::new(e), Box::new(i)) };
            } else if self.eat(".") {
                let made = [("push", "#push"), ("concat", "#cat")].into_iter().find(|m| self.method(m.0));
                let named = crate::poly::METHODS.iter().find(|m| self.method(m));
                if let Some(m) = named {
                    self.next();
                    self.need("(")?;
                    let mut args = vec![e];
                    args.extend(self.list(")", Self::expr)?);
                    e = Expr { line, kind: ExprKind::Call(format!("#m.{m}"), args) };
                } else if self.method("write") && matches!(&e.kind, ExprKind::Call(f, args) if (f == "stdout" || f == "stderr") && args.is_empty()) {
                    let to = match &e.kind {
                        ExprKind::Call(f, _) if f == "stderr" => "stderr_write",
                        _ => "stdout_write",
                    };
                    self.next();
                    self.need("(")?;
                    let buffer = self.expr()?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call(to.into(), vec![buffer]) };
                } else if self.method("read") {
                    self.next();
                    self.need("(")?;
                    let buffer = self.expr()?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call("#read".into(), vec![e, buffer]) };
                } else if matches!(&e.kind, ExprKind::Var(_)) && self.method("count") {
                    let ExprKind::Var(name) = &e.kind else { return Err("count".into()) };
                    let name = format!("{name}.count()");
                    self.next();
                    self.need("(")?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Var(name) };
                } else if matches!(&e.kind, ExprKind::Var(_)) && self.method("before") {
                    let ExprKind::Var(name) = &e.kind else { return Err("before".into()) };
                    let name = name.clone();
                    self.next();
                    self.need("(")?;
                    let other = self.name()?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Var(format!("{name}.before({other})")) };
                } else if (self.method("is_ok") || self.method("error") || self.method("value"))
                    && matches!(&e.kind, ExprKind::Var(x) if Some(x) == self.value_result.as_ref())
                {
                    let op = if self.method("is_ok") { "#success" } else if self.method("value") { "#payload" } else { "#error_code" };
                    self.next();
                    self.need("(")?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call(op.into(), vec![e]) };
                } else if (self.method("is_ok") || self.method("error")) && matches!((&e.kind, &self.owner_result), (ExprKind::Var(x), Some((b, _, _))) if x == b) {
                    let op = if self.method("is_ok") { "#success" } else { "#error_code" };
                    self.next();
                    self.need("(")?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call(op.into(), vec![e]) };
                } else if self.method("is_some") && matches!((&e.kind, &self.owner_result), (ExprKind::Var(x), Some((b, _, _))) if x == b) {
                    self.next();
                    self.need("(")?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call("#present".into(), vec![e]) };
                } else if self.method("seq") || self.method("keeps_spare") {
                    let op = if self.method("seq") { "#prefix" } else { "#keeps_spare" };
                    self.next();
                    self.need("(")?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call(op.into(), vec![e]) };
                } else if self.method("offset") {
                    self.next();
                    self.need("(")?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call("#loan_offset".into(), vec![e]) };
                } else if self.method("capacity") {
                    self.next();
                    self.need("(")?;
                    self.need(")")?;
                    e = match &e.kind {
                        ExprKind::Old(x) if self.owned(x) => {
                            let store = Expr { line, kind: ExprKind::Var(own::store(x)) };
                            Expr { line, kind: ExprKind::Len(Box::new(store)) }
                        }
                        _ => Expr { line, kind: ExprKind::Call("#capacity".into(), vec![e]) },
                    };
                } else if self.eat("len") {
                    self.need("(")?;
                    self.need(")")?;
                    e = match &e.kind {
                        ExprKind::Old(x) if self.owned(x) => Expr { line, kind: ExprKind::Var(own::length(x)) },
                        _ => Expr { line, kind: ExprKind::Len(Box::new(e)) },
                    };
                } else if self.method("put") || self.method("sub") {
                    let op = if self.method("put") { "#put" } else { "#sub" };
                    self.next();
                    self.need("(")?;
                    let i = self.expr()?;
                    self.need(",")?;
                    let x = self.expr()?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call(op.into(), vec![e, i, x]) };
                } else if let Some((_, name)) = made {
                    self.next();
                    self.need("(")?;
                    let x = self.expr()?;
                    self.need(")")?;
                    e = Expr { line, kind: ExprKind::Call(name.into(), vec![e, x]) };
                } else {
                    let f = self.name()?;
                    e.kind = match e.kind {
                        ExprKind::Var(x) => ExprKind::Var(format!("{x}.{f}")),
                        ExprKind::Old(x) => ExprKind::Old(format!("{x}.{f}")),
                        ExprKind::Index(a, i) => match a.kind {
                            ExprKind::Var(x) => ExprKind::Index(Box::new(Expr { line: a.line, kind: ExprKind::Var(format!("{x}.{f}")) }), i),
                            ExprKind::Old(x) => ExprKind::Index(Box::new(Expr { line: a.line, kind: ExprKind::Old(format!("{x}.{f}")) }), i),
                            _ => return Err(format!("line {line}: a field of something that is not a name")),
                        },
                        _ => return Err(format!("line {line}: a field of something that is not a name")),
                    };
                }
            } else {
                return Ok(e);
            }
        }
    }

    fn file_view(&mut self, out: u8) -> Res<(String, u8, String)> {
        if self.eat("any") {
            self.need("file")?;
            self.need("as")?;
            let name = self.name()?;
            return Ok((name, out, "#any".to_string()));
        }
        self.need("file")?;
        let at = match self.toks.get(self.pos).map(|t| t.0.clone()) {
            Some(Tok::Id(x)) => x,
            Some(Tok::Num(n)) => u64::try_from(n).map_err(|_| format!("line {}: file number must fit in usize", self.line()))?.to_string(),
            _ => return Err(format!("line {}: a file is a name or a number", self.line())),
        };
        self.next();
        self.need("as")?;
        let name = self.name()?;
        Ok((name, out, at))
    }

    fn primary(&mut self) -> Res<Expr> {
        let line = self.line();
        let kind = if let Tok::Num(n) = self.peek() {
            let n = *n;
            self.next();
            ExprKind::Num(n)
        } else if self.eat("true") {
            ExprKind::Bool(true)
        } else if self.eat("false") {
            ExprKind::Bool(false)
        } else if self.eat("(") {
            if self.eat(")") {
                return Ok(Expr { line, kind: ExprKind::Num(0) });
            }
            let e = self.expr()?;
            self.need(")")?;
            return Ok(e);
        } else if self.eat("[") {
            self.need("]")?;
            ExprKind::Call("#nil".into(), vec![])
        } else if self.at("b") && matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Str(_))) {
            self.next();
            let Tok::Str(text) = self.next() else { return self.fail("a byte string") };
            let mut bytes = vec![];
            let mut rest = text.as_str();
            while let Some(c) = rest.chars().next() {
                rest = &rest[c.len_utf8()..];
                if c != '\\' {
                    let mut buf = [0u8; 4];
                    bytes.extend(c.encode_utf8(&mut buf).bytes());
                    continue;
                }
                let Some(e) = rest.chars().next() else { return self.fail("a character after \\ in a byte string") };
                rest = &rest[e.len_utf8()..];
                bytes.push(match e {
                    'n' => 10,
                    'r' => 13,
                    't' => 9,
                    '0' => 0,
                    '\\' => 92,
                    '"' => 34,
                    'x' => {
                        let Some(v) = rest.get(..2).and_then(|h| u8::from_str_radix(h, 16).ok()) else { return self.fail("two hex digits after \\x") };
                        rest = &rest[2..];
                        v
                    }
                    _ => return self.fail("one of \\n \\r \\t \\0 \\\\ \\\" \\xHH in a byte string"),
                });
            }
            ExprKind::Call("#bytes".into(), bytes.into_iter().map(|b| Expr { line, kind: ExprKind::Num(b.into()) }).collect())
        } else if self.eat("|") {
            let mut args = self.list("|", |p| Ok(Expr { line: p.line(), kind: ExprKind::Var(p.name()?) }))?;
            args.push(self.expr()?);
            ExprKind::Call("#lam".into(), args)
        } else if self.eat("&") {
            let unique = self.eat("mut");
            if unique && self.at("own") && matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Id(_))) {
                self.next();
                let at = self.pos as i128;
                let x = self.name()?;
                let owner = Expr { line, kind: ExprKind::Var(x) };
                return Ok(Expr { line, kind: ExprKind::Call("#lend".into(), vec![owner, Expr { line, kind: ExprKind::Num(at) }]) });
            }
            let x = self.dotted()?;
            if !self.at("[") {
                return Ok(Expr { line, kind: ExprKind::Var(x) });
            }
            self.need("[")?;
            let (lo, hi) = self.bounds(Expr { line, kind: ExprKind::Var(x.clone()) })?;
            ExprKind::Part(x, Box::new(lo), Box::new(hi), unique)
        } else if (self.at("move") || self.at("own")) && matches!(self.toks.get(self.pos + 1).map(|t| &t.0), Some(Tok::Id(_))) {
            let how = if self.eat("move") { own::Pass::Move } else { self.next(); own::Pass::Make };
            let at = self.pos as i128;
            let x = self.name()?;
            let mut args = vec![Expr { line, kind: ExprKind::Var(x) }, Expr { line, kind: ExprKind::Num(at) }];
            if how == own::Pass::Make {
                self.need("[")?;
                args.push(self.binary(3)?);
                self.need("..")?;
                args.push(self.binary(3)?);
                self.need("]")?;
            }
            ExprKind::Call(how.marker().into(), args)
        } else if self.eat("old") {
            self.need("(")?;
            self.eat("*");
            let x = self.dotted()?;
            self.need(")")?;
            ExprKind::Old(x)
        } else if self.eat("if") {
            let c = self.expr()?;
            self.need("{")?;
            let a = self.expr()?;
            self.need("}")?;
            self.need("else")?;
            let b = if self.at("if") {
                self.primary()?
            } else {
                self.need("{")?;
                let b = self.expr()?;
                self.need("}")?;
                b
            };
            ExprKind::If(Box::new(c), Box::new(a), Box::new(b))
        } else if self.eat("match") {
            let e = self.expr()?;
            self.need("{")?;
            let arms = self.list("}", |p| {
                NESTED.with(|n| n.borrow_mut().clear());
                let pat = p.pattern()?;
                let names = NESTED.with(|n| std::mem::take(&mut *n.borrow_mut()));
                let body = p.expr()?;
                Ok((pat, nested(&body, &names)))
            })?;
            ExprKind::Match(Box::new(e), arms)
        } else {
            let name = self.path()?;
            if self.is_call() {
                self.invocation(line, name)?
            } else if self.eat("::") {
                let ty = self.instance.resolve(&name).unwrap_or(name);
                if self.layouts.contains_key(&ty) || crate::lower::limit(&ty).is_some() {
                    self.layout_member(line, ty)?
                } else {
                    let variant = self.name()?;
                    let args = if self.eat("(") { self.list(")", Self::expr)? } else { vec![] };
                    ExprKind::Make(ty, variant, args)
                }
            } else if self.at("{") && self.structs.iter().any(|d| d.0 == name) {
                self.next();
                let given = self.list("}", |p| {
                    let f = p.name()?;
                    p.need(":")?;
                    Ok((f, p.expr()?))
                })?;
                let fields = self.structs.iter().find(|d| d.0 == name).map(|d| d.1.clone()).unwrap_or_default();
                if given.len() != fields.len() {
                    return Err(format!("line {line}: {name} has {} fields", fields.len()));
                }
                let mut args = vec![];
                for (f, _) in &fields {
                    match given.iter().find(|(g, _)| g == f) {
                        Some((_, e)) => args.push(e.clone()),
                        None => return Err(format!("line {line}: the field {f} of {name} is missing")),
                    }
                }
                ExprKind::Make("{}".into(), name, args)
            } else if let Some(c) = self.consts.iter().find(|c| c.0 == name) {
                ExprKind::Num(c.1)
            } else {
                ExprKind::Var(name)
            }
        };
        Ok(Expr { line, kind })
    }
}

impl Parser {
    fn flow(&mut self) -> Res<Option<StmtKind<arena::Source>>> {
        let after = self.toks.get(self.pos + 1).map(|t| t.0.clone());
        let word = |t: &Option<Tok>, w: &str| matches!(t, Some(Tok::Id(s)) if s == w) || matches!(t, Some(Tok::Sym(s)) if *s == w);
        if self.at("continue") && word(&after, ";") {
            self.next();
            self.next();
            return Ok(Some(StmtKind::Call("#continue".into(), vec![])));
        }
        let looping = self.at("loop") && ["{", "invariant", "decreases"].iter().any(|w| word(&after, w));
        let counting = self.at("for") && matches!(after, Some(Tok::Id(_))) && matches!(self.toks.get(self.pos + 2).map(|t| &t.0), Some(Tok::Id(s)) if s == "in");
        if !looping && !counting {
            return Ok(None);
        }
        let at = self.line();
        self.next();
        let mut range = None;
        if counting {
            let x = self.name()?;
            self.need("in")?;
            let lo = self.binary(3)?;
            self.need("..")?;
            let hi = self.binary(3)?;
            range = Some((x, lo, hi));
        }
        self.loop_body(at, range, vec![]).map(Some)
    }

    fn loop_body(&mut self, at: u32, range: Option<(String, Expr, Expr)>, mut body: Vec<arena::Source>) -> Res<StmtKind<arena::Source>> {
        let mut invs = vec![];
        while self.eat("invariant") {
            let more = self.named("invariant", at, invs.len())?;
            invs.extend(more);
        }
        let line = self.line();
        let m = match self.eat("decreases") {
            true => {
                let m = self.expr()?;
                self.eat(",");
                m
            }
            false => Expr { line, kind: ExprKind::Num(-1) },
        };
        body.extend(self.block()?);
        let Some((x, lo, hi)) = range else {
            return Ok(StmtKind::While(Expr { line: at, kind: ExprKind::Bool(true) }, invs, m, body));
        };
        let i = Expr { line: at, kind: ExprKind::Var(x.clone()) };
        let cond = Expr { line: at, kind: ExprKind::Bin("<", Box::new(i.clone()), Box::new(hi.clone())) };
        let inner = arena::Source::Code(at, StmtKind::While(cond, invs, m, body));
        let mark = Expr { line: at, kind: ExprKind::Call("#for".into(), vec![i, lo, hi]) };
        Ok(StmtKind::If(mark, vec![inner], vec![]))
    }
}

#[cfg(test)]
mod cached_input_tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn declaration_snapshot_restores_constant_type_signature_and_lemma_label() -> Res<()> {
        let text = "const LIMIT: usize = 17;
            spec type Wrapped<A> { Wrap(A) }
            spec fn inner<A>(w: Wrapped<A>) -> A { match w { Wrapped::Wrap(x) => x } }
            proof fn stable(n: nat) ensures same: n == n {}";
        share_files(vec![("lib.peli", text)])?;
        let files = vec![("lib".into(), "lib.peli".into(), parse(text)?)];
        let body = "pub fn read(x: usize) -> (r: usize) ensures r == LIMIT { return LIMIT; }";
        let expected = parse(body)?;
        let sig = crate::poly::signatures();
        assert!(sig.contains_key("inner"));
        let state = Declarations::capture(&files);
        std::thread::spawn(move || {
            assert!(crate::spectype::find("Wrapped").is_none());
            assert_ne!(parse(body)?, expected);
            assert!(label("stable", "ensures", 0, 1).is_none());
            state.install(&files);
            assert_eq!(parse(body)?, expected);
            assert_eq!(crate::poly::signatures(), sig);
            assert!(crate::spectype::find("Wrapped").is_some());
            assert_eq!(label("stable", "ensures", 0, 1).as_deref(), Some("same"));
            Ok::<(), String>(())
        }).join().unwrap()
    }

    #[test]
    fn nested_arguments_leave_shared_tokens_unmodified() -> Res<()> {
        let text = "Map<nat, Seq<nat>>";
        let mut cache = TokenCache::default();
        let original = cache.scoped(|| tokens(text))?;
        for _ in 0..3 {
            cache.scoped(|| {
                let mut parser = Parser::new(text)?;
                assert!(Arc::ptr_eq(&original, &parser.toks));
                assert_eq!(parser.field()?, "Map<int,Seq<int>>");
                assert_eq!(*parser.peek(), Tok::End);
                assert!(!Arc::ptr_eq(&original, &parser.toks));
                Ok::<(), String>(())
            })?;
        }
        assert_eq!(original.as_slice(), lex(text)?);
        Ok(())
    }

    #[test]
    fn token_identity_includes_lines_and_invalid_inputs_do_not_stick() -> Res<()> {
        let mut cache = TokenCache::default();
        let a = cache.scoped(|| tokens("value >> 1"))?;
        assert_eq!(a[1], (Tok::Sym(">>"), 1));
        let b = cache.scoped(|| tokens("\nvalue >> 1"))?;
        assert_eq!(b[1], (Tok::Sym(">>"), 2));
        assert!(cache.scoped(|| tokens("\"unclosed")).is_err());
        assert!(Arc::ptr_eq(&a, &cache.scoped(|| tokens("value >> 1"))?));
        cache.scoped(|| {
            for i in 0..1100 {
                let _ = tokens(&format!("x{i}"))?;
            }
            Ok::<(), String>(())
        })?;
        assert!(cache.files.len() <= 1024);
        assert_eq!(a, cache.scoped(|| tokens("value >> 1"))?);
        Ok(())
    }
}

#[cfg(test)]
#[path = "field_range_tests.rs"]
mod field_range_tests;

#[cfg(test)]
#[path = "outcome_tests.rs"]
mod outcome_tests;

#[cfg(test)]
#[path = "choice_tests.rs"]
mod choice_tests;

#[cfg(test)]
#[path = "record_view_tests.rs"]
mod record_view_tests;

#[cfg(test)]
#[path = "open_tests.rs"]
mod open_tests;
