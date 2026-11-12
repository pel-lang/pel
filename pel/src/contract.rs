use crate::syntax::{Expr, ExprKind, FnDef, Item, SpecDef, Type};
use crate::Res;
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq)]
enum V {
    N(i128),
    B(bool),
    S(Vec<i128>),
}

struct Env<'a> {
    specs: &'a HashMap<String, &'a SpecDef>,
    vars: HashMap<String, V>,
    old: HashMap<String, V>,
    depth: usize,
}

fn num(v: V) -> Res<i128> {
    match v {
        V::N(n) => Ok(n),
        V::B(b) => Ok(b as i128),
        V::S(_) => Err("a slice where a number was expected".into()),
    }
}

fn truth(v: V) -> Res<bool> {
    match v {
        V::B(b) => Ok(b),
        _ => Err("a number where a bool was expected".into()),
    }
}

fn big<T>(x: Option<T>) -> Res<T> {
    x.ok_or_else(|| "a number too large to test".to_string())
}

impl Env<'_> {
    fn eval(&mut self, e: &Expr) -> Res<V> {
        Ok(match &e.kind {
            ExprKind::Num(n) => V::N(*n),
            ExprKind::Bool(b) => V::B(*b),
            ExprKind::Var(x) => self.vars.get(x).cloned().ok_or_else(|| format!("line {}: unknown name {x}", e.line))?,
            ExprKind::Old(x) => self.old.get(x).cloned().ok_or_else(|| format!("line {}: unknown old({x})", e.line))?,
            ExprKind::Len(s) => match self.eval(s)? {
                V::S(v) => V::N(v.len() as i128),
                _ => return Err(format!("line {}: len of a number", e.line)),
            },
            ExprKind::Index(s, i) => {
                let s = self.eval(s)?;
                let i = num(self.eval(i)?)?;
                match s {
                    V::S(v) => V::N(usize::try_from(i).ok().and_then(|i| v.get(i).copied()).unwrap_or(0)),
                    _ => return Err(format!("line {}: index into a number", e.line)),
                }
            }
            ExprKind::Not(a) => V::B(!truth(self.eval(a)?)?),
            ExprKind::Cast(a, _) => self.eval(a)?,
            ExprKind::If(c, a, b) => match truth(self.eval(c)?)? {
                true => self.eval(a)?,
                false => self.eval(b)?,
            },
            ExprKind::Quant(all, x, lo, hi, body) => {
                let (lo, hi) = (num(self.eval(lo)?)?, num(self.eval(hi)?)?);
                if hi - lo > 100_000 {
                    return Err(format!("line {}: a range too large to test", e.line));
                }
                let saved = self.vars.get(x).cloned();
                let mut out = *all;
                for k in lo..hi.max(lo) {
                    self.vars.insert(x.clone(), V::N(k));
                    if truth(self.eval(body)?)? != *all {
                        out = !*all;
                        break;
                    }
                }
                match saved {
                    Some(v) => self.vars.insert(x.clone(), v),
                    None => self.vars.remove(x),
                };
                V::B(out)
            }
            ExprKind::Call(f, args) => {
                let Some(d) = self.specs.get(f).copied() else {
                    return Err(format!("line {}: {f} is not a spec fn", e.line));
                };
                if self.depth > 2000 {
                    return Err(format!("line {}: {f} recurses too deep to test", e.line));
                }
                let mut vars = HashMap::new();
                for ((p, _), a) in d.params.iter().zip(args) {
                    vars.insert(p.clone(), self.eval(a)?);
                }
                let mut inner = Env { specs: self.specs, vars, old: HashMap::new(), depth: self.depth + 1 };
                inner.eval(&d.body)?
            }
            ExprKind::Bin(op, a, b) => {
                let x = self.eval(a)?;
                match *op {
                    "&&" if !truth(x.clone())? => return Ok(V::B(false)),
                    "||" if truth(x.clone())? => return Ok(V::B(true)),
                    "==>" if !truth(x.clone())? => return Ok(V::B(true)),
                    _ => {}
                }
                let y = self.eval(b)?;
                match *op {
                    "&&" | "||" | "==>" => V::B(truth(y)?),
                    "<==>" => V::B(truth(x)? == truth(y)?),
                    "==" => V::B(x == y),
                    "!=" => V::B(x != y),
                    _ => {
                        let (x, y) = (num(x)?, num(y)?);
                        match *op {
                            "<" => V::B(x < y),
                            "<=" => V::B(x <= y),
                            ">" => V::B(x > y),
                            ">=" => V::B(x >= y),
                            "+" => V::N(big(x.checked_add(y))?),
                            "-" => V::N((x - y).max(0)),
                            "*" => V::N(big(x.checked_mul(y))?),
                            "/" => V::N(if y == 0 { 0 } else { x / y }),
                            "%" => V::N(if y == 0 { x } else { x % y }),
                            "&" => V::N(x & y),
                            "|" => V::N(x | y),
                            "^" => V::N(x ^ y),
                            "<<" => V::N(big(u32::try_from(y).ok().and_then(|k| x.checked_mul(big(2i128.checked_pow(k)).ok()?)))?),
                            ">>" => V::N(u32::try_from(y).ok().and_then(|k| 2i128.checked_pow(k)).map_or(0, |p| x / p)),
                            _ => return Err(format!("line {}: {op} cannot be tested", e.line)),
                        }
                    }
                }
            }
            _ => return Err(format!("line {}: this expression cannot be tested", e.line)),
        })
    }
}

pub struct Case {
    pub line: u32,
    pub input: Vec<u8>,
    pub output: Vec<u8>,
}

fn quoted(text: &str, line: u32) -> Res<(Vec<u8>, &str)> {
    let rest = text.trim_start();
    let Some(body) = rest.strip_prefix('"') else { return Err(format!("line {line}: expected a quoted string")) };
    let mut out = vec![];
    let mut chars = body.char_indices();
    while let Some((i, c)) = chars.next() {
        match c {
            '"' => return Ok((out, &body[i + 1..])),
            '\\' => match chars.next().map(|(_, c)| c) {
                Some('n') => out.push(10),
                Some('t') => out.push(9),
                Some('\\') => out.push(92),
                Some('"') => out.push(34),
                _ => return Err(format!("line {line}: unknown escape")),
            },
            c => {
                let mut buf = [0; 4];
                out.extend(c.encode_utf8(&mut buf).bytes());
            }
        }
    }
    Err(format!("line {line}: the string is not closed"))
}

pub fn cases(text: &str) -> Res<Vec<Case>> {
    let mut out = vec![];
    for (n, raw) in text.lines().enumerate() {
        let line = n as u32 + 1;
        let t = raw.trim();
        if t.is_empty() || t.starts_with("//") {
            continue;
        }
        let (input, rest) = quoted(t, line)?;
        let Some(rest) = rest.trim_start().strip_prefix("->") else {
            return Err(format!("line {line}: expected \"input\" -> \"output\""));
        };
        let (output, rest) = quoted(rest, line)?;
        if !rest.trim().is_empty() {
            return Err(format!("line {line}: unexpected text after the output"));
        }
        out.push(Case { line, input, output });
    }
    Ok(out)
}

fn holds(f: &FnDef, specs: &HashMap<String, &SpecDef>, clauses: &[Expr], vars: &HashMap<String, V>, old: &HashMap<String, V>) -> Res<bool> {
    let mut env = Env { specs, vars: vars.clone(), old: old.clone(), depth: 0 };
    for c in clauses {
        if !truth(env.eval(c).map_err(|e| format!("{}: {e}", f.name))?)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn show(b: &[i128]) -> String {
    let bytes: Vec<u8> = b.iter().map(|&x| x as u8).collect();
    format!("{:?}", String::from_utf8_lossy(&bytes))
}

pub fn check(f: &FnDef, items: &[Item], cases: &[Case]) -> Res<Vec<String>> {
    let specs: HashMap<String, &SpecDef> = items
        .iter()
        .filter_map(|i| match i {
            Item::Spec(d) => Some((d.name.clone(), d)),
            _ => None,
        })
        .collect();
    let (input, out, r) = match (f.params.as_slice(), &f.result) {
        ([(i, Type::Slice(false, ..)), (o, Type::Slice(true, ..))], Some((r, _))) => (i, o, r),
        _ => return Err("tests need main(input: &[u8], out: &mut [u8]) -> (r: usize)".into()),
    };
    let mut problems = vec![];
    for c in cases {
        let size = (c.input.len() + c.output.len() + 16).max(64);
        let start = vec![0i128; size];
        let mut vars = HashMap::new();
        vars.insert(input.clone(), V::S(c.input.iter().map(|&b| b as i128).collect()));
        vars.insert(out.clone(), V::S(start.clone()));
        let old: HashMap<String, V> = vars.clone();
        if !holds(f, &specs, &f.requires, &vars, &old)? {
            problems.push(format!("line {}: requires is false for this input", c.line));
            continue;
        }
        let allows = |bytes: &[i128], n: usize| -> Res<bool> {
            let mut v = vars.clone();
            let mut buf = start.clone();
            buf[..bytes.len()].copy_from_slice(bytes);
            v.insert(out.clone(), V::S(buf));
            v.insert(r.clone(), V::N(n as i128));
            holds(f, &specs, &f.ensures, &v, &old)
        };
        let want: Vec<i128> = c.output.iter().map(|&b| b as i128).collect();
        if !allows(&want, want.len())? {
            problems.push(format!("line {}: the contract does not allow the expected output {}", c.line, show(&want)));
            continue;
        }
        let mut others: Vec<(Vec<i128>, usize)> = vec![(vec![], 0)];
        for k in 0..want.len() {
            let mut w = want.clone();
            w[k] = (w[k] + 1) % 256;
            others.push((w, want.len()));
        }
        if !want.is_empty() {
            others.push((want[..want.len() - 1].to_vec(), want.len() - 1));
        }
        let mut longer = want.clone();
        longer.push(48);
        others.push((longer, want.len() + 1));
        for (w, n) in others {
            if w[..n] != want[..] && allows(&w, n)? {
                problems.push(format!(
                    "line {}: the contract also allows the output {} instead of {}",
                    c.line,
                    show(&w[..n]),
                    show(&want)
                ));
                break;
            }
        }
    }
    Ok(problems)
}
