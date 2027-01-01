use crate::tree::{Binary, Endian, Expr, Kind, NumberSource, Type, Unit};
use std::collections::{BTreeMap, VecDeque};

type Result<T> = std::result::Result<T, String>;

pub(crate) type Scope = BTreeMap<String, Constant>;

#[derive(Debug)]
pub(crate) struct Constant {
    ty: Type,
    value: Value,
}

impl Constant {
    pub(crate) fn kind(&self) -> Kind {
        match (self.ty, &self.value) {
            (Type::Bool, Truth(v)) => Kind::Truth(*v),
            (Type::Number(unit), Number(n)) => Kind::Number(*n, unit, NumberSource::Constant),
            (Type::View(Unit::BYTE, false), Bytes(bytes)) => Kind::Bytes(bytes.clone()),
            _ => unreachable!(),
        }
    }
}

pub(crate) struct Definition {
    pub line: usize,
    pub name: String,
    pub ty: Type,
    pub rhs: Expr,
}

pub(crate) fn valid_name(name: &str) -> bool {
    !matches!(name, "result" | "error")
        && !crate::lex::keyword(name)
        && !crate::specialize::reserved(name)
}

pub(crate) fn resolve(defs: &[Definition]) -> Result<Scope> {
    let mut ids = BTreeMap::new();
    for (id, def) in defs.iter().enumerate() {
        if ids.insert(&def.name, id).is_some() {
            return Err(format!(
                "line {}: repeated constant '{}'",
                def.line, def.name
            ));
        }
    }
    let mut waiting = vec![0; defs.len()];
    let mut users = vec![Vec::new(); defs.len()];
    let mut ready = VecDeque::new();
    for (id, def) in defs.iter().enumerate() {
        let mut terms = vec![&def.rhs];
        while let Some(x) = terms.pop() {
            match &x.kind {
                Kind::Number(..) | Kind::Truth(_) | Kind::Bytes(_) => {}
                Kind::Name(name) => {
                    let dep = ids
                        .get(name)
                        .ok_or_else(|| format!("line {}: unknown constant '{name}'", x.line))?;
                    users[*dep].push(id);
                    waiting[id] += 1;
                }
                Kind::Not(a) | Kind::Length(a) | Kind::Zeros(_, a) => terms.push(a),
                Kind::Binary(_, a, b) | Kind::Index(a, b, _) => {
                    terms.extend([b.as_ref(), a.as_ref()])
                }
                Kind::Range(a, lo, hi) => {
                    terms.extend(hi.as_deref());
                    terms.extend(lo.as_deref());
                    terms.push(a);
                }
                _ => {
                    return Err(format!(
                        "line {}: only pure scalar or byte literal expressions in constants",
                        x.line
                    ))
                }
            }
        }
        if waiting[id] == 0 {
            ready.push_back(id);
        }
    }
    let mut scope = Scope::new();
    while let Some(id) = ready.pop_front() {
        let def = &defs[id];
        let value = evaluate(&def.rhs, &scope)?;
        match (def.ty, &value) {
            (Type::Bool, Truth(_)) | (Type::View(Unit::BYTE, false), Bytes(_)) => {}
            (Type::Number(_), Number(n)) if *n <= def.ty.maximum() => {}
            (Type::Number(_), Number(_)) => {
                return Err(format!(
                    "line {}: constant '{}' exceeds its declared width",
                    def.line, def.name
                ))
            }
            _ => {
                return Err(format!(
                    "line {}: incorrect type for constant '{}'",
                    def.line, def.name
                ))
            }
        };
        scope.insert(def.name.clone(), Constant { ty: def.ty, value });
        for &user in &users[id] {
            waiting[user] -= 1;
            if waiting[user] == 0 {
                ready.push_back(user);
            }
        }
    }
    if let Some(id) = waiting.iter().position(|n| *n != 0) {
        let def = &defs[id];
        return Err(format!(
            "line {}: cyclic dependency of constant '{}'",
            def.line, def.name
        ));
    }
    Ok(scope)
}

#[derive(Debug, Clone)]
enum Value {
    Number(u64),
    Truth(bool),
    Bytes(crate::tree::Bytes),
}
use Value::*;

fn evaluate(x: &Expr, scope: &Scope) -> Result<Value> {
    let bad = || format!("line {}: incompatible constant operands", x.line);
    let bounds = || format!("line {}: byte constant access out of bounds", x.line);
    let index = |e: &Expr| match evaluate(e, scope)? {
        Number(n) => usize::try_from(n).map_err(|_| bounds()),
        _ => Err(bad()),
    };
    let view = |e: &Expr| match evaluate(e, scope)? {
        Bytes(bytes) => Ok(bytes),
        _ => Err(bad()),
    };
    match &x.kind {
        Kind::Number(n, ..) => Ok(Number(*n)),
        Kind::Truth(v) => Ok(Truth(*v)),
        Kind::Bytes(bytes) => Ok(Bytes(bytes.clone())),
        Kind::Name(name) => Ok(scope[name].value.clone()),
        Kind::Length(a) => Ok(Number(view(a)?.as_slice().len() as u64)),
        Kind::Range(a, lo, hi) => {
            let data = view(a)?;
            let first = lo.as_deref().map(index).transpose()?.unwrap_or(0);
            let last = hi
                .as_deref()
                .map(index)
                .transpose()?
                .unwrap_or(data.as_slice().len());
            Ok(Bytes(data.part(first, last).ok_or_else(bounds)?))
        }
        Kind::Index(a, i, field) => {
            let data = view(a)?;
            let at = index(i)?;
            let (width, order) = match field {
                Some(field) if !field.unit.integer() => return Err(bad()),
                Some(field) => (field.unit.width(), field.order),
                None => (1, Endian::Little),
            };
            let part = data
                .as_slice()
                .get(at..)
                .and_then(|tail| tail.get(..width))
                .ok_or_else(bounds)?;
            let mut n = 0;
            for (j, byte) in part.iter().enumerate() {
                let shift = if order == Endian::Big {
                    width - j - 1
                } else {
                    j
                };
                n |= u64::from(*byte) << (shift * 8);
            }
            Ok(Number(n))
        }
        Kind::Zeros(op, a) => match evaluate(a, scope)? {
            Number(n) => Ok(Number(op.evaluate(n))),
            _ => Err(bad()),
        },
        Kind::Not(a) => match evaluate(a, scope)? {
            Truth(v) => Ok(Truth(!v)),
            _ => Err(bad()),
        },
        Kind::Binary(op, a, b) => {
            use Binary::*;
            match (evaluate(a, scope)?, evaluate(b, scope)?) {
                (Number(a), Number(b)) => {
                    let result = match op {
                        Word(op) => Some(op.evaluate(a, b)),
                        Add => a.checked_add(b),
                        Sub => a.checked_sub(b),
                        Mul => a.checked_mul(b),
                        Div | Mod if b == 0 => {
                            return Err(format!("line {}: zero divisor in constant", x.line))
                        }
                        Div => Some(a / b),
                        Mod => Some(a % b),
                        Shl | Shr if b >= 64 => {
                            return Err(format!("line {}: invalid shift in constant", x.line))
                        }
                        Shl => (a <= u64::MAX >> b).then(|| a << b),
                        Shr => Some(a >> b),
                        Band => Some(a & b),
                        Bor => Some(a | b),
                        Xor => Some(a ^ b),
                        Eq => return Ok(Truth(a == b)),
                        Ne => return Ok(Truth(a != b)),
                        Lt => return Ok(Truth(a < b)),
                        Le => return Ok(Truth(a <= b)),
                        Gt => return Ok(Truth(a > b)),
                        Ge => return Ok(Truth(a >= b)),
                        _ => return Err(bad()),
                    };
                    result
                        .map(Number)
                        .ok_or_else(|| format!("line {}: unsigned overflow in constant", x.line))
                }
                (Truth(a), Truth(b)) => match op {
                    Eq => Ok(Truth(a == b)),
                    Ne => Ok(Truth(a != b)),
                    And => Ok(Truth(a && b)),
                    Or => Ok(Truth(a || b)),
                    _ => Err(bad()),
                },
                _ => Err(bad()),
            }
        }
        _ => unreachable!(),
    }
}
