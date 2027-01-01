use crate::tree::{Binary, Endian, Expr, Kind, NumberSource, Type, Unit};
use std::collections::{BTreeMap, VecDeque};

type Result<T> = std::result::Result<T, String>;

pub(crate) type Scope = BTreeMap<String, Constant>;

#[derive(Clone, Debug)]
pub(crate) enum Constant {
    Number(u64, Unit),
    Truth(bool),
    Bytes(crate::tree::Bytes),
}
use Constant::*;

impl Constant {
    pub(crate) fn kind(&self) -> Kind {
        match self {
            Truth(v) => Kind::Truth(*v),
            Number(n, unit) => Kind::Number(*n, *unit, NumberSource::Constant),
            Bytes(bytes) => Kind::Bytes(bytes.clone()),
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
                Kind::Not(a)
                | Kind::Neg(a)
                | Kind::Cast(_, a)
                | Kind::Length(a)
                | Kind::Zeros(_, a) => terms.push(a),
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
        let value = match (def.ty, evaluate(&def.rhs, &scope)?) {
            (Type::Bool, v @ Truth(_)) | (Type::View(Unit::BYTE, false), v @ Bytes(_)) => v,
            (Type::Number(to), Number(n, from)) => {
                if integer(n, from) != integer(to.truncate(n), to) {
                    return Err(format!(
                        "line {}: constant '{}' exceeds its declared width",
                        def.line, def.name
                    ));
                }
                Number(n, to)
            }
            _ => {
                return Err(format!(
                    "line {}: incorrect type for constant '{}'",
                    def.line, def.name
                ))
            }
        };
        scope.insert(def.name.clone(), value);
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

fn integer(n: u64, unit: Unit) -> i128 {
    if unit.signed() {
        i128::from(n as i64)
    } else {
        i128::from(n)
    }
}

pub(crate) fn operand_unit(op: Binary, left: (&Expr, Unit), right: (&Expr, Unit)) -> Option<Unit> {
    use crate::tree::WordOp;
    use Binary::*;
    let (a, l) = left;
    let (b, r) = right;
    if !l.integer() || !r.integer() || matches!(op, And | Or) {
        return None;
    }
    if l.unsigned() && r.unsigned() {
        return Some(Unit::WORD);
    }
    match op {
        Shl | Shr => r.unsigned().then_some(Unit::I64),
        Word(WordOp::Carry | WordOp::High) => None,
        _ => {
            let signed = |e: &Expr, u: Unit| {
                u.signed()
                    || matches!(e.kind, Kind::Number(n, Unit::WORD, NumberSource::Literal) if n <= i64::MAX as u64)
            };
            (signed(a, l) && signed(b, r)).then_some(Unit::I64)
        }
    }
}

fn numeric(line: usize, op: Binary, unit: Unit, a: u64, b: u64) -> Result<Constant> {
    use Binary::*;
    let signed = unit.signed();
    let (x, y) = (a as i64, b as i64);
    let order = || integer(a, unit).cmp(&integer(b, unit));
    let result = match op {
        Word(op) => Some(op.evaluate(a, b)),
        Div | Mod if b == 0 => return Err(format!("line {line}: zero divisor in constant")),
        Add if signed => x.checked_add(y).map(|v| v as u64),
        Sub if signed => x.checked_sub(y).map(|v| v as u64),
        Mul if signed => x.checked_mul(y).map(|v| v as u64),
        Div if signed => x.checked_div(y).map(|v| v as u64),
        Mod if signed => x.checked_rem(y).map(|v| v as u64),
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        Div => Some(a / b),
        Mod => Some(a % b),
        Shl | Shr if b >= 64 => return Err(format!("line {line}: invalid shift in constant")),
        Shl => (signed || a <= u64::MAX >> b).then(|| a << b),
        Shr if signed => Some((x >> b) as u64),
        Shr => Some(a >> b),
        Band => Some(a & b),
        Bor => Some(a | b),
        Xor => Some(a ^ b),
        Eq => return Ok(Truth(a == b)),
        Ne => return Ok(Truth(a != b)),
        Lt => return Ok(Truth(order().is_lt())),
        Le => return Ok(Truth(order().is_le())),
        Gt => return Ok(Truth(order().is_gt())),
        Ge => return Ok(Truth(order().is_ge())),
        And | Or => unreachable!(),
    };
    result.map(|n| Number(n, unit)).ok_or_else(|| {
        let kind = if signed { "signed" } else { "unsigned" };
        format!("line {line}: {kind} overflow in constant")
    })
}

fn evaluate(x: &Expr, scope: &Scope) -> Result<Constant> {
    let bad = || format!("line {}: incompatible constant operands", x.line);
    let bounds = || format!("line {}: byte constant access out of bounds", x.line);
    let index = |e: &Expr| match evaluate(e, scope)? {
        Number(n, u) => usize::try_from(integer(n, u)).map_err(|_| bounds()),
        _ => Err(bad()),
    };
    let view = |e: &Expr| match evaluate(e, scope)? {
        Bytes(bytes) => Ok(bytes),
        _ => Err(bad()),
    };
    match &x.kind {
        Kind::Number(n, u, _) => Ok(Number(*n, *u)),
        Kind::Truth(v) => Ok(Truth(*v)),
        Kind::Bytes(bytes) => Ok(Bytes(bytes.clone())),
        Kind::Name(name) => Ok(scope[name].clone()),
        Kind::Length(a) => Ok(Number(view(a)?.as_slice().len() as u64, Unit::WORD)),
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
            let (unit, order) = match field {
                Some(field) if !field.unit.integer() => return Err(bad()),
                Some(field) => (field.unit, field.order),
                None => (Unit::BYTE, Endian::Little),
            };
            let width = unit.width();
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
            Ok(Number(unit.truncate(n), unit))
        }
        Kind::Zeros(op, a) => match evaluate(a, scope)? {
            Number(n, _) => Ok(Number(op.evaluate(n), Unit::WORD)),
            _ => Err(bad()),
        },
        Kind::Not(a) => match evaluate(a, scope)? {
            Truth(v) => Ok(Truth(!v)),
            Number(n, u) => Ok(Number(!n, if u.signed() { Unit::I64 } else { Unit::WORD })),
            _ => Err(bad()),
        },
        Kind::Neg(a) => match evaluate(a, scope)? {
            Number(n, u) if u.signed() => (n as i64)
                .checked_neg()
                .map(|v| Number(v as u64, Unit::I64))
                .ok_or_else(|| format!("line {}: signed overflow in constant", x.line)),
            _ => Err(bad()),
        },
        Kind::Cast(to, a) => match evaluate(a, scope)? {
            Number(n, _) => Ok(Number(to.truncate(n), *to)),
            _ => Err(bad()),
        },
        Kind::Binary(op, a, b) => {
            use Binary::*;
            match (evaluate(a, scope)?, evaluate(b, scope)?) {
                (Number(l, lu), Number(r, ru)) => {
                    let unit = operand_unit(*op, (a, lu), (b, ru)).ok_or_else(bad)?;
                    numeric(x.line, *op, unit, l, r)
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
