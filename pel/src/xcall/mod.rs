use super::{Expr, ExprKind, FnDef, HashMap, Res, StmtKind, Type, ARGS};
use std::collections::BTreeMap;

mod lower;
mod proof;

pub(crate) const MODEL: &str = concat!(
    include_str!("../../../prover/theories/xstack.thy"),
    "\n",
    include_str!("../xframe.thy"),
    "\n",
    include_str!("../xlink.thy")
);

pub(crate) struct Object {
    pub name: String,
    pub source: String,
}

pub(crate) struct Image {
    pub bytes: Vec<u8>,
    pub source: String,
    pub objects: Vec<Object>,
    pub stack: Option<usize>,
}

#[derive(Clone, Copy, PartialEq)]
enum Param {
    Word,
    Slice(bool),
}

struct Signature {
    params: Vec<Param>,
    need: usize,
}

impl Signature {
    fn new(f: &FnDef) -> Res<Self> {
        if f.given.is_some()
            || f.conv.is_some()
            || f.signed_abi.is_some()
            || f.body.is_none()
            || !matches!(&f.result, Some((_, Type::Name(t, None))) if t == "usize")
        {
            return Err(
                "x86_calls needs a compiled usize result and the standard convention".into(),
            );
        }
        let mut params = Vec::new();
        let mut count = 0;
        for (_, t) in &f.params {
            let p = match t {
                Type::Name(t, None) if t == "usize" => Param::Word,
                Type::Slice(false, t, _) if t == "u8" || t == "u64" => Param::Slice(t == "u64"),
                _ => return Err("x86_calls takes usize, &[u8] or &[u64] parameters".into()),
            };
            count += if p == Param::Word { 1 } else { 2 };
            params.push(p);
        }
        if count > ARGS.len() {
            return Err("x86_calls takes up to six argument registers".into());
        }
        Ok(Self { params, need: 0 })
    }
}

#[derive(Debug)]
enum Inst {
    Frame(u8),
    Move(u8, u8),
    Save(u8, u8),
    Fill(u8, u8),
    Call(String),
    Literal(u8, u64),
    Binary(&'static str),
    Release(u8),
    Ret,
}

impl Inst {
    fn bytes(&self) -> Vec<u8> {
        match *self {
            Self::Frame(n) => vec![72, 131, 236, n],
            Self::Move(d, s) => vec![
                72 | ((s >> 3) << 2) | (d >> 3),
                137,
                192 | ((s & 7) << 3) | (d & 7),
            ],
            Self::Save(r, i) | Self::Fill(r, i) => vec![
                72 | ((r >> 3) << 2),
                if matches!(self, Self::Save(..)) {
                    137
                } else {
                    139
                },
                68 | ((r & 7) << 3),
                36,
                8 * i,
            ],
            Self::Call(_) => vec![232, 0, 0, 0, 0],
            Self::Literal(d, n) if d < 8 && n <= u32::MAX as u64 => {
                let mut bytes = vec![184 + d];
                bytes.extend((n as u32).to_le_bytes());
                bytes
            }
            Self::Literal(d, n) => {
                let mut bytes = vec![72 | (d >> 3), 184 + (d & 7)];
                bytes.extend(n.to_le_bytes());
                bytes
            }
            Self::Binary(op) => vec![72, binary(op).0, 208],
            Self::Release(n) => vec![72, 131, 196, n],
            Self::Ret => vec![195],
        }
    }
}

fn binary(op: &str) -> (u8, &'static str, &'static str) {
    match op {
        "+" => (1, "XAdd", "WADD"),
        "-" => (41, "XSub", "WSUB"),
        "&" => (33, "XAnd", "BAND"),
        "|" => (9, "XOr", "BOR"),
        "^" => (49, "XXor", "BXOR"),
        _ => unreachable!(),
    }
}

type Signatures = BTreeMap<String, Signature>;

struct Body {
    name: String,
    bytes: Vec<u8>,
    ops: Vec<(usize, Inst)>,
    imports: Vec<String>,
    start: usize,
}

pub(crate) fn compile<'a>(
    functions: impl Iterator<Item = (&'a FnDef, &'a [String])>,
) -> Res<Image> {
    let mut signatures = Signatures::new();
    let mut objects = Vec::new();
    let mut bodies = Vec::new();
    for (f, imports) in functions {
        let name = f.name.clone();
        let context = |e: String| format!("{name}.pel: {e}");
        let mut sig = Signature::new(f).map_err(context)?;
        let mut ops = Vec::new();
        let mut bytes = Vec::new();
        let leaf = if imports.is_empty() {
            let (code, source) = super::compile(f, std::iter::empty()).map_err(context)?;
            bytes = code;
            Some(source)
        } else {
            let (instructions, depth) = lower::compile(f, &sig, &signatures).map_err(context)?;
            sig.need = depth;
            for op in instructions {
                let offset = bytes.len();
                bytes.extend(op.bytes());
                ops.push((offset, op));
            }
            None
        };
        let body = Body {
            name: name.clone(),
            bytes,
            ops,
            imports: imports.to_vec(),
            start: 0,
        };
        signatures.insert(name.clone(), sig);
        objects.push(Object {
            name,
            source: match leaf {
                Some(text) => proof::leaf(&body, &signatures, text),
                None => proof::caller(&body, &signatures),
            },
        });
        bodies.push(body);
    }
    let mut addresses = HashMap::new();
    let mut bytes = Vec::new();
    for body in bodies.iter_mut().rev() {
        body.start = bytes.len();
        addresses.insert(body.name.clone(), body.start);
        bytes.extend(&body.bytes);
    }
    for body in &mut bodies {
        for (at, op) in &body.ops {
            if let Inst::Call(name) = op {
                let next = body.start + at + 5;
                let offset = addresses[name].checked_sub(next)
                    .and_then(|n| i32::try_from(n).ok())
                    .ok_or_else(|| format!("{}: x86_calls needs a forward, nonrecursive call to {name} in rel32 range", body.name))?;
                let data = offset.to_le_bytes();
                body.bytes[at + 1..at + 5].copy_from_slice(&data);
                bytes[next - 4..next].copy_from_slice(&data);
            }
        }
    }
    let source = proof::link(&bodies, &signatures, &addresses, &bytes);
    Ok(Image {
        bytes,
        source,
        objects,
        stack: Some(signatures["main"].need),
    })
}
