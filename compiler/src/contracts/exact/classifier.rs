use super::{Derived, Expr, Node, Output, Path};
use crate::contracts::same;
use crate::ir::{Comparison, End, Graph, Op, StaticData, WORD};
use crate::range::literals::{cases, Key, Literals, VIEW};
use crate::tree::{ResultType, Type};
use std::fmt::Write;

const MAX_CASES: usize = 48;

fn guards(g: &Graph) -> Option<()> {
    let prefix = g.blocks.first()?.steps.get(..g.body.1)?;
    if prefix.is_empty() {
        return g.contract.pre.is_empty().then_some(());
    }
    let mut expected = g.contract.pre.iter();
    let mut path = Path::new(g);
    path.slots[0] = Some(Expr::new(VIEW, Node::Input(0)));
    let mut out = Output {
        contract: &g.contract,
        premises: None,
        clauses: Vec::new(),
        in_loop: false,
        checks: None,
    };
    for s in prefix {
        match s.op {
            Op::Guard(v) if s.value.is_none() => {
                g.regs.get(v)?;
                if !same(expected.next()?, &path.get(v).ok()?.term) {
                    return None;
                }
                continue;
            }
            Op::Constant(_) | Op::Load(0) => {}
            Op::Len(v) => {
                g.regs.get(v)?;
            }
            Op::Binary(op, x, y) => {
                Comparison::from_binary(op)?;
                g.regs.get(x)?;
                g.regs.get(y)?;
            }
            _ => return None,
        }
        path.step(g, s, &mut out).ok()?;
    }
    (expected.next().is_none() && out.clauses.is_empty()).then_some(())
}

fn caller(g: &Graph) -> Option<&str> {
    let [input, literals] = g.places.as_slice() else {
        return None;
    };
    let [name] = g.contract.names.as_slice() else {
        return None;
    };
    let [arg] = g.sig.parameters.as_slice() else {
        return None;
    };
    if g.sig.result != ResultType::Value(WORD)
        || name != &input.name
        || !arg.groups.is_empty()
        || !matches!(arg.leaves.as_slice(), [leaf] if leaf.ty == VIEW && !leaf.address)
        || g.data != StaticData::Local(1)
        || g.uses_le_view
        || g.uses_local_array
        || g.local_bytes != 0
        || g.blocks.len() > MAX_CASES * 2 + 1
        || g.regs.len() > 512
        || [input, literals].iter().any(|p| {
            p.ty != VIEW
                || p.mutable
                || p.home.is_some()
                || p.address.is_some()
                || p.parent.is_some()
                || p.reborrow.is_some()
        })
    {
        return None;
    }
    let mut seen = vec![false; g.regs.len()];
    let mut incoming = vec![false; g.blocks.len()];
    *incoming.first_mut()? = true;
    for block in &g.blocks {
        if block.unwind.is_some() || block.steps.len() > 128 {
            return None;
        }
        match block.end {
            End::Branch(_, yes, no) => {
                for target in [yes, no] {
                    if std::mem::replace(incoming.get_mut(target)?, true) {
                        return None;
                    }
                }
            }
            End::Return(Some(_), None) => {}
            _ => return None,
        }
        for s in &block.steps {
            if s.error.is_some() {
                return None;
            }
            let Some(v) = s.value else {
                if !matches!(s.op, Op::Guard(_)) {
                    return None;
                }
                continue;
            };
            let reg = g.regs.get(v)?;
            let source = match s.op {
                Op::Load(0) if reg.ty == VIEW => Some(0),
                Op::Bytes(_) if reg.ty == VIEW => Some(1),
                Op::Call(..) | Op::Binary(..) if reg.ty == Type::Bool => None,
                Op::Len(_) if reg.ty == WORD => None,
                Op::Constant(n) => {
                    if !matches!(reg.ty, Type::Number(u) if u.unsigned()) || n > reg.ty.maximum() {
                        return None;
                    }
                    None
                }
                _ => return None,
            };
            if reg.from != source || std::mem::replace(&mut seen[v], true) {
                return None;
            }
        }
    }
    guards(g)?;
    Some(name)
}

fn literal(key: Key) -> String {
    let bytes = key.value.to_le_bytes();
    let bytes = &bytes[..key.width];
    if bytes.iter().all(|b| (b' '..=b'~').contains(b)) {
        let mut text = String::from("b\"");
        for &b in bytes {
            if matches!(b, b'"' | b'\\') {
                text.push('\\');
            }
            text.push(char::from(b));
        }
        text.push('"');
        text
    } else {
        format!("0x{:0width$x}", key.value, width = 2 * key.width)
    }
}

pub(in crate::contracts) fn derive(
    g: &Graph,
    symbol: &str,
    functions: &[Graph],
) -> Option<Derived> {
    let input = caller(g)?;
    let mut name = String::from("code");
    while name == input || name == symbol || name == g.symbol() {
        name.push('_');
    }
    let mut definition = format!("spec fn {name}(word: usize) -> usize {{\n");
    let mut literals = Literals::default();
    let mut shape = None;
    let mut count = 0;
    let other = cases(g, |id, fixed, bytes, answer| {
        let key = literals.accepted(functions, id, fixed, bytes)?;
        let layout = (key.width, key.mask);
        if !matches!(key.width, 1 | 2 | 4 | 8)
            || *shape.get_or_insert(layout) != layout
            || count == MAX_CASES
        {
            return None;
        }
        let head = if count == 0 { "if" } else { "else if" };
        writeln!(
            definition,
            "    {head} word == {} {{ {answer} }}",
            literal(key)
        )
        .ok()?;
        count += 1;
        Some(())
    })?;
    if g.blocks.len() != 2 * count + 1 {
        return None;
    }
    let (width, mask) = shape?;
    writeln!(definition, "    else {{ {other} }}\n}}\n").ok()?;
    let bits = 8 * width;
    let mut read = format!("{input}[0: le u{bits}]");
    if mask != u64::MAX >> (64 - bits) {
        write!(read, " & 0x{mask:0digits$x}", digits = 2 * width).ok()?;
    }
    Some(Derived {
        definition,
        clauses: vec![
            format!("{input}.len() == {width} ==> result == {name}({read})"),
            format!("{input}.len() != {width} ==> result == {other}"),
        ],
    })
}
