use super::classify::direct;
use crate::ir::{checked_success, Actual, End, Graph, Label, Op, Step, Value, WORD};
use crate::tree::{Type, Unit};
use std::collections::BTreeMap;

const VIEW: Type = Type::View(Unit::BYTE, true);

pub(crate) type Site = (Label, usize);

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Pair {
    pub first: Site,
    pub second: Site,
    pub select: usize,
    pub update: usize,
}

fn call(g: &Graph, step: &Step, view: Value) -> Option<(usize, Value)> {
    let Op::Call(id, args) = &step.op else {
        return None;
    };
    let v = step.value?;
    (matches!(args.as_slice(), [Actual::Value(x)] if *x == view)
        && step.error.is_none()
        && g.regs.get(v)?.ty == WORD)
        .then_some((*id, v))
}

fn pair(g: &Graph, incoming: &[usize], at: Label) -> Option<Pair> {
    let b = &g.blocks[at];
    let End::Branch(test, yes, _) = b.end else {
        return None;
    };
    let part = checked_success(b, test)?;
    let Op::Part(input, low, high) = part.op else {
        return None;
    };
    if yes == 0 || *incoming.get(yes)? != 1 || g.regs.get(part.value?)?.ty != VIEW {
        return None;
    }
    let next = g.blocks.get(yes)?.steps.first()?;
    let (update, _) = call(g, next, part.value?)?;
    let prefix = &b.steps[..b.steps.len() - 3];
    let first = prefix
        .iter()
        .rposition(|step| matches!(step.op, Op::Call(..)))?;
    let base = &prefix[first.checked_sub(1)?];
    let Op::Load(storage) = base.op else {
        return None;
    };
    if direct(g, storage)?.ty != VIEW || base.error.is_some() || g.regs.get(base.value?)?.ty != VIEW
    {
        return None;
    }
    let (select, n) = call(g, &prefix[first], base.value?)?;
    #[derive(Clone, Copy, PartialEq)]
    enum Fact {
        Buffer,
        Zero,
        Count,
    }
    use Fact::*;
    let mut slots = BTreeMap::from([(storage, Buffer)]);
    let mut values = BTreeMap::from([(base.value?, Buffer), (n, Count)]);
    for step in &prefix[first + 1..] {
        if step.error.is_some() {
            return None;
        }
        let fact = match step.op {
            Op::Load(p) => *slots.get(&p)?,
            Op::Constant(0) => Zero,
            Op::Bind(p, v) if step.value.is_none() && direct(g, p)?.ty == WORD => {
                let f = *values.get(&v)?;
                if f == Buffer {
                    return None;
                }
                slots.insert(p, f);
                continue;
            }
            _ => return None,
        };
        let out = step.value?;
        if g.regs.get(out)?.ty != (if fact == Buffer { VIEW } else { WORD }) {
            return None;
        }
        values.insert(out, fact);
    }
    (*values.get(&input)? == Buffer && *values.get(&low)? == Zero && *values.get(&high)? == Count)
        .then_some(Pair {
            first: (at, first),
            second: (yes, 0),
            select,
            update,
        })
}

pub(crate) fn pairs(g: &Graph) -> Vec<Pair> {
    if !g
        .blocks
        .iter()
        .any(|b| matches!(b.steps.first().map(|s| &s.op), Some(Op::Call(..))))
    {
        return Vec::new();
    }
    let mut incoming = vec![0; g.blocks.len()];
    for block in &g.blocks {
        match block.end {
            End::Jump(j) => incoming[j] += 1,
            End::Branch(_, t, f) => {
                incoming[t] += 1;
                incoming[f] += 1;
            }
            _ => {}
        }
    }
    (0..g.blocks.len())
        .filter_map(|i| pair(g, &incoming, i))
        .collect()
}

type Bytes = [Option<u8>; 256];

pub(crate) fn composed(filter: &Bytes, update: &Bytes) -> Option<Bytes> {
    let mut table = *filter;
    for cell in table.iter_mut().flatten() {
        *cell = update[usize::from(*cell)]?;
    }
    Some(table)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn all_possible_emitted_bytes_must_pass_the_second_domain() {
        let first = std::array::from_fn(|i| (i >= 128).then_some((i & 127) as u8));
        let mut second = std::array::from_fn(|i| (i <= 127).then_some((i + 1) as u8));
        let combined = composed(&first, &second).unwrap();
        for i in 0..128 {
            assert_eq!(combined[i], None);
            assert_eq!(combined[i + 128], Some((i + 1) as u8));
        }
        second[127] = None;
        assert!(composed(&first, &second).is_none());
        assert_eq!(composed(&[None; 256], &second), Some([None; 256]));
    }

    fn count(body: &str) -> usize {
        let source = format!(
            "
           fn a(b:&mut[u8])->usize {{return 0;}}
           fn e(b:&mut[u8])->usize {{return b.len();}}
           pub fn f(b:&mut[u8], z:&mut[u8], n:usize)->usize {{ {body} }}
        "
        );
        let module = crate::build(&source).unwrap();
        pairs(&module.graphs[module.find("f").unwrap()]).len()
    }

    #[test]
    fn paired_calls_need_the_same_prefix_and_no_intervening_observations() {
        assert_eq!(count("let i=a(b); return e(b[..i]);"), 1);
        assert_eq!(count("let i=a(b); let j=i; return e(b[0..j]);"), 1);
        for code in [
            "let i=a(b); return e(z[..i]);",
            "let i=a(b); return e(b[..n]);",
            "let i=a(b); return e(b[1..i]);",
            "let i=a(b); let x=b[0]; return e(b[..i]);",
            "let i=a(b); b[0]=22; return e(b[..i]);",
            "let i=a(b); let d=1/n; return e(b[..i]);",
            "let i=a(b); if n>0 {return n;} return e(b[..i]);",
            "let mut i=a(b); i=0; return e(b[..i]);",
            "let i=a(b); return e(b[..i+1]);",
            "let i=a(b); let j=a(z); return e(b[..i]);",
        ] {
            assert_eq!(count(code), 0, "{code}");
        }
    }
}
