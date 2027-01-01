use super::{plain, Claim, Fact, Flow, Item, Node, Reason, Region, Size, Slot, Term};
use crate::flow::{bytes, Logic};
use crate::model::{Cmp, Signature};
use std::fmt::Write;

fn projection(flow: &Flow, read: Term, variable: usize) -> Option<(Term, Region, Size)> {
    let Node::Load(memory, region, offset, size) = flow.node(read) else {
        return None;
    };
    let index = match (size, flow.node(offset)) {
        (Size::Byte, _) => offset,
        (Size::Quad, _) => return None,
        (_, Node::Mul(i, k)) if flow.number(k) == Some(size.bytes()) => i,
        _ => return None,
    };
    (flow.node(index) == Node::Param(variable)).then_some((memory, region, size))
}

pub(super) fn paired(
    flow: &Flow,
    why: Reason,
    first: &Claim,
    next: Option<&Item>,
) -> Option<String> {
    let Item::Need(_, other, second) = next? else {
        return None;
    };
    if !matches!(why, Reason::Assertion | Reason::Invariant) || *other != why {
        return None;
    }
    prove(flow, first, second).or_else(|| prove(flow, second, first))
}

fn prove(flow: &Flow, front: &Claim, tail: &Claim) -> Option<String> {
    let (p, start, high) = front.bound?;
    let (t, from, cap) = tail.bound?;
    if !front.guards.is_empty() || !tail.guards.is_empty() || from != high {
        return None;
    }
    let (low, by) = match flow.node(high) {
        Node::Add(low, by) => (low, by),
        Node::Mul(h, by) => {
            let Node::Add(q, one) = flow.node(h) else {
                return None;
            };
            if flow.number(one) != Some(1) {
                return None;
            }
            (*flow.ids.get(&Node::Mul(q, by))?, by)
        }
        _ => return None,
    };
    let n = flow.number(by)?;
    let Fact(output, Cmp::Eq, rhs) = front.goal else {
        return None;
    };
    let Fact(now, Cmp::Eq, old) = tail.goal else {
        return None;
    };
    let (after, region, size) = projection(flow, output, p)?;
    let (original, b, w) = projection(flow, old, t)?;
    if (region, size) != (b, w)
        || flow.node(original) != Node::Memory
        || projection(flow, now, t)? != (after, region, size)
    {
        return None;
    }
    let mut before = after;
    for _ in 0..n {
        let Node::Store(m, b, _, _, w) = flow.node(before) else {
            return None;
        };
        if (region, size) != (b, w) {
            return None;
        }
        before = m;
    }
    let base = plain(Slot::Arg(region.0));
    let binder = plain(Slot::Param(p));
    let value = format!("(\\{binder}. {})", flow.show(rhs, &plain));
    let [start, a, b, cap] = [start, low, high, cap].map(|x| flow.show(x, &plain));
    let [old, new] = [before, after].map(|m| flow.heap(m, region, &plain));
    let (read, rule, limit, def) = if size == Size::Byte {
        (
            format!("(chunk_octet {base})"),
            format!("chunk_put \"{base}\""),
            "",
            "chunk_octet_def",
        )
    } else {
        let bytes = size.bytes();
        (
            format!("(chunk_word {bytes} {base})"),
            format!("chunk_store \"{bytes}\" \"{base}\""),
            " { rewrite [read_limits]; arith }",
            "chunk_word_def",
        )
    };
    let read_value = match flow.node(rhs) {
        Node::Bits(_, input, _) | Node::Mod(input, _) if size == Size::Byte => input,
        _ => rhs,
    };
    let same = matches!(flow.node(read_value), Node::Load(m, r, _, s) if (m, r, s) == (original, region, size));
    let mut proof = String::new();
    let load = if same {
        let access = |m: &str| {
            if size == Size::Byte {
                format!("{m} ({base} + j)")
            } else {
                format!("load {} {m} ({base} + j * {})", size.bytes(), size.bytes())
            }
        };
        writeln!(
            proof,
            "have unmoved \"!j. {a} <= j ==> j < {cap} ==> {} = {}\" {{ assumption }}",
            access(&old),
            access("h")
        )
        .ok()?;
        "apply unmoved >> arith"
    } else {
        "simp"
    };
    writeln!(
        proof,
        "have group \"chunk {read} {value} {a} {b} {old} {new}\"\n  {{"
    )
    .ok()?;
    for j in (0..n).rev() {
        let at = match j {
            0 => a.clone(),
            _ => format!("({a} + {j})"),
        };
        let how = if same && read_value != rhs {
            format!("have here \"{old} ({base} + {at}) = h ({base} + {at})\" {{ {load} }}; rewrite [here]")
        } else {
            load.into()
        };
        writeln!(proof, "    apply {rule} \"{value}\" \"{a}\" \"{at}\" {{ arith }} {{ arith }} {{ {how} }}{limit}").ok()?;
    }
    let params = format!("\"{read}\" \"{value}\" \"{a}\" \"{b}\" \"{old}\" \"{new}\"");
    let first = flow.announce(front, &plain);
    let rest = flow.announce(tail, &plain);
    write!(
        proof,
        r#"    apply chunk_start }}
  have front "!j. {start} <= j ==> j < {b} ==> {read} {new} j = {value} j"
  {{ apply chunk_front {params} "{start}" {{ assumption }} {{ unfold [{def}]; assumption }} }}
  have tail "!j. {b} <= j ==> j < {cap} ==> {read} {new} j = {read} h j"
  {{ apply chunk_tail {params} "{cap}" "h" {{ assumption }} {{ unfold [{def}]; assumption }} }}
  unfold_at front [{def}]; unfold_at tail [{def}]
  have filled "{first}" {{ assumption }}
  have framed "{rest}" {{ assumption }}"#
    )
    .ok()?;
    Some(proof)
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Map {
    logic: Logic,
    mask: u64,
    modulus: Option<u64>,
}

impl Map {
    fn read(flow: &Flow, value: Term) -> Option<(Term, Option<Self>)> {
        let (input, map) = match flow.node(value) {
            Node::Bits(logic, input, c) => (
                input,
                Self {
                    logic,
                    mask: flow.number(c)?,
                    modulus: None,
                },
            ),
            Node::Mod(input, c) => {
                let n = flow.number(c)?;
                if !n.is_power_of_two() || n > 256 {
                    return None;
                }
                (
                    input,
                    Self {
                        logic: Logic::And,
                        mask: n - 1,
                        modulus: Some(n),
                    },
                )
            }
            Node::Load(..) => return Some((value, None)),
            _ => return None,
        };
        Some((input, Some(map)))
    }
}

pub(super) fn transfer(
    flow: &Flow,
    signature: &Signature,
    stores: &[Term],
    spots: &[(String, String)],
    raw: &str,
) -> Option<String> {
    let mut steps = String::from("{ ");
    let mut mapped = None;
    let mut small = String::from("assumption | arith");
    let mut close = "rewrite [store_def] }";
    let mut word = raw.to_string();
    for (k, (&x, (_, dst))) in stores.iter().zip(spots).enumerate() {
        let Node::Store(_, _, _, value, size) = flow.node(x) else {
            return None;
        };
        let Some((Node::Load(memory, region, offset, Size::Byte), operation)) =
            Map::read(flow, value).map(|(source, op)| (flow.node(source), op))
        else {
            let literal = flow.number(value).is_some();
            let value = flow.show(value, &plain);
            let rule = match size {
                Size::Byte => "chunk_store_byte",
                Size::Half => "chunk_store_half",
                _ => return None,
            };
            let rest = (stores.len() - k - 1) as u64 * size.bytes();
            write!(steps, "apply {rule} \"{rest}\" \"{dst}\" \"{value}\" {{ arith }} {{ arith }} {{ arith }} ").ok()?;
            if !literal && rest != 0 {
                let base = 1_u64 << (8 * size.bytes());
                let factor = ((1_u64 << (8 * rest)) - 1) / (base - 1);
                let next = format!("({value} * {factor})");
                write!(steps, "have rest{k} \"DIV {word} {base} = {next}\" {{ apply arith_div \"{word}\" \"{base}\" \"{next}\" \"{value}\" >> arith }}; rewrite [rest{k}]; ").ok()?;
                word = next;
            }
            continue;
        };
        if size != Size::Byte {
            return None;
        }
        if k == 0 {
            mapped = operation;
            if let Some(Map {
                logic,
                mask,
                modulus,
            }) = mapped
            {
                let (_, op, rule) = bytes::operator(logic)?;
                let base = super::word(region.0);
                let len = signature.room(region);
                let heap = flow.heap(memory, region, &plain);
                let index = flow.show(offset, &plain);
                write!(steps, "have mapped \"{raw} = load 8 (\\a. {op} ({heap} a) {mask}) ({base} + {index})\" {{ apply chunk_map \"{base}\" \"{len}\" \"{index}\" \"{op}\" \"{mask}\" {{ apply fan_{rule} }} {{ assumption }} {{ arith }} {{ arith }} {{ unfold [fan_def]; arith }} }}; rewrite [mapped]; ").ok()?;
                if let Some(n) = modulus {
                    let bits = n.trailing_zeros();
                    write!(steps, "have cut \"!x. BAND x {mask} = MOD x {n}\" {{ intro; apply mask_low \"x\" \"{bits}\" >> simp [pow2_num] }}; ").ok()?;
                    close = "rewrite [store_def, cut] }";
                }
                small = format!("apply byte_{rule} >> {{ assumption | arith }}");
            }
        } else if mapped != operation {
            return None;
        }
        let src = flow.place(region, offset, &plain);
        write!(steps, "apply transfer_octet \"{}\" \"{dst}\" \"{src}\" {{ arith }} {{ arith }} {{ arith }} {{ {small} }} ", stores.len() - k - 1).ok()?;
    }
    Some(steps + close)
}
