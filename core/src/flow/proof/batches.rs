use super::{plain, Claim, Fact, Flow, Item, Node, Reason, Region, Size, Slot, Term};
use crate::model::Cmp;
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

pub(super) fn paired(flow: &Flow, first: &Claim, next: Option<&Item>) -> Option<(String, Claim)> {
    let Item::Need(_, Reason::Assertion, second) = next? else {
        return None;
    };
    let proof = prove(flow, first, second).or_else(|| prove(flow, second, first))?;
    Some((proof, second.clone()))
}

fn prove(flow: &Flow, front: &Claim, tail: &Claim) -> Option<String> {
    let (p, zero, high) = front.bound?;
    let (t, from, cap) = tail.bound?;
    if !front.guards.is_empty()
        || !tail.guards.is_empty()
        || from != high
        || flow.number(zero) != Some(0)
    {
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
    let [a, b, cap] = [low, high, cap].map(|x| flow.show(x, &plain));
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
    let same =
        matches!(flow.node(rhs), Node::Load(m, r, _, s) if (m, r, s) == (original, region, size));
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
        writeln!(proof, "    apply {rule} \"{value}\" \"{a}\" \"{at}\" {{ arith }} {{ arith }} {{ {load} }}{limit}").ok()?;
    }
    let params = format!("\"{read}\" \"{value}\" \"{a}\" \"{b}\" \"{old}\" \"{new}\"");
    let first = flow.announce(front, &plain);
    let rest = flow.announce(tail, &plain);
    write!(
        proof,
        r#"    apply chunk_start }}
  have front "!j. 0 <= j ==> j < {b} ==> {read} {new} j = {value} j"
  {{ apply chunk_front {params} {{ assumption }} {{ unfold [{def}]; assumption }} }}
  have tail "!j. {b} <= j ==> j < {cap} ==> {read} {new} j = {read} h j"
  {{ apply chunk_tail {params} "{cap}" "h" {{ assumption }} {{ unfold [{def}]; assumption }} }}
  unfold_at front [{def}]; unfold_at tail [{def}]
  have filled "{first}" {{ assumption }}
  have framed "{rest}" {{ assumption }}"#
    )
    .ok()?;
    Some(proof)
}
