use super::{close, collect, signature, Unit, SLOTS};
use crate::syntax::{FnDef, Type};
use std::collections::BTreeMap;

fn range(f: &FnDef, result: &str, g: &super::Signature) -> Option<(u64, u64)> {
    let mut ranges = BTreeMap::new();
    let mut order = [[None; SLOTS]; SLOTS];
    for condition in f.requires.iter().chain(&f.ensures) {
        collect(condition, g, &mut ranges, &mut order, Some(result));
    }
    if !close(&mut ranges, order) {
        return None;
    }
    let v = ranges.get(result)?;
    (v.min > 0 || v.max < u64::MAX).then_some((v.min, v.max))
}

pub(super) fn prove_for(unit: &Unit, public: &str) -> Option<((u64, u64), String, String)> {
    if unit.trusted || unit.again || unit.back.is_some() || !unit.cycle.is_empty() {
        return None;
    }
    let f = crate::modular::declared(&unit.face).ok()?;
    let (result, Type::Name(ty, None)) = f.result.as_ref()? else {
        return None;
    };
    if !f.public
        || f.name != unit.name
        || f.reads.is_some()
        || f.conv.is_some()
        || f.signed_abi.is_some()
        || crate::lower::limit(ty).is_none()
    {
        return None;
    }
    let g = signature(f).ok()?;
    if !g.unique.is_empty() || g.before.contains_key(result) {
        return None;
    }
    let (min, max) = range(f, result, &g)?;
    let mut props = Vec::new();
    if min > 0 {
        props.push(format!("{min} <= v_{result}"));
    }
    if max < u64::MAX {
        props.push(format!("v_{result} <= {max}"));
    }
    let name = &unit.name;
    let args = g.args.join(" ");
    let pre = format!("pel_{name}_requires {args}");
    let post = format!("pel_{name}_ensures {args} v_{result}");
    let statement = format!(
        "!{} (v_{result}:num). {pre} ==> {post} ==> {}",
        g.list,
        props.join(" /\\ ")
    );
    let hash = pel_digest::hex(&pel_digest::sha256(
        format!("{public}\n{statement}").as_bytes(),
    ));
    let label = format!("pel_{name}_bound_result_{hash}");
    let solve = if props.len() == 1 {
        "arith"
    } else {
        "conjs >> arith"
    };
    let proof=format!("\ntheorem {label}: {statement}\nproof\n  intro; have pre \"{pre}\" {{ assumption }}; have post \"{post}\" {{ assumption }}; unfold_at pre [pel_{name}_requires_def]; unfold_at post [pel_{name}_ensures_def]; {solve}\nqed\n");
    Some(((min, max), label, proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn result(clause: &str) -> Option<(u64, u64)> {
        let text = format!("pub trust fn provide(x: usize, y: usize) -> (r: usize) {clause};");
        let items = crate::syntax::parse(&text).unwrap();
        let f = crate::modular::declared(&items).unwrap();
        range(f, "r", &signature(f).unwrap())
    }

    #[test]
    fn only_unconditional_postconditions_supply_results() {
        assert_eq!(result("ensures r < 256"), Some((0, 255)));
        assert_eq!(result("ensures 3 <= r, r + 2 <= 9"), Some((3, 7)));
        assert_eq!(result("requires x <= 256 ensures r < x"), Some((0, 255)));
        assert_eq!(
            result("requires x < y, y <= 8 ensures r == x"),
            Some((0, 7))
        );
        assert_eq!(result("ensures x == 0 ==> r < 256"), None);
        assert_eq!(result("ensures r < 256 || x == 0"), None);
        assert_eq!(result("ensures r == x"), None);
        assert_eq!(result("ensures r < 16, 16 <= r"), None);
    }
}
